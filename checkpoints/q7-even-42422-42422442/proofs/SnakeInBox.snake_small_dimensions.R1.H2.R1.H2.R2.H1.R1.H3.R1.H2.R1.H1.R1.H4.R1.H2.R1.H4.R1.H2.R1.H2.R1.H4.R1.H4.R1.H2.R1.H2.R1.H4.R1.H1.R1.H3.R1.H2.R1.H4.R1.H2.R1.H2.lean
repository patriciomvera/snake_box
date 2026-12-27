import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s36250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 8781541983078813581350) (lf 57349)) (node (lf 1433647) (lf 109956800512067) (lf 1433647) (lf 1433647)) (node (lf 5167996939) (lf 1080959575597416494) (lf 5167996939) (lf 5167996939)) (node (lf 1621357445551784008) (lf 1130531062167699512) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 80396297311661228071944203) (lf 3178869) (lf 127557308317776) (lf 80396297311661228071944203)) (node (lf 9002857885867424759956) (lf 1135039060579942512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432137) (lf 900819986669961270) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735783) (lf 6051198663690790535176) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 819749701120606252) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 7896125283639350624284) (lf 4362575925) (lf 4362575925)) (node (lf 6510288969) (lf 9298167929425630068808) (lf 6510288969) (lf 6510288969)) (node (lf 69826975162455) (lf 91268860657676) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 15369347237) (lf 963869282075697204) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 9371846803936382615596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 1130531059214909452) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 7969876226739257507860) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3490125) (lf 8707755016679445807160) (lf 1597587)) (node (lf 1071952929991475342) (lf 112161125466188) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947140) (lf 8264961099116549947444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 13154345028) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505339063) (lf 9297933718055750565916) (lf 135802505339063) (lf 135802505339063)) (node (lf 1089988771729391762) (lf 8855446061760190873654) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7584211053) (lf 7969732104954111623176) (lf 7584211053) (lf 7584211053))) (node (node (lf 5972860937) (lf 1008913530458210348) (lf 5972860937) (lf 5972860937)) (node (lf 12685058205) (lf 9371954881531346681884) (lf 12685058205) (lf 12685058205)) (node (lf 1810643) (lf 9298239989218691383372) (lf 1810643) (lf 1810643)) (node (lf 135805189939383) (lf 114358605185036) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15503581351) (lf 900819991971561526) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 8855446056262632734764) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1130538755930636302) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 130851816718356) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 8560181070686570725444) (lf 10000375941)) (node (lf 7717969971) (lf 117660831105108) (lf 7717969971) (lf 7717969971)) (node (lf 130305886822541) (lf 8855337974269622157364) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 1130538760359821392) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1006739465) (lf 819744752848519196) (lf 1006739465) (lf 1006739465)) (node (lf 3825655861) (lf 7527082315773431414812) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254343) (lf 9298077853035035983936) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507124957392) (lf 7674737322161552801800) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10537312397) (lf 878307492130979886) (lf 10537312397) (lf 10537312397)) (node (lf 12819292335) (lf 7084360466799689891884) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 9372026971011221946454) (lf 6241755165) (lf 6241755165)) (node (lf 135255501242552) (lf 91268994875406) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 15637880969) (lf 1144021519950659638) (lf 15637880969) (lf 15637880969)) (node (lf 57729259970569) (lf 7084369475098456277038) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1130504671606538262) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 7969885235038023893014) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 8707800060372300988486) (lf 9597689991)) (node (lf 93091568025198314593337364) (lf 1135024764781297750) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130855844004038) (lf 9298122882434240004148) (lf 130855844004038) (lf 130855844004038)) (node (lf 139104127393965) (lf 1130537662861443182) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 7379562406379015110684) (lf 516147) (lf 516147)) (node (lf 135804116066455) (lf 9372081002112122585152) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 78074720927756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15033958556) (lf 1144009973803499566) (lf 15033958556) (lf 15033958556)) (node (lf 1630403) (lf 9297978762848117375020) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 1130522262853320712) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1139548161054703836) (lf 8559964871516177481748) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1417261) (lf 1008911876090257472) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 9371810776238875213870) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 16845668388) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 101166076067876) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 8560262118987189125158) (lf 1138821)) (node (lf 3154436111) (lf 963880284506996808) (lf 3154436111) (lf 3154436111)) (node (lf 13758980235) (lf 8855401021365870575662) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 1130538758749208632) (lf 15638257865) (lf 15638257865))) (node (node (lf 909820592747806859) (lf 3228023) (lf 135253889826896) (lf 909820592747806859)) (node (lf 1499191) (lf 1144052852273938499) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 9298059833138968330294) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735727) (lf 7674512142180183867400) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642899) (lf 878307491996762156) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 9371864809538799108124) (lf 4094074925) (lf 4094074925)) (node (lf 15101272265) (lf 9372081006510169096264) (lf 15101272265) (lf 15101272265)) (node (lf 13798700558169410289718) (lf 8560117989505461846028) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99517413499013) (lf 1080962877555081268) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504451858498) (lf 8855355984270085161004) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925351) (lf 1130485979371716622) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 7674737328758622568468) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 7969930289725995352120) (lf 2483101701)) (node (lf 4362461229) (lf 963882483530252364) (lf 4362461229) (lf 4362461229)) (node (lf 100344827939107644646129676) (lf 7379562419573154644020) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943787) (lf 972886377069330459) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095354028164) (lf 3408255) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 100617327796375) (lf 7084333436405832597532) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972254741) (lf 9372026953419035902006) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194665) (lf 7231952413996934955016) (lf 7584194665) (lf 7584194665))) (node (node (lf 1261056275651919880) (lf 1135001675037114412) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16980091037) (lf 6641611587432091074604) (lf 16980091037) (lf 16980091037)) (node (lf 2056403) (lf 1080981565829988436) (lf 2056403) (lf 2056403)) (node (lf 16577896633) (lf 127552744914956) (lf 16577896633) (lf 16577896633))) (node (node (lf 127005875364007) (lf 100066497560630) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 9372026947921477763116) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 1130494775867523092) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 90170020102166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 8560226106682844512324) (lf 13221666949)) (node (lf 16308936883) (lf 131948912214083) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 7896125296833490157620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 1130534362850115672) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5435940873) (lf 864776894858919964) (lf 5435940873) (lf 5435940873)) (node (lf 12416639157) (lf 8855247889082935050268) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151174) (lf 1080969471202066496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 7969930263337716285448) (lf 16577896691) (lf 16577896691))) (node (node (lf 14832345229) (lf 918829992434565166) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 7896017206044386557996) (lf 17114325167) (lf 17114325167)) (node (lf 15101304989) (lf 9372081019704308629600) (lf 15101304989) (lf 15101304989)) (node (lf 1040507) (lf 7969876223440722624526) (lf 1040507) (lf 1040507))) (node (node (lf 1044936279761125512) (lf 918839882200645667) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745161) (lf 7896026214343152943150) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 1130517865746268182) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 8560226081394077073430) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3260777) (lf 8781623065464292442182) (lf 10134610055)) (node (lf 99517816152213) (lf 1144031966183538774) (lf 99517816152213) (lf 99517816152213)) (node (lf 130855441318030) (lf 9298239976024551850036) (lf 130855441318030) (lf 130855441318030)) (node (lf 9298240007368015970476) (lf 16846323828) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5704425491) (lf 1080949679992627228) (lf 5704425491) (lf 5704425491)) (node (lf 1564861) (lf 8265006121918684200988) (lf 1564861) (lf 1564861)) (node (lf 1108004270018969750) (lf 9298077857433082495048) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13724904574675183108148) (lf 7231790286609372577804) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 417827) (lf 878301994975412276) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 864785692092792876) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305049) (lf 639588121155059724) (lf 15101305049) (lf 15101305049)) (node (lf 9335178535360133824700) (lf 6789149498030877360148) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7315234829) (lf 1080969471201927232) (lf 7315234829) (lf 7315234829)) (node (lf 128107668971721) (lf 8265042160611307880494) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 1130517866820010022) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 8560262117887677497380) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 130853024677926) (lf 1138823)) (node (lf 61026049810471) (lf 1080973869248479299) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 9298167915131978907694) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 936856480001851419) (lf 15638241481) (lf 15638241481))) (node (node (lf 3020136461) (lf 3449251) (lf 134154915053656) (lf 3020136461)) (node (lf 65424767508503) (lf 6715389547731715719196) (lf 65424767508503) (lf 65424767508503)) (node (lf 132506252353741) (lf 8855355989767643299894) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 6051207670890045292552) (lf 17114718439) (lf 17114718439))) (node (node (lf 963870385950048390) (lf 918828892922937388) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107757) (lf 1134992876326518812) (lf 8389107757) (lf 8389107757)) (node (lf 761931) (lf 1135019264605585484) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 7969876222341210996748) (lf 16577880247) (lf 16577880247))) (node (node (lf 8412526040113556504708) (lf 1135014320561684532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 1008900880974118956) (lf 14430052551) (lf 14430052551)) (node (lf 1990891) (lf 1130511268139532302) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 7969930269934786052116) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 118759604551736) (lf 4630618117)) (node (lf 7583834159) (lf 1080976068271767619) (lf 7583834159) (lf 7583834159)) (node (lf 130305886871693) (lf 8265006135112823734324) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478765) (lf 1130537660177088582) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828892453707908) (lf 774704902311346204) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7010591510958326464662) (lf 7895990175650529263644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 8265042170506912530496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 9076626821371245559816) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237595) (lf 1144021519279570988) (lf 237595) (lf 237595)) (node (lf 8523358271) (lf 7527055302971760164908) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 1135030259721961556) (lf 6510321749) (lf 6510321749)) (node (lf 16443580633) (lf 6789068429939049660430) (lf 16443580633) (lf 16443580633))) (node (node (lf 11208532105) (lf 1008906378532118582) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745223) (lf 7379508373079091216430) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 1130511268542185492) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 7231952421693516349462) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 8707836088069808390212) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 138551552344148) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027415695) (lf 9371864822732938641460) (lf 14027415695) (lf 14027415695)) (node (lf 132507057823949) (lf 1130533264412213352) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 663565) (lf 900827138327379996) (lf 663565) (lf 663565)) (node (lf 1515703) (lf 7379517370382741323804) (lf 1515703) (lf 1515703)) (node (lf 135804250415315) (lf 8855401031261475225664) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 118756383326216) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237135) (lf 1008901984982138926) (lf 1237135) (lf 1237135)) (node (lf 1441187619047702584) (lf 9371756731943835041836) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1135030266232406172) (lf 1130494775062216712) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2056435) (lf 7969930266636251168782) (lf 2056435) (lf 2056435))) (node (node (lf 3154485291) (lf 105558753935395) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 9371765740242601426990) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 1130534358420930582) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 129752439291926) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 129755660517446) (lf 13355901063)) (node (lf 101716973625493) (lf 1135030262339436640) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192781) (lf 7527136373262611120182) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 6789032397843495747592) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 1135014318951071772) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 7527172387765978988572) (lf 1564851) (lf 1564851)) (node (lf 48934106603593) (lf 1080973869248577608) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980549861) (lf 8559955859918876213260) (lf 16980549861) (lf 16980549861))) (node (node (lf 1466531) (lf 900818892459933748) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 9298023798844391161900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 828739305504964620) (lf 843877) (lf 843877)) (node (lf 14093884496544902398014) (lf 7231952420594004721684) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 130303739076749) (lf 1135012667535679552) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 918829987132964910) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 1130534359494672422) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 130852890460196) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3293515) (lf 107764488110136) (lf 1204363)) (node (lf 105015105872015) (lf 1135017070347386952) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162629) (lf 9372080992216517935150) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145161) (lf 1130531062973005892) (lf 16175145161) (lf 16175145161))) (node (node (lf 95118293049483) (lf 3391869) (lf 95118293049483) (lf 95118293049483)) (node (lf 93696104730989123407855638) (lf 774704903452196892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167571) (lf 1080963973643927606) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 7674521149379438624776) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825393673) (lf 107213927120940) (lf 3825393673) (lf 3825393673)) (node (lf 12953559213) (lf 9298122869240100470812) (lf 12953559213) (lf 12953559213)) (node (lf 778315) (lf 9371909871923351961676) (lf 778315) (lf 778315)) (node (lf 16577781975) (lf 108861046964236) (lf 16577781975) (lf 16577781975))) (node (node (lf 10847144907794593103878) (lf 864791188308672547) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503909063) (lf 8265105209906579554348) (lf 15503909063) (lf 15503909063)) (node (lf 1990819) (lf 1130531059349127182) (lf 1990819) (lf 1990819)) (node (lf 3358987) (lf 8560262109091584475156) (lf 3358987) (lf 3358987)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 130854232637496) (lf 9463472261)) (node (lf 925741) (lf 1144026463994478659) (lf 925741) (lf 925741)) (node (lf 121510062301325) (lf 7527172400960118521908) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792429645) (lf 1130531063778312272) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11745222795) (lf 878297595318222876) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 9371729701549977747484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400518164) (lf 918839882737614912) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1085498367919587536) (lf 7969876220142187741192) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478020865789331144716) (lf 819750793317302307) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575607) (lf 8855220876281263800364) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 1144052852273938516) (lf 6241820749) (lf 6241820749)) (node (lf 135256306680024) (lf 7969669057857863204878) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 15637733513) (lf 1135007172595253302) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874309) (lf 8264952088618760306734) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 1130531059751780372) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 101165136543766) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 129755526299716) (lf 4764852231)) (node (lf 64325255864341) (lf 1008923970718318659) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040681671) (lf 1135006070466052148) (lf 16040681671) (lf 16040681671)) (node (lf 132507057627309) (lf 16846225512) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 82814444134824463330082835) (lf 85767544659996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1581241) (lf 8264961085922410414108) (lf 1581241) (lf 1581241)) (node (lf 135804250415255) (lf 9298167925027583557696) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415221) (lf 134149546344456) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1581213) (lf 1080959579020197934) (lf 1581213) (lf 1581213)) (node (lf 581699) (lf 819749695819005996) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 891787497707888648) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347516) (lf 127552879132686) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11745452171) (lf 963875884313002048) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 7896071250339426730030) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 1130504672546062372) (lf 7986798663) (lf 7986798663)) (node (lf 3506485) (lf 91270471270436) (lf 3506485) (lf 3506485)))) (node (node (node (lf 598025) (lf 3285391) (lf 8707836094666878156880) (lf 598025)) (node (lf 134702859460757) (lf 1144037459110920259) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223433) (lf 8855301946572114755638) (lf 6510223433) (lf 6510223433)) (node (lf 13503584176538450182190) (lf 7674485120582419595272) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 85771907383428) (lf 783720904101576748) (lf 85771907383428) (lf 85771907383428)) (node (lf 2056371) (lf 8855337961075482624028) (lf 2056371) (lf 2056371)) (node (lf 5973401673) (lf 8855401035659521736776) (lf 5973401673) (lf 5973401673)) (node (lf 1135041812513980596) (lf 7674521151578461880332) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10773348923200854310916) (lf 98966985932852) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 7896107278036934131756) (lf 112713432342661) (lf 112713432342661)) (node (lf 876611) (lf 891789696731144204) (lf 876611) (lf 876611)) (node (lf 1148555360443678910) (lf 9002839851673342902292) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1062944631225090188) (lf 1144021520621748288) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443769480) (lf 9298077843139431333934) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551800420) (lf 1130511270958104632) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3506497) (lf 8781478932684030279718) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548871) (lf 3227973) (lf 108862791794726) (lf 548871)) (node (lf 3154468903) (lf 109964249694280) (lf 3154468903) (lf 3154468903)) (node (lf 12175328511995280900106) (lf 1135002771931168814) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16175145191) (lf 1130533261190987832) (lf 16175145191) (lf 16175145191))) (node (node (lf 9597722763) (lf 3195253) (lf 129756331606096) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 1144046255204073539) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206733) (lf 7896107283534492270646) (lf 15101206733) (lf 15101206733)) (node (lf 16175194343) (lf 6124985639985762959368) (lf 16175194343) (lf 16175194343))) (node (node (lf 3691175955) (lf 878301994438541356) (lf 3691175955) (lf 3691175955)) (node (lf 4362575917) (lf 8265060165114212745244) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509769) (lf 9371954905720602493000) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975162423) (lf 7231952416195958210572) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12148056197) (lf 1008905283517022260) (lf 12148056197) (lf 12148056197)) (node (lf 1026930679425286276) (lf 918828887621337132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990885) (lf 1130533258238197772) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 8560172037099036901396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 8781541992974418231352) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 112155823800387) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344237589254090412032012) (lf 8855256909476329340980) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 16845930564) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107859607) (lf 9371720694350722990108) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158341) (lf 9298167919530025418806) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856913489) (lf 90169080578056) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5973155861) (lf 1080958476085461027) (lf 5973155861) (lf 5973155861)) (node (lf 16980091061) (lf 9298239962830412316700) (lf 16980091061) (lf 16980091061)) (node (lf 1810635) (lf 9372026965513663807564) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 8560262104693537964044) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12282290311) (lf 900819985864613942) (lf 12282290311) (lf 12282290311)) (node (lf 44535120453701) (lf 9298167914032467279916) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 16845488142) (lf 7047258181) (lf 7047258181)) (node (lf 3358995) (lf 134150351650836) (lf 3358995) (lf 3358995)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 8707755023276515573828) (lf 11074117765)) (node (lf 92487031301390908245950482) (lf 123156241842260) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898132676) (lf 9298059832039456702516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091627) (lf 16846028880) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 122893) (lf 819740898585133084) (lf 122893) (lf 122893)) (node (lf 4362543159) (lf 810733700471226396) (lf 4362543159) (lf 4362543159)) (node (lf 48934106488855) (lf 9371864829330008408128) (lf 48934106488855) (lf 48934106488855)) (node (lf 132506990739664) (lf 7969885227341442498568) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 12684861589) (lf 900815587817930787) (lf 12684861589) (lf 12684861589)) (node (lf 1564855) (lf 7379508371979579588652) (lf 1564855) (lf 1564855)) (node (lf 8389369885) (lf 9372081014206750490710) (lf 8389369885) (lf 8389369885)) (node (lf 134155989614776) (lf 7231952417295469838350) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 101166211170440) (lf 900825489529700416) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333810761) (lf 7379517380278345973806) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 882787994900324374) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 8781541974282720559126) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 114362497499206) (lf 10134560903)) (node (lf 101716973740197) (lf 1135024762163740739) (lf 101716973740197) (lf 101716973740197)) (node (lf 114362766901390) (lf 8855446060660679245876) (lf 114362766901390) (lf 114362766901390)) (node (lf 9298240007368016167116) (lf 1130538762373087342) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 1008892084880957468) (lf 14161207443) (lf 14161207443)) (node (lf 516123) (lf 7527136358968959959068) (lf 516123) (lf 516123)) (node (lf 1108004270019068102) (lf 918844280784126024) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 64328208916533) (lf 6051198665889813790732) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 303139) (lf 1144009971319988270) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 9371765739143089799212) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 1130531058946473992) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1139548161054703804) (lf 9002686729286012026900) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3020251173) (lf 1008913531800387648) (lf 3020251173) (lf 3020251173)) (node (lf 114912455598217) (lf 7527172397661583638574) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 1130504672680280102) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 107763145932836) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 8781623047872106397734) (lf 1204357)) (node (lf 7449468967) (lf 1008916274136809539) (lf 7449468967) (lf 7449468967)) (node (lf 1925323) (lf 9298122879135705120814) (lf 1925323) (lf 1925323)) (node (lf 1908967) (lf 16845832248) (lf 1908967) (lf 1908967))) (node (node (lf 1155085) (lf 3252619) (lf 127557845188696) (lf 1155085)) (node (lf 31339772796967) (lf 1144052856904466556) (lf 31339772796967) (lf 31339772796967)) (node (lf 16175079633) (lf 918834385179476022) (lf 16175079633) (lf 16175079633)) (node (lf 16175194287) (lf 8559955857719852957704) (lf 16175194287) (lf 16175194287))) (node (node (lf 12282159239) (lf 900814494413422636) (lf 12282159239) (lf 12282159239)) (node (lf 4094074909) (lf 963856087936303132) (lf 4094074909) (lf 4094074909)) (node (lf 123159866687688) (lf 963882476215369804) (lf 123159866687688) (lf 123159866687688)) (node (lf 13798732086115580952630) (lf 8707691942095406694412) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 125906229502117) (lf 1080962874132160564) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 9298077842039919706156) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990887) (lf 1130494775464869902) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 7969885233938512265236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 8560226100085774745656) (lf 4630585349)) (node (lf 385069) (lf 1008918477656555596) (lf 385069) (lf 385069)) (node (lf 100344827939109294114897932) (lf 7527136372163099492404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 1130522267014070342) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418967) (lf 7379481341585722294300) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327672045637) (lf 7527172407557188288576) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584194641) (lf 7305739390291907379208) (lf 7584194641) (lf 7584194641))) (node (node (lf 1261056277933637652) (lf 1135001672419401772) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564735) (lf 6715398563727063498796) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1135024762163740756) (lf 2056395) (lf 2056395)) (node (lf 16577798361) (lf 129751768203276) (lf 16577798361) (lf 16577798361))) (node (node (lf 127005338427527) (lf 100061195821110) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852103) (lf 9372080991117006307372) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 828743703551475732) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 7305658333195195957270) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 8707800059272789360708) (lf 13221798021)) (node (lf 12282388627) (lf 131954482479188) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 8265060178308352278580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 1130538760896692312) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 663567) (lf 878307490923020316) (lf 663567) (lf 663567)) (node (lf 12416639157) (lf 9297969746852769595420) (lf 12416639157) (lf 12416639157)) (node (lf 103366625961301253300994070) (lf 1135012667535818816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 8560226073697495678984) (lf 16443662547) (lf 16443662547))) (node (node (lf 14832607389) (lf 918841538044854318) (lf 14832607389) (lf 14832607389)) (node (lf 2089151) (lf 8264952087519248678956) (lf 2089151) (lf 2089151)) (node (lf 16980353229) (lf 9372081028500401651824) (lf 16980353229) (lf 16980353229)) (node (lf 1007723) (lf 107761669537806) (lf 1007723) (lf 1007723))) (node (node (lf 127555698213000) (lf 918839888039215168) (lf 127555698213000) (lf 127555698213000)) (node (lf 99135164195684672269221896) (lf 8264961095818015064110) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 1130522263792844822) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 114359276273686) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 118760544075846) (lf 11208351879)) (node (lf 134702322573477) (lf 1080987066810892384) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 9372026952319524274228) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 16846340214) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3557007381) (lf 1080971123422527516) (lf 3557007381) (lf 3557007381)) (node (lf 1548467) (lf 8855301932278463594524) (lf 1548467) (lf 1548467)) (node (lf 1108003719927611542) (lf 9371864833728054919240) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549875) (lf 7305577262904345001996) (lf 16980549875) (lf 16980549875))) (node (node (lf 1351843) (lf 864790095440904244) (lf 1351843) (lf 1351843)) (node (lf 55530505183301) (lf 7896071249239915102252) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305041) (lf 1130485979237498892) (lf 15101305041) (lf 15101305041)) (node (lf 2089087) (lf 7231871355800711905300) (lf 2089087) (lf 2089087))) (node (node (lf 59926403915789) (lf 1080971125838446656) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013001) (lf 8855337970971087274030) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 1130522264866586662) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 8781623046772594769956) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 7305793459875714990136) (lf 1204359)) (node (lf 61026049777679) (lf 1080973874818842696) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 9371954891426951331886) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908965) (lf 1130517868833275972) (lf 1908965) (lf 1908965))) (node (node (lf 5167620109) (lf 3187075) (lf 129757942218856) (lf 5167620109)) (node (lf 30239992635415) (lf 7084324429206577840156) (lf 30239992635415) (lf 30239992635415)) (node (lf 132506252353737) (lf 9298077847537477845046) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452463) (lf 6124994647185017716744) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675913) (lf 918841537910636588) (lf 1543675913) (lf 1543675913)) (node (lf 8389107741) (lf 1144000075715477532) (lf 8389107741) (lf 8389107741)) (node (lf 1007709) (lf 1144026463994544204) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 107761535320076) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368103) (lf 1144013272338382900) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 1080958476085788716) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 1130512367651176462) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 8560226080294565445652) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 8707908139066776682552) (lf 2483200005)) (node (lf 925743) (lf 1080976073842098252) (lf 925743) (lf 925743)) (node (lf 130306155323589) (lf 8855301945472603127860) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 13288128539) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 878296495806578716) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 8264925057125391384604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 8855337980866691924032) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 101164197019656) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 221203) (lf 810743593928343587) (lf 221203) (lf 221203)) (node (lf 4228309039) (lf 783720898799976492) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 1144037459110920276) (lf 6510321741) (lf 6510321741)) (node (lf 16443580601) (lf 7674512145478718750734) (lf 16443580601) (lf 16443580601))) (node (node (lf 15637733541) (lf 1080963977066709046) (lf 15637733541) (lf 15637733541)) (node (lf 48933166964745) (lf 7527082325669036064814) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 1130512368053829652) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 7305739397988488773654) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 118760409858116) (lf 4764803079)) (node (lf 1482805) (lf 139648916504660) (lf 1482805) (lf 1482805)) (node (lf 16040730823) (lf 963869282075836468) (lf 16040730823) (lf 16040730823)) (node (lf 132507057823917) (lf 1130534363923857512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 663561) (lf 918820090991370268) (lf 663561) (lf 663561)) (node (lf 12953526453) (lf 7527091322972686172188) (lf 12953526453) (lf 12953526453)) (node (lf 119311441748119) (lf 9298122889031309770816) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056519836713138) (lf 127552476479496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1564823) (lf 1008901980485607470) (lf 1564823) (lf 1564823)) (node (lf 12953575609) (lf 7084369473998944649260) (lf 12953575609) (lf 12953575609)) (node (lf 6510338135) (lf 1130504670667014152) (lf 6510338135) (lf 6510338135)) (node (lf 2056427) (lf 114358739402766) (lf 2056427) (lf 2056427))) (node (node (lf 11745468587) (lf 105564055699520) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 7379562416274619760686) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 1130537656955863062) (lf 7986864231) (lf 7986864231)) (node (lf 3277107) (lf 134150485868566) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 130855172161606) (lf 13356032135)) (node (lf 134702591025317) (lf 1135030259721961539) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 864791189650931766) (lf 6510223437) (lf 6510223437)) (node (lf 69826438324271) (lf 7674476113383164837896) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516339626131) (lf 1144000075715338268) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564843) (lf 900805693018800156) (lf 1564843) (lf 1564843)) (node (lf 5973401685) (lf 1135017065582329928) (lf 5973401685) (lf 5973401685)) (node (lf 16980549813) (lf 8707529812508821061644) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351717) (lf 918833285130780707) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 9371810775139363586092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 1130504670935449612) (lf 942183) (lf 942183)) (node (lf 14093884496544365527102) (lf 7674674278363839266836) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 130304812884109) (lf 1135014321366990912) (lf 130304812884109) (lf 130304812884109)) (node (lf 7969930299079227113608) (lf 7896125293534955274286) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 1130537658029604902) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 7231952430489609371686) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335435) (lf 3391821) (lf 7674737348549831868472) (lf 1335435)) (node (lf 131403384938639) (lf 1144024264971190339) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 7084369478396991160372) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908937) (lf 1130534361507938372) (lf 1908937) (lf 1908937))) (node (node (lf 112710479093899) (lf 3416479) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104703966975552176150) (lf 7895981168451274506268) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309215443) (lf 8855401025763917086774) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 8559964864919107715080) (lf 1974385) (lf 1974385))) (node (node (lf 5972877321) (lf 963864884029186092) (lf 5972877321) (lf 5972877321)) (node (lf 12953559197) (lf 9371909845535072895004) (lf 12953559197) (lf 12953559197)) (node (lf 680011) (lf 8855446073854818779212) (lf 680011) (lf 680011)) (node (lf 16577781943) (lf 7969930265536739541004) (lf 16577781943) (lf 16577781943))) (node (node (lf 10847144912192639614982) (lf 864791194952532022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430036103) (lf 8855401020266358947884) (lf 14430036103) (lf 14430036103)) (node (lf 8929278100447367282850) (lf 1130533258372415502) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490059) (lf 118757188632596) (lf 3490059) (lf 3490059)))) (node (node (node (lf 10000343173) (lf 3473751) (lf 134152767569976) (lf 10000343173)) (node (lf 925761) (lf 1144026468625399884) (lf 925761) (lf 925761)) (node (lf 130306155323533) (lf 900818887158333492) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792429613) (lf 1130533262801600592) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11745222791) (lf 810737553593761820) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 6715425576528734748700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 7896125303430559924288) (lf 1761367) (lf 1761367)) (node (lf 132507124990184) (lf 8560172030501967134728) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10478164980977407000588) (lf 819750800632234030) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575599) (lf 9297942734051098345516) (lf 12953575599) (lf 12953575599)) (node (lf 8389369941) (lf 8855446079352376918102) (lf 8389369941) (lf 8389369941)) (node (lf 135256306679992) (lf 82472901722126) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12416491657) (lf 1135007169977540662) (lf 12416491657) (lf 12416491657)) (node (lf 44535120437257) (lf 8855247898978539700270) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 1130537656821645332) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 7674728322658879438870) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3195235) (lf 130855037943876) (lf 2617434119)) (node (lf 64324987297813) (lf 1008923977362178134) (lf 64324987297813) (lf 64324987297813)) (node (lf 13624729743) (lf 1144013269855010868) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590605) (lf 1130534364192292972) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 107212853379100) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 8855256896282189807644) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 9371954901322555981888) (lf 135804116164807) (lf 135804116164807)) (node (lf 64329148440629) (lf 7674485122781442850828) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1843357) (lf 1080971124630487086) (lf 1843357) (lf 1843357)) (node (lf 614467) (lf 7896026213243641315372) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 1130512367248523272) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675216444) (lf 6789077440436839301140) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15772016811) (lf 963875879145463872) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 8265006131814288850990) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798631) (lf 1044925280483049499) (lf 7986798631) (lf 7986798631)) (node (lf 3359031) (lf 7305739405685070168100) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13490004103) (lf 3342703) (lf 8781623070961850581072) (lf 13490004103)) (node (lf 134702322458773) (lf 1144037463741677664) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583965257) (lf 9298023804341949300790) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735787) (lf 7969633025762309292040) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 98966516703378) (lf 878297596391964716) (lf 98966516703378) (lf 98966516703378)) (node (lf 2056363) (lf 9298059818845317169180) (lf 2056363) (lf 2056363)) (node (lf 53332287332425) (lf 9298122893429356281928) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 82472767504396) (lf 2023543) (lf 2023543))) (node (node (lf 10773348927598900822020) (lf 98961684193332) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840311429) (lf 8265042159511796252716) (lf 125907840311429) (lf 125907840311429)) (node (lf 942147) (lf 1130512367516958732) (lf 942147) (lf 942147)) (node (lf 140204511772862) (lf 101165002326036) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1062952877763674252) (lf 918844280247222339) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262142083443753096) (lf 9371864819434403758126) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960349040712) (lf 1130512370469748792) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522881) (lf 101166210285606) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 7969930279830390702118) (lf 77978150488493595035746308)) (node (lf 3154468879) (lf 963880282359513160) (lf 3154468879) (lf 3154468879)) (node (lf 1679563) (lf 1144009971320127534) (lf 1679563) (lf 1679563)) (node (lf 132506789404873) (lf 1130534360702631992) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 3228021) (lf 130855843250256) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 1144046259834699888) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16174948557) (lf 8265042165009354391606) (lf 16174948557) (lf 16174948557)) (node (lf 132507192058031) (lf 7231790284410349322248) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838921751) (lf 864785697394393132) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 8855355975473992138780) (lf 4362575901) (lf 4362575901)) (node (lf 15101272279) (lf 9298239987019668127816) (lf 15101272279) (lf 15101272279)) (node (lf 69826975031351) (lf 7305739392490930634764) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15369412773) (lf 1008905279020490804) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878448541828) (lf 7896125292435443646508) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876163) (lf 1130537656284774412) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 9076680871163843870740) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3178833) (lf 9076689898154307928120) (lf 1089541)) (node (lf 1071961176664227982) (lf 112163272949836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827885064449117683724) (lf 9297978767246163886132) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 936857579513495579) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669479) (lf 6641611578635998052380) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133264076869) (lf 9371954895824997842998) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584211049) (lf 7305658325498614562824) (lf 7584211049) (lf 7584211049))) (node (node (lf 5973155849) (lf 1080958479508570156) (lf 5973155849) (lf 5973155849)) (node (lf 12684992669) (lf 9372026939125384740892) (lf 12684992669) (lf 12684992669)) (node (lf 2056413) (lf 9372081008709192351820) (lf 2056413) (lf 2056413)) (node (lf 16577896681) (lf 8707836057283482812428) (lf 16577896681) (lf 16577896681))) (node (node (lf 15503646887) (lf 900827140072210486) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964805) (lf 9371954890327439704108) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 1130485979774369812) (lf 7047258149) (lf 7047258149)) (node (lf 3391763) (lf 6789140491931134230550) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 108864805060676) (lf 13221601413)) (node (lf 12282405043) (lf 123151745450051) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 9371846808334429126708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 1130531064315183192) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5435940877) (lf 878301993364799516) (lf 5435940877) (lf 5435940877)) (node (lf 4362543157) (lf 7896017197248293535772) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254295) (lf 963875879145603136) (lf 65426915254295) (lf 65426915254295)) (node (lf 1990771) (lf 8560181037701221892104) (lf 1990771) (lf 1990771))) (node (node (lf 14832345237) (lf 900815593925050414) (lf 14832345237) (lf 14832345237)) (node (lf 17114325175) (lf 7527082324569524437036) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 9298240000213807661152) (lf 15101305037) (lf 15101305037)) (node (lf 2056315) (lf 101164599672846) (lf 2056315) (lf 2056315))) (node (node (lf 127555698213028) (lf 900825483422752832) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933703852041) (lf 7527091332868290822190) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 1130511268676403222) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 108861718052886) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 8560262136579375169606) (lf 11208302727)) (node (lf 101716973740181) (lf 1135024766928781398) (lf 101716973740181) (lf 101716973740181)) (node (lf 130855844003982) (lf 9298167918430513791028) (lf 130855844003982) (lf 130855844003982)) (node (lf 9298240007368016167084) (lf 16846274670) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 945853788350218387) (lf 1008913529384468508) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1007679) (lf 864776895999770652) (lf 1007679) (lf 1007679)) (node (lf 972895731106496662) (lf 8265060189303468556360) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13724936101522781798484) (lf 6124985642184786214924) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 319523) (lf 1144021519413788718) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 7379562415175108132908) (lf 1728707) (lf 1728707)) (node (lf 1585320401323098192) (lf 9127026696) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1139548161054572732) (lf 82473304375316) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3020201997) (lf 1080969471201902627) (lf 3020201997) (lf 3020201997)) (node (lf 119310502109321) (lf 900815588623450158) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 1130511269750145062) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 108862657576996) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 118758396592166) (lf 1335429)) (node (lf 7449468943) (lf 1008916280780783688) (lf 7449468943) (lf 7449468943)) (node (lf 1663115) (lf 9371909855430677545006) (lf 1663115) (lf 1663115)) (node (lf 15638257865) (lf 891820483057057819) (lf 15638257865) (lf 15638257865))) (node (node (lf 1946263563) (lf 3277175) (lf 129756868477016) (lf 1946263563)) (node (lf 31339772698647) (lf 6420241642551826022428) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556937) (lf 7896125297933001785398) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718443) (lf 9076464691784659927048) (lf 17114718443) (lf 17114718443))) (node (node (lf 14429642887) (lf 900827139401121836) (lf 14429642887) (lf 14429642887)) (node (lf 8389107765) (lf 1008892084881096732) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 1008918473160163404) (lf 778333) (lf 778333)) (node (lf 17114783987) (lf 101164465455116) (lf 17114783987) (lf 17114783987))) (node (node (lf 125905692565637) (lf 1135006073083625524) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 9371864818334892130348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 1130504671069667342) (lf 1892547) (lf 1892547)) (node (lf 3416479) (lf 8560181044298291658772) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 9002947957855609290808) (lf 1409392645)) (node (lf 7583686701) (lf 1008918473160097859) (lf 7583686701) (lf 7583686701)) (node (lf 130305886871749) (lf 864790090139303988) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1130531063107223622) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453707914) (lf 3506559) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105015642742935) (lf 7527055294175667142684) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 900825484228100160) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 7674674271766769500168) (lf 7584161873) (lf 7584161873))) (node (node (lf 1261056277933637640) (lf 1135014320024813612) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4362592311) (lf 7084333445201925619756) (lf 4362592311) (lf 4362592311)) (node (lf 137453719142602) (lf 1144031961552699476) (lf 137453719142602) (lf 137453719142602)) (node (lf 16577798329) (lf 130851279847436) (lf 16577798329) (lf 16577798329))) (node (node (lf 8486322024707295297670) (lf 107214598209590) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 6715425586424339398702) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 1130504671472320532) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 8781397859094644441110) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3408225) (lf 114362363281476) (lf 1105927)) (node (lf 16308953267) (lf 138549404860500) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 8855355988668131672116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 14496522328) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 106505) (lf 900809546141335580) (lf 106505) (lf 106505)) (node (lf 12953526455) (lf 9371756723147742019612) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215151126) (lf 1144019866924777536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 114358336749576) (lf 16443662515) (lf 16443662515))) (node (node (lf 121506572181645) (lf 107214061338670) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 8855247897879028072492) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 137999849668635) (lf 14832738461) (lf 14832738461)) (node (lf 2072827) (lf 7969885230639977381902) (lf 2072827) (lf 2072827))) (node (node (lf 127555698196616) (lf 918839882200670272) (lf 127555698196616) (lf 127555698196616)) (node (lf 99135754527527676485861384) (lf 8855256906177794457646) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986815079) (lf 1130531059885998102) (lf 7986815079) (lf 7986815079)) (node (lf 3260711) (lf 118757322850326) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3506539) (lf 8707908146763358076998) (lf 13355835527)) (node (lf 134702322573461) (lf 1080987063388209219) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395977) (lf 9372080995515052818484) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 5239505895649074839560) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5704491029) (lf 1134996726765027356) (lf 5704491029) (lf 5704491029)) (node (lf 1548459) (lf 9298023790048298139676) (lf 1548459) (lf 1548459)) (node (lf 1777753) (lf 963880277192114248) (lf 1777753) (lf 1777753)) (node (lf 16443662517) (lf 7674512144379207122956) (lf 16443662517) (lf 16443662517))) (node (node (lf 1368227) (lf 864790088998453300) (lf 1368227) (lf 1368227)) (node (lf 46734412128261) (lf 8265006130714777223212) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101272273) (lf 1130494775330652172) (lf 15101272273) (lf 15101272273)) (node (lf 14093884496544902529118) (lf 7674593213570546450452) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 130303739125925) (lf 1135012667535654947) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 9298059828740921819182) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 1130531060959739942) (lf 16577781959) (lf 16577781959)) (node (lf 3277117) (lf 118758262374436) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 7674728341350577111096) (lf 1335431)) (node (lf 96218744414351) (lf 1135017068199903304) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 9298239972726016966702) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145161) (lf 972885277557686299) (lf 16175145161) (lf 16175145161))) (node (node (lf 5167751181) (lf 3219847) (lf 134155988795496) (lf 5167751181)) (node (lf 65424633159703) (lf 7379472334386467536924) (lf 65424633159703) (lf 65424633159703)) (node (lf 1080987069898653896) (lf 9371864823832450269238) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040911023) (lf 7231799291609604079624) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825393685) (lf 94568939421740) (lf 3825393685) (lf 3825393685)) (node (lf 95509714830349899516968988) (lf 8265105201110486532124) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 761883) (lf 8855401037858544992332) (lf 761883) (lf 761883)) (node (lf 17114783959) (lf 7674737324360576057356) (lf 17114783959) (lf 17114783959))) (node (node (lf 10846928735012479320070) (lf 1144013269854871604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512007) (lf 1135001672419541036) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 1130517865209397262) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 9002947938064399990804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 127555697705016) (lf 4630683653)) (node (lf 532525) (lf 1135019264605519939) (lf 532525) (lf 532525)) (node (lf 114912724033677) (lf 9298023803242437673012) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930605) (lf 16845946950) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222795) (lf 783715955829489692) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 8855220867485170778140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974708232082422267924) (lf 9298059838636526469184) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192074449) (lf 7305793433487435923464) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 221195) (lf 810743601377476654) (lf 221195) (lf 221195)) (node (lf 8523341879) (lf 7895990184446622285868) (lf 8523341879) (lf 8523341879)) (node (lf 8389402717) (lf 1135039055815114836) (lf 8389402717) (lf 8389402717)) (node (lf 16443449529) (lf 81373390077966) (lf 16443449529) (lf 16443449529))) (node (node (lf 12416508041) (lf 1080963973643788342) (lf 12416508041) (lf 12416508041)) (node (lf 57729259986953) (lf 810743596075876398) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 1130517865612050452) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 7674674279463350894614) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 8707908145663846449220) (lf 1543626759)) (node (lf 31339638464533) (lf 139646433132611) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027382927) (lf 1008905279020630068) (lf 14027382927) (lf 14027382927)) (node (lf 139104396091597) (lf 1130537662458789992) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1225023080049508360) (lf 918841536836894748) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12953526453) (lf 819740899725983772) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415303) (lf 9371909865326282195008) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 129751499767816) (lf 2007157) (lf 2007157))) (node (node (lf 1564815) (lf 1008913530592428078) (lf 1564815) (lf 1564815)) (node (lf 106115624304824) (lf 7379517379178834346028) (lf 106115624304824) (lf 106115624304824)) (node (lf 8523620447) (lf 882780298318929928) (lf 8523620447) (lf 8523620447)) (node (lf 2072701) (lf 8560262105793049591822) (lf 2072701) (lf 2072701))) (node (node (lf 11611234443) (lf 105558753960000) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013063) (lf 7527136368864564609070) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927751) (lf 1130538756467507222) (lf 7449927751) (lf 7449927751)) (node (lf 3391797) (lf 6789149506826970382372) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3162479) (lf 134153707094086) (lf 1122313)) (node (lf 134702591025301) (lf 1135030264486920288) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965261) (lf 7896071254737473241142) (lf 7583965261) (lf 7583965261)) (node (lf 69826438291503) (lf 7969624018563054534664) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626117) (lf 1144021518205829148) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056383) (lf 7896107269240841109532) (lf 2056383) (lf 2056383)) (node (lf 53332287348809) (lf 1144024264971288648) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547829) (lf 81373255860236) (lf 16443547829) (lf 16443547829))) (node (node (lf 10773132750418740527108) (lf 918833290969448500) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115943859833552900) (lf 7527172396562072010796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 882782497342185484) (lf 843843) (lf 843843)) (node (lf 115457101795695841518534718) (lf 7969822183543728963604) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 846771849111306380) (lf 1144019869408149568) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560226109437932765320) (lf 8265060175009817395246) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 1130538757541249062) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 7305739406784581795878) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597579) (lf 3440973) (lf 7969885253729721565240) (lf 1597579)) (node (lf 855780147877691534) (lf 1144024269602144328) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162573) (lf 7527091336166825705524) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 1130537660042870852) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835723) (lf 3441021) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407757334) (lf 8264916049926136627228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134419) (lf 9298122883533751631926) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 82472499068936) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5973155863) (lf 1008900885470511148) (lf 5973155863) (lf 5973155863)) (node (lf 16980123837) (lf 8855446047466539712540) (lf 16980123837) (lf 16980123837)) (node (lf 614427) (lf 9298167931624653324364) (lf 614427) (lf 614427)) (node (lf 16577650871) (lf 8560226075896518934540) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282355879) (lf 864791188510081078) (lf 12282355879) (lf 12282355879)) (node (lf 127008023044231) (lf 9298122878036193493036) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876069) (lf 1130534357884059662) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 127553281785876) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 7674737355146901635140) (lf 11074084997)) (node (lf 1466419) (lf 117658683621460) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 7896107282434980642868) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 1130534362313244752) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171591) (lf 810733699330375708) (lf 1171591) (lf 1171591)) (node (lf 1515577) (lf 7084360458003596869660) (lf 1515577) (lf 1515577)) (node (lf 48934106587159) (lf 8265060184905422045248) (lf 48934106587159) (lf 48934106587159)) (node (lf 1085498367919587536) (lf 9002893888271801679880) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478164998020038606868) (lf 864786796906020910) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581247) (lf 9371729710346070769708) (lf 1581247) (lf 1581247)) (node (lf 6241820701) (lf 9298167937122211463254) (lf 6241820701) (lf 6241820701)) (node (lf 135256306548920) (lf 6789140487533087719438) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 15637880997) (lf 1135014320695902262) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745221) (lf 9297969756748374245422) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 16845537300) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 8560172038198548529174) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3228003) (lf 7969930297422576746566) (lf 4764917767)) (node (lf 93089501971846011145191444) (lf 1080981565829988419) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040681615) (lf 8265105214304626065460) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590573) (lf 1130537662727225452) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 963859940924637212) (lf 12013707411) (lf 12013707411)) (node (lf 499739) (lf 9297978754052024352796) (lf 499739) (lf 499739)) (node (lf 118211661586583) (lf 9298239982621621616704) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329300565) (lf 7969633027961332547596) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1843393) (lf 1135002774548742190) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 8264961094718503436332) (lf 680003) (lf 680003)) (node (lf 12986944728738600517712) (lf 1130517864806744072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050138345532) (lf 7231799298206673846292) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15771984011) (lf 963877535526600768) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147913) (lf 8855301942174068244526) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 1130531060825522212) (lf 6912794663) (lf 6912794663)) (node (lf 3408183) (lf 7969822192339821985828) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13490004101) (lf 3457393) (lf 118761215164496) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 1135039058432458864) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7584096337) (lf 9371810780636921724982) (lf 7584096337) (lf 7584096337)) (node (lf 16175194347) (lf 78074452492296) (lf 16175194347) (lf 16175194347))) (node (node (lf 98966046916740) (lf 810742501865848876) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126004373065187498) (lf 9371846795140289593372) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510288981) (lf 9371909869724328706120) (lf 6510288981) (lf 6510288981)) (node (lf 69826975260759) (lf 8560027917512914272268) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12148121765) (lf 107214463991860) (lf 12148121765) (lf 12148121765)) (node (lf 1026932878649893058) (lf 8855337969871575646252) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 106994141370981130044981282) (lf 1130517865075179532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204511707326) (lf 7305793440084505690132) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 8707709974640019669132) (lf 918844288233209928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 963865983540953134) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 1130517868027969592) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3547567) (lf 107763280150566) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1106053) (lf 3293509) (lf 114360350015526) (lf 1106053)) (node (lf 4228243495) (lf 963880277192015939) (lf 4228243495) (lf 4228243495)) (node (lf 15772262603) (lf 8265105211006091182126) (lf 15772262603) (lf 15772262603)) (node (lf 16175145191) (lf 1130537659237564472) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476787339) (lf 3277173) (lf 134154378182736) (lf 11476787339)) (node (lf 9002857885867424645268) (lf 1144052854756982908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206729) (lf 8855337975369133785142) (lf 15101206729) (lf 15101206729)) (node (lf 17114734831) (lf 7305577260705321746440) (lf 17114734831) (lf 17114734831))) (node (node (lf 12282159251) (lf 864785690951942188) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 9298077833243826683932) (lf 8389140541) (lf 8389140541)) (node (lf 14564384969) (lf 9372026963314640552008) (lf 14564384969) (lf 14564384969)) (node (lf 13798732086116386258998) (lf 7674674273965792755724) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 15369281669) (lf 1008913530995081268) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 8265060173910305767468) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 16845471756) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 107762072190996) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3211601) (lf 108863999754296) (lf 872488965)) (node (lf 8781505959233624260750) (lf 963882476215304259) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 9371765743541136310324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 1130517868967493702) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907278172292) (lf 3383707) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669463) (lf 6715398554930970476572) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610181) (lf 9298239977124063477814) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695761) (lf 91268592222216) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261038683465875464) (lf 1080971124496269356) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 16980091053) (lf 9372080982320913285148) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 1008923970718318676) (lf 1728715) (lf 1728715)) (node (lf 16577896665) (lf 118756651761676) (lf 16577896665) (lf 16577896665))) (node (node (lf 100617059360903) (lf 918841538581725238) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 9298239971626505338924) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 1130493676355878932) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 7969732112650693017622) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 7969930296323065118788) (lf 11074183301)) (node (lf 12148170899) (lf 123158389325908) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 918833285667848244) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873069) (lf 1130533263338471512) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 122889) (lf 864780749122306076) (lf 122889) (lf 122889)) (node (lf 106115288719541) (lf 8264952078723155656732) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 1008911876090396736) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 108860778528776) (lf 7986913395) (lf 7986913395))) (node (node (lf 12684861581) (lf 900827139535339566) (lf 12684861581) (lf 12684861581)) (node (lf 1564847) (lf 810742496564248620) (lf 1564847) (lf 1564847)) (node (lf 16980386013) (lf 9372026976508780085344) (lf 16980386013) (lf 16980386013)) (node (lf 1024123) (lf 7674728318260832927758) (lf 1024123) (lf 1024123))) (node (node (lf 127554490237064) (lf 900827140743299136) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729796874249) (lf 819750795330633774) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 1130512368188047382) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326245) (lf 7969930271034297679894) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 8707836089169320017990) (lf 13355786375)) (node (lf 134702591025331) (lf 1144031961552699459) (lf 134702591025331) (lf 134702591025331)) (node (lf 130855843971214) (lf 9371954894725486215220) (lf 130855843971214) (lf 130855843971214)) (node (lf 8855504637150434525356) (lf 1130538762775740532) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 1080953531236483100) (lf 1220629) (lf 1220629)) (node (lf 94905178124558540946620442) (lf 7896071240443822080028) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108004270019068054) (lf 8855355999663247949896) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13724936101522781798452) (lf 6789068428839538032652) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 352291) (lf 819754099167117364) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 7527136367765052981292) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 16845438984) (lf 123709890961617) (lf 123709890961617)) (node (lf 1139548160517701820) (lf 8560027921910960783380) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7315234853) (lf 1080969474624847936) (lf 7315234853) (lf 7315234853)) (node (lf 128106595131529) (lf 7896107279136445759534) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 1130512369261789222) (lf 16577847527) (lf 16577847527)) (node (lf 3440955) (lf 114360215797796) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 127554489745446) (lf 1597573)) (node (lf 25841409253391) (lf 1080973872671359048) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772246155) (lf 8855446057362144362542) (lf 15772246155) (lf 15772246155)) (node (lf 16175145189) (lf 1130512371275055172) (lf 16175145189) (lf 16175145189))) (node (node (lf 5167489035) (lf 3309943) (lf 130856380121176) (lf 5167489035)) (node (lf 65424767508519) (lf 6641602571436743295004) (lf 65424767508519) (lf 65424767508519)) (node (lf 132505178579145) (lf 8265060179407863906358) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040943791) (lf 81372987424776) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429905047) (lf 918828887084204067) (lf 14429905047) (lf 14429905047)) (node (lf 4094009373) (lf 1080949679992766492) (lf 4094009373) (lf 4094009373)) (node (lf 761939) (lf 1080976068271833164) (lf 761939) (lf 761939)) (node (lf 16577880279) (lf 7674728317161321299980) (lf 16577880279) (lf 16577880279))) (node (node (lf 125906229436549) (lf 1135006070465912884) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504384708614) (lf 963864884029325356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892515) (lf 882783596853813262) (lf 1892515) (lf 1892515)) (node (lf 3449251) (lf 108861583835156) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 114361557975096) (lf 2483134469)) (node (lf 532527) (lf 1008918479804039244) (lf 532527) (lf 532527)) (node (lf 112713566560397) (lf 7896071253637961613364) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 1130533262130511942) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7527046286980775231620) (lf 3539327) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968320663) (lf 783712102706954268) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632900) (lf 7896107289032050409536) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 8560117987306438590472) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1261056277933621256) (lf 1144008871808360492) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362592303) (lf 7379481350381815316524) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 1080987063388209236) (lf 1810525) (lf 1810525)) (node (lf 16577667257) (lf 134149814779916) (lf 16577667257) (lf 16577667257))) (node (node (lf 12416508069) (lf 963870386754863158) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 7084360467899201519662) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 882786895388696596) (lf 7852564517) (lf 7852564517)) (node (lf 3522841) (lf 91269531746326) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 8560262135479863541828) (lf 1543577607)) (node (lf 16308920467) (lf 138546787287107) (lf 16308920467) (lf 16308920467)) (node (lf 14027415751) (lf 9298077846437966217268) (lf 14027415751) (lf 14027415751)) (node (lf 139104396091621) (lf 16846094424) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5435924489) (lf 900805692213452828) (lf 5435924489) (lf 5435924489)) (node (lf 12953526455) (lf 7084369465202851627036) (lf 12953526455) (lf 12953526455)) (node (lf 119311441748167) (lf 8265105220901695832128) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 8560262102494514708488) (lf 16577880275) (lf 16577880275))) (node (node (lf 990895282651824268) (lf 963865983540813870) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362575929) (lf 9297969755648862617644) (lf 4362575929) (lf 4362575929)) (node (lf 16980353181) (lf 138004279394331) (lf 16980353181) (lf 16980353181)) (node (lf 2089211) (lf 108861181181966) (lf 2089211) (lf 2089211))) (node (node (lf 1400875) (lf 918841539252813888) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 9297978763947629002798) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 1130533258909286422) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 127553416003606) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 127556637229126) (lf 11208417415)) (node (lf 103916265447573) (lf 1080987068958376032) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448841) (lf 7379562420672666271798) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 5460866824533992112136) (lf 1957999) (lf 1957999))) (node (node (lf 5704687637) (lf 1134992876326379548) (lf 5704687637) (lf 5704687637)) (node (lf 2056381) (lf 9371810766343270563868) (lf 2056381) (lf 2056381)) (node (lf 53332287348821) (lf 1008916274136907848) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576181) (lf 7969660049559096819724) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1400995) (lf 878307492533633076) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 8855301941074556616748) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709823844560) (lf 828739301008433164) (lf 123709823844560) (lf 123709823844560)) (node (lf 14093884496544902529086) (lf 91269397528596) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 130303739125901) (lf 1135012670153392192) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906121) (lf 9371846805035894243374) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 1130533259983028262) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 8560172056890246201400) (lf 1597575)) (node (lf 131403384971407) (lf 1135017065582231619) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132727140421) (lf 9372026949020989390894) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974505) (lf 1130522266879852612) (lf 1974505) (lf 1974505))) (node (node (lf 42334217805837) (lf 3375485) (lf 135255768875116) (lf 42334217805837)) (node (lf 93694038668630720082395158) (lf 7527046286976412385308) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728595) (lf 1008906378532257846) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 7305586267904576503816) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972877333) (lf 94563637682220) (lf 5972877333) (lf 5972877333)) (node (lf 12953559221) (lf 8855401011470265925660) (lf 12953559221) (lf 12953559221)) (node (lf 778323) (lf 9298122895628379537484) (lf 778323) (lf 778323)) (node (lf 17114783927) (lf 7969885229540465754124) (lf 17114783927) (lf 17114783927))) (node (node (lf 10847144912193109418018) (lf 1144021519816441908) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023060679) (lf 1144008871808499756) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 1130522263255973902) (lf 1990851) (lf 1990851)) (node (lf 3383707) (lf 114359142055956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 129754720993336) (lf 4630814725)) (node (lf 7583834157) (lf 1135019269370642508) (lf 7583834157) (lf 7583834157)) (node (lf 130306960662733) (lf 9371810779537410097204) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129722466349) (lf 1130522267685158992) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171595) (lf 783712101566103580) (lf 1171595) (lf 1171595)) (node (lf 9076626847213796245654) (lf 9297942725255005323292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726246480931749908) (lf 9371846814931498893376) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856721) (lf 7674728314962298044424) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1286173) (lf 878300895061114926) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 8264925065921484406828) (lf 8523341871) (lf 8523341871)) (node (lf 6510321693) (lf 1144046255204073556) (lf 6510321693) (lf 6510321693)) (node (lf 15638143161) (lf 7231799294908138962958) (lf 15638143161) (lf 15638143161))) (node (node (lf 15637880999) (lf 1080971125167358006) (lf 15637880999) (lf 15637880999)) (node (lf 48933703852101) (lf 7896017207143898185774) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 1130522263658627092) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 8707691947592964833302) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 127556503011396) (lf 2617368583)) (node (lf 64325255864357) (lf 139651063988308) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730767) (lf 1080962874132299828) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091565) (lf 1130538761970434152) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3422724115) (lf 89620667334684) (lf 3422724115) (lf 3422724115)) (node (lf 1515701) (lf 7896026204447548293148) (lf 1515701) (lf 1515701)) (node (lf 119311441649815) (lf 8855446067257749012544) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329415253) (lf 130851011411976) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12751913102) (lf 1080959575597105187) (lf 12751913102) (lf 12751913102)) (node (lf 565315) (lf 7527091331768779194412) (lf 565315) (lf 565315)) (node (lf 8523604055) (lf 1130511267736879112) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675347548) (lf 118756785979406) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15772000427) (lf 107215269298240) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 864786791604420654) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 16845553686) (lf 7449927719) (lf 7449927719)) (node (lf 3424565) (lf 7969741127546529169444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73733) (lf 3244399) (lf 8560262142076933308496) (lf 73733)) (node (lf 103915996881045) (lf 1144037461594194016) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192777) (lf 8265006136212335362102) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995246) (lf 76974940848136) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 810733704834072708) (lf 783720896249823267) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466539) (lf 8265042150715703230492) (lf 1466539) (lf 1466539)) (node (lf 6510288983) (lf 8265105225299742343240) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461493) (lf 6789077436038792790028) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10773348927599370608674) (lf 918841538447507508) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907840344261) (lf 900814489111822380) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 1130511268005314572) (lf 942187) (lf 942187)) (node (lf 140204511772910) (lf 8560117993903508357140) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1062952877763674276) (lf 1144019866924638272) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262138234951729288) (lf 8855355985369596788782) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040712) (lf 16845684774) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473729) (lf 7674674288259443916838) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335443) (lf 3457357) (lf 8560181064089500958776) (lf 1335443)) (node (lf 1071961176664260774) (lf 112155823800355) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551661581) (lf 819754093865517108) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176133265261412394) (lf 13153894427) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669491) (lf 8855211860285916020764) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309182611) (lf 9371909859828724056118) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 6789140484234552836104) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3825377289) (lf 1008900880973979692) (lf 3825377289) (lf 3825377289)) (node (lf 12685058221) (lf 9298167905236374257692) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608356753915930) (lf 9371954907919625748556) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310192311) (lf 8707800028486463782924) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745419399) (lf 878307492667850806) (lf 11745419399) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 9371909854331165917228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 1130537656418992142) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 129752305074196) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 7969885260326791331908) (lf 13221568645)) (node (lf 3691421747) (lf 117653516222531) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 8265042163909842763828) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630956) (lf 1130537660848177232) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1433743) (lf 878300893853155356) (lf 1433743) (lf 1433743)) (node (lf 35737953558581) (lf 7379508363183486566428) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232775720983) (lf 8855355995265201438784) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507124990160) (lf 107761266884616) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10478164998020038606860) (lf 864786790463569966) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114341567) (lf 6715425585324827770924) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 9298239994716249522262) (lf 8389369933) (lf 8389369933)) (node (lf 1108019664322756792) (lf 90169483231246) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 15637717129) (lf 1144014369366499382) (lf 15637717129) (lf 15637717129)) (node (lf 48933166948361) (lf 9371756733043346669614) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 1130494776001740822) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 107762206408726) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 8560226107782356140102) (lf 4765048839)) (node (lf 93091568025198314593337380) (lf 1080981571400237142) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040648847) (lf 8855401024664405458996) (lf 16040648847) (lf 16040648847)) (node (lf 130307497500845) (lf 16846258284) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161191059) (lf 963856087936163868) (lf 14161191059) (lf 14161191059)) (node (lf 1007677) (lf 9371765730346996776988) (lf 1007677) (lf 1007677)) (node (lf 135804116164759) (lf 9372026958916594040896) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329300533) (lf 8559928838321111941132) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15101075613) (lf 1135014320159031342) (lf 15101075613) (lf 15101075613)) (node (lf 1614019) (lf 8855256905078282829868) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 972852292208517128) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 114852565098911132447113276) (lf 7674521155976508391444) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8633859947400709554314) (lf 1008911880586788928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013061) (lf 9298023799943902789678) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 1130537657895387172) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 8781478931584518651940) (lf 3424567) (lf 3424567)))) (node (node (node (lf 109960357789828) (lf 3482023) (lf 8707908152260916215888) (lf 109960357789828)) (node (lf 9002857885867424759972) (lf 1135039055815114819) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078755400) (lf 7527172402059630149686) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192090799) (lf 5534689829625983565832) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 98966516703364) (lf 878300894926897196) (lf 98966516703364) (lf 98966516703364)) (node (lf 1548349) (lf 918820091528314908) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 8855446071655795523656) (lf 5973385289) (lf 5973385289)) (node (lf 69826975260727) (lf 90169349013516) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 11611185285) (lf 963869287243235380) (lf 11611185285) (lf 11611185285)) (node (lf 918844288368394372) (lf 9298059827641410191404) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892581) (lf 972854491231772684) (lf 1892581) (lf 1892581)) (node (lf 1148555360443678910) (lf 7674728321559367811092) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1062952877763625100) (lf 109962102210632) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7181279307) (lf 1008901980485746734) (lf 7181279307) (lf 7181279307)) (node (lf 1621357445551800392) (lf 1130522266074546232) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3178821) (lf 7969885243834116915238) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p36250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x483e0b2821303310dce1ab8372a41b05940cd51cb82ca477c10991ca835b01bc0b682af0359482e2e7838aa41302e4011520789860e328d7c165235d48162d185cb0d4a17ea8e6d1cd1059480e2d09188a403173c8da51ff83de0bf28fec6972249218e3e8857d0fde218a8c9c071232544a61b0807109c20e7a1c1c049070522562aa912890e3225443851fb880a14b243bc88b10ed21ee33b87d10fde21ea8fcc03f00fd1f8e45387e305cd47de05280f8a3eb0a348e751f3807601fa8f8c71d056d47ae02f91eaa393017c8e49166a3df1c7427451d986be0e0a400c801112a017c8ec51ed807201fa21fc52709c509be1af8045087d0996137826505f947ae2ec91bf22cd47a62028464a2cf05948b351e78c3a19028f2c27501f5464e2f1836107b2464a8f1c359052a466c8e791bfa37e203a21fc441070110be21f842f0a59478626d852ca39347243e851df8baa0e2a8eec141008202a28d5d1ab0fa1476e386859a90b7225442d857ca3b320348b251d782ca01448b3c5db22cd47561ab802b06e5474e25d828902211c2e0ed82fc8e0f1c2c2b98706a3a300ac8d651cf82ca17740cd51cd913621342ae51cb901e46fc0cc51c98fde20448b251c78282010489b45d986b21764260838ca147001c00b90a2a38b1744146828722b646ea8e1c007002603e28e0c14102c146c60038013236146fe42487cea37b164434c51bb8b3e17f2269c4d30a5946e68d985fca36f17f48dac38b2367452443251b1828203e28d7c20b033146b61ab85ad094e0dca8d5c7ef10220e2a8d4c36107a645428d3c6c90b82166a8d2c4a906e5468e2e09152a3430d7c851519f808205048b5519d852a0a1a8cdc5d9098e0e3215cc5ed00ce0e7a15bc2b705e20ae28ccc03922f144ee0b1913a850f0594143519782ca0a3c0cd915b0bfd46562cb858b2327135c1cf42878ba2016c0cd4283850e0bac14151918722138a8c7c6870eed43a61a490e8a31b0c1c1808303169d462e20284628cdb036c07b46698cda160433451898b9e17f28c3c5c50321461615782a703890a8604180a6853f0a8414f82fca3070d0415851818afe160434c507ba0f641dc34e9078a2ff224c405838a82f3058c01781eb02f145f606d80fca2f718843355179810602aa8bbc16d035b17bc0d6517586be15141c25173915e1fae17387fd0fd545c614c88ab0fbf22443ef516f8e9e0bf28b6c35f0b8a0e128b5c0830151220e44a8882a27f44fc34c516982de07540115167851e066a8b2c5dd07170d641c5516386b2017c1c6488790f2221a8b0c16d0bd6166a8afc0e309a612828aec5fb0332456e3fd8864904b4524412515983a608726ddce0704aa36ea8abc4af22ab2274417c891105d454e1af83e522a300fc1c148998b361d44367852c8f1b22643c6914f909a157a8a6c5350ead0dc61ab8370a2970d641c451499126202a8a3c16302f11d663a38758a28b018c03f5143838a07340cf807e8eaf1d1c3ab513d8ea244f28a0c3570b460ee41b8513f83a60bf289ec6cb0a5944ee12a85a5006605ea89cc5a3077a17f289bc0db01f102c61a5877c815b02b400480b0a26b185424786c2a2670c4431e875c8857214c42a87f8884b1094288842aa2631d3c19f877c8ecf152c3b3512f88161d4c346877d05e618aa07fc74d0eca1d9c36485bb0b3503ee07d800b01fd44b6024837e8f0f127422a84e48f0b00143c38784a2571d3c386877aa25315843b99127914a212a3d5c8910f5544961a48778a24716dc1be51218d4a172c2ff511f8b4a05e2883c361220d447612682fca23709141595119809203f288bc89310c9445606d8110a2230d7c88851138b1a15fc888c38509020e0a43ac89310e9443e22784dd0a5944366ce852ca2171efc43351098b8a012c1c048079092201a3dfc8950f7d441e26b83d5073d441606e82fca207036c3e3c04704f603f23c5c78b0f8d44060498095153d43fe2a284050906111287ec26b0b861b3437c50fb82fe008a87ac45521e943e63378222a1ef16fc33350f588a6088a3bfc74f035a17ac2f7877ea1e705b40d650f1817e088a877c0bf21db074c11150eb907a1582874c74f0d2e1df2873c16d0be206b2439c88b10e543968728d450cb22e8a872c6550cc22e82871c74d0ecd438644a8800a1bf212c41ac8a7106943763d9884c907b427c426483990aa20f23c7c78f1071436e40388490f8943662a5844aa1af0c6486250d58fae22443da47798e9e1de2001c0030002168c1b885fd21a7200444a8866a1a30cc419b8bd2a19f188433250cd8fae224444e50cb83a6087a864c793114121f6045862d21891e463c8887ca1670c3c85950c782de05c417e50c583a607ea861c23b046a2df2860c74d064e19843b450a58e8e42923cbc7970fb60a62853c32d214d42fe8558350a17b1fcc3d9c89b0f6542ee0be831f03e91f5644d87d4a1730d8c1b2852ca16f126426650b584c642ba859c5430c6a1d72858c245215f074c18f82fca15b04c42a1813ca157427c3f950a9892e14b2853c23f053142962a1875aa14717041c148598f7a1fee44987c88f2b1e543fd47838f0621642be50a18306072284fc89b1131229645388a4a13b0c7c0fb47938f261ee23cec7b311361e7284dc1310a6e0c1409e4565880e110a2b1c5650a1a158a84cc40b08c1) (ReplayFast.packedGroup 6 0x4b5617b81f6a5a718f459152d18e0a1dc2967c23f0fc54b2e9658422a59b4b0c09352cb903e1eda41cc83911594b2641088a0a58f227c962c81f084d4b0e3d987a8a583075c3314ea5833a0872749d2c11d4a017c02e8e929d4b4b04752805b1d2d4b06027805100a63eaa95fc5b1005d48b61ee922ca57b17740cc52bb81ba094210dc06b04354ae635685fa900311d4400523d895a48f295bc5c507be217a95ac25302f5200640083708fdf16c43f746cd8d9a0942959c04506fd4ac61e891d8a55f17041c252ad8b4a00ba955c1df05f918a631481dea4ff16942e586a524fe00ba954c0db04e203f2953c5c5254d4a962e292a4a54f0f7c952c04b23b14a8e8698370899f133c29646a38b961a8a950c56d0a150f862db83e110bd4a7e02491a090bf011442f529d88b614b28d7c5d7235d4a6e0a082a0a533095c2d7817aa52f0ea41c55295880e18aa949c24505694a461d09272a51f011488f528d8d5a0eb42fd528b80ae216491b5289a4aa0dc2017c02f03ca451a943c05b051a4832942c82f0fc94a0e01b83a702f6442c8c45281863e431293fc7bf10ce17ea93ec05f0bba46ba93dd2450f7949e601b85a524f20dcc3ff90e10ff6219c0cc822d0bf549e61de9272a4ef00f403f5275807a07e2939c5b1228e436c1b9527185e607ea8b9d1730edd1fbe01b87ef02f5491e2e89246889b1f7414c4447888e148c226526f8bba017c10590a6a4db196435e421b843649ae2f590f2a4d30d0c15a520780ba481a933c6eb0b3549962618fa483df07bc3128084a4c7157c3d2884ca4c311041c2525f82820a0a92ec1db0b35496e2938464a4b3434c2b851b78b9e168c8db52578b12198a042c08503bd495686985f6a4a710142215251868a0bf2927c5470ec149362de8662a49722442b75249826e058279fcfe701963cfa923c5a30d5a17ec43287fb2405486e0a080fa8d470e2c351921aa48b45248b246cf8d9e1282921c5a3033549062d085fca34b00c48d2523f8d5a15c291ec5ad06e548ee082838ca4730d0c0ab52378412066291ac03f0b6e0e02919c68b08cd48c601f806700fd48be14691ca9007091c07247ed880a1112300c7ed100517fe43285718c0215c42ff522d80ce224a908c4090111480e02b820923eb17440cc51e38b4617ea8e9c5e9073d472e8b291a7a37e46e28d2c41b2281466e3a186c90e8142ce02c90b2a14f429c8b251978b4218028b6c5bd07014576309872b0e621b4c2cd51338a4e118a88fc5b723b142ce8b285dd0412429e40887d10331229e43b8676913717c41cf48938bc60e7a448c52308c5223685c9210911717448cb487f8082474a43cc5d122b921b62ea91ca90c3012c8b6477f82da1dfa42fc35f234921761d8920290ab0d7c8d3485380be478a424c3592335211e02f91f4908b058c88f48438e8e44ca09ec13102791d7e3a3875e82ef058c0bb417582c605d20bdc16302f504fe098813e827304c409c413b826204ea1b7c35706dd0dd61ab837490830afc853419582ca06521c6c359071906660b28198832f05940cb476f8e921dba3bac7490ee91dc63a487708edb1d243b647fd8e8e42ca3adc7470eb50e3e1ac838e8ebb1d1c3ae47738e921dca3ddc7fd0f751ebe3fe87ae8f431ff43d0478190aa1e02414c85510a5208642a88208f5b21543d644039092100a3c4c8490f11203e424880e903f21fc40f481790fe205a3cfc87f0f3d205644888148faf22443eb47a591361e923cdc89b0f351e6644d87989037226c40d47d3914e1f4a06cc8a701b1020645380808fb7229c3ed431590f20c52121c8790485206643c888c8fdb222c41440059126001230fc86d0c3d15f6430857c8fd3217c2be47e790ba15f228fc8470a3d1f96422851e8fa7210428f47a59086147a201c81908050c563f6831485cf1fa417347a38fce0b9a3cdc7e505cd090e3e9824281b31e8c06c47998f4a0362040c79901011e063cd8080800b1e0400247898f1200128efc5910cc9473e02c91dea32b01c48ca51b980be473a15cc3610571461e0b5918682f316ac0bc515f86ca457a8c7c74f231d459602f91648ecf1d343b3512d86be44b2891c35f2245441e03891068da71d4436941df82de077a3bbc74f0eed1dee3a7877a8efb1d3c3be419182d606421bfc35f06fd0e161af83848c571d4c31547658e9a1d923b1c74d0ec51d863a68760873f0d841cf425182e20942250c36509411da63a68768a14b0c4c852438186be0e021bec35f06f944a62f6912881631d3c05850e780e6439a884c35f221143062a590c0a34b10d41c0515b85ee0bcc15943898b9e0d648dc8388a2a30d7c8a8426d877a46920cdc5d102ca456c0cd41ff84da0bf20fcc1f905da07fa915c52308c948a634586bca44f1a942fc52258d161b028e9c14101ee0064053511787b60d8426a82b8a163188433147c98b9e1f2488b918884df16f4137480b868242c23dcc7b905ce21543f447ef84a603f23e8c7ef0fa11f260b283590f92202c0cd91d30719488e25d8110a44300ec8a2521f880a112290ec06100fd45760b2820b0d4a45728d5c5cf2355469601a913921a646928add15b0bf9486e8d985faa433149c2755217880a118290ac84d105b226c41651a586ae168c8d2438386be0e0a903c359240d484e2058662a42344f429680e30941)) (q (ReplayFast.packedGroup 6 0x4c7253bccdb286e185416b943b287e29ec53b822f046a304c5d286470ca650a2a1fca7b14ee1bb4117823518262e940be930503420712a1ec543268550ee66d822f046a304c5d2817d2873074c84e543799b650d611d8d46a8671ff42a190c9268550c62cd942b03520acaa17c24524e550b617b81fca8571c4438d859aa85349cc1789406a84f19f4341859aa4d30914934542589121b02a11c31f031650860e981f6a7f319fc342859a900311ec40053a38746480244ac74911290a761d3829ca37f17748df46a3875a1a8a999c5d1274514462889332a6e70c1c9b952838b624a0a946c5cf2519491e1dc9246a4870ef492151b7874e46da9a5c5c126954bee19b92faa7eb154c9fc53c78b424e2a9aac5af278d4a5e0299296a6770c3499d52e78a964d5296cc30b25b149ce18f92e6a46f00dc939474b80ae48da06cc13301b1187e3a5861e8f3304cc3cc4781826a1e02040c1350101090e0b4824288070d6c2015377861e4dda968c33525a14fae19193f48e270c4c38953018a8a4faa95ec05f257948f629d9300a3a30efc8e84035806a48f2958c0492561212602e8848a79f16fc9e753398b824f2a91ac54f2671226e1f3923480e701cc44d51878096461aa0fc74d06521da432d86490a5a126c2cd541d86921a4c0d090caa83714cc2388560a6ef15049bb52e58626150c3d9909f027a4b9485254198a7603b4189813ca30706748c152d18aae4b42a0bc7110e361912a0ac40509061192a09c545092215ba9a5c37d0a9a4d2aa08c53d26854f7e2a093dea81f0d1c05f8156a81b15542af540b83a60c940fa81f7013e0264011819f038a070c35880610441501ea03859b0ea209248575409848e4b8aa03c1a10d0a432aa02c5530a6e157a91cc10f2471500e2a284830add500623285230add4ffe27b8562a7fb157c9fdd1270ee14fe627790b69d4b0d0475253f786961dea9fac6f30ec54fce34380b0a7e30bdc175817d03ed4b8e10f822301064b8a96ac31f25a94fbe18f82d702fa4b5696a92e68e27150c09f46918d221c4c3bb53ed89161afa9f5c405090611229f4c13f27cf1eec451875ca7cb122c2b753e38cc21d9a346c68d0b354f86242921ea7bf024c09f51db8e26476a9eec34b01621dec34091daa7b709f40799168a7b305f40e653d5a7aa08bc9ebc23319654f565f593d384762f4a9e8c34b02ad4f3e02181f1032110f6216843d0a594f362dd938e853b173c2d191890056219c43290e122920dcc279939085370a74170829aa3eb01448fa47ef8f7e1fba9e5c04907094f262db91a8a22b018c88a51bfa40e46fc94353c784b605ea351c05f0d454f1687093aea78712048c553c1851a066a9dfc4330cc54ef62d183bd10f14eee15a90e6a14f017c853486d80be21b29dcc0370b62451a9dbc65901514ed60cf821ca14f177485353b38cc6028c33252618b7a011493053b1a36a49029d7c5a306e14e361e7938ca75b0f3c9d550eba1d61d729d5c43322114ea633784688e3f1c7c15d53a7807603e29d2c1030f094e8e2cf85faa743150c189875ca73f0b541aa539d882a1f4a9cdc71509c5436e01b85b121b64afa9c3c2d906a90f8e2de803f07c64e1a86dd0db06e14e661b08460a67703bc99d53978cde11829cac85903314e4e02f8878a723014c1c6538f8c4245829c6c5bd270d4e2e2e685fca71316f41ef938788660e029c2c28f12cd4e0e1f391d8a7031f3c407838ea6ff2a540498b74a6fb107c1e0837090f721ec0cc537b86c211a28bfc3a122fd4de630c83f4a6ef025c09f46458c8a19442cd537586ca0d8427253738a6a42fc3ae53718e3a043c273536f8652153c99c90e30dd64d629b6c6150e320e5c34281a10be548ce2448391017e48ca9b5c32d052e0d449b4c7df0fe9189e3a986270a594d9e0b7816d04394d9629b92d8a6c704240868022a6c315543a481310a6e1e929afc1a5038d4d760ec8222a6b70d7c1b18442a6b3193c321859aa6af154c2aa8cd4a6ab195422553538a6e4d0a9a8c537268643742af534f8a6e4d0c9a6d0dd0ac11e863d088568c0b18141cb83f0a697170494f91d9269302840a753478a4e139a9a2d21908d147a624291e8a6870c3c048813ea6831014225533fa0923b2c1d4905ea67b0674110533b8a761b843af9155266d4ce61948764a66f126427984b2a62b153c98a45918b221be299ac5c303214cce28d84130961089638a877a844308941798220a6631c548c7532f8e2a47f296fc06d073d210e29992df10854cb632a8442a657067415b53258d124c92994c6fb05654c9e0ce915b043d4c961a4877ca6471b841305321893a0392985d30b11394c7e2068088a5cb039c97251bd8b1646f298ec53f0eb94c6e06f86cea633025421353178b8616fc3b453158652438a989c53f10854c4637090cca61f1bcc3b2530d8a2e12ca985c82f09654c2608084cca60f069c8c153058ca6191c2cd530386621dc2980c30d0dc21d6a97fc83909994bb619392eca5fb05f413e52fb8ce21dca97cc24505014bde2de91d8a5eb068c15852f3864e4bc62a38764a5df4b2421050cd861a43343ad52ed8a8e4b82975c8a50ee54ba63dd8832a5cf05f413f52e58daa0a02971c06b00454b8632b90e2a5bf2284414855aa5bb022c96dc62d03f54b66075813ca19b433413052d7850a) (q (ReplayFast.packedGroup 6 0x4f3632c84850d7d1f7e24d870f0dda52223acd30528fe166a131c7df2a561d64a4389df13c64f6c0e9831f297217ac1319505281e160c0c5806f02c207dc0fa949b279a5142a5cd0ef27b51f7e9ed81d3290e1d64a9782232a561f7c2f589df13c6074c18f817d2972067c0fb8ae90c42526ca59950484c71d4c3108262aa0b54148b0553180de503aa97c0bf27b5521e16a9486aa5b0e9c760552ba7b6074ca8753db85ae4f6aa4dc2f7048e526aa3ac31328e954a623a8426aa4f044c6de53e98626150c9f45525822e3a3a9dbd3b703e94f6e3ac831f290e278c4ef952902fa549412281a304fa058407a93daaa4b521ca94817d2a4e5492a94d48702fa070ca93d51d0eb2277c4f1816129e24f6e0be831f27b5540ea4a8156a7b7540c85d82f727b554960e685e500d701ac87954938a4611a2035c06b2925548e2028468a97305f418f8313297249cc13e86d501ce429486490aca973150c18982f727e242ec31694b8a427118c8c59212aa430e4423054f180c653c2a8fc2f703e954760be94f3863e00ec01c94f28efb03e413e468d8d221a343be52cd86264b34856551b84d20bf2a8cc3fd084d545e45087932831545618f818901ea09f2a89d0311f9a04647685503813e540aa88c079196153fe0318110a5bb0c4c96e47df8eb2336416a94fe85371f7c14d550f817e0872a86c18b25a9542e41687a8aa13002c08855078352087aa82c75128f5540e18f8141013251f413e549ba1760264a4d5501874217f2a7fc75919b20cf4a43c31f06a9516e0e681c500ca45da935c06524d5502601d8282a5eb042c97a51438df619bc3b750b5853229be3ed87a68eb30d343ac8a6f0476351253bc71727ed29be16b8a77066253fc183875902c242d4451879506a208ec5358a6f29be521a85ac17d03a60c7ca2d50af894e406253bd4ff03a61d6418f8a7702fa07dc316823b216a351a53bc25314ee53fc0e9875902c20c7c0be81f72176029404f91430b66198c3a985930b2a1884a0490af069250d2a7fc759292153f61b384b0a9f7155c97d54f989da04baa7bc4ff025d508e32994228eb31d64a7ac1d321e1516e0fa81f7014a516a878c34721e1537604f81f48eb31d641178c10a16f13cc85b54ab8e3a043c15a475982c20c7c183817d29ea0cc416b8617295207340b680650eb2228c3ca822f06a225541618bcb048a0694939827d0dda03d4079930522d207da3acc16d0eb252ac87980f501e61634011916929b953d60be8161063e094c53b82d70c2e52a40e6806500fe027c01d94f3a1760bdc13e47598592091493986d50eb61d6429f853b0c5a343405294d6a9e301840ab54ef8a7e10743ae54ed814a153490f54eba2661392a6fc2452966202c3a894dea9d30cb41618350a8eb42b485280e728e9086e1a5821aa9cf091c06d827ca9cb0c1c3ad54e38de648d2878c68b21e1538632b93eaa9bf091440583410ea650c2a6ec0992175536e03a81cca9b3179c391542d863e50b413e54d782fa07e2a6ac61507f1534e37a818505054f7632c81f88cf702c433d93dca8e351c427253098df64c22a68d0b901fd533e0c1827c8eff060c1414693869242e42cd92090d26089a10dc77f04361ddaa66c6870ef9532e32a8766a99319640fb54c7860a4f7a9cac05b27295316650943315b15126a2488aea9870e44233540985e20bdca0454bd8d1652f2a60c5210a4e112aa5fc6170d7552f605f91e8a97705c4a3e54b981164fa2a5bc2f104f94b7684f87b3063e150c97287130eba0bdc96e54b58ea6075c17e54b3863e062c37a827ea96319bc35e54ab863e05f4a554b37966e50cc5595477814a51daa57c17d03f952b60c586f50505525605e9494a95709f414193f10daa18b43ac54a98c2e05f40e254a7839e07daa52c247215d528e2a18313293a04f2a50c6110dea1cfa904c0bb24114d2607a9348a93f071403281cca93b4324852548b831245aa53bca7727e6522aa4dc09f0045526607980f50045525e250852ca92b02dc011477f835a1dfc03593d0a917522ca48421b84361dfca49c06f02ad47de02091f6a92308ec1178c0ea917522c53b548f85ee0bb492e548d85ee0bb413f548ba902514a9bdc36326f5522612486d2923b2474490859aa90f0b0c650548594d629bc2cd54818d2e5202a41c53f0a862c0aa40c34921dd449638a9124a8ff102c315547d848e008aa3dc31f215e431c124859aa8f32db41158bdaa7cf0c442a193e7287951de2a6814ea8eb1b541425473833e02ec11054718a4e1182a37c4070812077a92ed0c724ba0bf2a36c22f046a2cdaa35c105099951a624486870c2a1b02a33c24905f951961af836107e1518ea168284a8c30bf486381d70b354e661b1939884c70c7c131545fa17245a2a2ec0190221515e059810102ad42d618382bd0e9e08bc11d8c0f05920d2465090b5065a022c1a887f30f66427c389875d0a7e515aa2dc62d0eba14ec29f8d0ca16b074c18f90b503e951660528160a8af346c0528b1ca8ab021c0ef5453847608d45d0426383ee098c17e545182820a1294ac1d72529513e2408446a89b1c5c8fe544b865a42faa24c79506a1511e3d993dea88b120490f5443864a029486254418d121aea53bca7718cd50fe1a182fca87705f49f8827ca86f0c7c0be92d6a853149c221531d8c66) (ReplayFast.packedGroup 6 0x1ee409c53358d164cf26d5d5710f69304e16082c518ed2c7658e81608c53085c3144b1d963a304a0f1c33503c5304e58f953d1826328c0d58c65047e0b64185813117464cd46a28dab058203ac6088139264a1ec43da8d490fae1d2419a825d03c7078c3f1533584722e8a6d5c33317460744632823f061604c416080eb02721ec43f18d7110fe36aa609c2d91826559a59bc19d2b0d2c7658e82d918262cdcaa84d47807a4cd2609c33d29f12cde58e8d4714ee0b6419e8b370c2e0d541758a2f0456304c6038557287a1ec445293e7293a18b436a95a30d752cde6a3822b166d497e0ce915b24be4caaa7cc35505d60bb48c1925f82a23a926a3ca9d03562d2cae087bb114656da58ecd47163a06acae98b1d24be08ac5e5525f963a553c11f8b1d05b2497c1608b370c2e53e258ecb1d1a8f351c5ae53238fb61f8c0e7940f017e040410e8193052d351e0d58b4b047e2a7418595c105821ed43eb932317212c7616c8b1d067a0d5417690f12b5d2c7687482d91a8e2c72a62c3350e0a45c49684b1dab9e08e458e47d98f5a1f626a3c2d91a8e573c16094c4ab471cec33786fb0ed9351e16c833d06aa0bb4878943d0f2604c41888747047232846a3823f066a568c0f182e6a9f350f43da87d70f560c4407595a304c205cc36a81cd0e8601d4a7c55d384562ee2ae8c6d50e75573ea9a95cd85da43c2ae5c2a90439572631686c2ab8f03bc58655c581d64b3212fc17304bd570e3168446a64703c499155c18a864b62adfc30b0a7a03c409e53118a8603c498855bd8f661fccaddc32d06a121f618985430f66427c43e55b9839e43c2adbd23d172156d6a1290c9263921f6389887d0eb956ce37d9302ab470c34ad1943cab5f06ac5638b4b2866318aad1c0eb2a631ed43eb825caa13179439d525f83a20c44a1e83330e8e497a607d0d504c12486450879325b11bde00d800d01511bbe021804104f9098ead49509015506ae1318c0f2a62568cad781ab06461d341a390c7246a4c542a786ef0dee2482ad3c5a502f5248605f940f21725634ad386670c461194446860788d20e4424a41aba46a1bdc3778323262a532c49083230e9a0d1c863854f26b24fe40d08607035608840a7919922f2060c0e3548fa172523aad8c62308d156bead18160a91f0d1c87895870342523aad6cf511e36030476455ab8502011c13f55a98022001c05555a7a81e1014234852d09ba2232ad2c01d001e029aad1cc0f067654c4191939e8bff1fec1d085feab431eec41f559f8d1647a2acec481072202fc8c54697817e503c202869723fa1194a918481225156660ec809b2421565e1c894eaab0f02fcac3553185ae54c2ac3c68b04414c1e0859306aaff064c0808296aa6354c4abf826328a7514c5b6823919ad19962dd8664aa6354c417b90f1181d55163019544aa63565cabf9587181e56643459530ab3751243b9553184c62484190827f02d60a0407980f5181e48249ae82212a62008aaccd5872afe303c19095970e16098c37a86ed2b321a1448e959b0e16166c11a89deab33561cabf8c0f0642565c38582632b31566e11a89e28357564c07a81aaab335664490c9e3046a2482accd5930dda1bd4190859b0c061aec360866b087610dc9a4814f035703cc904935d044206ac0115597868e303aacac1d9263d564e0b7816d043d56460d08220ab1f1c143ba5431848a1bd437694308e171d4c385558d8d1e1a542cd558b8216041c011558980de0872ac3d57f02c1561613f8047226d560e19d9581862e0d52abfc3172a6a303aa33c75128cd55f60208043050555ee191930e8c53021c31450b5a16a04b2ab6c54f262a534431080b0981f098cab68c0ea69315341909348aaf31ecc9a14c0f981e0b4c0b05577893a14b2a67c32101ea533aabac291025155ce30d807eaae31eac09554ab8daa039c99b4a2f868652aa515ca2b145e008aab7c5570e0a4b442798499020a4bfaab6c15928d9559eab38ba2aad71b543a14c0f84c6303ca365569881a11a2a3cc07102214bd61a192f4a87f0914a1f546da8da51e2ab3c22b1821303e0ac8c0eaacb13fc1b484af0a361082ab1c1c5039a01948795561a8de0bf2aafc0df01f120864108426aabb006407c555b869a0582607cc0f02c11dbe37d876e981f0c5ca8247178e2e0ad259bcc11166e303aaacc6150e85555e3438405090a1ddc8948460aaab42ac852555381263bb2aa8ca9d2a9f08ac559554d87321182a4ed49d2879552630b86c2a98b53145ae5547867e5332a6ac48929a954f65d18091163d497e09887b884c70b5c18f826303a605f40fa95472a92497a131c263063e551c2a795490ed2195ca4882632a8e5524a9e831f0a9e1da432b8bdaaa9752445ed549f8132527c0114bdb97b608cc66b55498de6098aaa3d53d02c155162f7873aaa8742f41a852c3a58604baa9fc53d2a7d517e085810728bd550629e83052a7f03b409e54d18e9a4fdc05885e729a154f618f953b85a65412a9cc5e709d547fe3a6831f0a9e48d498a827504ce47fc0a7553781da4cdaa9ac33b06a954ce080940eaa5f0c7c0c494dcaa5705442345505867a0d52a5cc5eb0d31526e32b86baa90f024c09d545181320222a12c31327bd4f6e30a9424a15b0c4c856426385ae4f6c13182f305e20c7c0be90bb238209f29edc33d04c5)))) (q (q (ReplayFast.packedGroup 6 0x2f7a8edc01128b944be34891db0c9244ba8edc76723b6552e174877a963b06a434a82208b2316ec2c8866283b72c740ed90e92be2552ab1ac31b2acd58ae2d990ceac2705049a042d3859a0b4c128515b85a206748ad8ea4ac23170c37c56018b7e0642af8c31b2c25573e0608f20ab8f57c463254d385ae534aa6ec17f29b955b61a5874f0652431cab65491869629dc1128110a06740cc20f901685570aaca48558f807245aaa88c45f08ae0fc2a87c65d0de21d8aa48c0e10da20942a3bc5bb0df1514e1929476a86b0cd4ac75323847a1b546074bdb81d6571a3ecc1151fa119fe11f8c0e84c30c0413041db83b619fca1a476f868e4c8a33fcb1d0ede19fc0ed823b246a4c541a694530dd61bc4325950f29091dbe3b781db03561f6411d8bdaa91f011c0fa47d983b61dbc11d81ab18c6328418095bb0fe6427c0d587d8a16b0c041818b4a99af092cb1a476f8cfe0b440ed876f04760d340d58cd68edf08ec3b74d45821e503a3b7c331069a06ac631830106a21fc445294532c1619bc3b7925e90c70594431819697b7573c63147d998c6351491e8d2e8cff52440ed4219860e1d720edcbdb2c7a2c740ed874d0a9e48d498a86f10dd6195ca47946c83b72f6cb1e8b1d0cfe076c66d82190d16336415e86170fb12db638796008fb31b0423586bb0c5a06ac618830d18ee08fc19a8749090a122465e90b50a7e2db404a958721e2503c0c981cf02020a5c3ee881b0f361474213421983562f6cb1e8c3119b20c3458e867f03b60af430b8c77047e277c4f18cdb2a2219bc8b88ccf04325844316946d0cb2304c65e87390a7e1b54b1c889d0fae1f64663561197b658f40d58c310cfe31dc11f8b1d03b60af466d95110cde45c466782190c2e1b0ca3689df13c61a0c229867d2c52166c0c09610ac531c3c24d84e2ac230c940fb81f905e6075404f93632bc9544615e86170d761b04235946d091242d2a05c6d50e7142d632c8cbd0a7e18b40d58c31061a08fc4ef89e31962544485a8ccf0432304c39c86d50ebe227444f882f103e55946634c138e1e1c6498241db8c2e277c4f181ab1826076c91a931526de195c0d08d4683b7304c34581da8fb303bc1304219835630c41868cc70dc203bc3ec962a83b7304c30b89df13c61aec0ed8325068e43b486582192c22502a0edc61703b61aeab10d5a923d9580638c8644a16b0cd4382810509f242d20edc61721e2561ca0794bd03b6068433585830b761cec3a1918589b21c8a609d1850356336463b8c131861579ea818141093a039417c852c913317b444c5185a62a195ca36467f97b658f44ef89e303562c7433f9235262a4dbc37886572c5119fe1688bdb0c2e58f44ef89e3035646140ce83410396071401e95e703a6582c0c0821d0cfe02d4b0055e78c2e0b440ce81cb038a00f40c885bf2c7546165ed963d163a06aca36832519b20b4430b89df13c630c48c2862d0c8e194ca15873b2bce58828c2c34305a2185c35d86c32c8252d451791850e82590e244850aa30b0d0ca158181230a5792b20c2f7049a07dc0c09426ac430b445179620ac7f03bc99b563d82b22c72b1dc68b0d7558e6186875eac6f15fc2df9562ac6b0b448c147d98fb20982303c60708c958ce3ea8260ac630b0413040098012006407e562f865255c2b13c11f266d588e20284d297b72c74b119627262a192c0ac89df13c648d42dd854f2c3e166c5ed950f868e074c0d0950eac5b141c24a5627ac4e2c72b15c4ed0a0e5444097562985a2182c0d281cb038a00f40c85623ac462c72b12c1b90e81588e0d581591862589c5ed81d319b202fc75296249827304cb11562782b2514ab12cc1318ee588e11f95ff198d5886667933b198d4f8e19393e2ac2b05fcb0a561f864e1bac3b2561d864e0bf2b0dc2d10565083e10787e2981f0c2c60795bea9a30d2c3a790c729a2438ab0cc2c10531534632594d0a59f0ccc967451381d60c2c098961904ba144c3d150d5a1aa4b623dcd2d9066608fc3dc5619861603aca98d53125b1585e18c9612ab6b0c4cada5615814607d2b09c33f270d58460bf9208ac1f0afcadd549b8c2e526ab06c24d056508660e9821903425814982560b833a0d04865559b8662566ab04c3d700fd127e24f86d2a2e30cd4ac78705020a45c29b5c23f26d54d9e1a380bf26cd581e7a980c71d9955ceab981c2a6d70afc9b556058ea2093c17e560185a25802b01c019001602a2b00d42b2b164caaaffc6e10a7603bc86655fd8632568aafdc49508c557e6337876cabef0b0412e55f583a602fc752558f8aae563aaf9c6c308ae1aeaaf8c2bf194557be186931cabdb56fc864923cabd70b14aa192d8abd305ac0b681c4abcf093437c55e588ae055a58ecb1d02c1335e66b8c62981f03c460755e382fe028c0fc55e18afe1a62a62c1052989577e12582b4963b2c74aeec33d2bb70c649c355d981f63bb2aebc6550ec1575618e9570aba70cb41988ca4a3b7499c8ed52e786be0d8cad292e6a4cf152c93355cf857e32826a3c1c51a8e072a66bc2c519ad56de18e95a2ab5f435409c55a386764e1a933c65b0de21d823b3c54b0ece1d94324865b24cd55c619c9567859a0d52aa8c5e30b35097e36a825eaa9f152c32a93e0963b2c740b0553d863a0cf49c34b1d85b22c74a7cc31d2a091e8e3eb87a2a93b) (ReplayFast.packedGroup 6 0x3f8437281bf037244a42d7903b20a642447f68fcd006e0a3402d92990f7a1fec8d78195211e082422f8f56a0770edcb8e45af9ffa0edc806417782ee0e84309872b0b5e454481d45af805e0e84309872b279242ba0bbc3a1223e05dc9e4802f0e56012481c417787c20e8401786130e4a1cac8679163007e06fc1f193831e5e3c6477f8f2b1e02095c2d781e702ee1ef43fd8847228a3bea9c1d163007e0e84017872b228a01fc03080c324dd3ea608e8fa8a4df3d5c08e8f3aa46f3d5c22b908ea2c71cac309802f074242ba867c3a1037242be1c19038a07740ec857906b075e41f2857c3b3078a418a81dced11d9a0eac7635039a0723b440918e8ea073049408f8f9a8dcb1b948319045076e41aa7fdd045077e41aa7f0cfe11d7e3b441db8ecc9fc33f841e283bf20993f8682983bb20f93d1608e8e9c900b201476883a920a520161d283b31d7d1b963729053074641f2372c38707565c7a26dd7051fd900be017872d0c26136c759803f2705136e017872d019a3c341f080d3205d00be396872b206200bc75980c71e8a046c0a88fb8829b04847bd40558bba458a017c72d005e1c9481d90190b5a1cac81890af0c26015481b81bf1fc200dc8d687ff100a20243fd88870f16186c30b81b9246e3fec0f0814d207249bc8d7902700b644a4b8d414d8ff6433c9228755204e1b9422f85730e963d1202ac72d00aa1c94396872b206242bc80c802f246e079c02ac1bf1fc100be3968725207640642d6872b206242bc70583a1077e0edc1d28eb3205e409c22a9129245a3d147dc845309b6015422790390a5a06fc0dc8fe11ff600dc8d787cb21c21efc1ba802f27724d542088f0d03c23dec0a680acae3f41341d29062ae3b406408e8fbeae373f4c7dc8fa9006e4a62b8cd149071d5c5e1b484b0a05b3f9c816971584b63dcab89c4ef28095c26b848ed0a15f42bc81d5449a8924c0a456c555115a4c0ab88d003074a3ff2b87c47908e6339a9fdc55527f55c36b868125077e4062b86cebf1d660e9408e8ec722523a72b85c2f306a95c261d4811920d644a47e65707827643742ae546b89321574425883528d55c167f283a51fc55c0e18e8762a39b14c42a991cd266d518e18f817d28c55c062a1855b107a4292ae1c84d0f66427c38993a10116570aa62c23f29895bfe2aa830706621584425884d10ae229484f879526061d6c1a886fb0daa0af439f56538de6594ab7ec31d29955beeb1e87f8ac370674b0d56f9a24e158a985d23d0dc24c2ab7bc33727f9497e166925ea90f1504a4354a985ae52a2877c34721dd5ace18296b2aa1f0c9ca8754838a6a520a9aac03326a94d961859364ab2b02e4aca449f849e127a3e4c05f0f91507e2a7941ea4f3174493c52e3ab264b8a8aec60b22b943ae29a90eaadeb0c84a4c94bb05095bce28084fd19595bc619a8bc0adc70c14b71550d8b6a5432b77c71d09c55b2e2aa96cb0abd5bb626b96daadd70cc4197832d17a15ba675c83b91d9d5b9e188875aadcb14d429b88f0ad670c3cb5956e3aa8604fab70d0c926255b7e3d9871301160c7c0fd82f725c95b765d59425154539ce06380c3019639ca736c0d301a239b2b6dc071073d5b660088007014d5b5e2f8859aad9b14045c04e7bad9a39ec0668edc83bb077431556d59d520e9c75556d3a02e0ea480f56d18dea5b42b2fd65f06fd5b460c585c68eb3166c0eb8758ad4b5a8c75c96a51d9d5b3e2bf839ead9b030c0638e74aca70c8c3b448adaca622b29fdd3fb0ac15b2e975884aad9308ac5b956c78aaa4c0ab62c22f2d8708d459e56c185e20ba413f56bfa1ce48e403956bd887e11a2b5dc019001602aab53c16b2d4d522e18f81f7291607eab5cc54f0ed15ade1988894ad6b14ac23056b386262dc2b58c07902595abe1c985f2ad5b0f0482356ab8146597c22356a9860a04fab51d6a3209e0ea483256a782de07dab52c3a71d855a8e1da83c1207d5a86299853119715a7e299853117e15a7629a853114a15a6e02991b6aafb55f48bc564586425264a5d9644ad335a64549822f15195a6611a822b15515a5e0f381e51e3d5a56884837d225a1704141569382323f1ab48c5b50b7209fab47c4fd19c55a3629a853119955a2e577809319855a2627e8b12ad0f13f427b8cc49a5713f427b8d2aad0b14dc299853115fd597e025965ead0714cc2988a24a7fb15549fe56818a96110aa4bc247292d59fe32786550709525e17c8249292d59f619094bb050209fc0b59498acf7153422141ad835a138ab3cc2f10509593618783132c9923ee117823511f559b60b5966cacef0e04006859a91f308d411788f8aceb14d429b8533160d59ce2398caaa8c30c7ca3056718fe6427ca72566f8a6a14dc2988b10acdb05b40e1566ba0ba41dc1da8ec8a5af0c7c96b56698b7a0df2b33c03b0509599615e8350acc7107c5ba52518e9e0914928566182a20392b2fc31f008a0124a31565d873e162c250565b8ab20582b2cc53529c9595e1158bd8acab14d42998cc0a8fb431ca3e82fcaca720a42b056518cb21214a76564f8a461182b26c50116fd592e23c847317c5592629a85330a623442b23c48900fd59160a780230a420392b20c52708d158f64148562ac77140403c847907954de61c8848926f158e68cc81c68993154c26455f184562dc2a2ecb2d0622)) (q (ReplayFast.packedGroup 6 0x14ac292816b06c217b444c8e4b0b7e170c6e28dcf1ba60dbc22a8dc89b2f372c14791eb1b35353e90185d11a9e37046c48d971baa0a3c8dc8d9b832e371c105845f1ba1365e88b91651b8d353e2e89287233a382488b91651bf5218e0d88003040e45246df88631c6e379c02e838a90c7000c0d88dbf0376378c01e886300ce366a431c11d1bd5000e0d881bb1116219c87080030b9217446a78e368007081c3fd87510e9e000c4319203241a0a246cb8d9d0bda368627087229b3b45243fd91af241a0a24901852b0ea214943a785291b3a1c8c2f381512219367625d838d02a2364a6cbc1bb1b2e05446c64d97840e1fec8b381511b41218e00181b1040e4524431838b1bcd218e0d881bb1116219c870803d05ea0be443182b31a9e365c6d48d9d1bca0f4c8a24d9d80c609b46f58d9b87b601fa6cbc063222a0e5c03f4d4f83620d8401e87530ea205ac725859b1bca170c0c28df3006a45f46d4486386c21d4c295852502d617b488b91291132392c6f583d70b7e170c6f28de91bde0dbc6f94003836206ec103888b10ce43843fd87530a5614940b580010006218c1b085ed222e226472585c31a9e37ac6f291ad1be5353e90181511b2e36448d68d9e90c7081c3fd8d4f02a2218a6a7c1b11bce01640a88d8a800706c410387fb000605444318de700b2362a431d20300be364a1a7c50709c5000e0a88003036206ec10387fb007a0d3c9018da1051e36321a7cd8b019637a4145c3d72289000e1b082f905ea06c40dd82b3040e1fec3a982fb0ea205ac0a8821d05160d3c901820b1b3a17a4725859b1b2216fc22980031b3610646ca434f86c21d4c3a8816b1b1608346f885e91c96166c6f285bf08a6000c6f784191bd10a2e0cb8bc31b160f5c0658de8840f21943ff81bb036206fc4458e011bda218c71691c9037e06c40dd8865111637b43ff88631c5a429c0df8e5710c638b40d88ded1a9e06ec70087530ea20bbc17a874f02d6082c10482070406394c6cc85e708ae48bc8e58e391b9a0a241458723270e13647228e4b1c320fc41a7859b0b7e170c728836f1ca90d3e3a2874f138e28741a791729c971d4c3a8816b06be17142cd436f8b4e129c20c836e90c706fc0d88ded03761d4c17d852b05ea14940b583611c0638644318e571132445c2ce85bf0b8606047228e511caa129c8d6836f0062104420c8d811c7246641eb821d1b3208245f24863837e06c40dd8e031c320d5c1b08ded1c021d4c3a882f505f205ac37d85db051e0acc723859b0b3a16fc2e18e511caa00d43638db910c6394c7258e678412117c6cc4e4b9bda0a3c2ed8067032e1f3440c87090976474c88a83db1b9a04747224863841618744314e479bda0a3c17d82f50bd2087c729820b17860e5c1ed8bc91c8a13140918dcd222a36e2701c3611bda38043a982fb0a561d4417a852505f205ac2e283d31132166c72b82b30bd20a3c10f8e5304162f0a445c03d0ea61d440b5888b06c2380c2e2859b0b9217a48dd857122421ab472d938d1c79380e1b087530ea205ac701859b0b9217a472391211c35391e2d185fc9c0716fc2e18e030ba237bc6f986a9232d380e8dd92411cb9222e17d82f51c8e222c7018201043a392c6f38de50b464a3422b8de89c97429c71a4e039c6e380c6fd8de31bf2168c9468dfd08ae42cc6c64e378b9e17446f34e038ea61d3c70185e70d321a6c8f18e229c07380c735828f1f5e168c8e58e0e9c07379c7fd8de4911700f43a9875102d60d7c2e2859b0b92179c44591bb1bde15c41f186ad1bd1222e4458e03237615c43568e3723d638bc1f18e269c6f425c1f18e409c0738249c5859f0ae21ab4701488ba2a2017c4458dff1c12468c9e38e06911746ec9208e671c6e392c356888a9ccf0f948d183811cba399c219888b0d5a38fa8a8ce2b2482468c7184e47a2423992701ce0307c637f271bce4707c638da867c5a30b423872857c5dd0e9621649dc5091863a1d92839c2d52a6940ee238863321d53fee2d183a723113f862ef85eb038d09a613492ba9f5f17442fe4fa985ee572a43ad40d100b10acadd47c581da36aca9f47c38ce222523b5c3110c6a43aa33cc31910f916be1918547261d15ce07690ad21ba5c4a26dc33f0ef505de017872b074205dc26d857303724034b889129023a3eba2b9c177074200bc396872b2e1a5c2482944df900a3fec76344db8e561c94396802f02ee16bc7f084db0742137c4028ebf208a44a408c8fbe89bf04740918fbf24423e1a26dc72b0e4a00bc30b81770e5a16bc7f083a10bc20efc1d28fa922521b9471a8ec720ea06fc2d684a709b600dc12b92990f7a1f0c3e287fb10ea221c40386e906ea15dc2b986c508221d2c7a7849508ae1144839820b0cf2065c3b582890e46137c7e9c56b0a593ea63958725005e05dc39685af1fc20e847e98fa9037e5c327e9c72b0e4a00bc0bb872d0b5e3f8408e8fd29f531cac392802f02ee1cb42d78fe1074a3ea408e8fc49f531cac392802f02ee1cb42d78fe1094e16b47d4803704ae4a6408e87bd0f863f2c3fd888708aa1ba479d85730e953ea63958725005e05dc39685af1f523f861d09053212241f4b8481bf1fda00dc94c87bd0ff63f84894906b0bba017c3a591af246d3f8694c87bd0ff63f34423828d00b641ac0ca8455041249ba2d7c3a108d6) (q (ReplayFast.packedGroup 6 0x1aa46da857121a600d20b2d10702ca06f4120c6a90d4a114c72d416582ca38020dec02b02ca381c6ff9259235905968be8da0826b04d4081878900a2012c0d78e0f1c2637e42f88119024a37148838e16826b040c3c48051009606bc0b585c5026637ec71392a71b3904ce3a9875106c25b5a081c0d30f11014e29a96fe80a3000c6b38051009606cc0d78e01018e04646cc81511b99014602587530ea2173c1da805106be17148b08dcb0ea61d348dd85710d361ab48908e3d277e396a028c3b5009606bc02880531bf2381c081818302fa3fec06cc02b10ce43849d78411019a031c6b991791b19014e02991b701b1040e2e187510e9a1be206cc0511c3a047c08c8db122063712040c7510e9e17bc157872280a30ed42e780532761012e0018135037a012c6a880811bca01446f3829d1bd603643978df481b30a746f587351be60f049e3886710ca43848a48035109236a46df8047255101461e080d91bd61cd46f9872f1bea4f1c43390e100a103661b083c10ea614ac292816b01b237d444c85bf0b8637bc6f986a924b2474206cc3c10b4600ac3a8874d0b9a4e2c13688671b52438413891ad2c2237ca028c0351b5209c407d814100a10206001804b1aa202040698de88103012c0018d51010237ac06680c71ada362c21a919f1b6d02062e280d31bd20f7c42f8051819a35b2025c789037a020402583b500a246aa025c0810ff621943e590e1037a174409a87510e9a012c06c81330b8a365c725816502060f1c91f413381b209cc867813281b3036413990cf0ba23ebc2fc83c907821a9443142038b460f048ea40d988d603646dc810281b3174406c95012755036695283a1079e3534717404b81021fec43281bd0ba204d439a80d91c96080c0b282d70095080e2cf85a11c62397406683d104de36120b2c165078e4ae20b2ce270bd2489c71e40d9826a1cd404087fb10ca1f2c87081bd219e0364099c133078e0f0470941338ba217ec09986ad1c2504ce2e885fb00a200ac9d784751c4e21e406381331c79036609a873501021fec43281bd0ba2433c06c83c10bf903668678e0f08a6489c70d408180a206f409a8081078e0f241e083b501b20b5c90191af02ca012c70784531c35012e025918682cb38f4713813388be3652025c04b05f60bbc6c041038b3e168472e8e3f275a38c206cd1af10c5020609a827300a206f44d291af2406373c06c80811cc2367c22f8e3102a236246e940d980a206f44d28865235e480c70d8d9108be4914707408180a204d40de89a51b9e21ac066886721c221c443490cf23ea080c90185d1241a0ccc0b282bd0e8a0d5c01593af23aa00d425584a3235a04cc0698233045e08ac040885b04821b1c36b86db0c7e0364200878502061e6422640d98f02109c1738823062a1eec09d4081826a06f44d28dcf0056034c43390e1235a014486791d5094612ac01a93af06ae033444191f5040646bc90185d1241a059415e857707fe187c3c0862d0c5e1f84373823f0532467409587a7010203643c2429982e606f48fa813504060af42e88051241a0ccc11f8513045608bc17d852b05de0bd4292874d02d60a64080810505b22dc44f98cd315da05fcaf381fa8f031eb43c093a50255187e1ff88210c3d373e8678fae84e71d443a682732c2136e62e287510e9a365e13986f8934b01448d789a51b2e034c71e4d97934a06f472581350bce03346dc8d971a9a4f1c6e78dd1279e48fc6be4dd1a47e38ea6e7c5c50ea61d34139817d1cba3614220866a9b2f06f402889a52402365a6dcc0d31c81365e72585e901a6389a6a6c6a926652696725804b222506f609a81bd134a35346e64d81a56e4e240fd4d4d85b206f40018d6301a6033471c8d810236044c7228db90ada47024d2c135037a000c6b180c702a2366209ac0030396182c0b585b9026a1e2470587530ea2392c2cd8e3505ea0be471183a91a9a0acc6cb861b134a0a3c6fb4d979bea0bec17a86170c36365c10f8e630416251a6a6ce2307521c94395861b1406393c2538e688f13000c6b341358ea61d441b09550826704cc09a8d4d02ca1e226e5c3b500a648026e0c361113136de0908da89b43049408f8db69b3b04947154d9b823e36ca6cbc7530e9e1a6410090a69b13174402888650ff6452491d91b8804f009c2cf937c9a9f107c1b8488b8232373a431ce2b1c2e39242f48e4a8b9304646e6436f89aa1c8a145d1492415081e2cf869d0bf1065671183a91acd000e0018195074200f48a2419585ea00f400183a1243a055a001c1bb036206fc17a82f9040e1fec0018e011bda0dbc6e6828b1c5a065488b83db1cae0acc72396ec8517000c0df8207036249146f64195800606fc10387fb037638040d88ded06de37343a8874f0516366410480570e9606548b385c90512368472b428b837e06c40dd80031c060d8410387fb1c0237b41b78dcd007a1d4c17d852b05ea14940b5845f043e394c14585d70416065c431828f1132395a431ce531c3239142df85c31ca2395425386a10d7a30021b7c05b108e0a348d78e2d032a399c7294003840e45243fd81bb03620bd417c888b10ce438400182b110c617449018d4f06de016c94391af1b1a38146ff920708be37ea1b7c7510e9e14a46e08d891b96365c6ea836f1b8e139402f8723235e179c6e8436f8ea6) (ReplayFast.packedGroup 6 0x427c3cc90ad0e2642949d0802d011616b4316844706ea20243c581791fce57044bb817d287a244a453c4f506be41341b0835f208a124c1d0835f075e1e0475f456787421e0227ac56709ea291a373c6e72159222e122831f25f921a62ab95b28f0b5b849bb44f588d6159c27a884d0f6650f448c909f274218b443444f58926150c2b1856109da13d42aa87848f03005c007807e82d321342b1416782ce05a43cd456788d6124c2b384fb0ac61a7e42687b3283118fe34580bf26f5170e18b90728b53150c97793a089271a7c249885a8acf57b43c444938ace124c289c56d0ad2390c85c44938a26170c3c08567026e003c00e80a90c7e222c2d48492911715ac83e463f8f0218fc0078137003a144c2e180a90ace124e512888b0126124c790488bab6a292a441c245058e4b9243cc36106ca4e6a410c23f2c311a7e3c085670a861a7c2b185610b52154c2aa84ed0f0b0d841b28a412736295a34fc7850d3e144c1af884d0f66427c38993a1011618b4a2747858f021e1442687998f66427c389841f27411e162b385130a86158c2b084ed0aaa154c1b08365104212243c284e30e2a56d45424785ab6a297a34fc5670a86220c3c0884d0d3e28923c0c5670f0a144c244858909021e6443c8543110621343d9878091070d841b285630ac213b42a9855514524e6c51d48798a86509404987b70f66207c426842310e314642b047998042005c007801d0f3228aa435c093259521a63d98543026e4b640b0897d05aa5b7a3c2c5670f09208e9ef8a248b131e142b585888f0b0d7c8264745903e10822e1c48d0b85159e28983130a86208c3a2856709da141c2848a5b148e1264a9f80ed0c3f1ed441784b08acf208c27685430f0a159c30f4785904613b42a187850c3f2134283861e8f0b11ac1af87b3213e1e123a2c513104611ac2a1835f0e8a21a44358a4710e221343d9909f0e264e84045862d088e2892438c4ed08d60d842af855514ae289490b868708fa292a435c46b0b862892434c513104613b42a195ed0d3e213443485070f12187e30f855e90d31424411486386620d4242dc7892bda291a411c46b10430d7c1b0861b07e1170e2a285c28f33164c2c685850b2e56d4a4247898356261a3c2c7132742022c31684470f035064512461f8aaa154c235836106c629a4230868708fa297a2e2c4fd14ad159e18987b3213e53bc389451386c2159c2e28a0d0c3e11ac239847d0f0227f450988a9109a170c501964f2e2619bc343868b141228744a38513066e1dca30fc5c5141a159c2a1836106ca187c2b085530aaa28249cd8a1c8f0311ac189835f0f66427c38993a1011653bc316844713f91d1620d841927d11b9e86493a08d3f1ecc84f90ad095a42922e2c5670b8a27f434f8a028db71b5407394a28d3f15142c4863f8b52393c85c45c58ace04dc007835f003a104404980a914063c4c2d48f268acf0c4c09b800f003a13b42b389fd0b8a02a404993df0f661eec42688a3280a4e84506835f1e2610642b68f208b8b13b42b389fd0b8a0c4c2a18a090a0a28342af85c9a88e21322e2c56713fa0d841b185c50c7e28242828a0d0aaa172231fc36106c6155c2e4ca1d08c21a1cada8a128acf159c2e485c588d615b42e28a0c8c3f21343d990ad01da280a2e4c3610b8615145068555143a485c34b8687128e08cc50945678b9211ac2b3856d141a150c2af9701109a1ecc85684ad1405159e2b385c98a860d7c2e18545141a570c2af45678b9228342b385888b9311ac2e2c3130ac621343d9953f1405170e1b1835f26b61114316808b27d116a625384a9294516261af85779c4642e2289c55526ea555c50e4375895a0dd226ad1a507724952255c6210c4a088a226c57f0b12199a200d55d014d0f3eaae91dc832f0a3c105819686df16942fd4315862218d429a875c8543106c86d41358b5204d214cc5a5251909ce31095e10cc509c62a3909084df17b442a42418e32138a101c313217e4e820dec69f23cd06162298e6482cb46b48699138826b00c46a7410389324a1499b40d98c2a5192028c7090c3a229c444404b8c3a1a74320403589ae4a82013c7510e9e17b41b7400385f60bd417c8003009606cc0d78027074200d42f880731c9603640818d6307760efc71c80511c89040e1d080730be20bec17a82f907820ef41dc8d6100a2357206cc3a100e617c417d82f505f2355c70c83c70792384c70b8051a1ea5bb426a93ba806b009c028804b0366000c6ad8e2d078e0f241e08e271c564a9c7074027820601440138e27009606cc71687890ea61d340668d7b006a1a6c3548e2f0b7e10ec3314035804e01440258789019a35ec0d98e2d035e37ec09a80030ea21d3401a80d927b215c443390e1040604646e386f9238e38c42568db281b3009c0288789009603346bd8043018e364c0d78dfb054205046cd4035804e01443c4804b019a35ec02180c71b2604d40d98e2d0b4600ac0c0917908224a8c2b8402782d6012c0998185030e06042e185bf0be204d40818789035e06cc0b281bd006a09040134035809606cc0d78789020605ac09985bf0b8604d42f88187030a05942e48e00804f00d4013888a806b036490284531c09009e01381191ba5009e2b8886721c200d401381191b4a486c6b541bd9bfa04646e4416582ca38e471f8e3b22fa))))) (q (q (q (ReplayFast.packedGroup 6 0x64416c8dcc86a736fc98a854f06521d342c985850042165c33387c7029e07bc0f88d8d2ae2094417e83531b9b005c2c690f3001e55ccab14d8da62a0ca42a7814f03e236341a991fe9b1b52dc1aa47c79b7e4c542c985850cce48d419481410042003c07e87c704ea36326dfc3290a9e37340a78021001e538c07e4a478e9e42e242dc65526291e263c48253148e076c010800f003a216c2a78329262a532c32b89e38156378a4aac3270cae1d8a4a3c32725c124762a5894691cb56fc97484b290b7239442d89e3148e076c2c9858d0b0a003c2cb801d045e08d44aa891d03a64f8c1938657015207ea523ca470f1129ee09787ab0fea0d4253acdbf2da63aba523c1db1baa278c53d8a75060e0b14523835094f70cbc1988955264a29ea6f2c2c506a1378e07e814e9b3b0d8c1af86591b39291e3f9909f247a291a6eac85b02b223926e9c6fb2525216e16c885a8f471e8c12e485b90b653e453a4dd18cae50826e7c021001e03da6e6c00f003a5bf40558dc98cae4c526e3c329029d289618b8a249b8b1bcc38bc32305010d1612283450e2d36feb6a83b50782404a6dcc731039136de3a6854f217136d69f892729b3f42f409e4a51828a3e7a512c245058e0a02057c8d511e2164c2c2800f06be0074057866b11664c4c31e88a120b23cac414841b0ac518fe18394e88acf1854361455185ae05f414144f5a1ba158a21cc0ed14490fa66d2843907d223c446d84f50dc214246cf816087d3008400780f906be0fa42568f8689eb0bfc17484ed0a5e23c446d88d10dc213d46cf88bf0a162394465831f044a22cc47a940d0662215c9fe82370f2a1bec47583510c2e0af439d44398042003c07c8da506be10e47c38569095a23c446d88e50dc222fc16b82812032091408a86e51f7d12b624980ed14a110e6010800f01f213b4297836106be16b41f488db095a3e3c2b485511b6a23941d0850711c2154c2af884f0f5610e434d848f0c2a0fd47ce80750b9e17dc2b38128887323ac240847d1f2d0fa6010800f01f213b4297849314a212b42b485511b6a0fa47cb8a7506c20d8c0b0847d067a2a04a6684610c7e2a2c337895f086f0cdcb6543e98872123c21b83e907d63bd45408f9f1f3a3a3c060869d1e6a115c7d04db586c23e3c00b800f1b0a0ea403f8e8e9b4b369485c4da994a2124c46d4da586be388c00182ef05f200840078da5095a36f46d480fc9b670cc49fe4db187420d8471a835f002e003c03f81949b4b000c17782f91b4a25f46d4c2d704fd36960018de10042003c129825b01fa36f26d0c36306ca39a42964d9f86360c5c45f4d9d8a9a02942254d99909a427c91e4d9588e615824c3c4fd14a121e607697068aef15dc4ee852f053a278c6cc898713d636544f9854b139e11c42a9855b1096275c24c854f119604c4007835f003a393482987d3082a02a479345779b320a744f1898713d636544f9854b139e11c4297836106ca21e4271857713f21bec4cf8555066a1dc46cdd1270ab5366614e89e31b2f13f44eb4d95853a278c6ca8d971b3213dc4ee4d99853a278c4c389eb1b2a365c4e786330b2616143aa866306c20d7c1b2887909c615dc4fc86fb133e41642aa83350ee222a484f914d094e275a6cbc98713d61d542c98585139e198c319908c9b2b153424988ca9b131a2c44a83371281261e50689c706c20d7c30a848907e10a764c3829c928f0d8c1af932c853b36244a3829d141a003c1b18365003a365435b849113fa14b43a682ef05f6000c50c81f7121a02ac31e80951b0536562b78d89941a36226c9c2391259364624988f4928f251c4c3c61b0539251e5069403128e15ac6c8874d130d36464fe8a130b2616141b183651432198c3198e5f0a59251e5068a13280627f423a85930b0a003c00e856f0a8e152450c866311a202a44a34d8dae1607d26c5c5470add251e31980931e3d162651d931312610a761b0835f053a121c1f8429d941a0a740ae89c6853b0d8400b800f128e11ac4c385891c6a393c72c807f053a359a4a3ca0d06c20d8c2318151281e08bc4a34d898a8e15246c2ca19092623426c0c6f90e85249e6c08a330c7a249a6c0c6330c6a244a6bdc23f262135b619d91589ad70d7c6b583a50762415a6b5c36106be41141de906e9ab7079c8574d51939e0da44eb4a0d801e0e8400b807f1419353eb1e88a09a9b48542584a69ad460ecc1e483bf2081296e1d283b11d7528ae24988d4941b0d7c1b084de94130d841b284e2934b0ef4762498786c60d947e948a786720d54aea831711e248f445f46e5918a008400b811102a6089447a833502a214bc1b08363114e1b9448cc4fd11b5229e27693a92d95201640285628dcb14bc1b08021002e0d9408888c509c621e437d88f5066a4ff22bbc36106ca5bba2b3c05d2369144e2a2935a8927124c01684f589ea0d841b183650ace144c2b483a31c6a14b22b3c56709ea0d8472783a51c69159e1b0836306be0d947e986e489eb0d841af858908d61b941af85690aed0dd642c9298805b124c1b0835f09ea00b427686e4805b124c1b088a7005a0eec1d185671d8d00b645384f5005a13d424983a1002e0dd48f6891907523b3248cc4f506c2418a3ccc3c12a590dd627a84930042005c007835f003a291c1b48a2b088e18b4a8b93a0805b0d7c2b1884d0f66) (ReplayFast.packedGroup 6 0x124c4c846e58dca22fc0ac896e90470cd444a46e5888602bc35a85850042003c2cb86f901fa1b9446d815913ad1b961b0835f01de3e1c7c78f9d1f460e9c37084891431110e05786b3262a373c22188db117e232c27e80ef2baa5c0c7cd88c50e6a0b047bd4443805a02bc35993150f8e373c23593f306be110c4cb897712fa155407684fd10f23e1c20f8f9e888700b405786b3262a11ac007801d0912115c054844309da12b627a93648887003c00b807f141a280c27e8e7a851713f443c414b8d1602ba016c02d082202bc34d836106be12b46fc8443209a418c840814b0b9e168c8f1928910ca000414544ad815e37b401680af27e619bc6c885550dca14dc44a856105b621343d984ad02791b9605793f31b221554016866f11e214d444a856106620cd442688cb118a427c46d82cf114d110e24280ae81b301e475f86e51d8d00b6057836306be11ac48e802d088659ec05793f31b2214bc23580af0cde208c23c849311a2036434584ed086e22e2411c46b015e19bc345847912be286419b96cb09da0362016c46b015e24743168659005a208c0ac895b121a24b411a89f2921b14d4486875c92b711ac057891d0c5a1964016882302b24fcc44b88a512b624c44fc8229297a25924adc0af0cde1554493c77306620cdc3458940921b0c1c1888908904702bc9f9866f11ea23c445985550a6a0c44345875d1172225c19b92ea805b02bc358865908d624742ac802d015e4fcc545892d0aaa11ac1b0835f08f228641f884ed26a11b961d38ed2815f1b9451480ae8dcb02bc4ad8569148d02be2c9858d0d3202bc4d3414b86c20d7c8269063074e4202057c95b0ada256c057814b074212544118dbf0f1211ac276866f0ac6212c4528d910aaa1dcc19583352bca42e4285810f137a124c372414b815e052c24a8dbf1b0a208e2a590b88297164c2c6869912b619bc240814b09021e2423584ed0ac6212c42688a5213e208c0ac8d911c3a15543b988eb11aa23c416d931c904713b43c48563109a1ecc42588a51b6e24342aa87730eda0b6c19a86fb124e208c46d492789da1e242b1884d0f6654fc92f88c4921b28ec47a8a570b1303b4a43414b815e1e24235858d0b261a644ad84ed0cde158c425884d114a427c0a58db702c1052e3c4968308d6164c2c2866302c2297c85c8149029643142c489270aaa1dcc16d875c815f1e24235859312b619bc2c2874d05de0bec00180af1b62058448696830cc63822057c7890e9a13b42c9858502b236c46c284810cc6387450980ae92b70a744ad8a5102c126b618781e9027d256e52889ad141a256c520848111a129064ad89ad141a124c5208481143129064ad854b14131d3485c495b94a226b4235829d0f1219bc3e3895b1482282471385611096213445287b310460b6c3b98a569c4f0a743c4855514ad387624987c708d6364451b85c98aaa22542b082db0b9128262c6859314821a6419d8a51053a1e243e389ad08d619bc47588d511ea155444a82db2bca40ec50488f092b70a743c484391c3a16342c98699067629444d6846b053a1e24337800f003a579489b80a9141228ec47a809312b5282618e833b053a1e243e38021002e15542b0884b114a1db437d8a092ace044270ec58d0b261a6419d89ad14a20a743c487c708d619bc01080171b2215542b0884b114a1db437d8a092bca497c0884d919b222a2a528c159135a290470e90b9053a1e246db866f141a164c4868dd50b0a198c235835f14be15dc1838e27124e423452890590952295c2aa90ea9c4f0a743c489ad148236dc50685930b1a1a644868e1d2172052c0a485850cc6431270ec29d0f1226b45208db70cde28342c9890d1baa1614331846b05de0bec00181591c13397c52f81f7124d297e4f996b71515284e00182fb05de07da486cdb708d612046df8a131432287417782fb000615543b5890d014a07d2520c29d145310e43c449b786c60d7c2a680a5088926b614e87890b26163421c8699134f0d841b180bf08c5256e27e80ed1ddd238623e8e0888734fcc01080170696291c297895b14ee44c426d822529221bec0ac8e1d0a96579400e800f0152008407c843911d62384462847d11b6154c27b946a887326dc23e8439148228a407695528873154c27b8439020a26b44d3809310f110e67af8ef9012610e24dbc9b714be292c519810501da11cc7af4e1d8696008400b895b2922056426d86fb044a44c453b93f31c3a389c4db8a5f1502041452593f52b425062713d3f30696256c53b9131044a008400b949102b2387424982392c2e24b270ec8eb11c2231423e81052bca3f2a4adc34b1c3a256c11289dc92b7256c70e85590aa60584523857709da4fcc3a785930b0a36dc6df814913e6273c331847d108640ec484830d12de08cc94089409c3b08ec4ad4e1b860e4c724adc34b044a29dc9f9834b0042005c088815713d602fc117895a9c2f0b449954e13862e4e7a707c4fd149538262398a329c0f22e4249895e9c0b11f4b874e03876a3ada700c72b27ed37e61b1835f0d6a1ac4b3d4df5aa7e03b49614df38aba207c4284df188560d426f7d353125937b69f192e69bd70d34b2d4de9869608926f3c61900fd375629a8533146d373686e93649b7f153485c4d8d820a1f123e3c5370a6623521a9c35327c658bc2c2800f29c6)) (q (ReplayFast.packedGroup 6 0x5e472f441980062f0c0bb945a871b179c3a8874f0e4612ec1c683b102ee39620cbc1971c6a17743a581511b45065e8948e6b0bb6065c3a58e6508be368a1b2c0031bc216943a8874f222e38d402f86a31cca179c0cd93c1051246146eb43639c46397c0018de105f614ac17785251b0e07f422581eb2cc50d86076813a8107003c0fd81f7010643ea1afc39926890b4e17b82ed04f90076b43801c8297003c2df938e815f1adc3b1402d805a02bc78d84191e2102be20e841f208d00b683c8f250836414200eccc709e6333a00bc4fd172d003e00780af0f11003e221800f1232003c00b801d05a608ec707401d802e003c21c85c5117e13b44c3969d0c360d841af83f108d65bfa00bc00f003a365a007c4430ab2007400b800f06be0d94465843913f215542c689f309aa212c42688a5213e00b40a585250aee15344eb89cf247a210c4b7890906c6141c03f89c711a201e475f4363803a27e44ee850b25a2267c405894125f6164c4f5402d805a0d841b18492829742e41b0835f0296393c71a8e431c4616143988d672d3639622c6c01d088636dc465436588860d942c6843911ea0b4c11d8a848b1b0d9421c8d91151600b411d822f046a2a144b289312c1636744e08a3b0c7e11ccb7d436586ca08d42e4892d0b1a23ea2e4c4431b6e22ca169c32929960b4a2c6c3310a6a0c1ca0693fd10ae1bec3ca863f06a2240c15e82c5033a0d0488d88fe86cb0cc411d822f0b92218c2c6884d10ae427c3ca836512be14d418394e50eba0d4436a862d058a4fbc49b4365805a582c2aa884b114a4c0c37d88570f2a213484f833106ca26f429a830729ca1d741a886d50c5a0b149f7896886cb0cc41b08017001e0d9416192d10c7e0d445328a810602185c4c884e305ae4f64283807e90c7110c0168e072dca23c4a06960b10ae23143ca863e8b93110c0168db7293623aa2c6d40d0ac6249c6ea44d5805a0d841b18563092711ac23044438ab2007492443e988fa158a1a9c3011bc903e62d184d480430c14431401d815e1e2421c801d0b1a02bc3c4802d06c211ac90b88e0803b0d4c1f481590042003c00e80a911ea110c07c8a5701da3bd21f4c3e902b24f8c6c8435387d20d4c0ac849327c623544ad44938b1a0fa4475849327c62a021a9c0af0f1215542c68353146614cc2b0884d0f6617240ac88ea8b931634a4380ed14950d4e05787890aaa23541a986711296506c42687b302b222e4a4380ed12990d4e46a80af0f121554b418561112a213416d8337213e252c2e4931d11720d4c4af495b815e1e2423e96e51b222434703492788d626da43cc33910f124762aa92fa922711f4486c3370f85236e19d90ca8b1b005c2c683e9063255c446a90f3005a003c16c86170d82591c0e548d5abfa0fa22cbc5551b29164e016836106c6122423043e9aa7a05642c9846b015e1e241f48597092622cc475876b0aaa10e447a45979b262a021f4c0af0f124fcc0ac859308d636442aa8597116623c429a83110ac2213484f93130eb6235436a848f1b0a0fa450648bf89da28344864879858e4a4a3e3c5352dcd1e06abc884c8cd70c749c345978a6e124c9a68dee8b270d84016836308c116161f587808a271e343ae429d875a0f1c75a40af805a0a749cc402d805a1e240ad80ae8a2314ec24c80ef2615052e6d28da0815f00b43c4814b0a8a02bc24885130cb20d7c1b195a50889052e288814b145628da14ec56d0539052e3e38511005a1e2414e85930b0a003c00e85690152165c33590b901260d7c0a58d83083235da3e3c511005a1e2414e800f003a15a4054859711e2164c2c2866b116618f404a8d832171165e85c82ef05f6000c0fa4511805a1e2414e85691411110e51d809311e90fce24c80ed0a221f4a0a5c29d0ada0a746be8569217100b60a5802d07e614cc46d89ce87e7052c45f42d38042003c00e83290a9e538c6e489e2829705640a583f310f200b433787c7112a0b4c19b895f02b2124c45c42d3867a02bc2c980210b2e00743a6831d0886195ca8281df05a60bf2221c31d2e06110c05795050e661b0a486c4fd140522fe1f988790aaa22fc2b048db87e621e4016866f2d065ada468cd51138d0fce01680af08e61a2c4a583f3045e273a1f9c1590cde21e42aa8473005a02bc345894b066e1dcc45487b311b6110c1b0800f06be00743e380a911aa124c9a988d12d96244c18e84ed0cae07e41f9833d03760d5246dc47308f227f2468c473146d21e605793f3005a28ec23980af27e621e40168443001e00744688f21015204dc46d48d1815e4fcc43c89f9005a28ec04988d090f302bc34580af27e62432221c0af27e6110c43c89f90d1624361178964917f02bc337884b114a249a43cc443005a02bc359887908d619bcb5b8d888887110c453c3172a7521e66ea93150f8d1b96235866f2d6d110e05786b308d600b49f9866f08861b9498a87c72d6e23d44cb8a5709fa12b2372c34d015e11ac01693f30cde375452f83072d6e265c16286e506a20cbc34589648dcb1fcc84f923d14ad110e22180af0d6a1b942768d6b09fa21e445f88a691b727e4468c15911e922fe0168dd5015e1ad423593f30cde22fc2448a1c917f155444a856105b6212c42688a5213e1db43ad86fb2815229e4f9815911e121e609b8da88dcb110c23586e5095a) (q (ReplayFast.packedGroup 6 0x361a136c0811ace034c721408182ca388c03380811cb2084c72180031bc20a848f68d868427019c0018de108a647b4732927f1b0d059671181651cb20f041dc8d671c86019c8f68d87018611546d1416580e2393c39b8026810307040134071809a39ac17a82f90a5213b40388e230102375c27384c500e637dc15d829519060ef41df8e59245a359a040c0711c460134735802702ca396404083bf032f07046b34081801e0134735807102ca39642f187530ea2184c040859a82cb000c6f08e23006e009c3a8874d0b9a0ef40b2826d227239a46de886704ea036c3f7804128ee0d8a0cac03f228901c602681950bc601c42768dd7022e084a0cac4ed009a39ac0018de10a52065472c85a5032e4e2c43287fb04de375c273919d00e637da137c04d032a01c60388d6709da0484109cdbd253e1ce2038c07123f1065e0268e6b032a39642e6802707920f0c6b38e4308a60f8c22a8e651cbe368c10381b510ca37dc3fd821300ae06620cac00f09da009c3a987510b6e166cb3b94030102140430b82d926ce29ac4ef823112a10206013861705b2283c4e1936704622512026c027057a01340178e58809b44a46eb80270e5e393c0268d67036a37dc2e8805b01020f0c1de8e431c46114c1f184551cca397c6d1861d0d3a084c43d4081804e01346b381b51bee000c6f080670b4a3ebc43387bf0e5239a49aa8196809b44a46eb80270e5e046c72740279c1602046b381951cb2009c0268e3522520aba026c0031bc2169401483b5231204944338e4f0f7e0a32013c0031bc2065472c85a5009a009c70580811ace39ac2e6828f04de38d41da91890232047c4328dd71b7a452406d922327210a3e0ca800301020722137c1950e8201342f890e72dda503a0cace0b0102359c0ca81251c9d06560ca872b1cd506560078e0b000637840408d6700521d4c17c85290e6239a494c87bd0ff6475c6fb816d22b9013602681951c6a17c40408d671c1604640928dd72dda393a0cac00f009a05b40408e0b000637843a982fb0ea20bbc17c826f1cb217942cd85b50b6e16ccb488e69032a397c0fb825703ce2d0a146c3e102f509be2e780031bc216940408d67076a382c0149189024a047c43388651c9e36f43df914902f64e4412984bb0a16056c07d404d8512382c0018de10102359c01482f505f237dc15982b122520a32013ce0b000637840408d6700520bd417c8027051201341378df7056201c4146ce3523721f2c3df9299024a39a4727872507c2569c72c426f8346009a026c2f505f20acc03782b4804f382c0408d67004e01bc1574027801e013400a8e0b0ea614ac2928df704de39ac1478e3500e2009c44c8dd71c9e184c3a185c1051a39649218e22851f37dc2ee826f1cd6382c0018de10102359c01487510e9e049472787271cd24a643de87fb257a4a1c6eb806909b2368c39182130bce3992137cdf7009a382c0018de10102359c014828f22ce1f2c3df92991cd20d540388e3504de472a1aace0b0102359c157c1191bad09be85181948103382c17d82f505f214a4040806100ca019c0318da3043a37dc71a8dd70562082414684191cd613ac2638bc88103382c17a82f9010209bc1aa82af0e5606e415943558006378412b87311cd10abe13780810006382c17782f90e6209fc007872b1cd61d4c17c8529037245749c28df684df003c04080031bc2382c3a882ef0e9e0be472c82af222e38d42e783e106aa1c9c137928304fe390c71186ad075a0d9401f8c4112e237dcaa286c30e462db48b643e18006378412b87271cd10d560078e5901020abc88b8e350b9e000c6f08e0b05de0be4393826f250609fc7218e230d5a0eb401f8c4112e21b0ca0b916c855f396404080031bc2382c17782f506aa0be4735873b2346388c22182af056a0f849418e350be25bb21f0c0031bc2094c12a8dbd007645f2157d1a31c4617340018de105f61d44177874d07c236f401d82af04a61be407e85bb01b6397c0fb8dd703ce0a441628b52855f000c6f080370b4a0bec17a82af02f50f860018de10b4a0bec17a825522760abe94187bf1c6a219c87385f921ea1ab4721426f800637842d2826f0f7e219c2fc8ffb0d52388c1f18e5e84df000c6f0913b032f47cc6de4081832e37dc1378741010205b41f0813284df065c6fb82af02ee065c6fb82af010205b472787531cb20ef4711826f0e850abe7278e0b087205b404081330b3a44a415783e18b6a1cf2157ce0b1cd6000c6f08e592716219c3df92ad2276361c8e38dbc8103003c0b68e4f0006378470582ef05ea0d543a982fb0ea214a471a83e10926020427185ef055e166c0dc87430b76170472c8e5f03ee388c0f3928316aa0afc5b2408189260204b1244939c9e382c21cc11d1bad0f86007816d0ea61d441d883a51cb2388c2f285b70b35065e7278e0b032e375c21c8e35108e46fc3e587bf07c110e60078dd71c160a3417a82f903260ac43a98751087217b424981770c2626842cd44938326110e00181c48873064c001852909ce224c0e241978326382c17782f506aa0be40cb87cd103210e48948e6b0566176c1478741001e1d4c3a888930bc612ec38486c71cd216d42cd899b0c2e08ec4d944399c16393c0cb87cf101e1f2c3df8e3522ca0f860018de107560ec41d28e431cb2388c1f083e31b0e) (ReplayFast.packedGroup 6 0x1df2484c74d0652431a481c98d058a27ba47fc2c5139519fe15f867e91f7067488d48f59ce639b473c80cd1db523c604a8093154523ae4758e991f6a047c7af48eb91d63a2408c8f7291d704540898eac855f088c157821c8cf319e442648e594b63ad2470c2232b260f82008c011000e02a246ac391278523466d590ac9197150404996e28f831504076836106d21edc3da881f105e108c28d84b0829710ac1a94147828e056463c89b3045e08d45e68b5f064a074c0fa817f2b2a02fc1a38223029658143e047cf88f2158a0a3c141028e056c650815918f226cc465815302a21f3c1178235179a2d7c0e990ed28a6026404f821d0cde3244146819f0a660444b5b80e122de32a23e7c14102b632840ac8c7908e63244a2987ce9197056463c940f117d231629c9564917f08bc5e648b989ee157a346c68d0ef522ce2a986449133127408484e6912f0064009800e90ff13dca02487ba9fe002c8a24863880a0ca42a7866121820294a22934b21b1217e33094428f1b1554298878d247921761c884e4908f4854259482586620d4a0a5c1d3043a43140a581f48173074c04c80b9263d1fbe1828d9f00411f3e11a8b5e8f9b0cc43e4c3010a8657aa3e0c02307c24ed23c4c5470ecf121c2b74759aa8654fa078c53d01e22392392d13323211ad61d6847f104a482a351c3272c3e543c871864b04b11a362f390e30c4203fa33dc6210bd20962322c5310abd17f630b86c08bb71ec444b85e4888b150cb7185db04050de61bc80a10889179638993a10bb7022c31693008bb342ac31f45cd8932154c26545c985f21d34177800304fa1be22e2c04524c20e142e08768801f003cb3e45a1801e5bd22cdc00f28c1164e00787588b1b003ca5d4585801e59122bbc00f28f9144e007949889ab003c89744c7801e562a252c00f1825124e00787668893003ca184443801e563221cc00f284d10d6007868c8867003ca814419801e527a1f1c00f29290f860079208871b003ca3d4371801e49721b7c00f0cf50d9600794de86c7003c9714355801e501a17ac00f282d0abe007938e854f003c98242a5801e507a150c00f27f10a3e007942a851b003c9b14275801e4dba137c00f26b109b6007864484b7003c8b440ff801e03fa12cc00f0b35008e007802284271c543bb419b8596446a0ccc5cd0b4217e20cbc5dd00be20049d1836e832b14d42aa8512830b010494d41658a764c2a099c03f06fd01c65a38ac3012e311a034c06900e22d143198b4c80e318f431a8c4c80d3313c5a7863718d10136024911e8097000c0258dd91bbe09646d3404b9b76095c12d8dac806b342457e8c452bda33d2014c03b029d009e01a8e59005238d4013804b0e6e01347274055ae321ef2026c3b3032d012e01a8e59005238d4013804b0e5a1cdc73584c11c9d012e01a8e59005238d4013804b1cca013440887d1036e49f46fb404d80aa06dc6fb404b806a39640148e35004e177c3a9874f036e07046fb8d670bba017c02a88110fa2066410080d30d321ad47214035805238d40018de10b4a00d472783b1009639ac26083888097012c73280291c6a00d472780270762173c0018de10b4a1ca42fe8e6910ce21943df914926aa481c8e78dbd1bae368c06d82a700d21f240888df7097606d49c88d66809700a471a80351c9e0ec42e780270ea21d3c0258df70bd6013415281b50e521c8c6b38e6909764e448d9885c809b003c3a88753005238d401a8e4f009637dc8b083b10bea009c15e874d0a5239ac27184c119f61ce437a86d50b8230f46768e23094a12a4866823f05a2320a025c3b1000637842d2805f009639ac9c591b30bb1012e02f80031bc20ec42e785a51f5e066c432828922920e3201ac0270e5e00a471a80351ace0ed40018de10b4a372c8c440359cd6009c01a81b5005238d46fb8063004e000c6f0804b009a388c8f68d8724f64afa026c063000637842d291a31cd24f1c3e4886701b61efc1098dbc809700a471a83a7032a388a01ace6b005238d40018de105f60bbc17a82f90a52375c27584c7006a37dc15d8853052a0e9c1d68e231c860f8c0fb8e5f03ce2d6a01ac1b5004d00a601380711c9e00a439b8e58805301c4727804d1cd6009c0018de10b4a17340148dbd04261efc43380351c861ab42fc4035804e01c47278035005236f410987bf10ce1f04439804d1cd6114c7328133086a012c6c341338b9a000c6f085a50ea61d342fc82070d36493472f404b800637842d284110866397c0f5804a8053000c6f085a5006a01c4727852b0a4a4ac42de912d1cbe10440148d87089207ac0bc87c110e6012c0c24029806a44b401484351c860f1c6b3808180ce47b2014c0031bc2169401a80711c9e013473580270a56149404081651bae04cc1098dbd256216f48968449236247b40a08d6701f600a495a41338f7a1efc3fd8867233a4f1c6fb8e6902da17040994213800637849aa87351cd105960388e4f006a0134735802700063784b76857f0e6a4ac47348dbd278e442c9aa40818426359c0b28dd72a4e00d48968455086a02020b2c03500e2393cb76857f08aa217c040cda30182361a01ac0711c9e013473580271c4605940408d6704da1cdc72c826f006a375a137c5cd000637842d88037022636f42fe886721c21efc1b893b902f602540f0825310fe)))) (q (q (ReplayFast.packedGroup 6 0x5ac0e386190d6e270c03c846f1d99007e00f8160928b14fc10c49418a825b8a130c2bf047e0982496c3271ba103de3a68197064e431c07b8347128224ec49689e69283065c19386572d4d24ee11d8233127924d618593de8e4b0e44392492d845e2562494c6372589249e198832f12c12346182854102791666055896a857703ac46841eb8f66213443f40ab83d60c144938537015629344c695bf0f662134b898a610b3257aa055c92912f202ac84d85730f6625fc3f9863f0576259a494d5ed0a6e02ac84d89370f660cb442689a910fe0aec51e4927803e07ac53889832bda290a2ccc331065a2a1c2cc89b8924b0a1439a827c922b1cbc39382829213126407848fb859223ea3bec27f0db609f200fc01f05ae007c3be831f032d07ae0f5823b11cd07ae0f5834d02c20b5c00f4905857e2406183944b0eb50b862c782e12bfd23e6aaa83508eb30c143ac471f9da23f340898f9a8bcb0e1c08084ca8b330d0c0b68171021e1c7a149c5550ee5065e2f280f705ae007c0b08293120a065c2cc923513dd166616b896b05a2266c11f82bd2bfe274a0cbc2d70b0e166437c8909068e065a149c5e501ee0b5c00f81610526240447c89089203161c2cc86f88527179416b82d1124a0a4c480832d046a24542c78928924b179407b82d7003e48d40b0492189fa1912480c235120123e61a388f892331d3c1a590c6832f08ac49e40ab8156065a2f2d66d2bd203dc006801500fe18642f249118a9e371a2f2c5e513ce08e4482490b862240ea481c20d04163d02476c3b9251123762a189212741235e6f395e89177198c0fe467f863200340b7816b00364edcb5345e5846a08ec49242b1a21e5af2107c7f302bf1ecc84f85e4803f007c07bc2d902da003400a816b2ae657a200fc15b003d01de3828820803f03dc03b8a4d01ee235c0af80f713a61f345298015003e29dca48854325b21ecc3f9830d2bd618fc197940f1275057e4bc80f780ee161c0b6800d003e16640b886f901fa083c0ad815f0cfe0d0c53b82bb056214ec07b88bb12fe264caa085570f621fbc45282bd26524c0a07bc2c50dc203da158c16d02e2263448188ed14c20c2c27987c502020b44158467f80ee083c0ad815f0b0e166437c890b0cfe263448188ed1372298418588c189e6363233fc01f002a044400680fd0a7624443708f630cfe230408288dc8cff550433f87b5135e20bc99b49119176259c4bf892d09e60414468490b80ee083c0ad815f1216244418386e11176259caa0892d2b79244603b820f02b6057c48188ed2a821ed43d588fd142a08ec1178a7d24662572485c90b131a23b433f89b89217242ca5188ba92172334a5188c0919b0b14400c23f2bfd057e4b588c713de057c29e86e10f6a20bc99b89d90576266c4968d7a857705b40b88343021e1c7415d45b18662163e498923c841f056c055419791ae03ac4bc40f785a23de2055c0ed01de22ea03bc0ab0ada1424006801500fe03dc2c78505073e161c8ec801f01fa01dc4b8891101da249c45d40778ada1424006801500fe163c282839f0b0e47640b6816b01de244403b8e871d0a3a047418e89006e16c44008a0f032e185c74540778a1214142c3800d23b200542c7839f00fe15b40778911140a126427680771232249c466820f01e21b5437192f3121624d40488eec926b05b40b580cf1dd23b8c7728257032e3b9c39b8ef0924f1424006801500fe05b40b592350e6a36e248cc0d31f11244648889191f120eec7be491987520ebc7bf49119d0e3a141d18e8881ef02ac00f800d01fa142400a897913fe01fc03c815b11ae083c07580f71cdd02ae0ad80aa91fb01e4a7b40f78122024c48a93e3144102ae00f800d01ee02ac47e88d701de3e6c2a384ff0ece233247fc497096123f600f800d01ee02ac10788fd28060574488809311fd2446055801f001a03dc0ae892d057a05c416280eb1336274c7778a2f09e6276247ec8fd01d63dea246c48d0add23f6a01820f02de05ac47e80910126244419381f491fb161c0069403070a03ac10785471dde3ba43b380eb001a005403f8e6f00f227fc0ae82d1094e270c33f89a08def13fc6fa420f801a006c05393e30ded07ae30b95e882bf250446340ab91fa151c107856f01560af40b88a2f057a259c0f5831d125902ae2a3800d003e006c1948909262a057c4b580fd125a053c4b3843b068202ac49a92ed0462262247ec97902ba25ac00f800d02b603dc45d853d01da3dec47e93f70fde264a47ec72925e60a4e11a88fc841f151c0ad856f12fe22ec00680150036500c2438975015225c403f809309f201e473a41eb82de05ac3be8927128a22ec48c896b065a083c863874d1bb226342a182032dc618b404581eb03fa23f2107c9450efa24644b588bb124e007c00680f70696264c3a48347126a0cb4182813102da054c0aa897901da55047b48f5b1e621ec4149820e92331df44a288bb124e007c00680f702de05c448c833d05f9246648c8dac928b2514493801f001a1df407b816f02e2382c17e816d068e055445a88d701de3da41048f30928b03ac00f800d0efa03dc4938f7a928356fc4e94937861657aa498c8a30f2a0d4a493c77d125a0cf486389310582249a498c01f001a03dc6de492d85820b0c4b549279176246607689788efb003400f817102d6) (q (ReplayFast.packedGroup 6 0x4b7a4d1c541126d22c67689053246241aa40ec35706b238cc70f92311ac9204e40e881290d70d5c1ae923d0dc2455a409c22506ae0d741ad815b13c614e44e589dd08de2764409881b105a108421184af096218b404a86d501ce03bc45894371179207640e822513c6056c27f88cf10d6531c279846b0f66281c2b787f30a42151c9b88a170c7e268a4f1c2251402056c4ee88d893bf01e476449dd88de21aa4ecc35706b201e41e549d393a623a24ebc37f06fa001cb6749cf80f229ea40ec4ed139e21ac112835706b2056c2b688cf209a418c03c881c93a7187c52449cf844a11bc500815b1397187c467481da4623b3240ac815103923be31686d511ad1e26477861f149d16a60ad88d2844b121c2d48509044a1e240ad88ee844b14246c582250a1216a42b78a4f123213cc531498b847629fa112c5090b52089430f8d8b149d1e9611a89168c3f0d5c1ae853d01da187caa045a98a1208943d285a90662262c30a9413136a288c076875929460af4ab549b5812657249f4498b844a26cc19895ed0476262c4e587590586297415e88e7136916a63d289cf0ade16a452a89cb1232299a2d4c9d30b52288c6f489cb144d274e1a58de913a6272ca668a4893a7533452e49cf8a8a15ba473c245145d1e963d288e702b6237c279835706b241f4835905307a6034c76849cb89e627023d2c15b11b1140e3d2883709950896243850302ba0d2c0ad88c90a12362c4f889d5138213cc11289da9383150c1ab835d01da187ca0c49a9a5d254fa281c15d13ee270428189f08b530d5c1ad84750b51140e28189db0aae056c464874706ba0d6c09889a88a07121c28188e78722239a4e3c40d07e20fe401f828c91cf15bc29088e693875bf4541486b86ae0d6ca63854110d515962b282589383151c4dec5090ecd26e62a48766936f10fca9049b384762922246c5450919176e2a1874706ba0d6c28f87d30f76176ca638a22935f0e4446f49a98a86147c3e987bb0bb650944e649a78c664e822d4c6330b5112d625a850f097126860a0948f01f9267e1f081569337091416494cf25ea008a4cbc1d305d6092c0fb90c50086008a38bc2450e2d264e4be90dd1269264615094be931b14fc2cb47a586b60d743d2498986824c9a4c3c4fd247a05944508517105224824c1c5470e6a1cbcaa5876480db01b444943e7807e0f9c88f43cf80820f3a0b5c60b02fa42740b592d503ae1bb412c421f8672460c995819d05ee1becafc821e89eb506427e84f492ff196486b497d8a66165a00fc33f063a152c00f49798906462a4bbcd0519fe4dcc65944c1898a13047d94975835630fa4b8c483242d25be23e934e92d725ac07580ef15e525ae55f80ed187525a631095b08bf316ec3118258892716942fc400d801a124a4a4c00d1291007e006801e916b003445a467b801a19ea351c00d0d45020e00680828b4300342d04209801a08222c2c00d0b09144e006851289ab003426a4967801a3702263c00d098d129600684a4889300342244443801a110a21cc00d087110d60068434886700342194419801a10621f1c00d07c50f8600683e086df00341b7416d801a05b2349c00d0d250d56006835485eb003417a42a7801a0a9a152c00d05490a8600682a0851f0034147428d801a0a3213ac00d04e909be006826e84db00341364855801a215207fc00d01fd096600682588047003401149658c5a52c20cbc54b2bad00360cb81e100192586282941292bf15544aec47d0ed5256e18f925092b30d1c01949518c2a009a249c31d0925252e36086210d85252605d80b50046131c66b493d839600f40e2493ba482442c94c42ad855a0aa417e49278e22093415a49198a420e44473c89111bb054427241778e7a05dc3a148d786525ae2463c00b000e04420f5c1eb26c922d6263940e88930b2c22445c98ea217222e6c4ef0b990de62a6837881030f5c04043618a7a0d8244bc3b314b51e661dc87988d1b0bc47d4467f85825312103c5cb040d1866358962a8b33002c44b434585960d122cac14715b5164e32692948b0f000c6ee4419813e10621aad42306a9098e8ed826288930d042244365acd2597a104c4390b2505c6180936a82df16ccb1b416d85960d920b5c5b32a1903de19c963481570c9ca68401f8d1a44c200dc33f044900566f8855e801b065c9b3800d01ee056400a895d0cfe08cc53e401582de05ac18c81f501165a9c31693e9116a19fc11988e6801b065c0b7816b001a5a9c84e8327064a166405589ef12a2231a006d367032e006c00f832b02e205ac316816d001a005432b8659045e25744a483070a7e1d74451879506a20af446b81c2803f007c0b8c22f12762562019c74d2c39007e31686570cb2007c1178948803f05bc0b8803305fa0c9400f41f381264fa2019c74f004e249c117895d060e14fc3ae88a30c321e54b3295e8803718b49b381970b2a161c0b6800d002a006c49e88dd011607cc07b89ef27d2256c46389cb0cc6252c03f83a10c32246486391dd0066082c6fb403382da37dc49e816b041237846d18e591b7a399422f85a5006638d493d91469233055448c832b127a14fc0b689f512be056c4ef495f88e6240c44a48dd8c5a065c0b7816b03ea0c9c192831f13de231c46e896a92b7022c05293e9118d2546af689d2929b1224912494b82da) (ReplayFast.packedGroup 6 0x206c1928421084608bc316808b218a258a238c10314ce138c1098a8914aa11c437089950a0605644fb4503a692140c302c49d021203cc4014503815629e41ab83590a061fdc3fc8817105258ec2b18a1b08d60e441f1918a8a0708bc31f8963137e0f8491c447194aa02ac53c853506ae0d742578831105a20bc40b884d113a11c45419651125e0c443af862d015629e41ab8359226a58ec50d4213842602ac1ab835d262a48d436a956d14f228e452a85310caa12bc541882d109a11c605583e914f111b6511801f13a905a6299835706ba0d6c0b484210c5a235c36a84af242a158a0b4c81b02d1084e1099315246a18b436a956d08221324055835706ba0d6c53c8a55150612bc23887451061084e20880ab06ae0d741ad9315246a09d4316842909921b5428184af1062207c210846d14b2084c53c4503947e084c52a446d88d611b4281869114cd140e1098a1b0a0e1812109c6810425138e05588e3103a02ac47185030aaa1d24081835706ba0d641ad92630abe0b8c42588512d964ff445288170cde1becb1d88cf09c622dc97d88e9135e122490b8e2508e6234a271c8df06ae0d644d780bf2c82138c70683df08cd140e28188f2903b14c446c45038a06204e05581608a07140caa388e88a07140ca078233116d140e08188df06b24fdc26c84e120d5132605583d5148a14e451643d58a6214cc51142258a7621aa081c103044a2362172c35d06b6157c172884b05be0b743e94225820608941ea815913aa04040828503099214d45118a4f0b8b08ec42d8a488b530d5c1ae835b1c42387c93144c98aa626ac1a1848f12f6154c1ae83590abe212c41a84c90df62072281c55306ba0d64299855f109620d426486fb13aa26ac2478343103a25ea247c301058a0b961ae835b002a0b8c172926283470ad415b824b0346008a1a2c35706b614cc239834487ab08941ac835d0aa6132c3c7884f0ac6157c29a8533020623645118a4f0652532c23e8a4887a308dc48b4225820602ac5224103815608941e888e302060f5453980ab02b213c44f085b113090f5621483d500ea155c055835706ba0d640ac84f113c226141988301058a01e40778a0b0c360d443f887f3106a20b426584b5020a1b544d890c105a2461c0e644298652153c2e2891100924ce41c285bd11ad040e05583d111c6089408183d58156056427889e1130a0cc418080ef058a29ea0c2c7350ec9040e05583d111c608940c2853902061a6c05581da830b12ec055835706b2061470a8e0d0a1606ac4c280ef1b5e0f540a08e11019e10a20c2c5570e920d5c1ae88150a0620ac458410380f20f440558a2d14da238c11285570e9212ec0c280ab06b606ac4c280ef091e4c54539853b0dc2040a247c0ab0c5a195499d8a72830b02ac5168a6d1416123c47183571c22033c21480c9014a06ac6c78185130a03bc6d743d1844a155c25d80ab06ae0d6429885a907a23854706850b07b622f46aa43d1844a16a42988557097602ac1ac83d10a1638a440988bd1abd0f4611285a90a62155c1ac83d1117b157c1ab835d06b2212c4268835105a132c458c11309610f461e88e2907ca35621e8c3d107a6357a409c0672d9e46a238bc2cb0e2d16a629885570e920d741ad9262885302ac1ab83591af235fc4098d74868b37cc211422581560d5c1ae8359044a238c2a985311166212c4268835105a132c25884af020a039c07786d5118622f45128160844b08942148345015629e42a9853b06ba0d6443585a91166265437d884b106a132c0808105137e0d0c40ec2cb2525204e1e8850a8bb705644f045a986ba0d6426490df11650d160ac853b10d60d5c1ae8345096220b442688b3015613c44c243458a7621ac3a380ab06ba0d641ad834512da261418385530c8a498c425885705c620d43ca89ee868b13c42a983450c8913c605581aa868b0d741ac835b1096215c41a87d30f2a132c17182dd0202041408a8351068a2672214c0ab06ae0d741ac8a731512154c29886451096213441a882d099612c4080810501de26ec1a2898e844b0d5c1ae835b0a9e0ca411285530a6255b427884b1095e039c36a814f11ae0564045862d13ee1914426881b085228e48608235125d13c6416914e844b02acab68a788157057440985db0b52276c11289c509e20d5c1ae815b119204c429e80ed096220ac41987bb102a27dca0c941113e2241c2a380aa902b0d741ad87490aae1f4a409c15d0b5227523f2c35706b6024c2a084228bb714142ed4789846624fa2edc5a9044a05744e29403139a11bc0ae85a9280627342d48225138a176c27f89d48bb716a411289c506ae0d6c0ad88c90a82024c4ec88150845140e1ae83590a0516a640988b109da176c511861f0b51176e45884ed13a614140ad89eb0f124fcc11289cb00f21f9451f8a5511b2155c09885da8fcb0c1c3a3835706ba0d641ad861f0a76237c47983310aae20743f287d3105e1e3c3f884b113df132c08a835093d7089420284910a8a1954aa796810ec201148d048b193a6204c112941313f627ac409822513f601e445849eb89fe288a458c35706b222c24e9c23b13a5272e4e58a0093cf10142a2940f017e50544bc86952db613744f1c0270a59274e1128a1102b6274a41dc8171075274e52484ff13a52776343918f091650042b7964f0bda))) (q (ReplayFast.packedGroup 6 0x3842814263a67a044413180db1221156e29a819512ca5b2a28fc0e11ada1a34281c06f0221138e32b90c10a96553c20284852d0244f42e080a3087208248ec8393242d12de112926c88db43e4b5b435b914a1dcc33793cc844b18544494213854e082430786b881ef0e7c00984a0815702ac07b8137102504ee18294e881570894109813b06b64fcc05580f70a6e0c4c4e08a4908fa50cc2568563122e25ec42687b3213e0d7638990ad214a1d7404580e706b31b543169462842703dc09d835b0426270452a413b827608941a680ab01ee0d742b1884d103620b41ac87e508d90d66055835901ed0d7600f80ab08e602ac9f9847d146104ee112821301ee02ac29b8a5501da156c419882d0f76213409d8563012611f44e18a3886b70d3410980ab15120d6c27b850286b7084c54480ab01ee4fcc53f847d0ac621344168359149d0d5e19393e306fa59a42e0876285cb17041be422584260b940554213815603dc29b835d06b61d24098855524c613f41ab87bb25b2089425b8335042625ec4d5810f0e3a21e225bc0ab01ee14dc1ae835b0e9204c42aa92630a0213f4500835d06b602ac07b85550a6e1d240989263042603dc055853702620d741ad9361109a1d242aa92630ac211ac27688a908550896055855501ee14dc1ae835b0e9204c493182250156155407b853706ba0d6c9b087490262498c1ab87bb0fe60c1419883510246426a1acc0ed0ab50d5e07b80ab0a6e04c41ae835b0e92155428f422d8e321c3c12c40ab815629141ab89e101ee187c2798a590a7a08b453c83310eb224dc15e82c3130a239c4d842c7858e560a1abc0ab148a02ac1168a7901ee04dc098835706ba0d6429e80ed0356261407d95bf0f621ed440a882f14b212c425b84ed09fe1b543708a0b14e60e4418e87631efa076cb3f803f29a908b605584e314e64fdc386834b086a4fcc874950f14da254c116891e8af756ac26345798c46438a278c65d0ed1138e05581ab130a03dcaf68a4489930e44202848108c10f56452842a82d3054423340f7815605a4471815913c2291407b84f314b2138c539956d14f20cc42a7874d09fe282c278898506020b14077835706ba0d6c1ea835114da1fcc40d882d0aea28b42648475096e23bc21045758902101446a852d06f212741f144e3815605a452281ab130a123e16282e088630a340ab4345926208620b4c16901ee13f446c416981ee05a41a2850109fa084c2188159044910c650083d5136510ae1c887730ee219bc37d89b687ab0d5c1ac885b04ea10a41cb904481430ca4218934b0d02244204dc09b0142008a1e8c5b50b66235a1a2c4fd149d0b9627e84f714aa006c51f416981ee05a427e8a5502b203dc27e89d501ee13f49f989b285c710ac31f422589fa27520b4c16901ee084e27b84fd147d05a607b84ed0a0213f40b4815913aa08ec0298617149105a6235847d140229242398615144610141c89521020758a41f88377087103de08184e3042603dc0b481590e9214d4112855506ae0d741ac835b24c6157c428881705c658ec4e28507072238a2171c53506ba15542af88570f2a0d6c3a4926305ba065417193fd2d9615ec2ba863f0e12222443b86a10aea15e41178676844b14d42aa82251302056424789da844b1d242aa8345144e14d41ae835b24c6157c16e884d032a427c316863d0eb6246c36a8a3f044a039ca1b416982060b9453180f70426138c0b48a270aaa0d1651f822501ce514c0ac891b046a276a0b4c47302d228fa172c4e302b2084c07b855509c60d144f883d1146a14cc24782e5131e0af416188e713750f462aa8a4f044a039ca29823512550d1610980f70aaa138c1a280e707a20f5411285c48ab70d5c1ae8531096110c6024929f25ee235a1eac0e70aaa0d5c1ad843107aa14cc2ad884d10361084257c62d262910c6073855508e60f561128a2287a30d14073821301ee155411289d4868b138c10980f70aaa244404585a907a227a41a289cd28a608e448343d18b52138c07b821307aa514c488854f0e9a15543a4835706ba0d6c2ed855f24c62134416843111ae1b5425783d1149110c61ab8359088210c470a84cf1c190f5610980f709c615543a4835706ba0d641ad83d50852498c1728e151c1a36bc26b81151b8516a627182130b5203da2edc5310bb516a62aa885b07aa10a42d445db8992514c3d2422586ae0d742988d4d0c8903de10984e3020602ac52c85db044a02aca718985058a0b044f080f713610896055822514e519560d282588bb702ac2ed869101561d1438a84f1130a1e240558357262a48d40ed86570caa4ce448f8a2d012a3c423c4c33101ce0c0405589cf0a0e282a38ac3310d22039c0558a73060e0d443f9882d0e2a29123a2c1410d211c561ab835d0a7612c2348c0ab148a05644f0833109e226141708a73122202ac52280ef06020d5c1a989cf0fe6282c4168507096a3e0436a8681a4c2235a238d29d09d50fa619680148427138c081821308e20fa4340815913b51a0600d8681266227a2340c715003647f43c4450394c6006c4f843e987d2298c998898a87d3140c6f483e927e629721f4c3e9109a427c18a822f123652044a74503815608960d58985044a2912238c10309c6084c055835706b62a2453c853508e228e4239815913ee158c11a884d125e) (q (ReplayFast.packedGroup 6 0x221c3f448d3817e505240cc75122391c2638488190fd120ce0b581d321e208340b5826902b6520405f834703a608ec10e8d151a822c5c0ce80930662326c161894082d709a446f88d304d208340b588328fcf1904222c8730fcd05ae32c84912ca24fcc1178ab1181a0cc43e68445176e0af40b586c28b8b17148ec40ab84763022002c0ab00091f9e05587e68afb02ac2be47e981561fa23c1c0ab0f05234e106826911a620ca46fc22f046a2cd246cc2351535234e46988d9091608bc5fe87c1136a18545f348d9845e2fca469c15b045e2ac2419c83304d1233e11d8692913f233c44f426985c209a2467c4910d16500c4b883d90d81188e361862d05ea188a44fc491113d232608b908a91874c0497b90fe8d03122c34048bd8a12556245bc3192ae122c63199528914303ac0768c52913f1a2cacf86c100da25c244ed4030a1212442a2865926021b0c92980a30c1e4762444c02725391a0634585fc85c30574106426984d2083434082e08f3b1e7406a48798dda1bd421c47c1812611bc27f87c090ef0d1c32c831f03a6508c94094671426028c15094a511c11a0634084910a8a2b9c2a194130a1213b46628027283203b43da87bb105e228c9d0862d0fef1014929852d06ce23fa340cae7197650943dd88a3214a1b5404993e90c5a1e145b58cc52bda4fbc61742e199a208341348ae705c256d465d85450906279c05f940f282a25e41ca943316d61a0404580a3013a4fa4011862d01c6494c21783770ea2110a340d5b519764c0431693a111421e4ca0c8cc48b430344770435b8ada414a170ccd104662f62134c15b041b08341ad8d3d199e06ac62e82c505c2349a106c6cb0d02083413482350fee0d1c29a80bf281e53d434581012b0e4d740c9819f033a2d6c46382c3120205c436a8b490b4206bc00747f7a7e61fdc1178b348fef14d4b28822f17e63034198898d109a215c84f87952cb208641a986d50c5a4fbc5db446d8686055c3fb84c70a560beca2842698d960834340846d08d611f42398d1504d21a4e11a8b9a84d30c1ca7694530c5a039c69484fd130e065462f8d4104d21a4a236c20d046a08343658833017e0d1c29a887704762e6c6a081d308d921dea40887184762e6a419c23b0d2708bc604420d8d9614d4340835b041a1a4ca5e94f519762dac2399313103b18f404a889f1142207c4148871084d1a4e29a8cd108fa1a4c5b5895d062a18d428c9357113e1a5c40f931919751a4e668847d0a6a52049ab8561109a427c349948119aa4d5c05c847d281e02fc1a3883319762074435c0270902390a419c5350ac2213484f81d3064a18cc81d875705b61b5444a866f044e01bc33b851305f2000c142420d86b62f64106883184663342415c33310412076a29854d2692039c079968707c610cc2b181010fee213ca3c87ab278604a403c8cae841b4fcc1ad8bd90d961a043b18cd516d6594465d898d109a427c1068693985e48f4662420d99aa0cdc5b596511976263429a8473112a21443cf884d213e19bc106817d0d26035404594d7217618b43ab86d505ae5232349c07927b632ba134c3470e9e52940e9832528ce256c17e80a528a615349a48269292e0f840fe8409080e4f4432f857700de1a4a123c1d3064a0d1ca1194672a5e0a8411188e101e6529412385292cc120569a48321048a0b2c97c93070b32144c1f0959890271404b584803814a4f72365c35b19a61b2c11d8d3e8fef131ca2f87a5881a5142365ccd3046a08bc5ce94f518151a061ad81608cef5294405811086b70d6c69e8159162a06ac62e95ed1a4d0d6e33b90e90cee0d6c3fb81590b861e9434085c303a60c6419e86cb16362b142aa830d017e503c875851f0c5a284c17e46cb90fa213436546818d022e6c54d847d09ea2e3a3fbc6770d1b43c417695a28cef0d6c33b815914ee551c34688a70fee08cc5db95ed17f91fde56b8ac5047e0b04aff8b0a8d1b29dc3a3833d1812326c58b83131c262c5c09883330d1a317c3d8823f0fc60744b0b8b9a8cef19dc1ad47e588fa11cc68a47c3861a40ea3d2c47d18be2c5caf68d288d1b317c9b28b168cef577429a868d0cee056434046778cee11f45cd46818d02155458d94331a811a360ac88a70d1a15543f2846b08f21e943e1935109fa08ac5fe47c3966a0cdc3e147a58aaa14d45588a9b0f4a2bd23f2c5550a6a158442687b30fca50f49b28b488fcb14d42aa8561109a427c562923d16151a363468c0c8f871554189853516f218543c48921171d1e9619b861506221e244908b0a8f13212c42688a5213e1dcc4b2875c8d9714d42b085630aaa1a4233bcb9f166a24345cd435b86b643a41ad95470d950d6e6a1835b1a7e19dc60581591a7e11f46a185550f122c6233bc47d066e1f0c29b87a486b70d6c33b87a582b22c6233bc6771a8615543c4c5370b8631849a693648cef11cca5e8d1686b7350c60583370aaa056458c88a718c2264c9b28d170f620d6c33b477d841a03523b1c2352cad1a064ae8b170d024d423a2c87d10991c5612292e48d97302c1198d3e8d2313f4696468d84562e7a340c4fd1a5119de5ce822b1815191615389968c4757443af461faa1e10d22edc54b21821014330852d0d96530490f85c12222171600584a0886b1dec38684348b530c7c0be82450ef90aa611382a90a07) (ReplayFast.packedGroup 6 0xc9414680fd0132053c29180888dcb074c4a746938aaa1a4c495884b114a1dcc49887708d272594b2086e5226503766e484290a9e1d342ac832512da24ac426882d0d2648e44bd8109021a054c4c5809f02fe263c48889b101ba235c32e864b045a26144d58699136609624c2c4d70722443cb798e052b5925ee6e4854f02ae0cac4c846939b92153c3a68151017e1a4c46b865d0c9608b423884970936127412c83e30732261404f84e9066e2444276850717ae2f545e980e72e2d1a4e05f8dc90a9e1b5435187190732261427584e9066e125c2768baf0d262f5a4b6cdc90852153c192855912f648e44ca8109021a054c4c5817f131e26c446b865d0c9608b44d788d70cba192c116825912da0bdc4a749b3ac5258b423340dd864a03724d8cdc90a9e0c9437586f10d9a52d41168259135f0e644d5c60b133a06140e6499d887e0fdcafd4995866237242a789918d46261638c8399243226124c7c09f131b00ec488498b81fa008c04c891092f70cc46e4854f0e9a05444bd85270d4626162ac8719073213a4276850713035b2c24a939692f74a744b2437783ae07f20a5c3770476052a4b6c49b0da5259627284eb09da1bec6d94963813e256e0bf81f892a70cc41a98bba929f0c94a6e4941ac82139249fc3012c1d21c604c8870923714c448d4939849600ca498c6fb0cde4d121afc7df125e1c64341835e925f0a9c104860f2da101462e99659043208ec3638050922f019cb044905ac922f7c5d78bd7122e2f52402ccc1197248f46154709857e0c0440246df86a61fe441484fd0b1e158c2398d2486ef59241bb822f17690dde198855509fa24846d996cb109a215c2e9909f0f2a08bc5de8bb3060e1d6c3ae863f0dba1b5c31789390e110d1638c80fe82970c0419885552c9224bc0a58a1f19162fc468882bf120a0d14acd86df0db20dda497c301066215542cbc2c509fa00520a5c3310296165a495c55512fa157c27e8cb891e7141c479491f828e2004664491b8a66344a48bd23d107a165a483c689224923fe0fa81f90b664b02400c2c1100123ce244842a8f4b0a3412d87a491df30cc1198bae91d3038ca9e80aa91c71bec92f48e18026001c07e476382263dea281c1151f9903760e989a101ba00ca1ecc01901ba4aaa131c1590157098c07185470156122c2b792ed0ec6561c05f868b08ce1b041ec8072896b19241474445896a542c47e40ab81560d1c071874d281e02fc222832703a60bf475285030439236611286b8855b195c4aa950f0dd62642131c263199e0ab446c94f5046a2e6246cc22f180d138e0d9822084c7138c1568263297a1d8a271c2ad01c6138c131c26302c1233e4908d0a84c7236413188cf055a038c13a86830c06238423586c091c31d8c19894e30aaa238c2b088570f2a23a4426881b262a18b491a854f0e9a503c4709519111923a61a98c4891c714c42998d0a91c3503c05f827529c6022c48880db01fa2c7446348cf82c2236413180e32ada233a46cc0e3055a37240b048b58dd610e2131c8b526ae23645b5826315ce5a1c9a8426381c60ab442d88d9055a038c470868b28e602fc131940e91c31d8c46cc8b526ae0ab4071832711b22b9c47094cb1975238629b847301260a2c66248d9855a372407148b582c255b40714871813e008a156c2ad08891a4e07784b28cef03bc095436383b24c1c00742ad855a333c11d8d3a855b02ac0e980e3064e1d3445a82ad047635041988363162e14dc49b8c5f287e42ec64d808b05865b8a1b1cd410662074c071885f0d263454299897d2d6e215c337879506a6317c379952f02fa42ec16b85992d820d8a156c16119a222d466a847d0156038c42f8cbb12fa212c3ed81d3068e00cc11e8cbb0a661d3433b8c2f10e20ab463a48b5a90202aa1e8c5370a662c02156c327068e074c40c874d017202fca0788b5055a027c11384291222110c02383d10de219742e34871868e0cd441182c10cde02fca07957f044d19de1a381d302da31d4411866f017e503c113806f0ced1f9632e864b04b11c36164817d048a1c34a1f477985a21bcca17470d85a64bd4a8a81d501e6008a349c8630fc90d26a0e86890692185ca2087790e1a0a9a222c69308891d8e3b1887091a7350411c8b9e915722ac6048239166922ae119822b1735227e2d382f490e32cd41178b6a9063509486e898c8d2708d411c8cd0888b21c45b540ab888a02ac5ec4445845e20c214dc29b1155100e2c191de86ef19d433982f5888a479a170c4030af909a629a8561107a4c4a107c20f012a024c54d420f970a024458040e3841a038c134820f1a7e0b8444f8c0a85c3083c69f849104562e7432c9548841f08ec1198cd3041e302a134c0e305c2334c68b820d047608d41178d3f173a302c992815b1a862c641988541119624dc1618c6102da3272107c2392bfa2e720b5c6170e75038e106837701c605ac1348697046a0d1c5cf815b1536083c3e68b490c7e2d6c11d8b9b092223ec30b82f50d850dde13480e3041a05ac3498376919f08d45cf4693817e08ec99a869286ef0ddc470815b11b208d45c28b5b10670b0c4654377a64a233a071c16b2bea234c106816b10661514241840513ce02fca0793c328f2038c29687510886197c1bb925291a708340b588d310652386198832d193d237e2d388878dd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c0a882268053013c302810d02a6054410980dd064a089c0a78523049e00a40e9952e805318140a88213064a053c291824f031214843ef815306561a4c120837710f224bc014836486ef1a641398376869f0cc4132432b83120c940a785250fbe0e64a9782f7050a1bd42cd4265866e5bc2127c10d051a096c044422781ea093a109c099069d03762a796530c96197411687df0fca1bcc3a6891101ea144c12d808904ca10fc2f1873e809f013c113854d014a514c431866101ba084ca07840509da141c013852d09361274268911926821fb432f864d08d6096437c856310ae1e5419582d12a1247c2109c0dd044e153426b84d90426588a06ec22728a602942a684d3044e514c052854d009e043c08480dd04224464330803b0ee21b94b7584050c121fb42258027221e18b426f93731a11093e08681090f49089e0278325044e198412784ed0a0e009c424856310ae1e541cb940f06561c7491c839d07c6027c1fb814f0a4213ac22a8f9712623f2a1fbd2390a0e009c38e839d064a0b4451782f713410e7624e824b08e205149904397821e054435b86e506575bac1a9822f177d093e02782270cc20c941ce940f049e027c1fb839710920cac0a7852109ca11542c7d07d1f2e045c7e5432ba25a00ec2c791ef08aa0caa2c7d6eb065611542c747078b8e08b236fc11b20510e5e1c8839723de1dc21fbc24f073a055c179894e872f002c1c8885d09d214840178397029d093e2ac839d009e089c3308325049e05240a0809907ee009c2c0815705e20bcc990802307361394b1494eb2c8212543598439030207da2c0c3e3093a4a7427243f7a81e0e4442e84e923de127438c83e300461dc4a759641005e122434c8581070a01ec1fb424f873a013c11383250dbe2174272839b00fe1c1c0a28849049e115483e8ecd02423e5a127c157049e0bcc48f81fa909311e42398cea8e0f009c296929d089e23d236fc521093a378a1cec559009e089c3308325021e04240a981510d6e027c3048707029e1b94b75839d0c2e258c31684a50e820af49b98c6d0dbe34e21cec523064a125430388910bd246f41ce86988e0f1824013822702a21adc04f810f009e19840a2912d2442093ca7a96eb12ca163e26f8d09188a163c67a424f8ab21254702824e8c13054435b809f02a604240878325072200a4b148251296a0a441cb814f0d2614842928241227d0e5e88c803b07ed0a46304861104b100a61c88489123200a4a6a42278ab2013c19284bb0a9e372421483970a0e4c540c284951c0a1974325822d044e48d4351902f1f964134844873107320a44383908120c6223c1d3880f1091089e0848226872f153c1cb86a312db0e6438c84e8872f15642148dc90a9e042408681511316263c351839707321c6424a86091339259688788f4928f140427e8cf492630454168902e923f194c25284e709360a9c37c86030e71240e1a3899e91df40c47dc811b1d651dc616182c5184d198661b8ccd19c2164e0778986873b0944a5a4397a62a192c32e854f128e1a8c1168899044e13a41ce8397131638144c7832ba0fa3f2c08d8ecc844f04340a8898b013e263c47a404f809e1534052945310c61014b28832b281e134c2c9849d044e14b401384c9072254e434c4593880a03f488c803b0fda112c240862d0cbe1934013852d099e08b424d86f904b2182c39d82bd01b243442ac897704664f4a269c40509a61274296885d004d134e269840522321fb422584550cbe193411684e889a7101446a80270a5a126c24e91190896197c32682590732548c2f384e886571014084815101fa446446a803b0fda112c013846b221e197c269852d2a46137c24d866f0886434444a85350a6233ca127cecd2b9e3d4a113c6270b2508460868151051a052e12d921081bb514c33080a50a9a042488c9340809f15543a4804f0a2a14c429996a1188e0cc418082c506a6566c3f8866f01ba0404087815302a2322c11f81710fc6064c0e78211044e2fc206ed40f045e2fc2027c1e109760374027810f02a2093c0a5892b120a212c42788a50f562474195891f18650cae2aa83370ee619bc087810111e65bcc19580e70d26439c48146b7821a042412d89308d270c942349493081a053c1a7c09f05190cae0948079185232d44c38cac849f074c3728930842714a41a78026809f03742aa81e10976503c027923902ae052c195892b120a1a4c42590e7114a240c3b9404fa81e0374109824f12562414425884d109e229484f87ab123a013c4778cdd247a3322027d40f120a0cdc2aa87710df61dcc33788f32de6013c22a85fc809f027c19284eb0a42149c24d814f08c2039c024804703f2194c35b86f90e760af4097812b019a013c7898f29236e3c62127c4bb03c2503c06e814b0662084c0aa8555049e25941c88e050ac2254e117823b10ae1e544a949658e3a15648f784eb09da141c2938980849f093c1cc896305a2249c153424f8e3a0cc404f832523de13ac27685210a4e126cb65814f0cde00ec023846103f21adc9af82a68427503c2aa81e107c612744b2892b120a212c19b88a50ee61dc448e866f0df6226427585070732116c22a80270a5a0514072824b049e084c4b6497b88f259ca4b6c8ef123f247c66e4965893a12ec4b2814b0722116c12580270a5a051407249318212) (ReplayFast.packedGroup 6 0x27fe13493130c7a146496349fd87b2595448f89fd139615542b0884d213e57c44ff82692dce32e4370820b045a30aa4ffc3d9123e57c45b4820b0b2608b45a049fd923e4cc44ea428bacaa025c4fe85550ac221343d9828b152609a4571428b89ea0a2c65c4097998233845768ccb16e2155404b49fd95de13d466649fbacaa27ea1ecc9fd07b2247c4ff83310aaa082c116969f0ac2215c3ca8353140308d459449ff87b237a44fe891f2d8527f611783d888530b0c01040978a66025a1ecc74d1bd227f45ea8be10a6615542b0884d10a21ecc3cf8029165a4ddc554820b012a0d0c91c80b307b203544ec807908524de45e949fd9bd21564014820b02c25a8438e89fb04ea1a0c1cc8603034a17ca4fdc22b13e527c64f88c3693f331e44868c7c93ef2cec5e7830329d127d631f859485175acc9bb953f16d1025e04b828a93e72dbc4868b7293e3243461942e381da30b2132c08b06c1082e4f4933105c6247c4e5855504ca082c115934f17aa2aa4299897d04d222544268bdf0cde206c4169235262a4f6c5eb86d50c5a23145e9420b8c2e4cc44e58b67165a14cc4be93fb112a213437d866f0416206c41693db0d762d94316807916d259a446283691ffa1b5475f81b50e7524ae6388ae329c648d4b508cb9125630ac36a884d01de08fc18482c12c650b8e4f493312dd6247c1718235045e2cf45988b2b12fa14cc1618823109a215c465866f103620b43ca969927b60d4c4f7d4e3262a48d45a18b470c5a1b5446242e393d24cc448f8235045e2cf459d8b3116560b8c4be49eb89fa344a4f4c91f13b2247c4e249e1975218cc5d549db9a460c5469249d993aa2f7411c8b2c93ab08cc1158b6e93a72cb404a8bd4939b32fc11c8b66881f1f7c37a825883bb103c0ee49cbad922f824e2c23b045e08d459c49c38a2624421ecc54f065226348cc83e3122255dc20583d88087064402380431221263601c898c9383460433d413fad6604fa108c55504221dca4dfccad196a164c61449bba31a00524dbc1c524ee072a0d3c1d3034d06b687381ad09c926d60be93d929e60714032800f013225521c2c03f070926ce3388436835b439c0d649b18f521eac416884f261a15724cfc7190be5189e1c894c3133e44cc31346a98d52420a4c7d0851f963c8484090071fce4ab42e5820b27291c8631085df0d621a622d0cf971f96044c76643398672206212bd60701a6032c73e404f809e16844c7424d84ae5c520d3c1a7049a0bf2322c1a90e4113660e9831909b1093612681a90c8926be0d38d6c935714dc14549a185ee039412d47a18ac61e8406a47218e420ada041c2a70496020a4cfc391112126760e38fe121e526560c081c689b3435c26c81f6932313f4587491f80520c6448f9504930f261c3a1498f809e3d4a4c5c7510312284a4c3c3f107f200fc957414da0723acc0a6903087130e247c747638ec63ee24c2c30d159126068528757161218cc59249778afe495a4b2c4fd19e1256614684e892ab05f4a4690ba9263439c8bb84e8802300448f6492fa3363602492c9251cfa03347704925818e030c73b46278c4e1a6248fc2d9005124662959521004d022601188710111240e29a853317f1239e23e847317ed223e11f80eb2c6121e61e483bd1d6d1e9608482508d7f2bbc670968b0e25138e15084e28d6f2bac664941919b91a7e66f95b519c11a4e34f89208cc31bccac28dc48cbf0fc401f83f889c7074c18f81f72916138c35d464d8d821afc30182a68c131484a1445e9841210e41cc85248b3f18b418f943a86cb0df42e08364888f0d9c223458f81da344a2bcc22f156903fe2bc80fe8aeb074c4ac4525880a121423044f18b3e4e4a26cc04322d5134e6618c37126a2bba081c5070205134632b950f12aa1bac10484390c061aea081c4850722185408184c887ef04340a5439d88b2133a0a5c3e302950e5e19386f109e10afe15f8d7a805300a4b2d414b829602740114377822a40c21afc54d0ae900a66f48028865705f484e428588fa11cc65f424faa6604aa116c2cb11cd0846b5b82648313197c32682588297052c01140dd81e60f8a027c0cb01863c82014c029009e029406e8605269208440ab82f3217503760278029269218141f1409f8de64302014c04f0c0a0c9401480dd0282026404f802307c610cc178839b031213a40be81f5850a1ca413e418982ae0bc40be892481bb00a40278605064a538c0fa814f0a4208b428380dd049e0f8c05b8189122a13ac16b899b21ce1154a548e0504e73e5c7e58115205d093e372890281bb141c291855902ae0d1c06e837d06be125430388910bd205f41bb422d864a07d40a78521009e00a430284e509ce093c1f1839108aa062411682f703fa1294702858e849f0c940a7852109ce1394291815705e20bcc044822d07361612116c32503125454394828483eb013c30280f507c607d4283912d0ab200a402780f529c60c940ab82f301ba4c7c1af8585092a0e6c90994ae83eb013c30280f507c607d2109c0032a3507d6014804f0c0a03d448194e3064a055c17980dd070a07d42c2835f07361394b20827303f507d60449347081e08b206ec2f3031607d2014c02909ae15641098151009e1814192850701ba053c291824f03121a4c231849510f21acc96b4227a67e1e64701903c81bb)) (q (ReplayFast.packedGroup 6 0x14604b823500a200a448f80971a8a2eac5b1863f0ff220a451396cd0ac5014604b8235012e25f442b8795109e1eac426909f0a6622b4b5b8029123e351410084bb281e289c0808051058618fc4098b7e80a301445b0424f9bd6025e239824f0052025c2108159094612bc11c8cde895f00a412780970842128c04a897d109a206c11c81590a6600a42ac8d4518f2208c33780bf0c0e0ff425744a382b2247c299855916e625f4426884f10361eac6a28b53104619bca0780bf020204343038b6907fa103427e84a3011612be257842689470ca42a7814f1386039c5a082c10255108604b855902c20c74ad1802885bb2a7c88089ab1725025e127891f0ab219a404b82dd012a27fc0ac8cdd0c6e420c24a8507199613f484642dd849e025c48f86690ab205645b78b710c66420c5b4849509fa141c8464097849e14cc04b809513fe09ac9a793770a3215543db89291a9509ae11c8b22812f247c127826b012e2a4c4188b7284d7247c0148a2d0aaa09ac4d8868512fa213484f881b109615543a4891f0a661564418875d229a242c16e88230cde02fc30383fd08421f4c2518a989363155448f828b0d0b2a8404989ab17290a2e4188633153d09ae4be884b114a1554087821e849f11cc2998029059a0a2c0ac824f04ea4c5491a94e30d0a18b436a826b136221342b085630aaa13f451549b18a66206c04a842707fa12b605f839908d109ae48f8b5316d22d0427e82c101de26c447e936d16c9093e0ac826b095a056429985550ac209a4428884f18f602543cf87ab104619bc30b89c7186a0b0412749c78c0a0b5c31480b307c203540c194da849f332c27e8c3501de093a135c159123e2dc45a98b73123e056429985550ac2213c3d58823066a19bc9fd8b690b262d04190826b057a271a135c7df09fa1bec1a38a4100ea01e45b2861705ae141c9b694a1039a37fc39f826b06e1290627e95330259271e05f8629868e088c9ae82f7299e10c2256cce1012a27fa145c02905160d1c2ac866b02c10a2e48f80ad059a14cc014828b0b8612b4314884d0ac2158c2aa8a27128d18a63d9909f26ee4c4c5658add0582025416c8f0c895b00a42e1891f138e18a45a884ad24665b324e3c5c3123e14cc2aa8561109a1ecc4e38aa1151e164c54c49c7a84a271a166cd450051087e166821e947f16f42e09702947b1a14ac84a3b84d22dbc3e18b409457241c666483d907a2bba4e3d2d926ee2d3a485c59512162a42473d2d926ee2d423b6c5551b361db240ec63725a518f631e8d4a8c53247c51540af8c524264a2a4029903a02bc01488e700362fea473c81d015e271c473891f166200a42aa934f02b22ab24e3c81d015e00a44e3954717f5271e014855502b2207448f80af16622ab49a7846b138e592a057c81d123e02bc1158531170528d623e8d4f062902be40e891f015e08ac1198b88815f02bc0ac8028815f00a4aa3891f103a27ac51a822b0aaa2e2c54b8b8309fa2484b7b884d0df61ecc0578a39a5b22d1251bc92121ba50424f5c91f015a2e3458489eb268602443d98f27109a141c4248562946b20741158555123e2a5c4fec69317050f561ea87b091e72ecc96c8aac903b11cc4fe881d11e628d404a89ff047230524ffc53313fd28d6479881d123e27f40148b39167656d40ac8a8c91e720744fe802911e608ac516c01b123e2ea45d595b51457056455148f3923e14cc486822b174e20c40ac8a9e903b247c4fe8533005223cc00d8a2d183228ac40e8b3c945b00a44fe891f11e615544be884d213e28b4989934f02b22ada516c15913272a344188b3a91e7247c014801b132623cc115801691e727f40148993123e155419b897d1096213445287b311e6056451a822b145928d6b2693de945b140454a49938052006c48f89fd0ac621343d9899302b228b24c9c563109a1ecc0ac822b067a247c709899294670d845ca49939326509454c878d151d28c619e82cf145e0bac9c34a2d84565b724c9caa113262d3a515cc1926262cf24c2c313130927f6a9e8028815f0c7437989fd05aa02ba514c50109fa2f924b2c50112c9289e24489c6942f03b45c94a05951a0d8459949d981260254546420b845608cc5d44029841627640148a17140900a6105846b140a271c01489c494470c0c1838b8a94431404b474a0f85861f12044c25b01111c36192870c916314fc45849d98822283a4eac9c513b1270611789d4911f46f44e042778616223a109c277042522ce27788b28a2313cc2884077866a01da50fc91f11d128761e992309437074c75248fb868223ea476c5a311d923e618288f8883313dc8e641f183e2106250cc3bd24f101de08280768ed30c9c32b8768942f11e450ac22f17c52846197832d1789283e239820a8c4f530c31385e70e49283629a83070029282e1838305160d2826197833117f5156e183855a940f0b141808014940b082c4bd820b08d60a144e3c50707221854a6a89c707e20e142de95f293fb1f7c9f5957b0c9e09bc29184392a99271e1c885070c2a118c4e39596920714cc2988d0e815f02bc39d483da6ee2dca1ecc63304310a2663d931316a5082e1ec84bb13fa247c5028903140e37a410582892d861554b5b88ad0ac220f40284a07846a2cea502c22f13f9280e27e8d3693fb0f64b2a89fd17aa2f7c48f8b2d13a6) (q (ReplayFast.packedGroup 6 0xa3c88d929300de041c438825b287e00cc00188ba8053005c02880ab26ae14cc335808312fa212c45292d1109a427c239802918f2306c4fc95ef178231ec0e98347017e503c05c8033118e0384ac48022805319ac00b805126ae020c0558029011207b63728949143502261a1897d109a427c41684f70a662f745d795ef17be153c5eb8397093203bcb1f84b10daa0da416888d717a6192c30d828f011224440f68206811307bc49c81f080530d0c4be884d105a11cc0f0874909ee14cc19b891313e25bdcb6589e50df61bf438086731992126428880ef2c7e12c466e86d50dc60da41b682d111ae1e0c65987bd10ca186c8a3819901120504103817f1dfa376c0144207a2fa577c07e41ed931a05fc0e6408992224f3c7b340838a6611cc4be884b114a020c0448247042219bc16b861729524f64a8e80650af50226041832505960914a8a94b3068652d414792690216041c12d943f0a5605440444083802e02ac4be884b114a4b446e484f7010631ec60d94f512fa213484f8533061a1d6c36c81950c7218bc4cc8851102e1e7c42588a508e62f041a782110cea1e0c30b88650f12081c2448c6f00f20f3420f877c81070c941a18083034f074c0d388190ca60a9c15095068107372448280170a6602ac4be884b068620d419284f7066e5bdcb6586fb0cde07b461682d108da054405e82b7056a249c0d282f7010511b61a1832502ae040408581070b9a21c41c3949308da053c01d892483db005c05584f70a660cdcb6586730cde5bdc38086fd12fa0d0c426882d08e6372434d832503c21c5c4f68ccb093203bcb1f84b10dc60da430b8783137e1ef44328489277217dc35e85871fce3e4c0bf81ed0f87441407e471789ee5bdc37d8337109a427c2ac830d0eb60b4430b86d50f12590c39f41a783a60d0c19290c5142602640d382fd043a02ec4cb466b80a2596a134c6f30e2d014602882688af74f6c03f426982b2005caee80ad11e209a42bd847311a6154c9a787c284d323c42398f21067a384c239883116362a8c2a982690cd62c9a418c4730a66239c3d9884d10fe158c280848919f91f0e4d58b968af72c9411c8aa285bf12c416f939c80a3056402844158e0a4bfa145c0b7098d0146a9e8473082a14cc2aa84f70abe212c45292d1109a427caee80ad1062014449589b11326270c1348a9f05160b3c98e87c30eae0bfc54786d5281e5654122857a938709ac55049b18a66244c1158a9e92571054aee892b2b9a55c2495c55509ee14cc2af884b114a4b444c9892b04562a42495c993059e24ac453822b151d264e2aa899310862ada495c5330aaa5bdc37d892b12f708ac550492b8a66157c426909f061a1d6c36a816a906314cc2aa84f70abe21343d9809310624d3c519451f817e147ca0744d989b2286a3c0c1fb03f20bdc0ea817f098e0ad220ac0172a7a038a166cb3926263052130d0b716d1025e36a933680a32b741348a9080531054931401780524cbc0288017059a242c04b878106060984494c23b1a451e0648f823b171109862aa891f12f614c448182371705025e00b878100a2247c1668929121600a491a827529c61b54378860305220cec02183510fe61fe43ea882904c213f42988563281a025a130cc8b188e09840738911147a0684b1c4929802e0144166890b123e288c4959649125225ee42484fd0476343a495c017123e014451182cd121600a4b24923314422124494c5550efd242e198832d1929212600a82c3109111de23b856286770b1419d490783b2084a424c23516ad1dfe11a8b8c85230c0c1808b4480a3005c148802900a24cbc6618d45123e2d9c3c08137125501461488017123e2d9c0148cc100a232fc4ae932f0aaa330a028c29100520144919897a80a30a4400b80291a8a31c44838cc30aaa5954660891f16ce1e042b08823109a19bc84f96e70daa20143028051016a02ec1f0851305ae1dfa409c23517111e06148965a8e134b646154021909a215c3d987952a8200841618c8a8cef2b8c6618b671972155451b4607909a215c3d9879521360084161812319262d5c4d6819486770b0c60e4291803600a448f8677002e0a446918b8d02b22c24a198708852300a433b80170f0205642aa891f067602b414880bf1a8a181c4ae934f2b6e2c1a303c5552d0a158442687b3123e156454b84a316ae208c33786070a4627f4abd8b8a852311ac70280bf2b2a0e4428394c3086258a432f868f05211e060148677002e056448f8b890aaa5a14582868526a24d3c3d884ed08d638144528d4508560cd46484709ab6e3492342d343171119de0ac8029123e02b433b846b017e013a33bc1590052005cb42890713d6170cb42891f067615542b0884d0f66128c9a78ac10cee19ac58346778b262bfa314c7810ac512be96c9411188d128e51c8a96849f31f46668c3704030b0433b40179bd211cc00b4097a466212200bc097002e080411a891f04762ea2100c097046a0b3404b85330aaa158442b8795104a21343d996b70cde005c48f8029298e0804127823b28e62d3416b86f30c5255f405a89c2884308ec2ca424f8476051c31f8ba6840308ec54f405185ae18a200bc097046a0b341008051049e025c48f8b6329c6005c3848b50840301441278097123e00a44be884d10ae206c4168795104a08d413a936d13dd) (ReplayFast.packedGroup 6 0x215c3ca85530cd604dc028819903ba090c12381a3064a074c1a39467048e08ec6a586e502fa1d3484e94a50cba0f84157424383a611cc9ff88570f2a21343ea877104760d1c1218033047a097c1568c6a84bf153c180893f028e24b412f87688487090c613863f18d9090e49f94f5028d07761a680ab0a660774161822f17a10776b7584f70aa608ec00a822f060e077460b4199abea19ac1928029002e0d34055847327fe2134416853300a2066411780531809066601480510cd608ec1178bbf182e06640eecdc9183106662478c04826b13dc00a408586060c045a84053848a0b240be827d295649ca028c029069a14cc00b805108e602ac45682350e0a19ac1308053045e2cac04294e316c1021616b897d109a427c29984732d6e19bc00b96590daa51cc2cc8111281d014e00b802900a219ac130897d109a427c416884b106a0d340558473046a08bca718533115a1bec27b88fb059614cc45686fb24d2041c0808343048a0c84b5b866f0e021bf42aa855911ee2cec1218b330c2e266c183903b2cb21d7424c85cd00a61b5436e862d0c5e142c97c827f0afa1e0c0ee83a101ce084c403880f10ca515404284b1026a473c0cc8ede84c325f442687b3298e14cc23996b70cde0d3405588ad0e0a098411782a11b9208ec0a342a190ae1e542aa82a1034643bc5e742a1909a427c1238bcf05ae185cb2c86d5136909862998473048a22b437d82cb29660914a8a8321068649a4a5a911b020e042c12d88190ca9093e37980e12ca5090e59c83d9167507c612187e883470c1c81d89f48107427c18396590eba005436a862d057a36d2028c029069a14cc00b847312fa02ac456823510ae1bec3828795104a01440418b4d167e24345948099817e456a041c051005225f442b8795104a14cc23996b70cde005c1a680ab115a1c140418c23121a43bc5d640838a6611ccb5b866f2c16254c4be4051805225f442b8795104a21343d994c71036005c1a680ab0a6611cc11a80510e9a020c5478275246a153c98a858b0daa2d1c316841901ce244404596bb084e12841fe852c810725f442b8795104a21343d994c7045e37241568aa480a300a44be88570f2a209429984732d6e19bc00b834d015622b438286fb09ee08d4198855500a226ec59f822f057a26245944051805225f442b8795104a14cc23996b70cde005c1a680ab115a1c140288307184a08bcb058bbc80a300a44be88570f2a209442687b3298e14cc23996b70cde005c1a680ab115a1c1437d84f70662155400a822f057a014404194f51759020e192960b177a06541a1862d0f02258c04c84c70345014655d960b154900a600b805101564d5c014808319be07c4127866b0512153c19186f32ca605f416b96c1291a519c3f2860b1369093e028801701564d5c014808319be14cc27b84730aba213c3d5884d0f66134c1278261051308e45b9424f98fa04141274261846607b45f041f199be14cc27b84730aba213c3d5884d213e212c41a8ce1108657bc3198b73186e1d5c36a808918fa04140be82d70506039c0948ccd216e01e437d80b9996e186c39d4089848a0b2c93940838a66005c02880ab09ee4d5c01484730aba21343d98083011220f4a718051005202242398533002e02ac27b93570aba213c3d589cb0d1602fca07933d0202093a044c083002e0144055802929c2195c29984f726ae11cc2ae884d105a1ecc2698c3711ae1b54b1f8ccc810714cc00b8051015613dc9ab802908e6157442787ab109a427c3d98ce10d7e210c5b980830172022463e40b9820a0b5c30b93d9136a01d436a81290eae039c2cf4089864a09141658343296a52cc38694a90ea21952041cce1186e14446664029802e014405580290106022405c897d10962294968866b03e231e4103c23916a507c637988d706461d34070d43f0596189487b948c817302240418029002e0144055847312fa212c42688a5213e4b4414482450686596c165832113f6038405c4089810600a400b805101564d5c044897d10962294968965b03e22754103823918f1081e00b80ab08e625f404a854f109a20b440d884b106a1d3427b85330682067416882391866503c0808107040e18b421383fd0a3614b426686fb04235834250420791ae1b54b1f8cc883e325f442588a525a220d4239853316a627cc59680bf281e04048ad86fb04c102262398a3b19ba08e45b840838cd6020ca71866b01060c8400b8051015625f442588a525a2213484f802926ae0a241a1824505960224070c70b260e1124ad5828104fe241c007408988e614cc27b897d10962294968884d213e0a2441a80b9066e5bdcb6586fb24d204040838089108657c2044c66f048a2da42e68387299e266c1f195688107005c02880ab12fa212c45292d1109a20b440d84730cd600a49ab853301061d342a78275246a4c5430186d50c5a0224b1f88c5183630a438d81a50d065aba044cc7316d21c6c04a842707fa0b440d2888d056d020e4be884b114a4b44426909f08e613dc1448083166e022405cc47313a62f7c4ff8b2c811308ac5b8851116d1020e5a08843186900a6299801700a202ac9ab866b064a020c239897d109622949688029011231e44fc8bc103a60d1c05f946721da19bc221889505b640ec63d854f072d022619282cb048a5454a598343296a)))) (q (q (ReplayFast.packedGroup 6 0x21343d9884b114a07a45838d2125b2247462782c717f107a601482a1109a427c42588a50aaa07a448e831504260c5c1b68a9702da2ab2109d09f005207a418a87b309460c6423e88f309b221f43168ac1061a43aa0f4c7b3160a1a1496c831911063132041c33104321a84b6540218042246c041402183d2020c298850d0a5e0084014801704c655ec13a8dc902b2311cb50860305222094162959b0ff219fc337882919164ffc38d847919c60694b5741e9ac92020a0d1d2d1020a1052041c0170052084c68c808300420a8442b879503d2330c0d194e318a1068e1a98a090346242a109c0210106538c10983310aaa00a491a82751b92180c148826909ee005442482bd034a351a109d4e3002e098c150884d105a005c0148263246a056465c86d52c7e30aa041c0210052005c04183111a3234941508307109a215c84f87952cb253a436a8c950686110c19082cb048a022497c95ab04fe2e34109822906c62fea221c0291a4a0c1ca748c95004231441a98a090347068c3bf431181060084014801706220c8413184f7054236cc4268705105a427c2218c931a222cdc0298b8b04522fe2221cdb30df60cc42aa8029060e596410c80150daa18b415e81d927de21220ecc32106860914934808925f256ac13f84c7042607641e6c22f046a2cc2188c3310d3600a413484f7054236ccb65884d10ae1bf43808705213e1e544128c4f12e63074b2c82190b4e18743c18b3710de2ecc114864084d3005c13140838052020c66181e982b20082041c02101060c84014801704c613dc150884b109a2294416909f25a205644e48cc118e2091416583431972014c5b383112dce065436a85a70dae18c497c827f01ce084cad581e906c62f520f4c4f709320a84426882d0962213c3d5884b106a5bdc37d8701252615f4080880f0b9a4a5c09440838052005c13182a1109a427c0ac880480435a141e68029002e020c0108b01161213dc15083311b66215c382879515a60d4c0b58ac08043005c01483cd010607a4150884d0f66426c2c7884d0f66426c07392d92a82311c134802083d334642aa8331126e31240b58d0b00422482041ca0b01062c045848b070aa613dc15083311b66065442680150e0a18b484f82c515a61d6c56086d5166e4fbc5568229152d020e50584430542213442b87b3213e1e54b54954125b253a40418d2518a2325410c847303d22e32041ca0b0542215c3ca94e9109a1ecc96c9541213e13dc2a983311b665b2c37e870108da12bc64980830c0d12be84f83312d9611b423984af171608a459b8bf8895f0cc4b65819507b21d6c30e890f11bd11ce18f836d1a2111b64b98c4f032a1d6c30e88de8887346468b85550d26342a1ecd40d032a21343d989ac879b5a141e68029054221343d983d9088653844538676888754f41f943d9879a0a84426909f0f66212c452802907b2229c6618ae319824b448528c710daa022422141f18e920cdcb7b87eb0dfa1c040f843d9879a0a8442687b31096229427b802907e60f645848b0715821e3457f43d9a5b2314462792d1183a22dc1ec4443a87a2d9a1f9c70915c50f66a1e84a2879b00a400b8d191976005c0148b010aaa0f3496c88a718910f363d9884d119d0e5e25784a286db0b2c38a4303820a42da16fc33d0c3d0aee3d882bb0f690b760758daa859b041438290b6857720bc09883f282d71bcc9f582cb0c9e190c147816a856f0a3c39d426b94de080212fc1a12b0d069e370963e83470d0c19281a680a30b0415d4029805243a4014805103464fcc4e24243846a2e9a0d1c0510a66005c0d187f910520a8412f41a3802e00a4028826b27e655b41a685330156154c27b855f109a427c0d1822f0476090a0d1d481026e14cc0d183d9045e0ab4600848f17750ab63a7870c8543154c45c426b9bd6014212fc34d0155090ea408c1480a300a4299801708e6090c02880ab0aa613dc2ae884b106a097c9f989d5281e47f4a2681010df64fd416f826184722da212fd65b00a3090c014834b08e6005c2ac815914ee136c056805127e643a421a821b0de228fc30997030b7e097c2a984f704c202547908f011e5e3c4c7948eff1e4e12542e880370e5e0e8449d8f0c84c314cc239855d109a1ecc16e823313b2281212fc029002e090c87493f3115501460ac84730a66038c2a984f70aba212c42687b3105a427c9f990e904be0984028823315190146a12805117290986239934f262609aa12fc2cd04562a7ca128ba6848700a42ac824304be55b40b0425f848600a49f99481054200a41218a1f0aa613dc29984730aba212c41a885127e60ab4b2d82610f22213484f80b10cde097c0a3810527ee1bec15b425f88e614cc31986af0eae17d436a825e85bf051c08282b7a16e3322130d48104c2287a157c23318650ab6a408a1f27e61d3cb2d870d04c314cc27b84730aa61574426909f04c20a865ef823319b9098613082332bde2eba130cc330a22332212fc2d71369091e082882a8487585c01441dd91422b140778b0a8333427c3d9947480a304c424c953f06c203b416f4029802e00a41a680510cd611cc05593ff10ae1e540cc81dd010a08d45b1863f29c62eaa042c771010a56ec11a8b6283bb00a4028819903ba08ec11a8b37175107760cc802900a25b120ccc029002e0d34055847327fe) (q (ReplayFast.packedGroup 6 0x4d62a9832d060e14d41618134837b0f640de832d060e14d43aa8559002e0b0c31f937312021fc43f987f90c5a169c45287b310520a8410683e90aaa21d4acd96c712421584280866f0ba61874363846b0d7a1ba430a888112861e0a1f4c2a1143e2cf421093490c0a12141f941bd87b20cb429a87550ab2005c161863f08224dcc48087f10ff2229441482a1041a287c0de83e902062e04b6687ce87d315643aa85350c7e1fe441482a1041a1fcc3d9801707d210869a1810315fa105628087ce87d315643aa85350c7e1fe441482a1041a181400b934905860cb49b9862d07d213f42b1846b07e7153420283e327c2118c1cd809a87d3040c4a387cf19e906f62d385350aaa1dccb63856112421b1c374888510e608a40de43d987b208bc5d643d987b20b0c18395bb0ff220a429a82a1143e0fa45df855512422ed21f4c22916a215544908b4687b34fcc1e8c22f17750e5e34486c086df08fc19987a286770cec1b1c36310f203d21b1c3b707860f1475d433f9d9659ac1d88ec086775ba47644315859a20e4a1a43118bce0962181c8c70cd90b362ab82cc84d701dc08284f304d50b7e8a1872485bb13cc3e242d3881a10c2021c3290a9e4c5c02142c7860e22c4964931c852301b423242858c1e194c361426988721932127c17d2176255436d82d284331a1c2fe4213847e0cd43b7420f8ede1ec20ecc44f23c103d68249077077e3b2a070d6a514d2239206ec2c105ba4b6200bc20f002e538c1274017804200a410c8017198208ec9f98d20802f00842ac8017041a00a40ec8219049e084c29a82a1109a215c84f87950c7e03749f980e081bb00a401081d9041e156400b820d09ee08641278213020a14d4150884d213e213c3d588570f2a18fc13482d7064205f4148828501ba4f448ed88c729ce008ca7f806f0392380430d849513be32aa06ec28501660b1c07a80dc858f05f416b85350542213484f882d09ee154436a914d197218b4b13942d01161e82148d325043652a2134c2d7025a04acb58807501ce32aca69861b06de4f640704213826e31c41178bc5264a084a127d65b04330084107833f1c25083e01081dd2ada083a109c42118e1083e00b81dd04c613dc2a981d9004200a410c820f183a313c6158535060e093a107c26309ee154c13481050582084c180832d127e00543f8850f106a083c2664269992631c429a830d067608ec00a8c91264a284210cc15903bb07640108029002e07740558219041f1bec9fb41dd84d2008401481d9002e5a1426d80fb0df607742a982a11096213441a87b3041e0b7c1cb420f95a60c0c57f41dd943e077410780ad1de909a601481d90042005c2ac820d02c259d4150884d0f6613dc2a9826915824d44b0b84a284d307ac5698b0710022bfa10cc4f70aa6086460e8ac1185614dc182824f86760fa210cc1eb15a62b8c082893f26d22102109ccbb198230ac2888cb883d314d410c41d994ee00820d1c199158203bc57f419981d603b4623416daa8e0082070ccbf062a2d9a028c23b19850086041802900a2330c010892880a354f400b8029010634640708c950042056469285350542213484f89db171a1ecc08284f71612260485687132742014436a80e7011618b4a318c5081c3575400b8029010634640108d250a6a0a8442687b3213e05645848981215a4b6436a80e7144a3142041c02101c2020c014801701560264648823b18e1026627b8555066a1c140d1850f27f9020e01080830e9a05b42a7832901321de41274099804203840148199013208ec19884f70aaa313418082c51206005204cd6a1005232fc2aa82a11096229441a891d17aa32e4a07809902021bec85b419981c2005c055416d82da13dc0708083004200a41a181990646091416587790cee5a143308dd31b65066601496850542213442b87b30f2a0fcc412823b189905b60708083004200a400b8d1519760f445808331126e08c46248bf3281e0c8c12282cb0cc103860ac80170052008404180e102da5a140cc82a11096213445287b325a224745698bc525b2170c60e4199ad0a13dc2aa8c91160a343c082870501da42dc41b883f0f1e1ecc3d7884f06c204a4067855c82db34540ac8c8d066a0c741e88d0b09fa5b2c33895a317e503860b680830042056418e874d00520664b4282a11096213445287b3123a07643bc86f301c24faa0ecd6852b4623ca0cccb050a6e21fc42687b325b231343bc868482db005c01481590aaa2c0468584fd143e4d445c24083ac9200a4010801701c613dc150884b109a229484f92d1033207a40b681471926020c638416d80520a8442b8795109a427c42588a509ee076448e816d19822fe46d988250df623ec627416d80520a8442588a509ee213484f88570f2a076448e831501062d9c5ea816d005220120ecc555197e348419883071b660054b2c88250df60af436a81d9189907a60ac8199802e00a401080e30542212c45292d1109a427c3d984f703d2084c0cc8c7101063242109cb07198255046884199a13e1ecc109891d062a020c57183f317aa2d9c122880b063e000c0cc4213997e2c1450587cd07b259646268b890daa02220f4c0170052008407182a110962294968884d213e1ecc0f48ad31926324438987fd274224740458b570c5a435c5e241e98052008400b80e30542) (ReplayFast.packedGroup 6 0x2f7c2aa891f165a517424281032de64d440ca8aa90c5a4d2430283f2810704f40468087010609940f8801727c6247c119820a84cb05649f982ae83bb0a2c565413d811a021c04181f1027a15640ee82650aa613dc13f82d5003e025a16ac5530a6a0a8442687b3051650f42b98b4685172a3c4ae8ac884ff2d049a88abc84cb099400f8de9185d0996106801b16822af46199433186907c69f98082827b056409e41ef82b230da04bcacb26a22d3a041c08d010e020c0f781f102b2025c9f18020812f287c48f84f7012e11f4132409798d62b2404b8c6884cb59bc105890d18da2b3427a8c5a84172b241f48c6883e302340f7823304562d3208fc763023e04647b241ef810e023404195dd010e023404181ef2dfa00820f7c087011a020c16c808d010e020c0ac8021090a185c36186c10c5a1944337892f09da59bc21b8b5118da4f9c56641b3838a24f4b0041679d3a3acc08a8e8e810730dc041813d143e13dc0b38c33123a11f4b7c416789ee30dc34d93e3186a025cb288abc827b08ac5a0408d914e0234043855902c20d2c2ac827f123e0ab400b80f3a6920294a2980f3003a0f8c219947929fe4f0c05cc50b1cf5025e19b853727fa5b2c37e87010ce6025a046c08d010e02e417a80168173229c00b80b92cb64d2409e81b301c613dc19b80172d1a5b2c337854d26920c84202848502ce47a42929497002603cc112814f02aa0544072852905fa07bc35c413d914e02e4b2d80170ab204f44f4820c827b13dc9a480992d1a0cdc48996f72d96165437d866f06860b2c0cd9269051604f20b3c3e323d102e600b88a715de059c05c41b38fbe18142104167aca2272a05ccce119be02e448f8b73199a13f451a40b999be11f4670853501c64d5c27b82a112ba212c426884f16e620d441687ab28a6039c666841909321b54258808918fa041485b85cd025204ac37d83a9057a02e209ec40508ca548c24096be81af14acab0408d811a008204bc5550a6e157c42687b326a250942aa85370abe213484f96cb0e9204c418981950eb6059c44f408d810e06cc046809701ae04f40f88a1f041507c604680d7280a21343d99353011a035ca02884d0f661d341198d37175209942ed413d81c614dca02884d0f66427c09e82331752352c189835c81af156427b82f50419025e06b82f5066e155429b813701c613dcb6596f70abe19c4382884d0f661adc18b882d0f66025ca0c836d1931025e69a8ba7194e03b404b808881af0bd406b408d880a07c43a6854b0a5a125c204891f082214dc09887490aaa0cdc16a832309fa5b2cb7b855f24c619cc33a8671109a248c3d9882d01da0d8425984b1011a1b1c2d682e083e307c4204c91f041507c648f85370aaa07c416a86930647244c5c942d58aaa4d442aa934f08d613b419b85550a6e244c9a983d512c907c648f853712262e9c19b853726a6244c3d887b3114a213422741b3836614dc043840903e2038c16a8443062613dca02884d0f66427c389875d011618b4a6b83228887121429b8bab09ee21fc32c884d0f6620b469c849901da0d84258808b088d0b5619b87490d36104429b813101c60b5418984f7280a5b2cb7b8195109a19cc33a86fd08d90b560718337090a14dc27b96cb2dee1bec382866f23d2149405e84b716e22d8416a815124d107c60d980e3027b154c27b935081af038c22184f7066e1d240e8830f0a6e04c4a0296cb2dee0654425884d10ae19cc382863b0fc61ecc0b381f101ae04f2221c0e30aa634ac9a84409810e102448f81b3020608ac5d58b81172e11e427a44098aaa247c0d98411045a040c204844b08861a4c5ac444386260cdc2aa87490d3614dc09884432d965bdc2af81950ce619d437f884d08db427c0b3875b0b4e1f9a225c8a716e1102608185550811110e45396f28813229cb79935087d3317c2b98c5687a313ec23b41d583aa4842191c573172d0ad6073814109320fa213fd3f313a9077e2988c02837b218c4ea41b38646532a043c23b037a110c204801708960f442a58a770e9a0d0c165824506461bcc04f9653287e09fc32d864903de077ca378087051e0ad488d94b9036606c40d2873f11ea441c234444b837a110c2258409869a156400b840908da08bc5de446d802e1564116820d09ee08bc239884b06860b2c53b8c1906621214202846d0932300a239c8b3180511b62a988a5106a1dccb63866f0df611842f29292888706f422183d108960d3400b809f13a9113e20a85550ee6248433784c919e1112e1178c14888708bc00b8443177a4f8c5004443802e0bd45e7844310ae1e544fb813b156e05f44014443802e0bd422193f31831110e2aa89211805108624283e307e647a48c586510cf5102642d816085eb152cabd41bd845e06f453b801708220c1c29a82f512662efc1988409054213dc426819527fa5b2c84f82350e021bf430e889f2cb1102650f8a0085eb005c20885350eaa15641658245045a083415084f7109a1ecc416909f03d2596431686d50b4e022417a8331167a50f497a8ab906424d242a68599001e301497c809b0812126407383e9a9fa112a17ac5352d8a08d49fe96cb11ee1c0437e861d05e906f60de88bf037a0d3409a83d9943e27520ded3f32dd606f400b822f17a2185c1ec84f7090a156a1ecca1f046a2caa0ded3f30379))) (q (ReplayFast.packedGroup 6 0x12ac66e40f1805203c42c9801b065e287c1158b96865f006c197802901e2164c0f58b12865f056407880290b26006c1178ccc81e30cbc00d8021005205642568a1f01e25bf422440f180520cbc00d8159095a287c20480f1164e34e46a58bab09fa11f431440f1865e0c7400d80210a961d34014825302b2128c07d84050a5a125c259884d0eca1b5425a847d1a6e10dc0788b24896b006c2b18f970902251a259c31d003600842a584a308121ecc416936516265a2414544ad803600840f58b27162604d62a5831d026a0072197c559065e0582251c0ef01d62c4a197c029003612b42598ce11a72128c1978301058a13f40778553139e02ac2018d088967006c42d8020803b03bc00e44ad803612b467084af8476352a256c01b004212ae43189c08947006c6708d39065e14c424a4477962259bc23b8b22892b0c042cb447789fa26ca239c029003607ac55c446d8036101c55c444f9832164c6024409803614dc204444b80522f7c2c98bd6864700a455b8323155d10de00d8a02866714b424b828b896604d636a8764817308ec5f0401b803600a434b8016803f2bb42c98ae48037006c00f401d8a6222cc24c84ef108d006e9f9801d002e1a5c00d89d4803b4fcc50f80b90646154c00e84f7026a10dc11d814703da300205cd56d123e34ac12985590172005a00ecde90036156400e825327e6005c34b80b913a9052e4ae8b68817315341059453014a238406f814b0d9e446401d87770fda120422b80b8848f08ec11a8b92803f596c00dd0e90036007c00b401b803600a4145853502b2551c27b81eb0542212c42687db213e29dc26d86fb066628d412396171519091e0ac8a7709b61bec12382f486672ad4123859485170a2c00dc01b01c50a2e0ac80292a8e13dc0f58ab7051629dc26d856315ba1bec425823f05820ccc0828796856f0b4415b444984562eaa0c8d6d923d905beab181b302de064400390f285c70b8c223c0eb01de2b92221cc7b034e31ca06ec10501b90c5e18b8aa8886f0b141978a0c88330b1400a44098a622c4a203c029180a57b460c434f869e2f841998c7c864314ec19042838e0a0a0a201c103144d0fce29e953686c713b41b143eb8d2a12b20d3c53b034d0fa618e953486db00a45dc41d5813a075207fc52301fd0d86b4b8fe686bb31644ae8c56802b155400a43558c6a3492195c23b16990c8e6cc88b2802b0cc400a43218dc248f48aa84b8862f00a4adf8bd685eb2b7491e8ad485c3496c447913285ab152c3939267096a1d82157cb670c662dc214dcacd25a22aea145c47d16450a0e14d92d0850327845c6427f8a6a14c45ca4279961e257458842658ac6157c23e80f2849310fc2f5846083ff09e40ff4221ab52244210bc4f70d210856aba812e833f114c11040e1ad4a038453488971349003e007801682cf074c195864706a9039683e8fcb0986418a007c253005252f400740bb875e4192007c253005243a41298029001e03941a3855901750396122834706422054385844881770b2c16a40b58e620a0a007c2d7001d01ee01e9666801f094c01485590b86003c0e994592175003e17a8253005215640b3832104ca15349a480b5001e186c30586130a16476439e87230492100cb098280801f094c0148167269202d42cc83e12b32003c0cf82650ab21d0c285807b039502d6129802902ce09942a68321068e1bd437680b50c36182c013825906e2101ca4b40b58dda1bd417a82530052059c132826309ee4d242a68321068e09fc05a80bb02a20f84289858d01ca16142e4870b05fa149c1b8828b0cca085c10a91ed07420abc3a0896721164234835908f09e24032157c72707b617ca13fc6ed04a600a4132827f0e821c8ca6c959084ff094c014834705ea09fc37686f50a9a09942ac850b055e07140e681a107d60f942b242af8ab2094c01482650a160d1c17a86ed0dea0c8400190fd06e20abc1ed83eb2315059e12980290b86596a08fc11f02cd0b56ac08160856b060ca0442af834218340e542ad836e1b02145c0bb016a0d1c0e681cb042a060c2bb427f89561992132c3470c0a4d241f09599086108362c1857f0e45082e3a791fa83e3186c0e641df84da4f820b6c48524a503ce29b8531161d035e29b8531155d0236b7e816c810f120428540838a6a077a029c47d180100a6041808700a600a45d940538106021c0468bbb08fa014c06b8bbf0aaa03cc5de876b1652056450f8aa50ae62ed2079c08d0106021c5dd80d7177e155423e805302b22a949f1934f1651035e0418087011a2eec029801f177a0564552961728662ca204fcab9156a2a344af8ab6810f229c029c08d0106021c5d7805300522f52029c05313d22f742ac81610156154c1a585592ada2f7c4ae8b2d055a03ca029cbe100422f742aa847d13d202ac27b80990ac62f0442682cb00a62aa49a88b2d013e4b745ef405397ba11f44f480ab09ee158c426882d01322f041908bd70a62014c4ea408da7e6020c04688a7177e00842aa96fd177a05645528693176902360418087175e2f84010855905ea2f7c29a808d041a13dc04c82a1178221341a18245059620b484f80d7063e0224a5994b50dda0964147813d834a066a06bc2cb048a0d0c5ef85350aaa2cb4a2e93510f8e065455486d50c5a0c842a692f901ae0ad45eb408d85ea) (q (ReplayFast.packedGroup 6 0x65413c862d297d007e00e966f0aaa157c42588a525a2007c50f833527fa08fc42787ab109a1f543c68aa101de0b04184821511fa097403a8afb02e60b640f8401f803a007a042c08d002e007400a801b013607ac07193650f6621342b184792b3a00d2025c01d011a59bc04f85550abe21343d99365011a012c0718d450029012e00e808d2cde027c04280fb0aaa157c426909f002e00540508ae516220c340ca875b0c5a1b54167804b013a2a6459b8278813b0d040e9831921ae0bf4051809d04960f844d7802281430074b3785550abe212c41a88a5002a1e3424c8aed043e4c2492f409f811a026c00a81eb1a8a038a04dc01d00362c4c2c98b26811b020c18e809e810f14dc6e6855e810b0c0420c400d87d60032041d65b003b006c0108015297a0074007801b0042020c27b84fd0a02287c1318c5b18762d1c2aa835d0e9a0d7a041c085003a003c11a8083123e0caa041c0870aaa02141988083109622943b9866f046a213484f801d001e098c04c832b003a003c00d8021002a0c940e9885f014a023496d81e8811b582c6124087810a006c00e800f047631aa042c01d001e021427e8159185902160ac800f003a00540468555186611f40428c350ed62d0450f809903da306a042c00f002a006c0108085001e007400a801b004202342ac82630132021c60d408d803607ba041c01d001e24842b1847d18ad007600d8021003a00a6a5e8014803b00a418082c5003600842a68015003a1554acd866f01061014a0780bf09921194a918027221d020e00e8555005220943fc882912420cc4162801b0042005413184f70cfe4ffc506808301ae11f469a408388fa326200ec029003a006c041823b0b26352a00ec01d002a006c010800f010b351404d401d80520b1400d8263042e154c041859301de248400e884f10ae1b543d5879502560404257801b0042005442f88d7010a192432d828f1c2d0216007801b0109020e00d823b1a6d00a605c8029002a006c029d4bd004100a601480830b26155402984f7143e052c66440538106155401485350abe2134416830d032a18b42c98755001e006c0108015199225745b48a1f064a074c052945303fa19fc221804700060d043e14029802a006c01094bd0052020c2aa801500a6098c0508cdd18f65a34665847d0ac213f404640a1801e006c010801501370d1c194874d0a9a10141af940f07d655dc29680a1021a0a94366809b093653042dd837080a700a4041801b0042005433f8c7b028e217c1034029802a00a400d80210a9a005425d80f119ba11f40ce82d110d6014a078c4f70976005400d802101af1564043c0bf281e56640858107098e026c4c68e7b010e23d2041c1590106164c00d8ccc8107056400d80830042216c6704083810602e618d809fab460052041c01b01063382046c84f0f5654cc10040838036337c00d8021002a217c144405386821014a07852d020e1b3c10840299a8a098a00ac0f10052014c00a809f0106023407180d708da155405c93650f6621342af8403145102e60418053011a00540788029155e164c55b409f802a04d4041d65b002b006c010815900a6216c07880290106112c18082c5013e005427b8a290806098a04fc0f10052006c2274053803602e42aa8021080a06f4079801b004203c401480d7026a287c029884d0f664d9404f82250e9a152c854405381e224840298560844b006c010854b063a03c406b8029155e13f40778921109a20b4145413580360084078802903d60c8c09a8aae81e706f405c855501e200a406b80f318022f741988494837b05641ec815901721554078802909ee06f4041844b0662281a0dec01b004205640de40f381e2035c2aa847d0ac221343d9823b062d02e607880290036305c05c8ab90a6e11cc010936501d630343da87b3105e21342038c050e9a152c27e892107a2158c28b8bef08d612c426488d50a0e1fdc1b387212a2102e600d8159017103c611880f3011a006c010848502b203c419b85550e9200a411284ed09ee13f42808a1f01c60994098936506161ec4452842b16ee28c40e892cf1901099628084fd003609fc0104225846203cc046801b00420564b37848501e20cdc2aa80290abe5b2cb7b884d0cde1bec3d9882d213e47a42929365017a089450f897b0b2608ac54c4225811a59bc25d867f05ea0894186875d0c5a2362112c4bb162203bc99b8225059e5742079c23102b203c4014829304ca08cc07942658aaa099427b84ed1242105419b89130ac226446788d2908d60f549b24293803600841188159080a03c4014884b109a22943d9882d123a4d944c880f3161e164c07784770e9a0c742a5833284631564118816084ff040c579401f909a215c3d9879526ca209400f423181e215541978921082a006c0108337005208c413f82a104c6077c3378293115e1e5441284031959077e24292170736077a13fc01b004208c442d9651045609fa118c01b0042101421b84ed09ee098c118848106be548446a837907221d4c34c85e7016e2562118d6f30462259221bc0f10aaa0cbc490856308fa08bc664432f80360084197965110b610da0efc525090a153420289192aee0e64296809b0936077a21bc0f10052215c3ca88252be2164c1158b68865f03c442588a50052215c3ca8825123a006c0108cc90b26) (ReplayFast.packedGroup 6 0xb5c11792dd17ee22a4afa92d11921112668a8813032a16bc10f92f31a1e1b542798908888734541828a7719220b0c08282dd1a1d0f2e10f80ef161d0afe19894488527127407e4245845e300460a8bcd057e2ad20fecbeb045e32ca081c25d02060a4c33f8210827b0b241228343063e0224a5a94b30dda0a3c09e859a825332d465589a715c103365cd8129019a07f41e58b6f0886056c0f78a771752155c5c995410f62229498186fb11f62752221c1fd02b60f2c5b7821f058a087c0f780eb172603ec27982d11ee90f2e0ae81fc819b07f41e581fd019a05745b740cd819a1ecc3f9813b16bd03365af832d060a07f45cd8449174e16bc10f8443020a0b0c075882102721f8406687ad024d112650b90ac88871bec38293f7175104a60fe8b9b02520f2e0ad81ee825307f45c9850916fa13b407683cb043e16bc5d390ad0f621ed445287ab08860af403c8129020204140ae8b5f16de29dc93488691751110e07688fc879707f45c980ed0a122df4adf815d0f6a2dbc3d582c511f907be221844b154611240f7844f0796503cb4c444f88861124a5e969883df11240f7850528262a5c201848b152a2a6427f846f20f911262218448889707bc0ae93f308932a7c11d8a92879707bc245844302a20f2c54a850928021a2cb4c43cb82a204040f7848b152e2a6c2ab8a9909e612641b4807908de0f2c1c38467089219bc18a8a908797132c41d83ca889307bc54b846f00f22a641b481510916118c20684c7209a00fc766444382ba07ba21bc0eb2b5e0f82215cef31e16048c79243559f3e1f6481b4281850210ac31b8354885718f46914419952e18d45834415953e207458242f989221b0a13ec2f9000609f2204c363068220041b64407865e13fc17a43eb863253221f0c23f01d657da1ecc2eb2a3d087e10f83d907ab087c1ea8c690a8e056c56483e1189a315c3e089bd18810f861ea8c6927c608d45a643d587aa317c10f8c5707d631ac2ab815d02b60f846198ac91846550419887b1046a22945a68773045e19bcb058bba87d729dc61183e187aa317c08284f3043e05740ad8c331592261450743d982ba30ca1eacc57043e14ec0ae815b18662b2407d954101da1ecc3f98de90a0a31ac7cd813b0fde0474611810f1ec900360068bda87a300344ba439b801a1ad20edc00d03b50de600695d286e300348724363801a30421afc00d1a390d760068b1e868300345e5433b801a2b6219cc00d18410cce0068c8e865f0034642432b801a31da192c00d19450c8e0068ca4863700346774317801a343217ac00d192d0b6e0068cc6854b00345ff42a1801a34c214dc00d1a650a4e0068b988517003467b4289801a333a13fc00d19b109e60068cbc84cb0034658425d801a2d2a125c00d189508c60068c54844b0034618421f801a318a10bc00d18c908560068c66842300345ae4207801a2e8a100c00d170d07f60068ba083e300345c841ef801a2a720f6c00d15d107ae0068b2083d3003457b41dd801a2c0a0dec00d158d06ae0068b0c8353003423f419d801a2fd20ccc00d156506560068d1a829700346974147801a340209ac00d19b5042e0068d1e820f00346a44103801a2e9207ac00d19fd03ce0068d0281e3003467240d7801a30fa05cc00d17d102960068b7a814708a455340a19fba49947ed409fa09e4ee47f4409d83322c245718b07158216c457f409b95e233ac6558c390f9a33a204cd08b20a60e9c83540978b6642c2046c7510ea60962043c611069610d2042c5470d45020e174927080a71964af1404b80ce0e7a014c45b099d008619d8363004203d41dd904e80430f1cb56401f801a51b200ec00d2169006e0068cb1045e2fa200bc00d2b8d005600681aa801f18d43198b66801b003c00a801b00a6005c00a801f0aaa00343aa8535003a008427e8c5701060d7423e809d168d008600e800d003e155400b8021010a4d443498b4680430074006801f0aaa005c3498082803b003429a8755003e155400b801d002a006c5618ac903ba11f450f856109de212c452829b04762af4010804b11b619bc471876c801b007c2aa8017001a00a427e8c5712de2d1c27b8a1e810730b411d8c568053003400f8083003600842aa8017003a005405f940f0052287c0438d4511aa009c04684dd23f6152c04b408d8036008420285370aaa157c42687b3002e548c231866f08d65b2c41182db2a7e307a043d351169100a600d80210aaa005c00e8015097602640438097097600a2043c0bf0a3e35b42ba804b1849003600b801d1596021c00e8017123e2a3c11a8abd0036008400a84050019021e00d8021002a020c014c31d0a961d34202940f111a1d9200fc017003a006c62d8acd18d611f400f84f518d9007e00d801718d611f400e8409159a316c01084fd0ac618a44268b51105a287c86086d507e5005e00b8029011a007c0438017013613dc07185370aaa00549b287b3109a158423e959d12c9027633c85608137005c0438555011a007c00e84f7143e038c04d810309fa1404579409b89fa007413c8a98810f023400f801709ee038c00a801b2b3a251a042c015143e0c643a294048097074c18c833903520624509809c803f02142aa8087003a0234b3780850aaa157c426909f1096229402582f5066a4b44b658a1f0cde007c5888a99061a))))) (q (q (q (ReplayFast.packedGroup 6 0x372400f80090046076c13a83990d06180c0d0899e8013076c30b8015004605640ed805327e6100ca5e80af281e043434594f51a8a02fc1a3800904be088cac382ed05f6020c00b9493029e4acc8f680d8802f064c0578101221e5bb4270852f0292005c0da8e7b080e13fc118817105b5005e39f86d5003a005c16182c506710076112827f05b620041954017803a0de41a89671002d020e3458467245648a4b76814f2cd247b40104053802a008c0ac81e300a6020c0a18053004605640ce8053004600540ac81db27e6100c0578083058a02cc06ac22f054902ce077836909fe1b842224083802a008c0ac81db27e6100c057822504fe0b6c13c80ef06d213fc190405383b61214011854d080a100c01381df2aee14b433e8683093609b412c837b0841005e0a382170542005c18080ef09fe273a004c1db00120d1c0118159003e00241a18023002a02cc06a83470106439c1cc88e100a647cc17982f10412253c24d870f01fa226439a86d28167035400483470686020c873801511c2014c4db4083802a00241a382f3004605640ed81530282007c4a780830526129427540098012014e20181da80130024029802302b2005405993f3015e09d41cc824112da1a0c293952a81670024011815904ca08ec07a400983b6014c0048049007602cc30b80e08167002401d804900a602cc011810b0c2e0082085c45502ae051488740b392a201e46b08d57077a358a029c507004e141c276800901ce008c0ac801500a648e40ab810109ae042c06b826501660cbc095823f065a1e9c3ed82970476064c00d958701e9042e024803b01b2035630b81da80a7008c0a2802900a6076a059c0d7058a0992029c61727e6008c05f85070012011c024803b01ce056400a8053092e149c059848501aa372400f40d589da02bc06a822504fe059416d40d580f213b40a180d5042a0a6c08582c50dc20da453a87351d79050e117836281ab0cc418389cf057a0732057c0d704ca0c6c05780f28167012401d8461044e1a0c06b8265063603cc13a80af8b62051a029c52d08ba11443604009802a0024011917d01fa0a4c218940f028a050c02980b30a5a441494e847108ba114405787190e561c3c0ed82a70d7102ce283802680a70054149917d10ba009c2c04023804628c40b040238046014c0d54023804602cc0298316816702cc0b0833d0302075416080d501d6014c37395b50f0a18b40a581810166008c0ea95c1047e0b04186948301d654c40b987b1026205843a395470806077607980a5066a11f206ac0932b821edc3cf846f00f20354a2b95c483ab0bd4029c18103ba02ca011c0b303020054029802303ba1d540ea82330295008e029818102c202cc0ee81ab029650cc01181f083bb57b4400833a83ab10241524053830202cca5e805303320d0423b82a480a70604059822b00a607bc108823f05824c440f8405382c20cf400a80528303058419e801503ba092c0ea836d046608ac10f825d00a7014c0848433002612740c080fb134107760598015037a058419e87852bb609720eac015037a058405994bd0046087ca19825c816707ac1ae80b303da07720c0c3192c0a0fac0c085e8821304241fb40238632503c05f81d3021204340ea9615004507ae0b0833d2bb607aa0f1c1e306d9067613c822f033907ae05981eb012208020f5c0b303d60806103820103db07b40ed41eb847207aa109c0ed046107ae0f581db297a07b4115836283db5bf40b041eb861e04c40598015032a0d7c12580eb02721ec49f9810b0e9200541258235045609e40ce8d4507d20ccc15e8212824f024c04a81ee8167076c00a80b3042e134409341e3845e0892093c015037a049c91983d10f8208c2093c25d018f08ac1b640b3aab607ac098830b27be024c3d881ed061202cc192827f040e08fc21b954704b6078c08340b3882202b418593df0f6a1eac3db879f0a82024c15693f301d60c2c059940f017e05841f4923302020af40938079018e03cc1978d69066a083a059c161067a0c74a8282bd016604040a8812700ea01e447a848908fd02ce00a81570166035403c847f09125762156c46b08de0ab4201847f814a08ac05c42ad82c20fa434582ad2b0d0c260f68d4502c257541b1822b040d07b6aee816083d7556c0f6835d09a20c74ab881ef012a0c24aa381eb0e920c7419e833b047e0b0419a822b03325414a0780bf24661a2cac38223020207a40c981b7039e11bc14b86bb0fba18b440d879b0a3a1454213447d8fc60c64a53425b8e921d1c083417d82fa07dc9f886ef04b50dee1bd860888f332e40498ae4841326541044269850a09a223bc2c11af511ce164888a841f04c4160823f041e4b62236c51105b511962828d8a82273f3c76981131f39118e7da86df1d59116e22183ad1d9d110e19f80bb07860eac76240bb878e0f1405d433f867e59ac1e483b320bd0a762609024844f110c11387990539113e2de93ca8897133cb2e444996122c0457f831515a5110e113844307760e8c76244439d760ebc8204195888632fc0ae819488870654116815b160908b60ca8443045a348428285af1b16087c07582c51a1e55043da87ab11fa121c673422d845a087caf68d0e845b11243d987f3088608b409d8c908893550468744439a2a110c69184491a421f3410f82351712) (ReplayFast.packedGroup 6 0x6d41fc810700de0a8c0c982bd0222231c095810d02b60fe42b781510a8a580c1bf95ad018a3d3478b80c11d85031607c8f55018a3c8a07cc0f91dba032473a40f98b9e03e47a480c11d7104ae6c580e2821b0404279810c81e70a2c197828301e5043667a82831901041e0db81b50135040e363861d0e06237a070d5d502c10276242862280ef04d4195809d05b5007e070807703b605846e48107003e005408690e9020608d4034813482070024081410d844a08d412e4107865608d410840ff90b6238411040fd838607144c68de681c301dc192827f002a085c08681db0cfe041c992814280ef076ca9e832527e6076c00a8217047e05641ae830b01d604c4083825b066a01dc1b180e105ce1e4c09c9487011602441af897f040d03860ed8015042e01dcadc836280ef041c19a825b058208fc0ac835d061603ac0ed80e1040e0c6407e81cf01fe04e43d887db00ee043600486ca81ff081c045809303f60dc41af40fd861608fc12d8107066a0384103813105ce0dbc3c981730272521c04593dd06bd0386098809103a2527206cd0d504ed02f60ac81ee817705640de40b78456084204ec26b00120a2204dc33f088602ec22d8ec2813315148fd407b842e09740de8785049501a633f8055801202aa019c1e1024e0244578401d8bae483a00bc009002e007423381530ada250200ec155002f002400b801d016e0f8c146849d0a0a139200ec01705a611a200bc07b21de00240ad803300d215b4245848702ba25c402a801702ee044a00bc00902b6005c03d831f00660bbc034801d0ada122c243815d000e1c74396917702fe4f540e3803f01310076004856d0ad6007427440558066005c03d831f001201a42b696290df217042da818d05da51dca3f815b01f602c4245848702ba25c402a815108d2044c1fe809d025501ee00b800900d201ec0a882ed0916057404d407b801201a4245815d00f500ce00480690916057400b82ed05d600cc03d801700d20bac17680330012122c0ae81510137088c4ea407ba81e2752034c00908ce054405e404785c6111c55e40178162005c17d80090a0a01ec0b4949301b20ac4b149641048211a420582590c261034218802501fe056c1fe815d0916121c235810d021e0bdc4b8804701c2061c0348729013a026c0ca821f02922c3c5758b250b622c8a04dc14501fa026c0a4c5410126521c3db881f0846109c1b3862d0b8d05160a280fd15f62b8457985b115f903f60958079007e3a3a04ec96b013a03d407e81450476111a0a2c23b157903f604987c105c603ac1638c5881eb087c07583ca813f3b5434e8ed680d358a412082590c2612ec3a188550bf207348f6806903c243b40d681130256027407a809f024640cc784409fa0ca40242ee809e81eb052c07e8145074e03d47a441459e2e419c20f903e81fb052c09180fc825704ac7be8f8d077a3e2a034c06912d6026c0938ef480d301a40a484ff024e02740a2406988560604034809d01d620740f7412b82563e641d28f8282570ec409541819de23bbc1d88eea81c3063c0fa40478c2647cc024804701f6038420785c70cd2074c089416982a201ea089c113142a32aa089c1fd047632d4ada8ae081b305a403dc00900f602f6282947080f70024a07815d002e15ac245856d09d227540eb8345002e00244b8815d281e055c05e815b0ad6121c245856d05f616044ea81d705ee01ea02ac1e1004a12ec06c908d1f9a423c7f6906b2116172c2d5914700ba015206cc00902b6055c05e940f02260604274896d0e52215420780fb034203640ce41a18246014a0cecf77023a3d820c0c4e912da47bc394840f126203ec4b583551f3a3d947b791c51ef5044e274800902b625c425d8707009200fc1be83650b3a06044b583890225060608983c907623b1a03dc4e9030259a433185bb0b664f54070807b0e3a026604c84ff0306087c1228cc8830708cc11d8bd68303053c9ea81812246137a0c0c95b256603820a7d1ed24e90526093807108f2344468987cd15fd005e00480170a5214acb5a84690ada23720a2cf8b1f3204ae1d38f80802f0024282800902b60bf40a4815128e213a43c386d1002e094407d829f0165042e7e683771f35005e0a48151001251c42b5858105fa13a43688451091602fc05e801712e250fc498814f05ae042c0a28253004a13a425d85e10256060c15a862b1d2619a40f08165071e20343df8175030206747d2811b1d3d067608e81251d2106067d38fdd02323a820b2c1651f82407408c8ec282cb05947d9811b1d55059608e81251d2d042e274810b0e5a05942ea85d71f563ffc08e8ff482cb05942ee8fad1ff204748054165a0d23f0c08e9022829f07fc13380b28297172c2e785d12001052617e846902ae102c21f82ab0da21c640954145856a4282095c259081e184c085c2d70e85005e00b85af001103f681383b1229620343df88451e7a3f544368fde81eb01641c7880d10221efc3e888451fae483c7f5409f9eaa419404f805900a903661d883bd1ef902ce05980d9023a048c7b240d98a063e6a059d03101073dec029c1171f71005e00b82fc8047043c3d240178012151c4b8850508ca1d9487186f1002e021438c896d003b05441584017801214149f29629089a199c2fc89692aee05448f782508013008c0ac81db0012)) (q (ReplayFast.packedGroup 6 0x1d8421d8eee815f00d400d809d195e00cc0838cad0a7a099427680af021e03f49f180dd12122d9407986d506860b5497882eb0456586c5e940af806a006c65a8035003602746578cad0066041ca0c87b1106a0b3407987b5105e0fcc36a81a7185202245b280a5196608ac59b8bd2814b00cc0838035003632b4076809d195e1444a51943318521b540448b64813b027401a801b006609942829403021d027601a801b013a2d9465a801b006a02bc65580a504c902be0198785020d0296019810712c250cc659409d8066041c01a801b196a0c4c6568265013a03b4a9f87bb114657b43738c290c5a279c00d8035006604a407f8cb2813b00d400d8cb50066041c1328cad004e57b4614831f01da1b9ca51862d0daa02742a28483080a487c92996ab2aee47dc95281092cf210ca04ec01b006a00cc0838cb52bda30a40978112806b057400a81db0066041c06b80eb006a1d1cae086e70f621ed43dd862d0fae228c052878501e202bc07982cf0066041c01a854301ae0c2c30b809c815f076c06b80350e8e00cc08395c10f6203ac373862d0f6a1f5c052830b03ce0f82052c033020e0c2c09880a5116e0c64079823f07c205cc0ee81f70692073c96780b8806b1a6c0a395d5003d00ce0ad801b02b2099200dc23b006a006c1a6803314ee03cc0578107060a031428280ab01f208bc5f240c5803600cc062933113b9031601a834d03f902be11780330036152401a8beb021a4f92019c033006a08bc5f74035846a04e4057948100660314019801b020e4bb40958877006904ae0198ceb298e1ecc3f9813b2bea03ca07fd4230fbe138a057c03321d22e02019c01b026a00cc11a80af045e2cba057c03301fe0cc411a823b16fa52f45ba87cd119604ac05740ff81fe00cc11a8b7e806703fc0198143188608ec682822f17da0d1c0b34033803600cc09a412f8c2e04dc18f82d729524f6412780650116580c9f4862d02f900ce09780f30852150c3f987b300661fcc0af801a825f05240a1801b028a185c0a5812f1871052e32c82f88293050c11d83d5028b0b242d441438036050c09a8331058a03fc3ac8cf28287006c198815b0f92041a07fc01b01fe010c9f190c28273056c00d40af858603ca00dc34d002a006c0ed8043015d006e1a681db264a006a081c2c306620c1c3e48759040623e415f81032b3504d60ad8106825708bc013812b10162cdc861412f860a4f7c3d987f3066208d41178541027603cc49b812b976257d45a14033826e531cb5480f1006604bc976812a825f531c674941919c504ae11d8093045903fe0ad80fe821f041c2d7804302ba04ac6598c29195a32ac29c89350f6a20bc0978bd3021e08e45b2410f82ba16bc61492f3010a15d436a823d01b258fc60780f3195e0af40878644825f010c0ae93d68257010c11d8cf10086041c2d783d5058a057486181fd25e64c8c2ba40ff820e0cc41a680fd13460b143ac8ce281fb16bc021821f047630a207cc10505860b72070c5210add028e1be966901f101ae0938aff01222e0a021c0430eaa1a6c03581428087010c2fe406b8c2e0b44035865702d6193c321828f0e761bac13781a5036501ae98a95d502c24fb4021c7550d3601ac00f80430c0609d4070404381461d5434d806b003e575432b812b02d605842a78329008603fc13a81850bd603f2095c7550d3601ac00f80a30c9e190c14788b50e71028e09586c2801b003410981bc80d7151c9f2806b0d621cc4927406b8d1604d4927864f0c860adc2a3876505d214240cb96690b5e48d407d82710256119497680a3025e089c4b58145027217ac0354139844e071c0d996010e5e231c09c80d31ebd05160798105015504e67438e7f1d06214c746412f80e6474c0e380072c01028e09a924f0c9e190c15b85470eca0bfc28481972cd216bc91a80fb04e213b4095846525da19bc03a926b03660af439789830872127ca7f8145025e028c6398df5159d028e09c80a303dd04e637b8b5904522f1a097c12f027205245668ac3062a2b120a4c6f7168e08a45da4139985e2af44608c2c825f08fc09c86f7025e33348b88cc4827308fc224813906d203bc7c28f6b052a3d7209ccb1322e22c2a097c6f701d604bc3d487b30faa04e446883e103ca2e0a0a2c1071bea32b45f2822916ed050e245801e825704ac09ac6eb0de210e2019c03326fd04ae3598111a62a5c0c9278160821b15b410c822f21d208ec5f54107820e2b840ae81e8820f08ec57c810d29ea041a086c23503dd041e1178aaa81e703cc637815d065d03ce11d8c87046a2d54a7a80f281f31bc492740f3845e2f0a060c6ad212501be06082a300de43cc0da80bf04ad031611d8d06818303042f885ef0491030615180c121ce43a406081b5036e01cc1fd80c505461d9ca0188c722ea4abc1068738818b030415190e700e606dc4a681da818306dc151819302020af408381b507f20314079815b0182041c0db81b507f20314151819302020af407c810d19fa2bf40ae8cb7060a0b7467a410d82ba0a0c05540f981f2362c64440f982b62b44ada8c7f02a2462a062c2a321d2086a060c1b7036a0fe40838101057a030406281db19f215bc6c585491a0a0b5c6788af9130a0b72062c1b7054601bc0d786c1072e2672060c1b7036a0fe408382a30326040415e80f3036e) (q (ReplayFast.packedGroup 6 0x15a400442038a9200220f8c5470011078e2a2800883b7078c00440c181821aa484041c3801225c4a0a850500d900e6004921d0072287487f416d8012070c2a286b102da4a3c98041c78012142401341b38d0200220cfc48700110496a8988ef024a3d12090c71f0242549474e41218242046c7b2418f831e03742798fc701963ce20c7cf3701963eea0c1c9b9001105be22a819e82b315b40044131801215b43958509031d037601b9290817b26f400440b7a1fe002203dc009013611ac0e640559f72130c813401f8e22583200ac1c721ce026a006d4770e710026004805503b604c400a800d0c2e0b6436086c30d161a0c0b7400980aa076c09880150912121400f8755001a056419e8009017a520c071807b02924e1c06e82ed016e43c41a0401f83b61a6c006801e82ab12242b34131abba015602a81da8047008c66494f50261008e16d81551972060c16d815b15ca008cada8cca8047503c05f81d3068e151c2ba80852c3e03f434a8023055105564f3818282632f5c16d93f3199a0cdc9768ccb0e8e122c03c89d103e22b9409885430626080c65c847902d606cca1287b10f6e1eec452879f103e228c3be82050bfa0a1413495490c2e19f4362862d0ebe109421386d502aa14641ff82b70eea31cc38187b9110d080e44e82da83e3056c16d4157820204140ab834318e5079e117823b1829078e0d781cf06b605dc84541cf821a006c82b41af835e3b420c6c1e7039d060622b8455002d03568e191f28177252c0c64077835a3b44891814280d340d480c8129204d017e02f8180801b076c0348077017a00540068055294602ec45b86e103e208ac59b82a480ef056402a406980aa01a402188b7040d01a611580d480ab4fcc00a8069042a08c403b83392ade015203bc01500d22cdc0f1406980aa01a4021820280d301dc034822f01ab010c59b836280ef01a42478b3701a901a69f9869b003e01dc10593f30d36007c03b88cd00d20a6a105c3230b620bd203bd3f300ed082620e8194840711b413f42018402080c836810f20fd080e0af812920c1080682a9043026a412a0ffc16902d6065200ece7d003a3a9a0fed10f2db5073e0e7904c803b3acc76b8ed91d7e3a8c00e803706e9050e0fe8143003641120fecec702263afa095c12b20d507ee65c853d15c507de8268ecd02ee42020face8b026a3a1a0f6c1f503da059c0af8eae83eb40547568177205507b67548109202d07ae759901902ce40ba0f4cfc902ce3ef205ac7370169079e0f3810f026e3afa0f3cec702ce41120efc0730391077620a81ef0c6e10620ebcb1101d6075662c80ed159501c678f904b006a01c204ec09d03dd027e04f8133034601e40b58ecc813f04cc89180791da600342b68079026659a4891800d0ad64f9407a809f08a606b20e8d08b021241f20b0c16120a641f40b38ed082c30584826814b1d7d0586079801b1d9902f60b080bd0d1a076a0ded02b202a04a480d40bdabba02f203dc07b037907360d681cd0286051c84541cf9d9a04ac83140c18d5603020e6cec720c641bc2b6810d20d5070e2849412833316f41c241858b4600c40c240bd833208ac05e41b784aa3e520d9cccb15ca11e4189879d27bd06be76981731d7d06b67688ed302723b1a0d5c039007a0f620d4caeb04662aa20d3d3e301c502e62ee80b881c30384272417da28218040be41a1a2fe21920cec5cb11d9065e261829c817701ec05d418d8e861d040c686c0831f0e7c0484181a34e06020c6c6c90621061e1d085fa830b0e841b9418187420e2a0bfc3a10ae105f61d081a880370efc00d41778782006a0b9c3bd003505ae237801a82d311ec00d41678776006a0afc3b9003505561b5801a82970f1400d414989f2006a0a3c3b50035050e1d9801a82730ec400d4137875e006a09ac3ad003504be1d5801a82570ea400d4129874e006a089c3a50035043e1d1801a821b0f2400d4109878e006a02bc3c3003500061d68000803b015c00e40978d62025a083d6eb069d03fe177827c81fb16bc00a40f9811a0e32079c3b7003503c6664821f19ba57b457540af815e118a06dc4ff0035035e24388910ecd031e2bc8aea818b0314284848707f601240ad9136818b036c0ad93a680f301e400d40298ad200a205cc05f270102be05781252d25008601083fb003502be764811d1d3102962de9152800306a41cd882700024f1203dc01500f6085c02181da80f7492400a807b2bba097203dc015018e076ca7a801503b61d5409b94bd00f5027607580ed168d026e1fc809b003502461fa8227003500d61b4801a8067176470d401b803600d40488cb7006637a46574033814a00cc08380350036027465a8313012232dc9ef87bb1146269c9f98cb2814b00d400d8cab003600d41328545097600cc083809d196a150c1898091196e1d3c2418cad01da13cca9f87b5105e069c1a58c2904161fdc89584350ade1dec25085bf01be245204ec09d003600d41328033021d027600d80350122135465b40918066041c01a801b017232d418980af013a32bc2ab8265195a14f43a484f32a7e1ec43da8835105e0b341f981a701e61b5461480a5011232cc5b29413012232ac05682bb09163c6a05cc035003632b404e8caf09e600cc08380ed04ca151c05785af021e362c07e80fb27c624245b286d50122) (ReplayFast.packedGroup 6 0x454c13c81f5089610f2022c0030e6a48d407e821501e900e60018735003a48d40128111043603f40ac8737042a085c0228047007203d41324039809600e42264047808e03d4137404780ea059c07a826c808b000c39a801d246a009410d80fd044e05640238f96803b007403680450006056410b821500e24bdc039873703ed011610a8217003a01b403892f700e6000c39b808f02ce0112047c08f042a085c00e806d00e6000c39b8ed2811f085410b801d00da01c497b807300061cdc046c15f008901ce025803912ed01c610a82170016001cb2e839f23a625dc11281e3042a2222036c06d02b208540018737028d01b600e815900061cdc10a80a5002100760ac80030e6e085410b8027000a007403890811d9a05dc036904c80e3009c035804500db03dc4eb406b82ce01b2022cebf0212415a00ec15900061cdc10a821700ce030401c91ed037607e413581ff06c10016001821502b21cdc0a38027042e0044002827f007e160c03f921d0026013c250842e800b051c8a98010800705640028045042a085c0018285003a01ac26a82330e4101ae0018005008a0a142d98217042a00742ef808d0c4205b405b872b0e6218649d98189093e02641f18e0104660b8200ec405052208c2001c005008a085410b801d012207b4039800303d204540388119051602dc04c91b101be5972001d19522be072400180988073019c8e9803904490076002801d00ce0184116401d842a47b4022800503c61fb2008c271025100161028159003a085410b800502b6023c39d81d500d60044022821503da046408a828b238603ec13d81de811f01ac0088005008a085410b82b90bda04c40f691c302320454145406d82be3b4a00ec06b0022085410b800500e60114398872b245a01b42f18893011e0a4492d840b003a0964a4488e1023d00762dc81eb02320072047c005042a085c449801300d6071c22c852d0942185c700940f237901c60f6826902323572035c06b042a001410b81d480d708540029193039500460088159042a085c002922d00d623ac30b81fe80d7085c0088215000a0564449806d245a46c447a401182b2004410a80599f96057c7e74011808a3efa002c215008a05640c6801102b6056400282150c2e03540b4401182b2011410a8129008a0854008402581fa48d407d401182b209c2002c20502b2011410a821702b605440a9809f228a004443d80d5004a00f479f806b000a1cc439581b90c2e0acc0ff82eb035609f40db824b039e027403881a2800b06f413281a304aa05ac0028f1d1e1e4a0c78a400582d6058c0478093012a2b0c0ba80e9006a1ef47a3903d00b20012035c215042e027c43d9145007a056c06a801102a608140ac804501fa02d415a891501fe066c2398265111a1bb40d285f9040255240ee81ff1e4203b4035409f82b209d4022c215051a0564022813322465a5489681f502b6027a022c159051a08540228147007e09320dbc1b72059011610a911f008a380411981c30e420882146c217042a275c146800725ee0a3e01380f6851b085c10a89d703c60e7c8e9858b0afe08942e28888851723ac137ce8502be3a2a0e5c21700e6072a0ebc26f1f890756033922d00e626da0b4c1ff04e503d60b480f4813b03d40778635013903be0ea825301de075a13ac215031907d60fa82751f1a04dc7c9427583ea09d40848f8884f310b4b344271851a043c0af906e82534134094908084cb09e4132426984d2358c0af8d5684d304240b38e1883d309a40f4817702123eea0a3c14704e20a2c09b8ed2828f420483181471d990a2e09a8270837b0a2c0de428da09a411409a9056825304a4831428b8516043c0af901e8517405c09a90128513474c360423780ce0e748e94047808e03d411b809c850b078c1089252850721649aa40f78442026402291d90b0615fc07b427f87ca04ca13ec1b9037e07047c48f331eda3f9c7b985dd0e961f2c3df83e71efe044c01b8f9125321cc47ca427984f204d40af8f7c84f33e340878f8283eb07d474442778bc6081c0fe4275828e04d47444271a0de04247634267a116414c0af907c839f1d9413341afa0e24164089908c828706bc0e7908b02ee414a095c14320a604ac768426f9f7e043c7e5426d9f06042474241df842e085439a873123e6077c048426b842e0332132c2651f2509a674c8e9502be3a6a133c669037e23fa132cf8902523dfa12fd0771ea2480c802425184760652070c25101c1093690e822c836f09340db41d9840e076212bc1ff20f6065206ec4a901b9094612b805704a1095e12b812f01e6410212bc257209109760b9906e84b704a4089908a827304e482b42578226417a128c0e1027205cc81e40e181c2411c81f8135209d0386070905d025241da070c10f02be4192004c0e1001107360e68008849f492c004402980520022062c0c50011092e97880088493123400440d781ae002204cc0990011028e0518008848b362c0044085810a0022120c35b001108fe45e8008847b230c004423393ce0022118c971001108b64bc80088457504c00442298ece0022113c27100110896a0a80088447500c0044221a602002210dd2f3001108668ba8008842f141400442158a1200220adc15b001105760ae80088427122c004421189060022105c56f0011081e2b58008840b)))) (q (q (ReplayFast.packedGroup 6 0x245c90e81b90022004c00d800102b200a401ec11d00a500a683582411fda40347ab90af1ab607840f281af01323c9a008c013003600440df81b9005247cc0338061007a47cc030806720c641347f390071ea642bc0f081e501223c8201ec03d01963d2a01ec10f1e9e030c8d88f188053006c00881c1002600040208273021600a401e81151f1e043c7c3403da04e043c80c4029804e019c91691ed0052013a008c01b0026009c000801100ce01fc8f991ed007a01041338205009a09cc11b81b5131d0136009801b0022019c8f6804d02be0344789404d8026006c008806723da01260688f288083045c7c380f31f2d004e024801b008200fc50e807f243a019402b81c1009a016401f807f0026056c9d3404d803600fc50e85c1009a0e0202cc0591fca3e3c8018f4f20ea027c837405980b204d47a98f97200e421c7f3809f8506480a02cd0951eb2403c7f78f9d26aa17749454057803600fc03f806500920f9c0e2404d849a006a024c01b221200fc50e824c8083006c10881328037000c00d803982c200e402080492102052c7694049821a015c766404182c200e40e88ed08073082c0f191228037006c0a180270002048494f80390292046c04781ad03b21ce200dc01b070e0134095401b800200e400d811b1d8d006e00d845502420104492401b803600e603c8ed08037006c09081250e5a139c16b8292803705240478733024900060008fcb042200047e5819f00023f2c050801b1f9e05cc0868fbf02663a7200dc0011f96006c1f6889b1f7e00e47e68113013e3f1201cc00102b23f2a00dc0011f9605640008fcb033e3a747e6801b015100060008fbf0146012402c800d00023efc02c80a508d600e432f809b1f9e028c114824f0332080c8b58efb1fa21a9c104403980b200047df83d31d3a02940908039019e3bea02cc059014700047df80a7015e16dc0518fc5025e04dc7e691531d39028e05780a700023efc9e48e9d0296028a057c0a700023efc7e78109026a3a749188fc4814f00047df80a50445000600080f30147000c7e64001814602e400083ef0445016605380ae80570104200400180021ab47e7400188d601647e780b90822000474e802b02f9000605c8223017210447e7846b00b20f6c0008fc48173000c7e680f3015e034477d80cb1e7602d60c1958e815f3a740678efb01923cec8cf800302410126001846b0416226c2db8049043102a68918fbe814f029c03391ed01a23bea053c46b1f8a075c09a889b1f9d01260248120814b0f941ef8fcb0147034c74e40398082375c0a08039079d02860ac8fcc813f3f3404f8917143a00ec7df8f6502e63f3c0e081231f71027e7e68e9d003604347df8fcf009b0134090409d93520fca04cc43b2c4102562f181fc812305040c8408f8156089c071407586263372036c08f00ea01b2047c06d011b000c115407582b606cc03a808d045e2a92046c21303e618b4aa44075845e2eca038c15d0006056c038800d0456313c62c80fb01de05ac06d8f9080e7000c1054071986a01b611d821e80630574109803104c23322018c213048d00be0f88228803300c40f184bb00a6046c26284c3020a056c036801902ca065c6fd803b2abe14b401783f1203e10b481086a702fe10bc43388651e0a1efc3fd8179050e02840d88ff480330e4c00c8d531d624c6c04c401980764e9c50e955f003202dc04c898b014d01b60578dfd007600e6aaf8098806313cc25d805300da046c25f84c3020a12f40ad83cf01f6094c03880af20363c1c50e922d202a40ac01885a3030a1ffc40487fb0f160a1c0bd80391fed01c60ad80fb079e057407380d11ce235c46b78f051ae62874781940f00e232e4645813d079901c62098475082e1f4c3d89487001a2c3a036c4f31f6a056c07383cf01f63bdc0368aff019e4b3407e8d1080db106c20e8fb1089e3eda029c12500a601ae50e803f243a08b4099405380a601ac08980f3204e019c8f691f31ee63b9c22a80c31e6101ae0a48fb1022e3dc401d91f3243a019c0328f4320263fcc2ee80b90e95011e1178c16808b05341c1812a803b0074835403983623f9a006d469001a00e4168823e8073000c244800d0c2a00e402282cb0175011601c86150006003402182d1125d00e62dd8154802b000c111400d8c2a000c2448223244a00343a0919b130e17b41c88722801b0b649ed82d7080618540218003002a160c106800d02a9005624480030446185401c8861070a005201cc0030912100c01c80d721ce02f410182d701f6010c0718107057a088c29786150d36008403e81bb02aa3cfc8bd81e1008a01ac2798047031e476c054804e80d701ac9dc905280d71ef43df87fb10ce097c0bf80cb1ea9011e08281572dc62b52022c0c301a23d1c7a880dd1e6500e600182230c2a544422f838529a9009600e906b04ba411200ec25b0272414a002c24500070854001873702b2009410b801d000a00e4023808d042e0854002815900061cdc00e8039008a3b32023c02500061cdc82b801d042e000c39b8159042a001401c806b00061cdc0ac9080808b085403c403980ce0a22012c1590006085439b801d004a0a340a34025814a1b0a00ec15900061cd439b8215042e00743a681f10222009401c80a325ee16f48a98047008a0b4446385a0808f4bdc003800b0b7a) (q (ReplayFast.packedGroup 6 0x132008c01115de014c0198ade802300f4ada80308017074c0cf8347281e02fc001815b02ba186cafa90ed043a1a3c34a819300de031400c800b002201b402e8c2b2b6a2af2008d40f0202004400f87cd02e22b4a00fc74915c631c42a1801e80231d24a0781010a7e0084013833500222004572402780c256d456740218f9a05c411d80688017067c002940f0202002c0388021002605c456e40218e922bb463d8541003f0cd40084019a95a03e2009c0930a8208ec19896e305860192005c19f000a00846604009914a002a000c15d0076000400380270006088c009809102a2054c00b922129e2003400482070032184c04a81b90c16007c014896904b1005e03c8003044602440098007004e3b3410380190c26025402240098026054c0018223012200240038027029a53c443d800d040e443c00c80170e4200a2006c02b20f90026003815b1bd20d2c53b802f00260c0c46380428003000c0ad815d033e00246f480b1002a021c03980ab0002117c1ca93d12922580c0274001912205440004009833e000c006839100720544004400d82b60574020808f0156067c002807700ce00340258015009a4f7c3d887bb114a228c96890a500c21b54044808280ef067c002803d002a330a033c19f000a019c5ef94fb11521ecc00a8005198216246654067ab6a00545ea94fb11521ecc84f90ad0e2657049d090a501ce022c1ac8c2a80830574055819f000a023411d822f0082020403b85570f9a040c02e814500cd02360ad815d0476023203dc23b00990076316801d00b900c6029807b065a20ca00ed439031603e200cc007000600748948030801b003400c4091801a07fa047c00d0351023600680c6810700340784081801a079a03fc00d050100e6006803880fb00344e6407b801a32a203bc00d12ad01d60068d4a80d700343344069801a1652033c00d179901960068ca680c3003463c405f801a2c3a02ec00d043d016e0068b6e80b300345af4057801a2baa02ac00d1645014e0068b24809b00340ca404b801a3372024c00d0485011e31b82ae8087000c003914502990106006823b008d00f6006869e806b036c01a402f886a184c37a802e806b00d4120904c803b007403d403b801a275201cc19f0c4d00de00680cc8063000c3a0402f80061d0a008c30b041d00360468003001a001c30b801300221d048948024805b02b40ac8f2701b600c2015cf97024640ba000c09b00020392010c1b304a1006e571830b04a632e4adf87bb1146201401080ab013a1b5400d811080432b8c0fd81f10036044487186d505d6036463882d1145d006e3168ae301d6008400d86d515c60c2c0028cb903f6027406c80ab18e2060491c40218dce3302005c19f0015006e021824b064e2732008c0070006448c172874280170b7ca6140078006006c003800b0136038401f807f00c60042005c0030036001c005801d80d60092005c0030036001c23581cc800f007400d800700420b4400181db122e002ca7f801280430074003821113ad001e001802d03c6006c0158021003a00bc220842d13c608f400580072cb900be00e802d0056006c001828f004100b6001801b0056008400e89d68057007400d8003143a019c02591ed23a60b6405b85fd015600144bb8149005a095a00ec01d0056019c8f6801102a2013a015c003003a00e2014c14f00fd007600e91290025007600e801b00061ce410882e50006050a00ec01b00061ce4108845308aa084c16b82d9037602040da816f040e00742c8874d0562004a00ec1f913a9006e00d81c10006088c03c8027002609dc03b401b8382000c01c4019860a01d2000c019001223a400980190036422c83585cf00020174082801d03623fb40d08298803b422c2e7801300be403200dc001023a000400c80090036006400e805511d1007600c8013000206d400e84c3020a1ab480185ff050d0076009802f01c5006e83784c304c6023c08e804123ca40d200cc0130306004c1eb801b003241f40598249079e00a200cc01b0166007400983d70002047481780d11e1a050408e8019079e069c015401b80260f5c1ee8001006e00ec124801a8077060c0094037837606d400983d307ae000401d8117003a00dc8268f97200e3f9c02d8a19094e13cc843826323c900de0dd81b500260f4c01d803d006e01240688f008093000402d80d1248e4ef4770845f1e5900f600980011ffa3f8c356805b0ba216940c388650ff646bc901905b08be3d2a01bc1bb036a000401d8117007a3dbc7ec81410d5a00dc02480cb1e81012622f958f202210440ce403d8376004c1eb807d00760074000805b007a3cfc9de845f1fe100f6000805b022e00dc2e886ad248e286447684f30822098c8b583cf1e6900ee00983d307ba0f5c83e9053211606d40dd900d1fda1ab406885d1248e00dc79388ed1eae104405a402981a23c9a00ec3910025006e8408041079e0122009c0290022004c00d8001003a06ec01d8159004a114c03391ed008200f479381171de901064648f9c807b00f495687bf10ce010482d8173211d01062e586a5092500f67f181731fd900ee01d891702b2009200ec0290022004c00d8001007a00ec48b8069023a056400e403d802200040ac810b023a020a014c01102b2006c0e08029000200f40854029803607040df803b0022) (ReplayFast.packedGroup 3 0xd4c00e8944800b0054000815b02ba002c002823503de531c11d87b3006e1fcc6a2813b00b100160ad815d00020054004800b024e003c11c80570f0a0014025400f824e02b402d801f000b00b4002400b80f601f2004d0e9017e056c0ae819f000a002c004804d047601346608b6715c6003c9f34009833e001403580ad024e00440048019003e016c3c28056803f01ac0238f2a80332dc402586371e5500260cf8005001208ec02440098662049c0cf8005000608d429f823b03de04fc01b80090f610046093806b015a01fc795400b833e0014874815b02ba002c0088ce1047601d2008c19f000a57d4874801100a2))) (q (ReplayFast.packedGroup 2 0x5c0319145244243b4014803f001a43d404b8024801f0d5c01a8022801701e4a07810121d202fc0ad800b0476014c198800f0fea1eac008812d01b6017a008c2c3143601a2007c35300ba286c07e80690c7e0152005c1d321d20d1c05f94c704761ecc3dd87f3114643bc752868f0d2a00c404283310026) (q (ReplayFast.packedGroup 1 0x540028007009a08ec003815b02ba000c07e801b1855000e0048347281e02fc0014007801202441a3940f017e0574005800f0007074c04880070006) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36250 : (runProg 6 (evenMask 217) (s36250,get4 s36250 0) p36250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [12] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h79 h80 h84 h103 h106 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s36250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,Z7601,(R u1 Z3 1)⟩,⟨Z1148,(R Z4563 u106 106),Z1148,Z1148⟩,⟨(R u45 Z1880 45),(R Z5568 u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6512,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z218,Z3842,(R (R Z7807 u64 64) u128 128),Z218⟩,⟨Z1356,Z4716,Z1356,Z1356⟩,⟨(R u103 Z2057 103),(R Z5665 u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2818,Z6750,Z2818,Z2818⟩⟩,⟨⟨Z512,Z4322,Z512,Z512⟩,⟨(R u29 Z1501 29),Z5159,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u12 Z2260 12),Z5781,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3016,(R (R Z6970 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨(R u84 Z922 84),Z4447,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1761,Z5472,Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z6080,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,Z7250,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,Z7700,(R u65 Z32 65)⟩,⟨(R Z1197 u88 88),(R Z4594 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1945,Z5593,Z1945,Z1945⟩,⟨(R u113 Z2708 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨Z1393,Z5100,Z1393,Z1393⟩,⟨(R Z2133 u106 106),Z5698,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u24 Z2844 24),Z6799,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u12 Z580 12),Z4352,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1532 93),Z5186,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2314 109),Z5812,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3045,(R (R Z7015 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z969 84),Z4474,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1818,Z5499,Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z6164,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R (R Z7289 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z7735,(R u65 Z66 65)⟩,⟨(R u29 Z1267 29),(R Z4652 u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1969,Z5613,Z1969,Z1969⟩,⟨Z2757,Z6624,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z354 8),Z4142,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u12 Z1416 12),Z5118,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2197,Z5723,Z2197,Z2197⟩,⟨(R (R Z2891 u88 88) u128 128),Z6848,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4380,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1590 93),Z5432,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2338 45),Z5859,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7106 u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u84 Z1035 84),Z4512,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1834,Z5521,Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6252,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3491,Z7363,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,Z7771,(R u65 Z115 65)⟩,⟨Z1330,Z4686,Z1330,Z1330⟩,⟨(R (R u103 Z2024 103) u111 111),Z5641,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2780,Z6692,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),Z5138,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2235,Z5752,Z2235,Z2235⟩,⟨Z2965,(R (R Z6900 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4418,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5452,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6004,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3205 u128 128),Z7182,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1095,Z4535,Z1095,Z1095⟩,⟨Z1856,Z5541,Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3578,(R (R Z7521 u64 64) u128 128),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7612,(R u65 Z20 65)⟩,⟨(R u24 Z1154 24),Z4568,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1906 109),Z5573,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2662 124),Z6528,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z244 u77 77),Z3853,(R (R Z7817 u64 64) u128 128),(R Z244 u77 77)⟩,⟨Z1360,Z4731,Z1360,Z1360⟩,⟨(R u103 Z2062 103),Z5670,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2822,Z6756,Z2822,Z2822⟩⟩,⟨⟨(R u79 Z551 79),Z4328,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1505 29),Z5164,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u124 Z2285 124),Z5788,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3023 u60 60),Z6986,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z926,Z4454,Z926,Z926⟩,⟨(R Z1786 u39 39),Z5477,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2511 113),Z6108,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,Z7257,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,Z7705,(R u1 Z38 1)⟩,⟨(R u24 Z1203 24),Z4600,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1949,Z5598,Z1949,Z1949⟩,⟨(R u113 Z2720 113),Z6573,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3882,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1400,Z5104,Z1400,Z1400⟩,⟨Z2151,Z5704,Z2151,Z2151⟩,⟨(R u24 Z2853 24),Z6829,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4362,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1536 93),Z5418,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2323 109),(R Z5839 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3082 124),(R (R Z7026 u64 64) u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z980,(R Z4486 u106 106),Z980,Z980⟩,⟨Z1822,Z5505,Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6184,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3433,(R (R Z7319 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7742,(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),(R Z4659 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z5619,Z1974,Z1974⟩,⟨Z2768,Z6640,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z360 8),Z4147,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u84 Z1441 84),Z5123,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2210,(R Z5734 u106 106),Z2210,Z2210⟩,⟨(R u113 Z2921 113),Z6856,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z712 80),Z4386,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1594 93),Z5437,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2359 109),Z5868,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7130,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z1039 84),Z4517,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1838,Z5526,Z1838,Z1838⟩,⟨Z2575,Z6264,Z2575,Z2575⟩,⟨Z3498,Z7371,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3797,Z7778,(R u65 Z125 65)⟩,⟨Z1341,Z4692,Z1341,Z1341⟩,⟨(R (R u103 Z2029 103) u111 111),Z5648,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2784,(R (R Z6708 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z463 12),Z4175,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u93 Z1484 93),Z5143,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2240 u111 111),Z5759,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z2970 u60 60),Z6907,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4424,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R Z5457 u106 106),Z1723,Z1723⟩,⟨(R u80 Z2474 80),Z6031,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3209,Z7216,Z3209,Z3209⟩⟩,⟨⟨(R u24 Z1111 24),Z4539,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1861,Z5546,Z1861,Z1861⟩,⟨(R u113 Z2613 113),Z6420,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3595,Z7546,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R (R Z7629 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1161,Z4575,Z1161,Z1161⟩,⟨Z1924,Z5579,Z1924,Z1924⟩,⟨(R u124 Z2668 124),Z6537,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z261 8),Z3861,(R (R Z7831 u64 64) u128 128),(R u8 Z261 8)⟩,⟨Z1370,Z5090,Z1370,Z1370⟩,⟨Z2070,Z5676,Z2070,Z2070⟩,⟨(R u103 Z2830 103),Z6765,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z562 u76 76),Z4334,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1509 29),(R Z5176 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2299 45),(R Z5800 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3029 124),Z6994,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z934,Z4464,Z934,Z934⟩,⟨(R u103 Z1796 103),(R Z5489 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2515 113),Z6132,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3335,Z7265,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R (R Z7717 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u24 Z1210 24),Z4607,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1960,Z5603,Z1960,Z1960⟩,⟨Z2743,Z6592,Z2743,Z2743⟩⟩,⟨⟨(R Z299 u72 72),Z4131,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1407,Z5109,Z1407,Z1407⟩,⟨Z2158,Z5712,Z2158,Z2158⟩,⟨Z2867,Z6837,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4368,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),Z5422,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),(R Z5845 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3092 124),Z7042,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u84 Z1018 84),Z4495,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1826,Z5511,Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z6196,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3451,Z7343,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,Z7749,(R u1 Z91 1)⟩,⟨Z1304,(R Z4668 u106 106),Z1304,Z1304⟩,⟨(R u103 Z2007 103),Z5624,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2772,Z6656,Z2772,Z2772⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4152,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5128,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2218,Z5739,Z2218,Z2218⟩,⟨(R u113 Z2934 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4402,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5442,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2381 u106 106),Z5980,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7145,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4525 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,Z5531,Z1846,Z1846⟩,⟨(R u49 Z2579 49),Z6280,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3506,(R (R Z7391 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R (R Z7790 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1347,Z4702,Z1347,Z1347⟩,⟨Z2044,Z5654,Z2044,Z2044⟩,⟨Z2796,Z6720,Z2796,Z2796⟩⟩,⟨⟨Z478,Z4184,Z478,Z478⟩,⟨(R u93 Z1489 93),Z5148,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2244,(R Z5770 u106 106),Z2244,Z2244⟩,⟨(R u124 Z2983 124),Z6911,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4430,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5462,Z1735,Z1735⟩,⟨(R u49 Z2490 49),Z6059,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3234 u64 64),Z7238,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1140,Z4547,Z1140,Z1140⟩,⟨Z1865,(R Z5552 u106 106),Z1865,Z1865⟩,⟨(R u113 Z2617 113),Z6436,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3614,(R (R Z7563 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3668,(R (R Z7696 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1191,Z4584,Z1191,Z1191⟩,⟨Z1936,Z5586,Z1936,Z1936⟩,⟨(R u84 Z2673 84),Z6548,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z281,Z3874,Z281,Z281⟩,⟨Z1383,(R Z5095 u106 106),Z1383,Z1383⟩,⟨(R u45 Z2084 45),(R Z5689 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,Z6771,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z573 12),(R Z4344 u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1528 93),Z5181,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2303 45),Z5806,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3033 124),(R (R Z7008 u64 64) u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4469,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1808 103),Z5494,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2519 113),Z6148,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3361,Z7272,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R (R Z7729 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4619,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1965,Z5608,Z1965,Z1965⟩,⟨Z2751,Z6608,Z2751,Z2751⟩⟩,⟨⟨(R u103 Z342 103),Z4136,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1411,Z5114,Z1411,Z1411⟩,⟨Z2162,(R Z5718 u106 106),Z2162,Z2162⟩,⟨(R Z2887 u128 128),Z6841,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4373,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1580 93),Z5427,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),(R Z5852 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7061,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u84 Z1025 84),Z4506,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1830,Z5516,Z1830,Z1830⟩,⟨(R u113 Z2552 113),Z6212,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,(R (R Z7352 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R (R Z7762 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1323,Z4675,Z1323,Z1323⟩,⟨(R u103 Z2015 103),(R Z5636 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2776,(R (R Z6672 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z429,(R Z4163 u106 106),Z429,Z429⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5133,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2225,Z5745,Z2225,Z2225⟩,⟨Z2953,(R (R Z6882 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4406,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5447 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z5993,Z2435,Z2435⟩,⟨(R Z3180 u64 64),(R (R Z7162 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),Z4530,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,Z5536,Z1852,Z1852⟩,⟨(R u49 Z2589 49),Z6360,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3569,(R (R Z7500 u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3823,Z7798,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1352,Z4707,Z1352,Z1352⟩,⟨(R u8 Z2048 8),Z5659,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2813 u39 39),Z6740,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4314,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1495 93),Z5153,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u12 Z2251 12),Z5775,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2997 u106 106),Z6924,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4442 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1751,Z5467,Z1751,Z1751⟩,⟨(R u49 Z2500 49),Z6065,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3259 u128 128),Z7245,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z1144 u88 88),Z4552,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1869,Z5557,Z1869,Z1869⟩,⟨(R (R Z2650 u20 20) u60 60),Z6496,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3618,Z7584,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R (R Z7604 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u24 Z1149 24),(R Z4564 u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1894 u39 39),(R Z5570 u106 106),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 Z2659 124),Z6516,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R (R Z7811 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1357,Z4719,Z1357,Z1357⟩,⟨(R u103 Z2058 103),Z5666,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2819 103),Z6751,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z515 12),Z4324,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1502 29),Z5160,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2273,Z5782,Z2273,Z2273⟩,⟨Z3017,Z6982,Z3017,Z3017⟩⟩,⟨⟨(R u84 Z923 84),Z4450,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1762 u106 106),(R Z5474 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2508 113),Z6084,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,Z7251,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,Z7701,(R u65 Z34 65)⟩,⟨(R Z1198 u88 88),(R Z4595 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1946,Z5594,Z1946,Z1946⟩,⟨(R u113 Z2713 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨Z1394,Z5101,Z1394,Z1394⟩,⟨Z2144,Z5700,Z2144,Z2144⟩,⟨Z2846,(R (R Z6805 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z581 12),Z4353,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1533 93),Z5188,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2315 109),Z5813,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,Z7016,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z970 84),Z4475,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1819,Z5501,Z1819,Z1819⟩,⟨(R u49 Z2525 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3401,(R (R Z7291 u64 64) u128 128),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,Z7736,(R u65 Z67 65)⟩,⟨Z1278,(R Z4654 u106 106),Z1278,Z1278⟩,⟨Z1971,Z5615,Z1971,Z1971⟩,⟨Z2762,(R (R Z6628 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4143,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u12 Z1419 12),(R Z5120 u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2198,Z5724,Z2198,Z2198⟩,⟨(R (R Z2892 u88 88) u128 128),Z6849,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z709 80),Z4381,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5433,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2339 45),Z5862,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7118,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4514,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1835,Z5522,Z1835,Z1835⟩,⟨(R u113 Z2557 113),Z6253,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3493,Z7366,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R (R Z7775 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1335,Z4687,Z1335,Z1335⟩,⟨(R (R u103 Z2025 103) u111 111),Z5643,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2781,Z6696,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z447 65),Z4171,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1475 29),Z5139,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2236 u111 111),(R Z5754 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2966,Z6903,Z2966,Z2966⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4419,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5453,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6008,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3206 u128 128),Z7185,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u24 Z1096 24),Z4536,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1857,Z5542,Z1857,Z1857⟩,⟨(R u113 Z2604 113),Z6408,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3589,(R (R Z7530 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7614,(R u65 Z21 65)⟩,⟨(R u24 Z1155 24),Z4571,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5575,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6532 u64 64) u128 128),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z247,Z3854,(R (R Z7822 u64 64) u128 128),Z247⟩,⟨Z1362,Z4732,Z1362,Z1362⟩,⟨(R u103 Z2064 103),(R Z5673 u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2823 103),Z6758,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u79 Z555 79),Z4330,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1506 29),(R Z5172 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5796 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3024 u60 60),Z6987,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z927,Z4455,Z927,Z927⟩,⟨(R Z1788 u39 39),Z5479,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2512 113),Z6120,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,Z7258,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,Z7706,(R u1 Z39 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4602,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1950,Z5599,Z1950,Z1950⟩,⟨Z2731,Z6576,Z2731,Z2731⟩⟩,⟨⟨(R Z296 u72 72),Z3883,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1402,Z5105,Z1402,Z1402⟩,⟨Z2153,Z5708,Z2153,Z2153⟩,⟨(R u24 Z2856 24),Z6830,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4363,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1553,Z5419,Z1553,Z1553⟩,⟨(R u109 Z2325 109),(R Z5841 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3086 124),(R (R Z7030 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z981,(R Z4487 u106 106),Z981,Z981⟩,⟨Z1823,Z5508,Z1823,Z1823⟩,⟨(R u49 Z2529 49),Z6191,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,Z7323,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,Z7743,(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),(R Z4660 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z5620,Z1975,Z1975⟩,⟨Z2769,Z6648,Z2769,Z2769⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4148,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u124 Z1443 124),Z5125,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2211,(R Z5736 u106 106),Z2211,Z2211⟩,⟨(R u113 Z2927 113),Z6857,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z713 80),Z4388,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5438,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2363 109),Z5871,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7136 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z4518,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1840,Z5527,Z1840,Z1840⟩,⟨(R u49 Z2576 49),Z6268,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3500,(R (R Z7376 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R (R Z7781 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1342,Z4694,Z1342,Z1342⟩,⟨Z2030,Z5649,Z2030,Z2030⟩,⟨Z2785,(R (R Z6712 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z471 12),Z4176,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1485 93),Z5144,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2241 u111 111),Z5760,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z2973 124),Z6908,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4426,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1724,Z5458,Z1724,Z1724⟩,⟨(R u80 Z2476 80),Z6040,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3211,Z7217,Z3211,Z3211⟩⟩,⟨⟨Z1114,Z4540,Z1114,Z1114⟩,⟨Z1862,Z5547,Z1862,Z1862⟩,⟨(R u113 Z2614 113),Z6424,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3596,Z7548,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,Z7688,(R u65 Z25 65)⟩,⟨Z1167,Z4576,Z1167,Z1167⟩,⟨Z1925,Z5580,Z1925,Z1925⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6540,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u8 Z262 8),Z3866,(R (R Z7836 u64 64) u128 128),(R u8 Z262 8)⟩,⟨Z1374,Z5091,Z1374,Z1374⟩,⟨Z2073,Z5678,Z2073,Z2073⟩,⟨Z2831,Z6766,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z567 12),Z4336,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1510 29),(R Z5177 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2300 45),(R Z5801 u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3030 124),(R (R Z7000 u64 64) u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z936,Z4466,Z936,Z936⟩,⟨(R u103 Z1797 103),(R Z5490 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2516 113),Z6136,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3337,Z7266,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,Z7718,(R u1 Z43 1)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4608,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1962,Z5604,Z1962,Z1962⟩,⟨Z2748,(R (R Z6597 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z300,Z4132,Z300,Z300⟩,⟨Z1408,Z5110,Z1408,Z1408⟩,⟨Z2159,Z5713,Z2159,Z2159⟩,⟨Z2869,(R (R Z6838 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4369,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1564 29),(R Z5424 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),(R Z5846 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3093 124),Z7045,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u84 Z1019 84),Z4498,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1827,Z5512,Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z6200,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3452,Z7344,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R (R Z7753 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1307,(R Z4670 u106 106),Z1307,Z1307⟩,⟨(R u103 Z2009 103),(R Z5632 u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2773,Z6660,Z2773,Z2773⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4155,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u84 Z1450 84),Z5129,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2219,Z5741,Z2219,Z2219⟩,⟨Z2942,(R (R Z6873 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4403,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u80 Z1638 80),Z5443,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2383 45),Z5988,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7151 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4526 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z5532,Z1848,Z1848⟩,⟨(R u49 Z2586 49),Z6284,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3559,(R (R Z7396 u64 64) u128 128),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R (R Z7793 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1348,Z4703,Z1348,Z1348⟩,⟨(R u8 Z2045 8),(R Z5656 u106 106),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2802,Z6723,Z2802,Z2802⟩⟩,⟨⟨Z491,Z4187,Z491,Z491⟩,⟨(R u93 Z1490 93),(R Z5150 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2246 12),(R Z5772 u106 106),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 Z2985 124),Z6912,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z883,Z4433,Z883,Z883⟩,⟨Z1736,Z5463,Z1736,Z1736⟩,⟨(R u49 Z2496 49),Z6060,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3235 u64 64),Z7240,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1141,Z4548,Z1141,Z1141⟩,⟨Z1866,Z5553,Z1866,Z1866⟩,⟨Z2626,Z6440,Z2626,Z2626⟩,⟨Z3615,Z7578,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3672,Z7697,(R u65 Z29 65)⟩,⟨Z1193,Z4587,Z1193,Z1193⟩,⟨Z1937,Z5587,Z1937,Z1937⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6556,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z282,Z3875,Z282,Z282⟩,⟨Z1384,Z5096,Z1384,Z1384⟩,⟨(R u109 Z2121 109),Z5694,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,Z6773,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z574 12),Z4347,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1529 93),Z5182,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2306 45),Z5807,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3034 124),Z7009,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4470,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1809 103),Z5495,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2521 113),Z6152,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3368,(R (R Z7277 u64 64) u128 128),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R (R Z7731 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4620,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1966,(R Z5610 u106 106),Z1966,Z1966⟩,⟨Z2752,Z6612,Z2752,Z2752⟩⟩,⟨⟨(R u79 Z343 79),Z4138,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1412,Z5115,Z1412,Z1412⟩,⟨Z2189,Z5719,Z2189,Z2189⟩,⟨(R (R Z2888 u88 88) u128 128),Z6842,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4374,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1581 93),Z5429,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2335 45),Z5853,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7067 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u84 Z1029 84),Z4507,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1831,Z5517,Z1831,Z1831⟩,⟨(R u113 Z2553 113),Z6224,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,Z7354,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,(R (R Z7765 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1327,Z4676,Z1327,Z1327⟩,⟨(R u103 Z2016 103),(R Z5637 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2777,Z6676,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),(R Z4164 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z5134,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,Z5746,Z2229,Z2229⟩,⟨Z2956,Z6893,Z2956,Z2956⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4408,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5448,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2456 u64 64),Z5996,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3181 u64 64),Z7177,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4531,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,Z5537,Z1853,Z1853⟩,⟨(R u49 Z2590 49),Z6377,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3572,Z7513,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3825,Z7799,(R u84 Z177 84)⟩,⟨Z1353,Z4708,Z1353,Z1353⟩,⟨(R u8 Z2049 8),Z5661,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2815,Z6741,Z2815,Z2815⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4316,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1497 93),Z5155,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2253,Z5777,Z2253,Z2253⟩,⟨Z2999,(R (R Z6931 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z907 u20 20),(R Z4443 u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1757,Z5468,Z1757,Z1757⟩,⟨(R u49 Z2502 49),Z6068,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7247 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R Z1145 u88 88),Z4555,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1870,Z5558,Z1870,Z1870⟩,⟨(R Z2651 u20 20),Z6500,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3619,(R (R Z7587 u64 64) u128 128),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3637,Z7605,(R u1 Z18 1)⟩,⟨(R u24 Z1151 24),Z4566,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5571 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2660,Z6520,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z226 65),Z3845,(R (R Z7814 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1358,Z4720,Z1358,Z1358⟩,⟨(R u103 Z2059 103),Z5667,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2820,Z6754,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z522 12),Z4326,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1503 29),Z5161,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u124 Z2274 124),Z5784,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3018,Z6983,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z924 84),Z4451,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1763 u106 106),Z5475,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2509 113),Z6092,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,Z7255,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z7703,Z35⟩,⟨(R Z1199 u88 88),(R Z4596 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1947,Z5596,Z1947,Z1947⟩,⟨(R u113 Z2714 113),Z6569,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z293,Z3880,Z293,Z293⟩,⟨Z1395,Z5102,Z1395,Z1395⟩,⟨Z2147,Z5701,Z2147,Z2147⟩,⟨(R u24 Z2847 24),Z6809,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u12 Z585 12),Z4354,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1534 93),Z5189,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2316 109),Z5816,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3080 124),Z7017,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u84 Z971 84),Z4476,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1820,Z5502,Z1820,Z1820⟩,⟨(R u49 Z2526 49),Z6172,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3403,Z7309,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R (R Z7740 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),(R Z4655 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,Z5616,Z1972,Z1972⟩,⟨Z2763,Z6632,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z357 8),Z4144,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u12 Z1425 12),Z5121,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2199,(R Z5732 u106 106),Z2199,Z2199⟩,⟨Z2893,Z6850,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z710 80),Z4382,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1592 93),Z5434,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2357 109),Z5864,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3105,(R (R Z7127 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4515,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1836,Z5523,Z1836,Z1836⟩,⟨(R u113 Z2558 113),Z6256,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3495,(R (R Z7369 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,Z7776,(R u65 Z117 65)⟩,⟨Z1336,Z4688,Z1336,Z1336⟩,⟨(R (R u103 Z2027 103) u111 111),Z5645,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2782,(R (R Z6700 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R Z455 u77 77),Z4172,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1476 29),(R Z5141 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2237 u111 111),Z5756,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z2967 u60 60),Z6904,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4420,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5454,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6025 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3207 u128 128),(R (R Z7187 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u24 Z1107 24),Z4537,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1859,(R Z5544 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2605 113),Z6412,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3591,(R (R Z7538 u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R (R Z7617 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u24 Z1158 24),Z4572,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5576,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u84 Z2664 84),Z6533,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u8 Z249 8),Z3855,(R (R Z7826 u64 64) u128 128),(R u8 Z249 8)⟩,⟨Z1368,Z5088,Z1368,Z1368⟩,⟨Z2067,Z5674,Z2067,Z2067⟩,⟨(R u103 Z2827 103),Z6762,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u79 Z556 79),Z4332,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1507 29),(R Z5173 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2297 45),(R Z5797 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3026 124),(R (R Z6991 u64 64) u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z928,Z4462,Z928,Z928⟩,⟨Z1789,Z5480,Z1789,Z1789⟩,⟨(R u113 Z2513 113),Z6128,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3331,Z7259,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,Z7709,(R u1 Z40 1)⟩,⟨(R u24 Z1205 24),Z4603,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1956,(R Z5601 u106 106),Z1956,Z1956⟩,⟨Z2734,Z6580,Z2734,Z2734⟩⟩,⟨⟨(R Z297 u72 72),Z3885,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1403,Z5106,Z1403,Z1403⟩,⟨Z2156,(R Z5710 u106 106),Z2156,Z2156⟩,⟨(R u24 Z2859 24),Z6831,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4364,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1554 29),Z5420,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z5842 u106 106),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R u124 Z3087 124),(R (R Z7033 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z988,(R Z4488 u106 106),Z988,Z988⟩,⟨Z1824,Z5509,Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6192,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3437,Z7328,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R (R Z7747 u64 64) u128 128),Z88⟩,⟨(R u93 Z1293 93),(R Z4666 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,Z5621,Z1976,Z1976⟩,⟨Z2770,(R (R Z6651 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4150,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u84 Z1444 84),Z5126,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2212,(R Z5737 u106 106),Z2212,Z2212⟩,⟨(R u113 Z2928 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z715,(R Z4396 u106 106),Z715,Z715⟩,⟨Z1606,Z5439,Z1606,Z1606⟩,⟨(R u109 Z2364 109),Z5902,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7138,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z4519,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1844,Z5528,Z1844,Z1844⟩,⟨(R u49 Z2577 49),Z6272,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3503,(R (R Z7382 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3808,Z7782,(R u65 Z127 65)⟩,⟨Z1343,Z4695,Z1343,Z1343⟩,⟨Z2041,Z5652,Z2041,Z2041⟩,⟨Z2786,Z6713,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z472 12),Z4182,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1486 93),Z5146,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2242,(R Z5768 u106 106),Z2242,Z2242⟩,⟨(R u124 Z2976 124),Z6909,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4427,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1730,Z5459,Z1730,Z1730⟩,⟨(R u80 Z2479 80),Z6052,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3232 u64 64),Z7219,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1128,Z4545,Z1128,Z1128⟩,⟨Z1863,Z5549,Z1863,Z1863⟩,⟨(R u113 Z2615 113),Z6428,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3602,(R (R Z7551 u64 64) u128 128),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,Z7689,(R u65 Z26 65)⟩,⟨Z1186,Z4582,Z1186,Z1186⟩,⟨Z1931,Z5582,Z1931,Z1931⟩,⟨(R u124 Z2671 124),Z6541,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u8 Z263 8),Z3868,(R (R Z7841 u64 64) u128 128),(R u8 Z263 8)⟩,⟨Z1380,Z5092,Z1380,Z1380⟩,⟨(R Z2082 u72 72),Z5679,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2832 103),Z6769,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4342 u106 106),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1526,Z5178,Z1526,Z1526⟩,⟨(R u45 Z2301 45),Z5803,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3031 124),Z7001,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z957 u20 20),Z4467,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1798 103),(R Z5492 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2517 113),Z6140,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,Z7269,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R (R Z7722 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4615,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1963,Z5606,Z1963,Z1963⟩,⟨Z2749,(R (R Z6600 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u79 Z340 79),Z4134,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1409,Z5111,Z1409,Z1409⟩,⟨Z2160,Z5715,Z2160,Z2160⟩,⟨Z2872,Z6839,Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4370,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1566 29),Z5425,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2332 45),(R Z5848 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3094 124),(R (R Z7052 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u84 Z1023 84),Z4499,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1828,(R Z5514 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z6204,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3454,Z7345,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,Z7754,(R u1 Z99 1)⟩,⟨Z1321,(R Z4671 u106 106),Z1321,Z1321⟩,⟨(R u103 Z2010 103),(R Z5633 u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2774,Z6664,Z2774,Z2774⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4156,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u124 Z1452 124),(R Z5131 u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2223,Z5742,Z2223,Z2223⟩,⟨Z2946,(R (R Z6877 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4404,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5444,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2385 45),Z5989,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3158,Z7152,Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4527 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1849,Z5533,Z1849,Z1849⟩,⟨(R u49 Z2587 49),Z6288,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3564,Z7490,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3818,(R (R Z7795 u64 64) u128 128),Z141⟩,⟨Z1349,Z4704,Z1349,Z1349⟩,⟨(R u8 Z2046 8),Z5657,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2805,Z6724,Z2805,Z2805⟩⟩,⟨⟨Z502,Z4188,Z502,Z502⟩,⟨(R u93 Z1492 93),Z5151,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2247,(R Z5773 u106 106),Z2247,Z2247⟩,⟨(R u124 Z2987 124),(R (R Z6916 u64 64) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z904 u20 20),Z4434,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1737,Z5464,Z1737,Z1737⟩,⟨(R u49 Z2497 49),Z6061,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3237,Z7241,Z3237,Z3237⟩⟩,⟨⟨(R Z1142 u88 88),Z4550,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1867,Z5554,Z1867,Z1867⟩,⟨Z2628,Z6444,Z2628,Z2628⟩,⟨Z3616,Z7579,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3674,Z7698,(R u65 Z30 65)⟩,⟨(R Z1195 u88 88),Z4588,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1940,Z5589,Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z6560,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z283,Z3876,Z283,Z283⟩,⟨Z1385,Z5097,Z1385,Z1385⟩,⟨(R u109 Z2122 109),Z5696,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,(R (R Z6778 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z575 12),Z4350,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1530 93),Z5183,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2310 45),Z5809,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3035 124),Z7010,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u84 Z967 84),Z4471,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1811,Z5497,Z1811,Z1811⟩,⟨Z2522,Z6156,Z2522,Z2522⟩,⟨Z3393,(R (R Z7282 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,Z7733,(R u65 Z64 65)⟩,⟨Z1254,(R Z4650 u106 106),Z1254,Z1254⟩,⟨Z1967,Z5611,Z1967,Z1967⟩,⟨Z2754,Z6616,Z2754,Z2754⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4139,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1413,Z5116,Z1413,Z1413⟩,⟨Z2193,Z5720,Z2193,Z2193⟩,⟨(R Z2889 u88 88),Z6845,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z694 u16 16),Z4378,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5430,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2336 45),Z5855,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7084,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u84 Z1030 84),Z4508,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1832,Z5519,Z1832,Z1832⟩,⟨(R u113 Z2554 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3488,Z7356,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,Z7769,(R u1 Z103 1)⟩,⟨Z1328,Z4679,Z1328,Z1328⟩,⟨(R u103 Z2019 103),Z5638,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2778,Z6680,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z4166,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1471 29),Z5136,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2230,Z5748,Z2230,Z2230⟩,⟨Z2963,Z6894,Z2963,Z2963⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4414,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5449,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2457 u16 16),Z6000,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3182 u64 64),Z7178,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u93 Z1088 93),Z4532,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1854,Z5538,Z1854,Z1854⟩,⟨(R u49 Z2591 49),Z6380,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3574,Z7515,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3829,(R (R Z7802 u64 64) u128 128),(R u84 Z183 84)⟩,⟨Z1354,Z4714,Z1354,Z1354⟩,⟨(R u8 Z2050 8),Z5662,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u103 Z2816 103),(R (R Z6747 u64 64) u128 128),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4318,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5156,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u12 Z2255 12),Z5778,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3011,Z6953,Z3011,Z3011⟩⟩,⟨⟨(R u84 Z920 84),(R Z4444 u106 106),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1759 u106 106),Z5469,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2505 49),Z6072,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3261 u111 111) u128 128),Z7248,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z1146,Z4556,Z1146,Z1146⟩,⟨Z1871,(R Z5566 u106 106),Z1871,Z1871⟩,⟨(R (R Z2652 u20 20) u60 60),Z6504,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3620,(R (R Z7596 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R (R Z7611 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u24 Z1153 24),Z4567,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u109 Z1905 109),Z5572,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2661 84),Z6524,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R (R Z7816 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1359,Z4730,Z1359,Z1359⟩,⟨(R u103 Z2061 103),Z5668,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2821 103),Z6755,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u79 Z550 79),Z4327,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1504 29),Z5163,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u124 Z2276 124),Z5785,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3022 u60 60),Z6984,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u84 Z925 84),Z4452,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1765,Z5476,Z1765,Z1765⟩,⟨(R u113 Z2510 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,(R (R Z7256 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R (R Z7704 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1200,Z4599,Z1200,Z1200⟩,⟨Z1948,Z5597,Z1948,Z1948⟩,⟨(R u113 Z2719 113),Z6572,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3881,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1396,Z5103,Z1396,Z1396⟩,⟨Z2150,Z5703,Z2150,Z2150⟩,⟨Z2852,(R (R Z6817 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4356,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1535 93),Z5192,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2322 109),(R Z5838 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3081 124),(R (R Z7021 u64 64) u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z979,Z4480,Z979,Z979⟩,⟨Z1821,Z5504,Z1821,Z1821⟩,⟨(R u49 Z2527 49),Z6180,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3432,Z7313,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,Z7741,(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),(R Z4656 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,(R Z5618 u106 106),Z1973,Z1973⟩,⟨Z2764,Z6636,Z2764,Z2764⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4146,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1440,Z5122,Z1440,Z1440⟩,⟨Z2209,(R Z5733 u106 106),Z2209,Z2209⟩,⟨(R u49 Z2895 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z711 80),Z4384,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5436 u106 106),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2358 109),Z5865,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7129,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z4516,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1837,(R Z5525 u106 106),Z1837,Z1837⟩,⟨Z2574,Z6260,Z2574,Z2574⟩,⟨Z3496,Z7370,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,Z7777,(R u65 Z118 65)⟩,⟨Z1337,Z4691,Z1337,Z1337⟩,⟨(R (R u103 Z2028 103) u111 111),Z5646,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2783,Z6704,Z2783,Z2783⟩⟩,⟨⟨Z459,Z4174,Z459,Z459⟩,⟨(R u29 Z1483 29),Z5142,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2238 u111 111),Z5757,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z2968 u60 60),Z6906,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4422,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z5455,Z1712,Z1712⟩,⟨Z2472,(R (R Z6028 u64 64) u128 128),Z2472,Z2472⟩,⟨(R Z3208 u128 128),Z7209,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u24 Z1108 24),Z4538,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1860,Z5545,Z1860,Z1860⟩,⟨(R u113 Z2612 113),Z6416,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3593,(R (R Z7545 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R (R Z7622 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1160,Z4574,Z1160,Z1160⟩,⟨(R u109 Z1917 109),Z5577,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2665 124),Z6536,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u8 Z251 8),Z3856,(R (R Z7829 u64 64) u128 128),(R u8 Z251 8)⟩,⟨Z1369,Z5089,Z1369,Z1369⟩,⟨Z2068,Z5675,Z2068,Z2068⟩,⟨(R u103 Z2829 103),(R (R Z6763 u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u79 Z557 79),Z4333,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1508 29),(R Z5174 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2298 45),(R Z5798 u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3028 124),Z6993,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z929,Z4463,Z929,Z929⟩,⟨(R Z1791 u39 39),(R Z5488 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2514 113),Z6129,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3333,(R (R Z7264 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R (R Z7711 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4604,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1957,Z5602,Z1957,Z1957⟩,⟨Z2742,Z6584,Z2742,Z2742⟩⟩,⟨⟨Z298,Z3886,Z298,Z298⟩,⟨Z1406,(R Z5108 u106 106),Z1406,Z1406⟩,⟨Z2157,Z5711,Z2157,Z2157⟩,⟨(R Z2861 u64 64),Z6833,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4367,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1555 29),Z5421,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2329,(R Z5843 u106 106),Z2329,Z2329⟩,⟨(R u124 Z3088 124),(R (R Z7035 u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u84 Z1017 84),Z4490,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1825,Z5510,Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6193,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3439,(R (R Z7331 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,Z7748,(R u1 Z90 1)⟩,⟨(R u93 Z1299 93),(R Z4667 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2004 103),Z5623,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2771,(R (R Z6652 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z366 8),Z4151,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u124 Z1446 124),Z5127,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2217,Z5738,Z2217,Z2217⟩,⟨(R u113 Z2933 113),Z6863,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z722 u77 77),Z4399,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u24 Z1617 24),Z5441,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u109 Z2365 109),Z5930,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7144 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1042,Z4520,Z1042,Z1042⟩,⟨Z1845,Z5530,Z1845,Z1845⟩,⟨(R u49 Z2578 49),Z6276,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3505,(R (R Z7387 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R (R Z7786 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1345,Z4696,Z1345,Z1345⟩,⟨(R u8 Z2043 8),Z5653,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2787,Z6714,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z475 12),Z4183,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1488 93),Z5147,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2243,(R Z5769 u106 106),Z2243,Z2243⟩,⟨Z2979,Z6910,Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4428,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,Z5460,Z1733,Z1733⟩,⟨(R (R Z2482 u111 111) u128 128),Z6057,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨(R Z3233 u64 64),(R (R Z7226 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1131,Z4546,Z1131,Z1131⟩,⟨Z1864,Z5550,Z1864,Z1864⟩,⟨(R u113 Z2616 113),Z6432,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,(R (R Z7556 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,Z7691,(R u65 Z27 65)⟩,⟨Z1190,Z4583,Z1190,Z1190⟩,⟨Z1935,Z5583,Z1935,Z1935⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6544,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z267,Z3873,(R (R Z7848 u64 64) u128 128),Z267⟩,⟨Z1381,Z5093,Z1381,Z1381⟩,⟨Z2083,(R Z5688 u106 106),Z2083,Z2083⟩,⟨(R u103 Z2833 103),Z6770,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4343 u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1527 93),Z5179,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2302 45),Z5805,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3032 124),Z7002,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z958 u20 20),Z4468,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1799,(R Z5493 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2518 113),Z6144,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3341,(R (R Z7271 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R (R Z7726 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u24 Z1216 24),Z4616,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1964,Z5607,Z1964,Z1964⟩,⟨Z2750,Z6604,Z2750,Z2750⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4135,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1410,Z5113,Z1410,Z1410⟩,⟨Z2161,Z5716,Z2161,Z2161⟩,⟨Z2878,Z6840,Z2878,Z2878⟩⟩,⟨⟨Z671,Z4372,Z671,Z671⟩,⟨(R u29 Z1568 29),Z5426,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2333 45),(R Z5849 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3098 124),Z7058,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u84 Z1024 84),Z4500,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1829,Z5515,Z1829,Z1829⟩,⟨(R u113 Z2551 113),Z6208,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3455,Z7348,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R (R Z7758 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1322,(R Z4672 u106 106),Z1322,Z1322⟩,⟨(R u103 Z2013 103),(R Z5634 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2775,Z6668,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z414 1),(R Z4162 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5132,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2224,Z5743,Z2224,Z2224⟩,⟨Z2952,(R (R Z6880 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4405,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5445,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2394 45),Z5992,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3179 u64 64),(R (R Z7157 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4528 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R Z5535 u106 106),Z1851,Z1851⟩,⟨(R u49 Z2588 49),(R (R Z6292 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3566,Z7494,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3821,Z7797,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1350,Z4706,Z1350,Z1350⟩,⟨Z2047,Z5658,Z2047,Z2047⟩,⟨(R Z2810 u39 39),(R (R Z6730 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z506 u76 76),Z4313,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1493 93),Z5152,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2249 12),Z5774,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2990,Z6921,Z2990,Z2990⟩⟩,⟨⟨(R Z905 u20 20),Z4436,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1750,(R Z5466 u106 106),Z1750,Z1750⟩,⟨(R u49 Z2499 49),Z6064,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7242,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R Z1143 u88 88),Z4551,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1868,Z5555,Z1868,Z1868⟩,⟨(R Z2649 u60 60),(R (R Z6448 u64 64) u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3617,Z7580,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3675,Z7699,(R u65 Z31 65)⟩,⟨(R Z1196 u88 88),(R Z4593 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1943,(R Z5591 u106 106),Z1943,Z1943⟩,⟨Z2705,(R (R Z6565 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨Z290,Z3877,Z290,Z290⟩,⟨Z1390,Z5098,Z1390,Z1390⟩,⟨(R u109 Z2128 109),Z5697,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,Z6795,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z579 12),Z4351,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1531 93),Z5185,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2312 45),Z5810,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3044,Z7011,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z968 84),Z4472,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1815,Z5498,Z1815,Z1815⟩,⟨(R u49 Z2523 49),Z6160,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3395,(R (R Z7286 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,Z7734,(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),(R Z4651 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,Z5612,Z1968,Z1968⟩,⟨Z2756,Z6620,Z2756,Z2756⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4140,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1414,Z5117,Z1414,Z1414⟩,⟨Z2196,Z5721,Z2196,Z2196⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z6847 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4379,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1583 93),Z5431,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2337 45),Z5858,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3102 124),(R (R Z7094 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u84 Z1031 84),Z4511,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1833,Z5520,Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6244,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,(R (R Z7361 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,Z7770,(R u1 Z104 1)⟩,⟨Z1329,Z4680,Z1329,Z1329⟩,⟨(R u103 Z2022 103),Z5639,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2779,(R (R Z6688 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z441 65),Z4167,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1472 29),Z5137,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2231,Z5749,Z2231,Z2231⟩,⟨Z2964,Z6895,Z2964,Z2964⟩⟩,⟨⟨(R u80 Z819 80),Z4416,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5450,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6001,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3183,Z7180,Z3183,Z3183⟩⟩,⟨⟨Z1091,Z4534,Z1091,Z1091⟩,⟨Z1855,Z5540,Z1855,Z1855⟩,⟨(R u113 Z2602 113),Z6392,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3575,Z7518,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3830,Z7803,(R (R Z189 u72 72) u76 76)⟩,⟨Z1355,Z4715,Z1355,Z1355⟩,⟨(R Z2051 u39 39),Z5663,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2817,Z6748,Z2817,Z2817⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4320,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1500,(R Z5158 u106 106),Z1500,Z1500⟩,⟨(R u12 Z2257 12),Z5779,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3012,(R (R Z6958 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u84 Z921 84),Z4446,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1760 u106 106),Z5471,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2506 113),Z6073,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3263 u111 111),Z7249,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z1147 u88 88),(R Z4562 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5567 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6508,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3632,Z7598,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36250 ok36250)
