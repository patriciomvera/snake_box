import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s31957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134996725959720976) (lf 57349) (lf 57349)) (node (lf 7046897705) (lf 7527046293573482151976) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323533) (lf 1071941932593037320) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 9076897053841562697766) (lf 2023543) (lf 2023543))) (node (node (lf 1138699) (lf 819754099167117364) (lf 1138699) (lf 1138699)) (node (lf 3154452497) (lf 8265006130714777223212) (lf 3154452497) (lf 3154452497)) (node (lf 189124053745748) (lf 1130517865746268182) (lf 189124053745748) (lf 189124053745748)) (lf 14093884496544902398014)) (node (node (lf 14026940559) (lf 1144052854756982908) (lf 14026940559) (lf 14026940559)) (node (lf 1107989974220161174) (lf 8265006135112823734324) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106994141370981130044981282) (lf 1130533262801600592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847)) (node (node (lf 14966579351) (lf 92369580261406) (lf 14966579351) (lf 14966579351)) (node (lf 8523341855) (lf 139650862661696) (lf 8523341855) (lf 8523341855)) (node (lf 139104127590605) (lf 936825693676175372) (lf 139104127590605) (lf 139104127590605)) (lf 3514795))) (node (node (node (lf 1335435) (lf 10603749406) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 8264961092519480180776) (lf 15772000427) (lf 15772000427)) (node (lf 1071978771065159822) (lf 936833944040112140) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139654621749490) (lf 9003056057440805912656) (lf 139654621749490) (lf 139654621749490))) (node (node (lf 5167489029) (lf 12215148598) (lf 5167489029) (lf 5167489029)) (node (lf 16308953267) (lf 11543429164) (lf 16308953267) (lf 16308953267)) (node (lf 1663131) (lf 1130537657895387172) (lf 1663131) (lf 1663131)) (lf 141304224751809)) (node (node (lf 7748434236364146507923) (lf 94567664025616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499763) (lf 138550545711156) (lf 499763) (lf 499763)) (node (lf 7852564549) (lf 1108015261108060268) (lf 7852564549) (lf 7852564549)) (lf 3195187)) (node (node (lf 1368227) (lf 9371729702649489375262) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 9298276018015710412876) (lf 565315) (lf 565315)) (node (lf 1648386740300070958) (lf 9076861011850404134926) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3309933))) (node (node (node (lf 11074084997) (lf 1144006675268616232) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 9371900844932887904296) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 137998239203342) (lf 14295916691) (lf 14295916691)) (lf 141303956300009)) (node (node (lf 1171471) (lf 954875282128011340) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 7822239238048180518958) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832804045) (lf 1107976778201088038) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 1008906378532274230) (lf 1400987) (lf 1400987)) (node (lf 7986864231) (lf 1152999579059339272) (lf 7986864231) (lf 7986864231)) (lf 3440961)) (node (node (lf 125906229502117) (lf 864777995645616158) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839556) (lf 16912449622) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2007157) (lf 1153029266813255702) (lf 2007157) (lf 2007157)) (lf 3309943))) (node (node (node (lf 9740061023700435124228) (lf 1144008874291871788) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 61026049810447) (lf 95669054717996) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704470204565) (lf 747682760227078164) (lf 134704470204565) (lf 134704470204565)) (lf 14020088513050138345532)) (node (node (lf 1187857) (lf 136347495612483) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 1116988373153267758) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843297) (lf 1130517868833275972) (lf 1843297) (lf 1843297)) (lf 3277077)) (node (node (lf 1220745) (lf 1116971880478851088) (lf 1220745) (lf 1220745)) (node (lf 12953559213) (lf 8265096213702441074752) (lf 12953559213) (lf 12953559213)) (node (lf 7315742795) (lf 8560226073697495678984) (lf 7315742795) (lf 7315742795)) (lf 3342673)) (node (node (lf 1384489) (lf 1008893184392740894) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 698139315229851656) (lf 13758980235) (lf 13758980235)) (node (lf 139104933028069) (lf 140748494667812) (lf 139104933028069) (lf 139104933028069)) (lf 3539327)))) (node (node (node (node (lf 548869) (lf 756694358199435294) (lf 548869) (lf 548869)) (node (lf 128104447402149) (lf 9150359772062875484200) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132676) (lf 140747891343368) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826975260759) (lf 1098992666072973368) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5033287691) (lf 1008905283517022260) (lf 5033287691) (lf 5033287691)) (node (lf 4362444817) (lf 9371810775139363586092) (lf 4362444817) (lf 4362444817)) (node (lf 1827037) (lf 137999715598372) (lf 1827037) (lf 1827037)) (lf 141304358953183)) (node (node (lf 936828446616682632) (lf 7822131135164449013776) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772813353) (lf 112162266251316) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990891) (lf 1130538760359821392) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 1581215) (lf 6420241643651337650206) (lf 1581215) (lf 1581215)) (node (lf 17114341567) (lf 8265096220299510841420) (lf 17114341567) (lf 17114341567)) (node (lf 1135037413930598604) (lf 7674512145478718750734) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3228003))) (node (node (node (lf 872488965) (lf 1144003926154002462) (lf 872488965) (lf 872488965)) (node (lf 3020251173) (lf 864783493203755048) (lf 3020251173) (lf 3020251173)) (node (lf 184723389906960) (lf 1130533258238197772) (lf 184723389906960) (lf 184723389906960)) (node (lf 139654554599606) (lf 9076861061328427384936) (lf 139654554599606) (lf 139654554599606))) (node (node (lf 112709673787531) (lf 1135007169977540662) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638579221) (lf 123156845821996) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510321741) (lf 882796796832153638) (lf 6510321741) (lf 6510321741)) (lf 1157564759124410560)) (node (node (lf 3556941829) (lf 7527055287578597376016) (lf 3556941829) (lf 3556941829)) (node (lf 1564861) (lf 7527136373262611120182) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 1108016360619688046) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 29140078370853) (lf 8264952079822667284510) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940565911115702338) (lf 1144030862041071700) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 17114718383) (lf 738671706507608084) (lf 17114718383) (lf 17114718383)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 819749701120606252) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674276) (lf 9150593959243499175976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7852433491) (lf 1130517865209397262) (lf 7852433491) (lf 7852433491)) (lf 136905708437736)) (node (node (lf 25840603750411) (lf 13690830915) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859460773) (lf 7822284274044454305838) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826911) (lf 114359611818040) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 47830836371463) (lf 105562780467216) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548349) (lf 9298167919530025418806) (lf 1548349) (lf 1548349)) (node (lf 1621361843598311524) (lf 738665109437841416) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3195205)) (node (node (lf 8412490009117514285188) (lf 9298023791147809767454) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1908945) (lf 138553498501216) (lf 1908945) (lf 1908945)) (node (lf 68727597867061) (lf 9076861016248450646038) (lf 68727597867061) (lf 68727597867061)) (lf 3219847))) (node (node (node (lf 1188972292932182022) (lf 918829986596020270) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 131404458746023) (lf 810742496698466348) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098995421161226388) (lf 1130511268542185492) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304224719037)) (node (node (lf 1140973577) (lf 15033720928) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407855654) (lf 9298167915131978907694) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843877) (lf 1130533261996294212) (lf 843877) (lf 843877)) (lf 3277079)) (node (node (lf 1269899) (lf 136349106503696) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 9371900858127027437632) (lf 16980091053) (lf 16980091053)) (node (lf 15906726059) (lf 9076861008551869251592) (lf 15906726059) (lf 15906726059)) (lf 3211609)) (node (node (lf 3825541159) (lf 123155906297886) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921925) (lf 1130494775062216712) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905641205941) (lf 8707800041680603316260) (lf 136905641205941) (lf 136905641205941)) (lf 783715955024183312)))) (node (node (node (node (lf 155659) (lf 819744752982736926) (lf 155659) (lf 155659)) (node (lf 1044928033423917192) (lf 95668786282536) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854107422429315212) (lf 666609718919331852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826975031351) (lf 140753058463800) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11476787339) (lf 1135006070465912884) (lf 11476787339) (lf 11476787339)) (node (lf 1369129474180055056) (lf 9150503889449974857772) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1810587) (lf 936838890701586468) (lf 1810587) (lf 1810587)) (lf 9408965512754617893054)) (node (node (lf 3422740499) (lf 6346436645261274316816) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136297) (lf 1008905279020646452) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876069) (lf 1130533264412213352) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 1843345) (lf 94568603549726) (lf 1843345) (lf 1843345)) (node (lf 12819226783) (lf 1135019264605601868) (lf 12819226783) (lf 12819226783)) (node (lf 9298226494919463764140) (lf 936826793187803150) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178857))) (node (node (node (lf 1409392645) (lf 810740296400142376) (lf 1409392645) (lf 1409392645)) (node (lf 3020201997) (lf 9298023796645367906344) (lf 3020201997) (lf 3020201997)) (node (lf 14027432081) (lf 1107970729880502284) (lf 14027432081) (lf 14027432081)) (node (lf 66528440295481) (lf 9076870070726705397868) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 112711552868493) (lf 105558888153123) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538930286613) (lf 136350985551916) (lf 33538930286613) (lf 33538930286613)) (node (lf 8389369941) (lf 1044926383417786406) (lf 8389369941) (lf 8389369941)) (lf 1157563659344150720)) (node (node (lf 12147925139) (lf 9150368766067990708240) (lf 12147925139) (lf 12147925139)) (node (lf 2056381) (lf 105565330604086) (lf 2056381) (lf 2056381)) (node (lf 15906676933) (lf 5239505895649074839560) (lf 15906676933) (lf 15906676933)) (lf 3309881)) (node (node (lf 88255274414894044026257412) (lf 7084369466302363254814) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 139652204838996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852679251) (lf 140747420925972) (lf 7852679251) (lf 7852679251)) (lf 3178869))) (node (node (node (lf 7231862348606289805445) (lf 94563771899948) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763625100) (lf 138549740404776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7852433429) (lf 1130533258372415502) (lf 7852433429) (lf 7852433429)) (lf 1040507)) (node (node (lf 9731956875) (lf 14227767331) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675319574676) (lf 9371810776238875213870) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8523604055) (lf 129752774836280) (lf 8523604055) (lf 8523604055)) (lf 3260681)) (node (node (lf 10671546515) (lf 7822338300747308433424) (lf 10671546515) (lf 10671546515)) (node (lf 8389140541) (lf 139650191573046) (lf 8389140541) (lf 8389140541)) (node (lf 1621361843598295080) (lf 747672308692598792) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3342661)) (node (node (lf 30239724216359) (lf 112160789856286) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027366537) (lf 9372081019704308629600) (lf 14027366537) (lf 14027366537)) (node (lf 112434676557187077582389332) (lf 8560036937906308562980) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3441021))) (node (node (node (lf 9731907717) (lf 1008901980485435427) (lf 9731907717) (lf 9731907717)) (node (lf 1071952929991475342) (lf 7822239236948668891180) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839151127) (lf 1130531059751780372) (lf 5839151127) (lf 5839151127)) (lf 9445872513900345131228)) (node (node (lf 44531361882121) (lf 1144037461594194016) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617327796375) (lf 139649654702126) (lf 100617327796375) (lf 100617327796375)) (node (lf 827427) (lf 1130537660042870852) (lf 827427) (lf 827427)) (lf 3440925)) (node (node (lf 156136825651212) (lf 9372062961325334003728) (lf 156136825651212) (lf 156136825651212)) (node (lf 4362592303) (lf 1135012667535835200) (lf 4362592303) (lf 4362592303)) (node (lf 68726792478765) (lf 7674512144379207122956) (lf 68726792478765) (lf 68726792478765)) (lf 3359067)) (node (node (lf 57728185999399) (lf 136350046027806) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162629) (lf 882790748243132424) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104664330421) (lf 1153035864822644772) (lf 139104664330421) (lf 139104664330421)) (lf 954852740864573456)))) (node (node (node (node (lf 1138821) (lf 86867190505502) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 98967321215016) (lf 3154485291) (lf 3154485291)) (node (lf 16040730767) (lf 1130494775330652172) (lf 16040730767) (lf 16040730767)) (node (lf 140204444672243) (lf 140753998102584) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1140957195) (lf 954863187500105782) (lf 1140957195) (lf 1140957195)) (node (lf 12282405043) (lf 9150539918246993887276) (lf 12282405043) (lf 12282405043)) (node (lf 1728715) (lf 1062939682415673380) (lf 1728715) (lf 1728715)) (lf 141304358969569)) (node (node (lf 14161191059) (lf 92368640737296) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023593) (lf 123157382692916) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047258149) (lf 140753058619496) (lf 7047258149) (lf 7047258149)) (lf 3178801)) (node (node (lf 319523) (lf 7084333437505344225310) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 9298167931624653324364) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 69826438291503) (lf 8560226076996030562318) (lf 69826438291503) (lf 69826438291503)) (lf 3309929))) (node (node (node (lf 4630683653) (lf 918826693899681832) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 112161460944936) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432081) (lf 738675560569667598) (lf 14027432081) (lf 14027432081)) (lf 8121131065)) (node (node (lf 7527046280383705464964) (lf 12886237248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 7084360467899201519662) (lf 64324987297813) (lf 64324987297813)) (node (lf 1024093) (lf 1071947981182058534) (lf 1024093) (lf 1024093)) (lf 3227907)) (node (node (lf 14295408773) (lf 98965710602256) (lf 14295408773) (lf 14295408773)) (node (lf 2056383) (lf 8265060179407863906358) (lf 2056383) (lf 2056383)) (node (lf 15369543845) (lf 6124958618387998687240) (lf 15369543845) (lf 15369543845)) (lf 3522875)) (node (node (lf 99517145063557) (lf 9297978755151535980574) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295801989) (lf 1117015860944044118) (lf 14295801989) (lf 14295801989)) (node (lf 16577880275) (lf 8560027923010472411158) (lf 16577880275) (lf 16577880275)) (lf 3309941))) (node (node (node (lf 1543626759) (lf 11544059948) (lf 1543626759) (lf 1543626759)) (node (lf 7449468971) (lf 9372080988917983051816) (lf 7449468971) (lf 7449468971)) (node (lf 134704470319253) (lf 1130537656418992142) (lf 134704470319253) (lf 134704470319253)) (lf 2056427)) (node (node (lf 10671480971) (lf 1144030864524427348) (lf 10671480971) (lf 10671480971)) (node (lf 1499191) (lf 116559910174766) (lf 1499191) (lf 1499191)) (node (lf 17114603743) (lf 138005084799032) (lf 17114603743) (lf 17114603743)) (lf 3244301)) (node (node (lf 100066162565266) (lf 9150539902853831098384) (lf 100066162565266) (lf 100066162565266)) (node (lf 499757) (lf 112163071557696) (lf 499757) (lf 499757)) (node (lf 16712016041) (lf 936823494652919816) (lf 16712016041) (lf 16712016041)) (lf 3178833)) (node (node (lf 100617059377319) (lf 116558836432926) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 9372081032898448162936) (lf 1663051) (lf 1663051)) (node (lf 136905641320629) (lf 1044925280483213348) (lf 136905641320629) (lf 136905641320629)) (lf 3383707))) (node (node (node (lf 11342585993) (lf 11677491246) (lf 11342585993) (lf 11342585993)) (node (lf 3154485289) (lf 9150404810258172526636) (lf 3154485289) (lf 3154485289)) (node (lf 6510272597) (lf 1098963531162615828) (lf 6510272597) (lf 6510272597)) (lf 9335178535360133824700)) (node (node (lf 9731956877) (lf 16912449603) (lf 9731956877) (lf 9731956877)) (node (lf 135802505322663) (lf 9297978767246163886132) (lf 135802505322663) (lf 135802505322663)) (node (lf 942187) (lf 140750642700356) (lf 942187) (lf 942187)) (lf 3359007)) (node (node (lf 1288081172555022350) (lf 7084306415907579953182) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4228309023) (lf 9298167925027583557696) (lf 4228309023) (lf 4228309023)) (node (lf 13429720636300764741676) (lf 7674584201973245181964) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3318163)) (node (node (lf 7046766629) (lf 9372062969021915398174) (lf 7046766629) (lf 7046766629)) (node (lf 59928551661581) (lf 1044920334828765192) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298276040563618382004) (lf 1044926379994841126) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 10939924496))))) (node (node (node (node (node (lf 90117) (lf 1134986279256612880) (lf 90117) (lf 90117)) (node (lf 7046766601) (lf 7822194198753371848744) (lf 7046766601) (lf 7046766601)) (node (lf 121509793800333) (lf 1130534357481406472) (lf 121509793800333) (lf 121509793800333)) (node (lf 69827109511255) (lf 1044942872669356088) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1006739467) (lf 918833285130903604) (lf 1006739467) (lf 1006739467)) (node (lf 4362461201) (lf 105564659515436) (lf 4362461201) (lf 4362461201)) (node (lf 189124053827670) (lf 1130531059885998102) (lf 189124053827670) (lf 189124053827670)) (lf 14093884496544365527102)) (node (node (lf 9731940489) (lf 6346391609265000529936) (lf 9731940489) (lf 9731940489)) (node (lf 1107986125593821334) (lf 105565196386356) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925349) (lf 1071971070926241872) (lf 1925349) (lf 1925349)) (lf 3178789)) (node (node (lf 12819095695) (lf 9150341752166807830558) (lf 12819095695) (lf 12819095695)) (node (lf 12953575607) (lf 9298276011418640646208) (lf 12953575607) (lf 12953575607)) (node (lf 139104127590573) (lf 1062926485121597452) (lf 139104127590573) (lf 139104127590573)) (lf 3539297))) (node (node (node (lf 1335443) (lf 1116979577060089886) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 100066832859176) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 1130517865075179532) (lf 1712209) (lf 1712209)) (node (lf 1144050661371822262) (lf 9076843033735778336848) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 5167751181) (lf 12214362166) (lf 5167751181) (lf 5167751181)) (node (lf 16308920467) (lf 1116987273641639980) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956932425629850) (lf 1107975678689460260) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224555201)) (node (node (lf 1220629) (lf 9150359758868735950864) (lf 1220629) (lf 1220629)) (node (lf 1007677) (lf 139650057355316) (lf 1007677) (lf 1007677)) (node (lf 7852564517) (lf 1130538762238869612) (lf 7852564517) (lf 7852564517)) (lf 3277107)) (node (node (lf 1400995) (lf 6715425577628246376478) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 9372062994310682837068) (lf 614467) (lf 614467)) (node (lf 17114718443) (lf 1153052356020912142) (lf 17114718443) (lf 17114718443)) (lf 3342701))) (node (node (node (lf 13221568645) (lf 783720904101576748) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 1008898681950879784) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309182611) (lf 882790748645785614) (lf 16309182611) (lf 16309182611)) (lf 141303956283625)) (node (node (lf 17043571204107) (lf 954875276826345539) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702322573477) (lf 819750795464851502) (lf 134702322573477) (lf 134702322573477)) (node (lf 16980353237) (lf 140748629696550) (lf 16980353237) (lf 16980353237)) (lf 3449251)) (node (node (lf 30238650327059) (lf 9150404794865009737744) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056363) (lf 12214517814) (lf 2056363) (lf 2056363)) (node (lf 7449927719) (lf 7674512142180183867400) (lf 7449927719) (lf 7449927719)) (lf 3506497)) (node (node (lf 125905692565637) (lf 8265006123018195828766) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712325) (lf 17046683734) (lf 1712325) (lf 1712325)) (node (lf 68727329415253) (lf 9076734915458884042774) (lf 68727329415253) (lf 68727329415253)) (lf 3342711))) (node (node (node (lf 1188959098322862084) (lf 810743601377476654) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96218744414351) (lf 9297942734051098345516) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364932) (lf 85222083723284) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 114852565098911132447113276)) (node (node (lf 9346855575561) (lf 138546787303491) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 1144009971320143918) (lf 65424767508503) (lf 65424767508503)) (node (lf 1585320401457348688) (lf 1044942876092203076) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162391)) (node (node (lf 10067542152) (lf 123154966773776) (lf 10067542152) (lf 10067542152)) (node (lf 16980123837) (lf 116561118134336) (lf 16980123837) (lf 16980123837)) (node (lf 7315742763) (lf 9002947931467330224136) (lf 7315742763) (lf 7315742763)) (lf 3342675)) (node (node (lf 2751782949) (lf 10603905054) (lf 2751782949) (lf 2751782949)) (node (lf 1925323) (lf 738675560167014408) (lf 1925323) (lf 1925323)) (node (lf 139104933028053) (lf 7674728330355460833316) (lf 139104933028053) (lf 139104933028053)) (lf 734173610343907344)))) (node (node (node (node (lf 90119) (lf 774708756708950046) (lf 90119) (lf 90119)) (node (lf 128104447402121) (lf 9297933724652820332584) (lf 128104447402121) (lf 128104447402121)) (node (lf 8117504253868195217548) (lf 140746616168456) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826975260727) (lf 1107999865461932088) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 9597722763) (lf 12080021539) (lf 9597722763) (lf 9597722763)) (node (lf 4362412049) (lf 7822338316140471222316) (lf 4362412049) (lf 4362412049)) (node (lf 1810643) (lf 882795697320525860) (lf 1810643) (lf 1810643)) (lf 9445881521099734106302)) (node (node (lf 1204243) (lf 86871082516496) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 9150503893848021368884) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925283) (lf 140751448268880) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 1843359) (lf 7084324430306089467934) (lf 1843359) (lf 1843359)) (node (lf 12819292335) (lf 116561923440716) (lf 12819292335) (lf 12819292335)) (node (lf 1135037413930598572) (lf 1153003977508569102) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3260771))) (node (node (node (lf 1409359877) (lf 774711505823563816) (lf 1409359877) (lf 1409359877)) (node (lf 3020251149) (lf 8265006128515753967656) (lf 3020251149) (lf 3020251149)) (node (lf 184724396580880) (lf 1071941932861472780) (lf 184724396580880) (lf 184724396580880)) (node (lf 2039929) (lf 9076897090125446414440) (lf 2039929) (lf 2039929))) (node (node (lf 112711552835723) (lf 1144014371850010678) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864371) (lf 9150593961442522431532) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389402717) (lf 1130511269750145062) (lf 8389402717) (lf 8389402717)) (lf 9482770506747171569856)) (node (node (lf 5704425477) (lf 7822203192758487072784) (lf 5704425477) (lf 5704425477)) (node (lf 1548467) (lf 7822284278442500816950) (lf 1548467) (lf 1548467)) (node (lf 15638241477) (lf 140753461534830) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 88253503491431971867082756) (lf 98966650126366) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953868503918561476612) (lf 123159530176596) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 139654017663150) (lf 7674584206371291693076) (lf 139654017663150) (lf 139654017663150)) (lf 3309935))) (node (node (node (lf 11074183301) (lf 918828887084392492) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 9298167911833444024360) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933397) (lf 1044920335231418382) (lf 5704933397) (lf 5704933397)) (lf 140754200477928)) (node (node (lf 25840603750407) (lf 1135019264605519939) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322458773) (lf 8265006131814288850990) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338135) (lf 138002668585016) (lf 6510338135) (lf 6510338135)) (lf 3178761)) (node (node (lf 47832447049751) (lf 9150449830861283524624) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 9371954895824997842998) (lf 4362575925) (lf 4362575925)) (node (lf 1621353597059760168) (lf 7674584199774221926408) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3227973)) (node (node (lf 8412526037914533249156) (lf 9371810767442782191646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712265) (lf 139653010145376) (lf 1712265) (lf 1712265)) (node (lf 66528305913909) (lf 1153051257046138902) (lf 66528305913909) (lf 66528305913909)) (lf 3375485))) (node (node (node (lf 1188972292932182020) (lf 954858789453594670) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 131403384938639) (lf 98967589650476) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 936833944576983060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304224653501)) (node (node (lf 44531361898505) (lf 15033172035) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 9371954891426951331886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 1071964473856475204) (lf 876645) (lf 876645)) (lf 3326231)) (node (node (lf 156134677839884) (lf 138548129792016) (lf 156134677839884) (lf 156134677839884)) (node (lf 1135012671898681516) (lf 1008911876090413120) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 9224444023324234301610) (lf 1153056753664835592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277145)) (node (node (lf 2751782921) (lf 9150593953745941037086) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162635) (lf 85221278416904) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905641074869) (lf 8781587017975575740452) (lf 136905641074869) (lf 136905641074869)) (lf 810737552788455440)))) (node (node (node (node (lf 548875) (lf 864777994370547742) (lf 548875) (lf 548875)) (node (lf 127554691580040) (lf 7084360464600666636328) (lf 127554691580040) (lf 127554691580040)) (node (lf 8707854109071898083468) (lf 738675560435449868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 113039213253971786519593014) (lf 1108015258624950328) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 13624270987) (lf 1144013272338382900) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 9298077842039919706156) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 1130517866685792292) (lf 1827027) (lf 1827027)) (lf 141304359002361)) (node (node (lf 5570224147) (lf 6641584550441164013584) (lf 5570224147) (lf 5570224147)) (node (lf 35737953542185) (lf 12080300084) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315726437) (lf 1071984265065775208) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 1843393) (lf 9150359766565317345310) (lf 1843393) (lf 1843393)) (node (lf 17114325167) (lf 1144026463994560588) (lf 17114325167) (lf 17114325167)) (node (lf 1135037413527748780) (lf 1044913185855307790) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3211625))) (node (node (node (lf 2483134469) (lf 819747502097350696) (lf 2483134469) (lf 2483134469)) (node (lf 7315234853) (lf 9371810772940340330536) (lf 7315234853) (lf 7315234853)) (node (lf 1843409) (lf 1130538755796418572) (lf 1843409) (lf 1843409)) (node (lf 8121147449) (lf 9076897092324469669996) (lf 8121147449) (lf 8121147449))) (node (node (lf 112711552835717) (lf 105558888177728) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 138550008840236) (lf 31339638464533) (lf 31339638464533)) (node (lf 761941) (lf 1130531060959739942) (lf 761941) (lf 761941)) (lf 3187075)) (node (node (lf 14295408787) (lf 9297942718657935556624) (lf 14295408787) (lf 14295408787)) (node (lf 1564851) (lf 9150449851752004452406) (lf 1564851) (lf 1564851)) (node (lf 15906676901) (lf 630578718380752904) (lf 15906676901) (lf 15906676901)) (lf 3359035)) (node (node (lf 99517413531813) (lf 8264961087021922041886) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295867589) (lf 9298276022413756923988) (lf 14295867589) (lf 14295867589)) (node (lf 16577896691) (lf 1153049057888632852) (lf 16577896691) (lf 16577896691)) (lf 3195253))) (node (node (node (lf 1006706695) (lf 1008900880973791267) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 139649252048936) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 1071941932995690510) (lf 64327135043605) (lf 64327135043605)) (lf 2072827)) (node (node (lf 96217938927759) (lf 14227767363) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098977826827436180) (lf 112161863598126) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376054815) (lf 138004547862584) (lf 6376054815) (lf 6376054815)) (lf 3293449)) (node (node (lf 12282159251) (lf 112159850332176) (lf 12282159251) (lf 12282159251)) (node (lf 4094074925) (lf 9298276005921082507318) (lf 4094074925) (lf 4094074925)) (node (lf 16712016101) (lf 7674593206973476683784) (lf 16712016101) (lf 16712016101)) (lf 3162443)) (node (node (lf 88858040197222780681601030) (lf 9150503881753393463326) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15637979273) (lf 138555109113976) (lf 15637979273) (lf 15637979273)) (node (lf 112434528969722038816768052) (lf 8707610890496253411364) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3506557))) (node (node (node (lf 11342520453) (lf 1008901984982138926) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260750) (lf 819749695953223724) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6376054807) (lf 1062934734143586324) (lf 6376054807) (lf 6376054807)) (lf 9445872513900345131196)) (node (node (lf 5435957261) (lf 16644333688) (lf 5435957261) (lf 5435957261)) (node (lf 135801968418983) (lf 9372080992216517935150) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 1107993270875504708) (lf 876647) (lf 876647)) (lf 3473693)) (node (node (lf 1279072875734794252) (lf 9372080975723843518480) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362592287) (lf 1144019866924793920) (lf 4362592287) (lf 4362592287)) (node (lf 68726792429645) (lf 7674521151578461880332) (lf 68726792429645) (lf 68726792429645)) (lf 3391835)) (node (node (lf 57727112241161) (lf 138549069316126) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 1130511267736879112) (lf 44535388872717) (lf 44535388872717)) (node (lf 134705544077493) (lf 9003056033251550101540) (lf 134705544077493) (lf 134705544077493)) (lf 954842291477438480)))) (node (node (node (node (lf 1204357) (lf 1008895937332641822) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 9297969753449839362088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663119) (lf 85221546852364) (lf 1663119) (lf 1663119)) (node (lf 136905775538359) (lf 9076734940747651481668) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5167489035) (lf 100061330038838) (lf 5167489035) (lf 5167489035)) (node (lf 12148170899) (lf 9298113870836938735660) (lf 12148170899) (lf 12148170899)) (node (lf 2056403) (lf 1130533259848810532) (lf 2056403) (lf 2056403)) (lf 141304358969537)) (node (node (lf 12013723795) (lf 6420241635954756255760) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750364200) (lf 9150593965840568942644) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7852630117) (lf 1071986464089030764) (lf 7852630117) (lf 7852630117)) (lf 3211569)) (node (node (lf 352291) (lf 8264925058224903012382) (lf 352291) (lf 352291)) (node (lf 17248559295) (lf 136353133035596) (lf 17248559295) (lf 17248559295)) (node (lf 1648386740300103782) (lf 9002947934765865107470) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3342697))) (node (node (node (lf 4630814725) (lf 1008898686447255592) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 9298077839840896450600) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 747682759824424974) (lf 1728595) (lf 1728595)) (lf 8121032761)) (node (node (lf 918828891648401546) (lf 12885450816) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93089501971846011145191444) (lf 810743596210094126) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101305045) (lf 1130534359494672422) (lf 15101305045) (lf 15101305045)) (lf 3260675)) (node (node (lf 14295670933) (lf 9371756716550672252944) (lf 14295670933) (lf 14295670933)) (node (lf 1466539) (lf 112162400469046) (lf 1466539) (lf 1466539)) (node (lf 7449944167) (lf 639585917635510280) (lf 7449944167) (lf 7449944167)) (lf 3350935)) (node (node (lf 125906229469349) (lf 9371765731446508404766) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377247941) (lf 1135030259721961558) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577880243) (lf 1153011674626949142) (lf 16577880243) (lf 16577880243)) (lf 3342709))) (node (node (node (lf 2617368583) (lf 1116987273641295907) (lf 2617368583) (lf 2617368583)) (node (lf 3154436111) (lf 6641611587432091074604) (lf 3154436111) (lf 3154436111)) (node (lf 134705007206597) (lf 1107970730014720014) (lf 134705007206597) (lf 134705007206597)) (lf 2072701)) (node (node (lf 11745222795) (lf 1144030862041055299) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796951) (lf 9371900848231422787630) (lf 31339772796951) (lf 31339772796951)) (node (lf 2089183) (lf 17181139000) (lf 2089183) (lf 2089183)) (lf 3162383)) (node (node (lf 1237141) (lf 9298113855443775946768) (lf 1237141) (lf 1237141)) (node (lf 8389107757) (lf 9150503900445091135552) (lf 8389107757) (lf 8389107757)) (node (lf 136355080077480) (lf 1044909887320424456) (lf 136355080077480) (lf 136355080077480)) (lf 3211601)) (node (node (lf 95668787273890) (lf 9150539910550412492830) (lf 95668787273890) (lf 95668787273890)) (node (lf 12175328511995280900106) (lf 698134917183275016) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104664576213) (lf 1062939679261130788) (lf 139104664576213) (lf 139104664576213)) (lf 3408255))) (node (node (node (lf 1187977) (lf 1116988376039227438) (lf 1187977) (lf 1187977)) (node (lf 4362461229) (lf 9297978762848117375020) (lf 4362461229) (lf 4362461229)) (node (lf 8120885333) (lf 1130537656821645332) (lf 8120885333) (lf 8120885333)) (lf 2089087)) (node (node (lf 114908697059469) (lf 17046986878) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968320663) (lf 9371765743541136310324) (lf 135801968320663) (lf 135801968320663)) (node (lf 876611) (lf 1044949473161969744) (lf 876611) (lf 876611)) (lf 3408159)) (node (node (lf 1288081174635470870) (lf 7822176178857304195102) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8523341879) (lf 9371954901322555981888) (lf 8523341879) (lf 8523341879)) (node (lf 139104127639757) (lf 9076536751577721241612) (lf 139104127639757) (lf 139104127639757)) (lf 3375457)) (node (node (lf 31338833158153) (lf 9372080983420424912926) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344237589254090412032012) (lf 1130531058946473992) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150688575524852891828) (lf 1062940778772758566) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 9664225296))))) (node (node (node (node (node (lf 155653) (lf 1144003925214478352) (lf 155653) (lf 155653)) (node (lf 57728185999369) (lf 8264916056523206393896) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886822541) (lf 1098963530357309448) (lf 130305886822541) (lf 130305886822541)) (node (lf 69827109511223) (lf 140750642249784) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 2885787659) (lf 98961818411060) (lf 2885787659) (lf 2885787659)) (node (lf 4362444841) (lf 9150449846254446313516) (lf 4362444841) (lf 4362444841)) (node (lf 189124053827668) (lf 747687708499165220) (lf 189124053827668) (lf 189124053827668)) (lf 115457101795695841518534718)) (node (node (lf 114908697043081) (lf 6420178585559972954128) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107989974220062870) (lf 9150449850652492824628) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990885) (lf 1098992668690514000) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 8191210140077751713934) (lf 9297915704756752678942) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 9372062987713613070400) (lf 12953575599) (lf 12953575599)) (node (lf 130307497500845) (lf 1153035863212032012) (lf 130307497500845) (lf 130307497500845)) (lf 3162467))) (node (node (node (lf 89070240874628) (lf 1134996726899245086) (lf 89070240874628) (lf 89070240874628)) (node (lf 15772016811) (lf 7527136365566029725736) (lf 15772016811) (lf 15772016811)) (node (lf 53331750395921) (lf 1044920335097200652) (lf 53331750395921) (lf 53331750395921)) (node (lf 136356019716278) (lf 1153049061915164752) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 81000834017446539126980612) (lf 1116992771199623222) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8929043885775664726162) (lf 1135001672419557420) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810525) (lf 140748495478820) (lf 1810525) (lf 1810525)) (lf 141303956119745)) (node (node (lf 3556941843) (lf 9297933711458680799248) (lf 3556941843) (lf 3556941843)) (node (lf 516147) (lf 9298276004821570879540) (lf 516147) (lf 516147)) (node (lf 6778560549) (lf 1099009161364930670) (lf 6778560549) (lf 6778560549)) (lf 3326259)) (node (node (lf 1466531) (lf 7084360459103108497438) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 9372081008709192351820) (lf 680003) (lf 680003)) (node (lf 140203773485231) (lf 9076897040647423164430) (lf 140203773485231) (lf 140203773485231)) (lf 3162479))) (node (node (node (lf 10000375941) (lf 810742501865848876) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884109) (lf 11274993704) (lf 130304812884109) (lf 130304812884109)) (node (lf 133055135768722) (lf 1130511268139532302) (lf 133055135768722) (lf 133055135768722)) (lf 1153058410315284712)) (node (node (lf 17043571204103) (lf 112155958018115) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702322573461) (lf 100067235512366) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353229) (lf 107762541953080) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 47830836371475) (lf 9297978747454954586128) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056347) (lf 123157516910646) (lf 2056347) (lf 2056347)) (node (lf 7986798631) (lf 1153003977105915912) (lf 7986798631) (lf 7986798631)) (lf 3522881)) (node (node (lf 6641602578041397330052) (lf 105563719991326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1908933) (lf 1144050653250650198) (lf 1908933) (lf 1908933)) (node (lf 68727329415221) (lf 1153035863883120662) (lf 68727329415221) (lf 68727329415221)) (lf 3449251))) (node (node (node (lf 9740061023700435124228) (lf 819750800632234030) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131403384971431) (lf 9371729710346070769708) (lf 131403384971431) (lf 131403384971431)) (node (lf 990909030104334484) (lf 137998641856532) (lf 990909030104334484) (lf 990909030104334484)) (lf 141304224719085)) (node (node (lf 1140973581) (lf 139646433148995) (lf 1140973581) (lf 1140973581)) (node (lf 65424633258007) (lf 123156980039726) (lf 65424633258007) (lf 65424633258007)) (node (lf 17248821469) (lf 1130531062973005892) (lf 17248821469) (lf 17248821469)) (lf 3211543)) (node (node (lf 1302683) (lf 9150593946049359642640) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 9150539929242110165056) (lf 12685058221) (lf 12685058221)) (node (lf 16040960235) (lf 9076734907762302648328) (lf 16040960235) (lf 16040960235)) (lf 3359063)) (node (node (lf 31338833174565) (lf 1116979577060245534) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663115) (lf 1130493675550572552) (lf 1663115) (lf 1663115)) (node (lf 139104933028021) (lf 8560172045895129923620) (lf 139104933028021) (lf 139104933028021)) (lf 756694357259911184)))) (node (node (node (node (lf 155655) (lf 783715955963707422) (lf 155655) (lf 155655)) (node (lf 92919873962120) (lf 7822203205952626606120) (lf 92919873962120) (lf 92919873962120)) (node (lf 8707800064226900869260) (lf 698136016963354636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826975162455) (lf 1099005860212703288) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11476770955) (lf 12080930868) (lf 11476770955) (lf 11476770955)) (node (lf 11215908652483279650832) (lf 8265060173910305767468) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1810635) (lf 1130511269615927332) (lf 1810635) (lf 1810635)) (lf 9445881521099733975230)) (node (node (lf 1543675923) (lf 9150296708473952649232) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558569) (lf 116560312827956) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990819) (lf 140751448006736) (lf 1990819) (lf 1990819)) (lf 3162407)) (node (node (lf 15101075615) (lf 7822194193255813709854) (lf 15101075615) (lf 15101075615)) (node (lf 12819292319) (lf 1008918473160179788) (lf 12819292319) (lf 12819292319)) (node (lf 1067481769849749676) (lf 7674584203072756809742) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3309923))) (node (node (node (lf 2483101701) (lf 783718705078321192) (lf 2483101701) (lf 2483101701)) (node (lf 7315234859) (lf 105564391079976) (lf 7315234859) (lf 7315234859)) (node (lf 1712333) (lf 1098963530625744908) (lf 1712333) (lf 1712333)) (node (lf 8121147509) (lf 1153055660595642472) (lf 8121147509) (lf 8121147509))) (node (node (lf 95117487743109) (lf 918839882200670272) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412517) (lf 9298167914032467279916) (lf 64324987412517) (lf 64324987412517)) (node (lf 794717) (lf 936839992360697894) (lf 794717) (lf 794717)) (lf 1157564759124213952)) (node (node (lf 5704687637) (lf 8264925050528321617936) (lf 5704687637) (lf 5704687637)) (node (lf 1548459) (lf 864791189785149494) (lf 1548459) (lf 1548459)) (node (lf 15638241445) (lf 140753863925876) (lf 15638241445) (lf 15638241445)) (lf 3211577)) (node (node (lf 88255274378863047984037892) (lf 9297969747952281223198) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512599404548) (lf 136353669906516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990771) (lf 8560027921910960783380) (lf 1990771) (lf 1990771)) (lf 3342703))) (node (node (node (lf 13221666949) (lf 954857689941966892) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763674252) (lf 9371954888128416448552) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7852433477) (lf 1130531059349127182) (lf 7852433477) (lf 7852433477)) (lf 140754200461544)) (node (node (lf 9961448974183116652550) (lf 1144026466477916236) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 846776247694688404) (lf 105564793733166) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8523620447) (lf 127553751547960) (lf 8523620447) (lf 8523620447)) (lf 3211529)) (node (node (lf 10256777044238822162438) (lf 9298023783451228373008) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575917) (lf 136351656640566) (lf 4362575917) (lf 4362575917)) (node (lf 13282196222757368004648) (lf 8560027915313891016712) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3260741)) (node (node (lf 8412526040113556504708) (lf 918821191174160414) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1908873) (lf 9298276029010826690656) (lf 1908873) (lf 1908873)) (node (lf 68727329300533) (lf 747687701855387684) (lf 68727329300533) (lf 68727329300533)) (lf 3391869))) (node (node (node (lf 9731907717) (lf 95663283355683) (lf 9731907717) (lf 9731907717)) (node (lf 855780147877691534) (lf 9297969755648862617644) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269653250196) (lf 1130517865612050452) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139104664527069)) (node (node (lf 5435957263) (lf 1135030259721961507) (lf 5435957263) (lf 5435957263)) (node (lf 93696104703966975552176150) (lf 136351119769646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 942181) (lf 1130534361507938372) (lf 942181) (lf 942181)) (lf 3375389)) (node (node (lf 156136825323532) (lf 139647641436176) (lf 156136825323532) (lf 156136825323532)) (node (lf 1564735) (lf 12885606464) (lf 1564735) (lf 1564735)) (node (lf 1941613) (lf 7674485122781442850828) (lf 1941613) (lf 1941613)) (lf 3293529)) (node (node (lf 7046766631) (lf 9298167906335885885470) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 74775045537800) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104664461525) (lf 9002947946860493013028) (lf 139104664461525) (lf 139104664461525)) (lf 819744752043212816)))) (node (node (node (node (lf 548883) (lf 918821190502998046) (lf 548883) (lf 548883)) (node (lf 127554691563656) (lf 7822230227550390878248) (lf 127554691563656) (lf 127554691563656)) (node (lf 1958097) (lf 1130493675819008012) (lf 1958097) (lf 1958097)) (node (lf 113039213253971786519461942) (lf 1108019656671526968) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 7453250302387237781643) (lf 918834390481076278) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 8265096202707324796972) (lf 3691421747) (lf 3691421747)) (node (lf 2056415) (lf 1044925283906158628) (lf 2056415) (lf 2056415)) (lf 141304359002337)) (node (node (lf 10134659219) (lf 7527028265980833103888) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 1116991671688151092) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852597349) (lf 1130534363923857512) (lf 7852597349) (lf 7852597349)) (lf 3309867)) (node (node (lf 123158188507280) (lf 9297933719155262193694) (lf 123158188507280) (lf 123158188507280)) (node (lf 17114325151) (lf 123158993305676) (lf 17114325151) (lf 17114325151)) (node (lf 1957999) (lf 1098956382189060110) (lf 1957999) (lf 1957999)) (lf 3228009))) (node (node (node (lf 4630618117) (lf 864783491727163427) (lf 4630618117) (lf 4630618117)) (node (lf 7315365933) (lf 7822338313941447966760) (lf 7315365933) (lf 7315365933)) (node (lf 1712273) (lf 140747891376140) (lf 1712273) (lf 1712273)) (node (lf 8121131113) (lf 1153056760375722092) (lf 8121131113) (lf 8121131113))) (node (node (lf 774698310208405636) (lf 1008911876090232867) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864357) (lf 139649520484396) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389369933) (lf 1062940781927301158) (lf 8389369933) (lf 8389369933)) (lf 3195139)) (node (node (lf 117110136283283) (lf 9371729694952907980816) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 9298023804341949300790) (lf 1564843) (lf 1564843)) (node (lf 16443547845) (lf 7674476113383164837896) (lf 16443547845) (lf 16443547845)) (lf 3391803)) (node (node (lf 95119098552453) (lf 100066161770526) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369609413) (lf 9372062998708729348180) (lf 15369609413) (lf 15369609413)) (node (lf 16443662547) (lf 9076861015148939018260) (lf 16443662547) (lf 16443662547)) (lf 3228021))) (node (node (node (lf 1543577607) (lf 1008900885470511148) (lf 1543577607) (lf 1543577607)) (node (lf 3154468903) (lf 9298275998224501112872) (lf 3154468903) (lf 3154468903)) (node (lf 134704470319301) (lf 1130534357884059662) (lf 134704470319301) (lf 134704470319301)) (lf 2089211)) (node (node (lf 11745239183) (lf 1117009263874179139) (lf 11745239183) (lf 11745239183)) (node (lf 9002857884217955877012) (lf 9150503890549486485550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8523603999) (lf 130852286480440) (lf 8523603999) (lf 8523603999)) (lf 3326217)) (node (node (lf 12282224791) (lf 9150503874056812068880) (lf 12282224791) (lf 12282224791)) (node (lf 499765) (lf 918839882871832640) (lf 499765) (lf 499765)) (node (lf 136904835899561) (lf 8560036922513145774088) (lf 136904835899561) (lf 136904835899561)) (lf 3293515)) (node (node (lf 88859811084653856798556166) (lf 954849988193189918) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077577) (lf 139654620758136) (lf 15638077577) (lf 15638077577)) (node (lf 139104933028083) (lf 882795691481956388) (lf 139104933028083) (lf 139104933028083)) (lf 3539325))) (node (node (node (lf 1122437) (lf 11677319203) (lf 1122437) (lf 1122437)) (node (lf 1071961176664227982) (lf 8264961094718503436332) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7986667543) (lf 1130533258775068692) (lf 7986667543) (lf 7986667543)) (lf 9445872513900345000124)) (node (node (lf 5435957257) (lf 16643981379) (lf 5435957257) (lf 5435957257)) (node (lf 135801968418967) (lf 8264961099116549947444) (lf 135801968418967) (lf 135801968418967)) (node (lf 942183) (lf 1130538759554515012) (lf 942183) (lf 942183)) (lf 3490077)) (node (node (lf 1302559) (lf 6641584558137745408030) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 123158187999296) (lf 8523358271) (lf 8523358271)) (node (lf 68726792429613) (lf 1153003977374351372) (lf 68726792429613) (lf 68726792429613)) (lf 3490139)) (node (node (lf 3825541157) (lf 139648580960286) (lf 3825541157) (lf 3825541157)) (node (lf 59928820162573) (lf 936833943771676680) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298276040563618513108) (lf 9076861023945032040484) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 79170609111056)))) (node (node (node (node (lf 1335429) (lf 10603487262) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 9371756729744811786280) (lf 11745468587) (lf 11745468587)) (node (lf 1826959) (lf 882790748511567884) (lf 1826959) (lf 1826959)) (node (lf 140204444672183) (lf 1153049061109858372) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3020038157) (lf 1008906383028650038) (lf 3020038157) (lf 3020038157)) (node (lf 16308936883) (lf 9371900847131911159852) (lf 16308936883) (lf 16308936883)) (node (lf 1728667) (lf 1071946881670430756) (lf 1728667) (lf 1728667)) (lf 141304358772929)) (node (node (lf 14161207443) (lf 7527046280379342618640) (lf 14161207443) (lf 14161207443)) (node (lf 11511308769138242404392) (lf 9298167918430513791028) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 7315693637) (lf 1130534364192292972) (lf 7315693637) (lf 7315693637)) (lf 3244337)) (node (node (lf 417827) (lf 95668115193886) (lf 417827) (lf 417827)) (node (lf 17248559293) (lf 138552156323916) (lf 17248559293) (lf 17248559293)) (node (lf 1648378493627318318) (lf 1153035863346249742) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3195245))) (node (node (node (lf 9463472261) (lf 11275624488) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 116559507521576) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438002440724053245970) (lf 1130494775464869902) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 141303956300021)) (node (node (lf 918828891447050372) (lf 1135012667535679552) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 8264952088618760306734) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101305037) (lf 1098969578946330662) (lf 15101305037) (lf 15101305037)) (lf 3293443)) (node (node (lf 117110136283269) (lf 7084369458605781860368) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466523) (lf 116560447045686) (lf 1466523) (lf 1466523)) (node (lf 7986815079) (lf 7674485120582419595272) (lf 7986815079) (lf 7986815079)) (lf 3375425)) (node (node (lf 125905424130181) (lf 7527136360068471586846) (lf 125905424130181) (lf 125905424130181)) (node (lf 117111747289221) (lf 1144037459110920278) (lf 117111747289221) (lf 117111747289221)) (node (lf 16309182643) (lf 1044917583901818902) (lf 16309182643) (lf 16309182643)) (lf 3162487))) (node (node (node (lf 2617434119) (lf 1116987276527599660) (lf 2617434119) (lf 2617434119)) (node (lf 7449468967) (lf 7527055302971760164908) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 738675560972320788) (lf 121510330671253) (lf 121510330671253)) (lf 14020088513050675347516)) (node (node (lf 11745353871) (lf 704547) (lf 11745353871) (lf 11745353871)) (node (lf 65425170178103) (lf 1008901980485763118) (lf 65425170178103) (lf 65425170178103)) (node (lf 1826975) (lf 17180876856) (lf 1826975) (lf 1826975)) (lf 3244303)) (node (node (lf 10134659209) (lf 9371900831738748370960) (lf 10134659209) (lf 10134659209)) (node (lf 1024061) (lf 9371864829330008408128) (lf 1024061) (lf 1024061)) (node (lf 1925227) (lf 1062924286098341896) (lf 1925227) (lf 1925227)) (lf 3244369)) (node (node (lf 100066833784994) (lf 9298113863140357341214) (lf 100066833784994) (lf 100066833784994)) (node (lf 1679563) (lf 1130480481410842632) (lf 1679563) (lf 1679563)) (node (lf 139104664576181) (lf 1098968476816965668) (lf 139104664576181) (lf 139104664576181)) (lf 3441023))) (node (node (node (lf 11342585993) (lf 1135002774548742190) (lf 11342585993) (lf 11342585993)) (node (lf 3154485265) (lf 7822284272944942678060) (lf 3154485265) (lf 3154485265)) (node (lf 8120967255) (lf 1107970730417373204) (lf 8120967255) (lf 8120967255)) (lf 14093884496544902529118)) (node (node (lf 9731956873) (lf 17046683715) (lf 9731956873) (lf 9731956873)) (node (lf 855784546461073558) (lf 7822284277342989189172) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942147) (lf 1130531063778312272) (lf 942147) (lf 942147)) (lf 3440927)) (node (node (lf 1288081174635470862) (lf 756691604588527646) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4228243487) (lf 136352327729216) (lf 4228243487) (lf 4228243487)) (node (lf 139104127639725) (lf 1153011673955860492) (lf 139104127639725) (lf 139104127639725)) (lf 3408225)) (node (node (lf 57727112224777) (lf 6420241649148895789096) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 1062934733338279944) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298262528114529304756) (lf 9076861025044543668262) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 1116982327450206224))))) (node (node (node (node (node (lf 286725) (lf 1143993478645571600) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 94569274638376) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629901) (lf 1130537656016338952) (lf 130306960629901) (lf 130306960629901)) (node (lf 66528440148023) (lf 1044949469739221048) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 2885804043) (lf 1008905279020367907) (lf 2885804043) (lf 2885804043)) (node (lf 3020234769) (lf 9298023798844391161900) (lf 3020234769) (lf 3020234769)) (node (lf 12765696389844770111562) (lf 90170355810340) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 141304358953199)) (node (node (lf 14026940557) (lf 7084261372214724771856) (lf 14026940557) (lf 14026940557)) (node (lf 35737953558581) (lf 9371810779537410097204) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876131) (lf 1130537660848177232) (lf 1876131) (lf 1876131)) (lf 3227941)) (node (node (lf 1302673) (lf 9371702681051725103134) (lf 1302673) (lf 1302673)) (node (lf 12953575583) (lf 9372081002112122585152) (lf 12953575583) (lf 12953575583)) (node (lf 139104127393965) (lf 9076861010750892507148) (lf 139104127393965) (lf 139104127393965)) (lf 3195235))) (node (node (node (lf 1089541) (lf 1134993975838007326) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 7822284270745919422504) (lf 1417261) (lf 1417261)) (node (lf 184724396580940) (lf 1062934733606715404) (lf 184724396580940) (lf 184724396580940)) (node (lf 139654621749430) (lf 9076861048134287851600) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 95117487743115) (lf 1135007172595253302) (lf 95117487743115) (lf 95117487743115)) (node (lf 1482805) (lf 1144008871808516140) (lf 1482805) (lf 1482805)) (node (lf 6510321749) (lf 91269867438118) (lf 6510321749) (lf 6510321749)) (lf 1157564759124410592)) (node (node (lf 5704425491) (lf 9371720687753653223440) (lf 5704425491) (lf 5704425491)) (node (lf 11585104751533025017898) (lf 9372062981116543303732) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15906709733) (lf 1130537662861443182) (lf 15906709733) (lf 15906709733)) (lf 3424565)) (node (node (lf 1351717) (lf 810734800117071902) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 14227783764) (lf 1613893) (lf 1613893)) (node (lf 16040943791) (lf 1153056754067488782) (lf 16040943791) (lf 16040943791)) (lf 3244399))) (node (node (node (lf 11074117765) (lf 810742495423397932) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 123156577386536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 936833944174329870) (lf 1744981) (lf 1744981)) (lf 140754200477940)) (node (node (lf 25840603766799) (lf 13690830883) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915996881045) (lf 9297978763947629002798) (lf 103915996881045) (lf 103915996881045)) (node (lf 1135030266232471756) (lf 138001863180344) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3547567)) (node (node (lf 30238650327047) (lf 8265006115321614434320) (lf 30238650327047) (lf 30238650327047)) (node (lf 9224227824150015983770) (lf 9150593966940080570422) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1908841) (lf 6125057697579801018376) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 8412526040113757855906) (lf 9150449838557864919070) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613961) (lf 136354475212896) (lf 1613961) (lf 1613961)) (node (lf 68727597867093) (lf 1153049058022850582) (lf 68727597867093) (lf 68727597867093)) (lf 3187075))) (node (node (node (lf 1188972292462395396) (lf 918829992434565166) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 105015105872015) (lf 7527082324569524437036) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098999269653364884) (lf 882790749048438804) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304224719069)) (node (node (lf 44531361898509) (lf 15033172003) (lf 44531361898509) (lf 44531361898509)) (node (lf 93694038668630720082395158) (lf 9150593962542034059310) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1153045214564942032) (lf 1062957274601717828) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227927)) (node (node (lf 1269907) (lf 9298167898639304491024) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 9298113881832055013440) (lf 16980091061) (lf 16980091061)) (node (lf 15906726091) (lf 1153035862943596552) (lf 15906726091) (lf 15906726091)) (lf 3424599)) (node (node (lf 22542605918217) (lf 1144001175227121694) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 747682759421771784) (lf 1679437) (lf 1679437)) (node (lf 136905641205973) (lf 8560226089090658467876) (lf 136905641205973) (lf 136905641205973)) (lf 774708755769425936)))) (node (node (node (node (lf 548871) (lf 810737553727979550) (lf 548871) (lf 548871)) (node (lf 127554691580068) (lf 8264925063722461151272) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854109071898132620) (lf 698139315498287116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826975162423) (lf 1108013059601662008) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 13624254603) (lf 1135006073083625524) (lf 13624254603) (lf 13624254603)) (node (lf 1369119578441187344) (lf 112161729380396) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 2056413) (lf 936838892849070116) (lf 2056413) (lf 2056413)) (lf 9445881521099197104318)) (node (node (lf 3422724115) (lf 9297870661063897497616) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 9150539922645040398388) (lf 66524816023607) (lf 66524816023607)) (node (lf 133056612303010) (lf 1062977065811017832) (lf 133056612303010) (lf 133056612303010)) (lf 3227943)) (node (node (lf 1581201) (lf 8264916051025648255006) (lf 1581201) (lf 1581201)) (node (lf 17114325175) (lf 13690912844) (lf 17114325175) (lf 17114325175)) (node (lf 1135037413930401964) (lf 1153012773601722382) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3342691))) (node (node (node (lf 4630585349) (lf 810740295393411107) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 9150449844055423057960) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206733) (lf 1130537656284774412) (lf 15101206733) (lf 15101206733)) (node (lf 8121147497) (lf 1153056760107286632) (lf 8121147497) (lf 8121147497))) (node (node (lf 112709673787525) (lf 954868679756505152) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412501) (lf 9371954890327439704108) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820749) (lf 1130517866820010022) (lf 6241820749) (lf 6241820749)) (lf 1157564758855778496)) (node (node (lf 10182981059645083369476) (lf 95667175669776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548443) (lf 8265006136212335362102) (lf 1548443) (lf 1548443)) (node (lf 16443613413) (lf 140753998405750) (lf 16443613413) (lf 16443613413)) (lf 3277113)) (node (node (lf 88255274414891845003001860) (lf 9371756724247253647390) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940565910645915652) (lf 138552693194836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986913395) (lf 1044916484390191124) (lf 7986913395) (lf 7986913395)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 94563771711523) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 136350717116456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704818709) (lf 1062934733740933134) (lf 5704818709) (lf 5704818709)) (lf 1024123)) (node (node (lf 96216999387275) (lf 116554004594755) (lf 96216999387275) (lf 96216999387275)) (node (lf 1098981675319574692) (lf 9298023799943902789678) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510338079) (lf 138004279394360) (lf 6510338079) (lf 6510338079)) (lf 3227913)) (node (node (lf 10256777044239291965446) (lf 9371810759746200797200) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 532541) (lf 138550679928886) (lf 532541) (lf 532541)) (node (lf 1621361843598311464) (lf 8707601867903835865096) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3293509)) (node (node (lf 1368103) (lf 8265060166213724373022) (lf 1368103) (lf 1368103)) (node (lf 15638077637) (lf 9372063005305799114848) (lf 15638077637) (lf 15638077637)) (node (lf 68727329169461) (lf 7674593222366639472676) (lf 68727329169461) (lf 68727329169461)) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 95663283527726) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664260774) (lf 9371756731943835041836) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7986667603) (lf 1044920335634071572) (lf 7986667603) (lf 7986667603)) (lf 139104664527037)) (node (node (lf 1140957193) (lf 1135030262339436640) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407757334) (lf 138550143057966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 827459) (lf 1098986071620747332) (lf 827459) (lf 827459)) (lf 3391773)) (node (node (lf 156136825651220) (lf 9298275985030361579536) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362592311) (lf 1116998268757917760) (lf 4362592311) (lf 4362592311)) (node (lf 68726792478797) (lf 6051198665889813790732) (lf 68726792478797) (lf 68726792478797)) (lf 3342681)) (node (node (lf 31338833174537) (lf 9371954882630858309662) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710789) (lf 137997836550152) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104664461493) (lf 9076734923155465437220) (lf 139104664461493) (lf 139104664461493)) (lf 918813493921603600)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954849988058832926) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8264952085320225423400) (lf 1400875) (lf 1400875)) (node (lf 1712271) (lf 747682759690207244) (lf 1712271) (lf 1712271)) (node (lf 113038991888536552793096246) (lf 140753863868472) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1155085) (lf 918834384642531382) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 116559775957036) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1826971) (lf 1130531060825522212) (lf 1826971) (lf 1826971)) (lf 141304359002305)) (node (node (lf 12013707411) (lf 8264898028930557345808) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 1144013269855027252) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047258181) (lf 1130537662458789992) (lf 7047258181) (lf 7047258181)) (lf 3326251)) (node (node (lf 303139) (lf 9371720695450234617886) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 9150593979034708475980) (lf 1581121) (lf 1581121)) (node (lf 69826438324271) (lf 1107963581578018830) (lf 69826438324271) (lf 69826438324271)) (lf 3260777))) (node (node (node (lf 2483200005) (lf 864783491928686632) (lf 2483200005) (lf 2483200005)) (node (lf 7315234829) (lf 8265060171711282511912) (lf 7315234829) (lf 7315234829)) (node (lf 15101206733) (lf 698139315632504846) (lf 15101206733) (lf 15101206733)) (node (lf 66528306077753) (lf 9076897093423981297774) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 918813498284261508) (lf 12885426211) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864341) (lf 9298276000423524368428) (lf 64325255864341) (lf 64325255864341)) (node (lf 761933) (lf 1130533259983028262) (lf 761933) (lf 761933)) (lf 3219847)) (node (node (lf 12147925125) (lf 8264952072126085890064) (lf 12147925125) (lf 12147925125)) (node (lf 1564827) (lf 9371810780636921724982) (lf 1564827) (lf 1564827)) (node (lf 16443547813) (lf 5460875831733246869512) (lf 16443547813) (lf 16443547813)) (lf 3506491)) (node (node (lf 125905692598437) (lf 9150404802561591132190) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758931077) (lf 15033172054) (lf 13758931077) (lf 13758931077)) (node (lf 16443662515) (lf 7674584207470803320854) (lf 16443662515) (lf 16443662515)) (lf 3277173))) (node (node (node (lf 2617319431) (lf 1008900880973979692) (lf 2617319431) (lf 2617319431)) (node (lf 3154468879) (lf 9372062974519473537064) (lf 3154468879) (lf 3154468879)) (node (lf 117112149942421) (lf 1098963530759962638) (lf 117112149942421) (lf 117112149942421)) (lf 2056435)) (node (node (lf 96217938911371) (lf 1135023662652096579) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675319459988) (lf 9298077843139431333934) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1843423) (lf 134150821412920) (lf 1843423) (lf 1843423)) (lf 3195149)) (node (node (lf 100615985488019) (lf 116557896908816) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 8265060184905422045248) (lf 8389107765) (lf 8389107765)) (node (lf 15638241449) (lf 8707610875103090622472) (lf 15638241449) (lf 15638241449)) (lf 3457357)) (node (node (lf 88859811120682653817520134) (lf 8265096195010743402526) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127557309071496) (lf 139654889193596) (lf 127557309071496) (lf 127557309071496)) (node (lf 136905641320661) (lf 936838887815708708) (lf 136905641320661) (lf 136905641320661)) (lf 3359103))) (node (node (node (lf 11342520453) (lf 11678277678) (lf 11342520453) (lf 11342520453)) (node (lf 8781505959233624260750) (lf 100067101294636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 1071941933398343700) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445872513899808129212)) (node (node (lf 79724190736521) (lf 16912769148) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642742935) (lf 100067638165556) (lf 105015642742935) (lf 105015642742935)) (node (lf 843843) (lf 140750642962500) (lf 843843) (lf 843843)) (lf 3522845)) (node (node (lf 1288063580368977934) (lf 6715371534432717832222) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228309039) (lf 9150593972437638709312) (lf 4228309039) (lf 4228309039)) (node (lf 68726792233005) (lf 6125057699778824273932) (lf 68726792233005) (lf 68726792233005)) (lf 3539291)) (node (node (lf 2751766537) (lf 9298275992726942973982) (lf 2751766537) (lf 2751766537)) (node (lf 59929625468997) (lf 1130517864806744072) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298276040563618513076) (lf 936839987327336486) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1008895936393117712)))) (node (node (node (node (lf 1204363) (lf 10940039198) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 7084369471799921393704) (lf 11611234443) (lf 11611234443)) (node (lf 1958031) (lf 1130511268005314572) (lf 1958031) (lf 1958031)) (node (lf 140204310421687) (lf 9076861041537218084932) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5167521805) (lf 12214255651) (lf 5167521805) (lf 5167521805)) (node (lf 12282388627) (lf 1008900880974135340) (lf 12282388627) (lf 12282388627)) (node (lf 2056395) (lf 1098968479434702884) (lf 2056395) (lf 2056395)) (lf 141304224751841)) (node (node (lf 14161436819) (lf 8264916043329066860560) (lf 14161436819) (lf 14161436819)) (node (lf 516157) (lf 136351522422836) (lf 516157) (lf 516157)) (node (lf 7315693605) (lf 1130537662727225452) (lf 7315693605) (lf 7315693605)) (lf 3309873)) (node (node (lf 1351843) (lf 9297942726354516951070) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 139651667968076) (lf 140750441922748) (lf 140750441922748)) (node (lf 1648386740300103726) (lf 9076842997451894620174) (lf 1648386740300103726) (lf 1648386740300103726)) (lf 3244397))) (node (node (node (lf 10000343173) (lf 1134999476013858856) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 9298113868637915480104) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309199059) (lf 85221681070094) (lf 16309199059) (lf 16309199059)) (lf 136905775554793)) (node (node (lf 918828891648401540) (lf 1144019866924638272) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16980386013) (lf 1130537658029604902) (lf 16980386013) (lf 16980386013)) (lf 3318163)) (node (node (lf 954862087049461892) (lf 8264961079325340647440) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 9150539923744552026166) (lf 2056371) (lf 2056371)) (node (lf 7047274535) (lf 8559928836122088685576) (lf 7047274535) (lf 7047274535)) (lf 3408193)) (node (node (lf 99517413499013) (lf 7822284265248361283614) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 16643981398) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224480056519836713138) (lf 140747555143702) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3252619))) (node (node (node (lf 1122313) (lf 1135001675037114412) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 8264925065921484406828) (lf 7449468943) (lf 7449468943)) (node (lf 134705007206549) (lf 1130493676355878932) (lf 134705007206549) (lf 134705007206549)) (lf 14020088513050675216444)) (node (node (lf 783713206245908618) (lf 704579) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339772698647) (lf 11677646894) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587295) (lf 936856485035114564) (lf 17114587295) (lf 17114587295)) (lf 3195157)) (node (node (lf 1237129) (lf 9664380944) (lf 1237129) (lf 1237129)) (node (lf 12953559221) (lf 954868679890862144) (lf 12953559221) (lf 12953559221)) (node (lf 7449976939) (lf 1071931485487300616) (lf 7449976939) (lf 7449976939)) (lf 3260753)) (node (node (lf 100067236438178) (lf 9371900839435329765406) (lf 100067236438178) (lf 100067236438178)) (node (lf 15772262603) (lf 698136016694919176) (lf 15772262603) (lf 15772262603)) (node (lf 134706483601589) (lf 1107975676205924388) (lf 134706483601589) (lf 134706483601589)) (lf 3506559))) (node (node (node (lf 1384585) (lf 1144009973803499566) (lf 1384585) (lf 1384585)) (node (lf 4362461225) (lf 864785692227010604) (lf 4362461225) (lf 4362461225)) (node (lf 8120967253) (lf 1130511268676403222) (lf 8120967253) (lf 8120967253)) (lf 14093884496544902529086)) (node (node (lf 114908697059465) (lf 1135043453861691459) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974220161190) (lf 864790090273521716) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 548899) (lf 1062963871671484496) (lf 548899) (lf 548899)) (lf 3490079)) (node (node (lf 10671546511) (lf 8264898036627138740254) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 138551351017536) (lf 8523341871) (lf 8523341871)) (node (lf 130307900154029) (lf 7674593209172499939340) (lf 130307900154029) (lf 130307900154029)) (lf 3490145)) (node (node (lf 3825541129) (lf 6641602578033813061672) (lf 3825541129) (lf 3825541129)) (node (lf 114912724033677) (lf 1130533257969762312) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298276040562678857908) (lf 1153052357631524902) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 1116971880478695440))))))
set_option maxRecDepth 524288 in
private def p31957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42e0d0814f03ba015403486d30ef21b2c3e386e30e621b343e4874906360a9c2ac810a88b3324c31586330c7237c46f78ded0a5216cc791850f044a0f8c2b5414f85b211640a78db71eda00bc30a806b19233c343a44615874200bc1d783ad089e01ac22383f91b561b4c6bc81150ef20114398831b054e04fa0a7c2d900aa01a436686d50da61b2c3e4873b0ef21f1c3a4876f0f861cc4371831d06360a9c08586891bde11d42408483029e129c26783731be232443218ded0b5e185c30a85411dad1a2631f8ded078a378c333c02f1eb1042e02a83c51bc60e8401783af075a166c223844f07f237bc6d58d7908ea01140a6810b027d166e01783af1eb2111c6f685291e5d116616c81a10c5618cc31c8df11bde37b417d85290b6636dc287805500d21b3436a86cb0f921cec3e387490f5a1b8c2cd84f708b205347b7845f805e3db222cc5b31926323c085810d1b56117c2d986210d120f8c25184590889166e2ae8def1bda16cc2cd8df088bf117c33385f48b37188433d86870b3637aa7b7c47b075e3db61e28de29e23066416f8f1100d13dae12d81d49ec30ebc2278f609ed319046f84f498a7e0b7c31d8f491e0e3d927b3c5090b553d96289854c9ec700ac7b0c15b1b553d7e12e81d49ebb19947adc58b0a1217d27acc3a10a4211341d74f5789ae06527aac5b30a6a143a7a9c1611b551ef622783ae800b1ef4371853d08ea185c276854d0f321de43698055029a00140334f51805e019a7a7c0451e413d3601680291af10c163bc86d286070c0c19983049e9717d414e85929e93066402e4f4783320b840f881d71e0e153a7a2c70f0dbb1efc36e4f43833207bc0ea8f419e1e019a02ec53f00ba075a374c7a90dd10b5e0dc813d05a70b5c19582d29d43194426683810d0217fe722817a8bf30e4c75045938bfe14142fc458f8b26140c2c74f3f8a72073279ec45709453cee04580b49e730e341c881de9c430e2c17e4e098a1a0092703ce091c42381a79bc5030b55381e7048e069e6b14c420285929c4318e471042398e761e6a0d6c197006608e40d64e098c7618d47044f338b663c8a798c08b01bd02e604580b89e5f16cc2fd4f2d870a3a92795c4bb097a0f02794c7e10e730c9c3a387389e4f0bac792c7dd0e571f143954f238d0e188a790c08b016d3c7e0b480b69e3b10fc2df47b38f921eca78dc1a3043e009278cc6870b553c5e17081d69c2b18d431d8e148f6f1ea43db4f1585320d1a789c1a10a1d3c460eb8f0f8e8a1b2a382c0650e0a3c363e486cc9e171e5438ec7bf0e393c262a581d51e0f1d143c84f058f8e1c62781c7c70d953c0610e826c9dff33641598c7a9dfb143c32b85b909453bee0cb8e8d03613be61d083ac9def1244250840a9deb065c0d6465d8c9e0d5c32e4ef18cae3bc2779c3a10a2e0eb2778c5b509453bbe28b854c9ddb17c433a40bf89be0e5434740bb8176006405f4eeb89820ecc2054ee98712195430c869b0d193b9e2f685db0a1d3b961ad85770cc13b8e2b286b69dc3194c26185e30cf13b7e1c4868e8d871b0c37e4edd88a205ba33bc4c50ced3b6e1f1865909b6168c34783350ad51ade32986750cee16cc297850e8d6b005c35b86b49db3195430c868d092616fa76bc4e30d063b563eb877a961f003c0008b0e9da70e4c7624ed18a76153a767c51903591a2e1c7868a88b7115422d84a29d9b13840ca4ecb8122098c06f4ec985420d1a763c4c1081d388e2f586489c170a6417f4d9f9b3e381c3178e0a9b3f18ec3198e229b27364c6cf863b1b2d364e319862f1b253b1632a86909d871ea43974ec1833e013c0124ebf885a0f0275ec4c109453aee3e387a48f730d7c0ca46bf8d7e1ee262acc5518a6128a75cc7790e9d3ade3e487048e17045c1a346c18d821c2a04ac16901292c3e2408e85075d1dae3d4876a8ecf0adc58746f98ece1be221bc4bd07ba10da75ac2c30a6e16dc2fe4eb3836a0092756c4171d593aae75586f89d63165413946c98df21b24757c77b09c53ab620a82729d571f643bd4ea9826604e40124ea781ba3a9610e82729d4713042324ea18caa136c2d4868e9d3f06840ef4e9d897a10de21b840a9d371d2c36cc7bf0db13a663a68e978f521b823cfc7bf0f3d3a565e4858715513a4e32986769d231f243a447658fb21d92747ce5d0ef91d9e3ec87ca8d871b0c3b34e8d8e9e1de43844e8b86c2399a744c55907ad3a1e007800107561204742c7490f921da2741c7270f8a1bc2345c6550d153a063a487c90f2539fe2e483570cbd39f62b2858a9cf71c9c3e287d09cf308741374e77843a16140db82489ceb091c1a381a705260af2739c6c50fa539c604b856d1ccd39be09e83bd08d939b63eb87ca9cd71f34731c3551cc539a60d181a5068d399e10e824c9ccb194c1b485870cf11e1632787849cc7193c25c85c90cbd398672783989cbf1cfc72ec7cf0ddd396e0d98365048d39661de80249caf048c2e084669cab0a64729c21d06ca0d1a728c4b902dd393e3e6873e8f0b12e432f47458f8e1c32363c6c70e891ace35987850a0139361c983850d51392e08a80248f9b1f3c3e64e498e7a391e3ec86f89c8b1f7c37fc7810dfd1f5e3ec87d69c87025c1264e4186ca092271fc7d70fb21cf2362c6c50de938f6256834f02dd38ee267837302f538e62b583410945) (ReplayFast.packedGroup 6 0x1efc3d34749846e14741fc82dc8e67075c147472d8b3a1c4c39d87ac8ddf1f6439983268dc70664074825b00d63c3c0e946df821a113c01c812e8d2306640f58f6a8c2f135c273459b8b661882278c527114913b615b8453025d11b66d58dd71bda0b4c15b8453142911a66f18dab089e375c6f682d308be1d9a006c00d1a960f346f3445f88d2122c2364407889e00e424087690eda1f243bc87490f820ebc276861685f30d8412341d79e0a1c32034c7c70dc500366f380691bae075c17c800c83af07fc203800d0a2203840eb8db709e237bc319845f00ae014c6e78d8d02fe3cc420e841f1da6156c070817f078a378c79881d902b636ac2278b4d0b363a1c1f38f210cdf006c0ac459b8c222f5222fc00d03ae36dc22f84e909d6038403386d50e761eb40748d8d02fe3cc420f82530b3a37aa278c45f09e213a41e28de30a4237b42d9862505b20bec6e780570cdd075e006845f09da13a402a80670d9a1b5436987c90e761de43a486df0f861c440eb8dcf0b3637bc31984750cd70b8c30b41d789e213a416f81d68b37117c006851109de03840d083c51bc614742908de91bda16cc287859b1b56113c08683ab025e0f9c15380bb0afa17da2cdc0e91b1a038402286130afe3cea006c59b001913961ee8420875b066478b400d8cd600343158dd71ed237bc348825308be1bbc6e781a103ba0eb416c8397063a139439646ef80ae15147a143ad88be0eb46db80550edd13963e4874909c90eb60748d8d001a18ac070817f078a06546f1815b09c20eb46d586e18e92113c3e4876909091a46006866b1ed237bc6eb80ef1af203a46c6862b01c23cc40bf8db700aa0b8c22f80670da61de4398831d05062842335c5590019101e0778d7885bb157c2bc400d8b36038464984071bde19ac02b805500a603bc6e78db71b1a35e40d0808b1bae05fc798826704d6107434883c51bc60eb43a787490e9a1de43e487a90e621da4370800d1b560ac60228e4a801b18cc0068001089e2c3c097848505621384256819502e20e5c377831d0f9e0b7430886fb02ee27e2337cf4103ad19ae22f876e89cb0eb47b644078cde3dc43d5866f1ee203bc6bc80e91b1a03846498c8f078a378c1d687490f921b342038db700aa019a203c1a105f605fc0ef841b083a18943138ecb04ce16cc2dd85b90bf2056c1a384a308d219ac2728407098d3dc60778d79005e00ac6f18dab1edf10143094e4d88060ff4251466f88be19bc3d5cdcf00ae1dbe1e280670ede378a337c66f1bd11dbe36687c90e920eb2337c1a101d236341e28de3005e0eb43a787490ef21f243d586cd00ce01546db82fb03be107c31382531bd619ec2af859e875b00bc1d080ef1af20eb41d783e7089e36ac309c04501c203a47908d8c8217011405b40699bce042c2cd806905f30f146f88de30c8614846f6423d8c32143a034c4f109d201a42888f6f05f2375c03586d30ef21cc436a873b0f8637bc31984ef1926323c2ad83c51bc614846f6861305b23a7c6f8802f00d61b5439d876f0d9a1f243a48665047a393422383ab090a0f9c27085890d4e159426d8ec48c2713b42748613063a19ec1cb8df10c2b199435442f989d213c417c80699b9e015c03442f980d61b343e48749034214447b78c93191e0f146f1802f0a4237b42d9850f0ad219bc30a82f385e60be41a3466f8a2213bc33785f70bea0d94223858f07ce0eaa7b7cde90a3a3db2085c59b02153d8639d87c28f0f1f243c385009ebb06840ee46bf8d7e1d3a2cdc1ff1bad116600f80bc8217379c085845900d61b343e48749078a378c0178df107420ebc22686431bd911662cd8dd680d301a436987790e2211627a5cdeb083e36322cdc59b1bde01ac36987790e223d2c6e7819900ae3c5e2a28f169e9701ac36687c90e92166c6f786330a4e324c64781a11ec20b6474f81dd078a378c1d0802f1eb20ebc6f68447047a37c2452c5650b1908f64528f5d0cca091411e8f4b1c9a0d1a035c069000201aa7b0c6cd0da61f243bc87490e620c6c1538f61078a0e846f14f61878a378c0178f59075e37b42238df10cca164a2cdc59b1b9e015c03486cd0da61f243bc87490e221cc46eb8f611ee2015c0cc831b03ae0a9c27b8f6e8b37375c2cd800100aa01ac6db86cd05f61f243a486148b3701a436687c90e923dc430a80690da61de439886cd0f921d2416c831b054e0f146f183a10b353dc629386391be237b41708447078a378c1d0802f075d22967ae8665043a396c2c94689844e1632170c5b30cca17d2085cde70216373c1708dd688b3075422c825d1bd5116620f825b1b190b8602b80690d9a1b4c3e487790e921c4422c88a505c21a246f748a58332075c2a28f691bdd11667b8805700d21b343e487490da61de438884590e62229417086151bdd229602b819903ae229418d8545054e0f146f7859b1bc53dc602b80690d9a1f243a486d30ef21c4422c873103320b640eb831b09ee15141538def0d123dbe2cd8f6c88b3015c31586330c7237c46f78ded0b6611647b0c2d90c2911660cc81d70a8637ac0a7c6870c41042e6eb81a11bd2053c74f8459021636dc1e28de3005e01ac36687c90e920e847b04f239cba1bea085c14f00aa01a436687c90e9237c408582e31bde190430a4f0d844a0d1a30ac625078a16cc6f186671bd9)) (q (ReplayFast.packedGroup 6 0xe478b4f5581aa076a4b0c96112ca11e44ac4f5384d6076a3ecc7d90f793d062ea850e89d713ac7a04f4d85320b327a5c2a10f093d26112850e9e8f124c24c84209e8b01d40124f438f2615227a0c25f0b393cfe26e81849e7b1ef41f98de89d033a042a44e9b8a3a020c01a8237014a3a6c77c4f398a4e156a6f1c1ed1bc53c761f88ef29bd337a42144f17889e0eaa788c6431b193c3e1ee84089e130e3c1a34f0788060f02781c5130a913bbe39b86ec8dc31b846a54eed8b72053a772c4bb08c91f3e3e787c49bc71f143a28de29dbf16cc31e814e9dbb3a44767c7930aa13a1e09a81208a2b145431b854c8f7b00d43de4e7f8a420bea737c25b03a9399676180169cab00c435cc6b901991e3e12d878e8f8f113c3e34e398c7e166a6f8c9410296257a6f7c1a11eba009414f81208f1b1e346ec81ed1b991ae636e86b89bdb119424c840a9bd70f742054de98eba1d2a6f1c7910aa31544274854e9baf1d742144dd181061ad26e7c4df030936de1f080949b570fcc77c47d99d021efa3e7cf070f7d1f2639e83988f8f1efc28b80390f263a4417d47c580b6096c29f81d48f7f145c2a547bd87e63bca3d7c64d0b66192a3d4c3e500491e3e0668f4503a91e3610081e91ba11e2e74b80168f1312b476e46e383d61b8a398c53f0e611e0628987bc8eff07c47a447798cb238e23bbc0531d0d1a4602b86908eeb065c76747738c9e3b923b8c6531dd9198e2608e6e8763193c33141b1832e06c20d5c197035506be0cb81ae87530e841d443ab87420eaa0e9c3a1076106660cc81d283ab06640ea467f8ca219fa342c6510d091a0632886808cfb194433e47478c9e39fa32fc64f0cbd198632786608d07194434142e18c7a0b82380c7470e011bde3a386f68e6b1e0439a473b8f021dfa38bc73b0e2d1aee39d86ba8dab1cec36a47238ef21c8a35ec7790d791db63bc876c8eaf1ebc3ab47278f8a1c9a392c7cf0e491c863e787208e6f1f6439b47298fb21ca238ac7a90e291d763df875c852f1f2414b46d78f921b5a1edc7c707b514063c785008ec71e3428047558f1614023a9c7890a01121e3bb84868e6f1dc424347358eea121a392c773090d10f63b1843c87b71d4c1ed47238eaa0f6a193c737064d1c8639a8326852f1c8414b47178e4a0a5a38ac723052d086e38a821a8d771c5c10d40178d76005a35cc6b9002d1af635e80169b1b19942978f5a9af314242c54b0f83423ce23cdc19f1e7d1e1632b8f1c835b147c0d646778ca619da389c6551dbd04860b381208b7f195c2df468d8caa1a32347c6550d1d076e0d081da839b067c0e641cb833e072a0e3c19f038d07260cf81c88ad719642b546758ca619d2339c6530ce519c63298670854b069415241c5833e07120c2c165030919e6329867888db0d743c2446989b62c3a05fc655017d101e2628e6484a30cec19a82fe8497054401241dd8d5e178c356400d800a057c006405d84960cb4128400d9b6e00140068dd70c7607746e781990a7e07c416f805d0e261cec3cd8eef078e378a0eec00d1bae06846db863b000a01fc1e381dd1bc60b641d08df11af237ac23484071bc600346eb8201000a18f40b0845f08d911a60d080051bc60e840ee82d9001a375c6db863b08d2101e6f7853d08ea101c7a94d79801a080431d80050a761bac7a94469801a375c31d8df1000a058423485b3029d352e01c86d28e6307b43984c938aca1622647c38b1ca91bd637a83270f021cda3dec2010a951e961ee840e8e63066412e8f088e5f3c1c2a546eb80723bbc74086d28db73d8437546d38742145c3de46699de2128c08e84448c27046425143af88ba3cf217dc3a1075d038e071806483bf068417d81de85c314bc170424580060192040c02b00cd00160068d4b0a8e375c10a863b07ae091402680051b6e0454040805700a6373c6c681a103b6098e06d80248103045400682631bde14f40408f471b9d020602681a103b60094129808101b6184c6c686cb01d21da2131c00d04063b5c6e782631ec6019a131c00d04061b54369873b0ef21e6c3888ed11d0e3d2a002c00d0c76080c02a86691b9e06840ee826305b237bc3098f03000919a602a800d040614fc7a48f111bd203bc7b78d7884c7003410181a103b6184c36a873b0f36098c27485508c270134006820300d6019c0748f4d1b1a022c20e80250232184a131c00d1da215346f585150b4e3d546f64245801a151c1eb8d4b1bae18ec10a82031926323c6d581630cd2015c0298dcf1b1a06840ee81db1dae09ac13182d905ee0bc41298def1bd60d1c29e8ed10f221e5c3cc87c70f521de43d2872f0da6167418e831b00d6157c6f88397054e0adc0778de91bda35e4332824506d519a6015800d0406324c64780670daa1b4c365873b0ef21f1c3cd87110e621b6c7688deb083e36340748e871b9e06840ee81db1dae0b6417b82f104a609946f7831b019a0d1c29e8df1056e020c7b28ded1af237a433482451e693c160cc8f5e9daf068417d81dc9d0f14fc3484e4d8a2e392e29d854a8c27324c64780ef1af239343094de78aca19942c4423984721b52587c5a91da51c3638687c70d960182452c41d09451f0e07480608f5b13042334011802203323d5c4cd1dad1e763e4879c8f4f0f74251476f8a42114c2e94769819a1d9e3e386da8e9f) (ReplayFast.packedGroup 6 0x3ca43404eb181823ac27f3c61d0d193f96196832906560764137868705fd0af614a830b057912be26684ae8ee712d43b94e7b8b9e39ea7f1c69f1fc3179433a4fdf87ca034404a4faf89a23eba7eec5c108d93f6e1ba86809fb31f547c24fd786ae173c32f4fd583660a6c1664fd3897e0da426c8695071e3a4c346857d0d6d3f1e0568fc69f9f087406a85a91f9d3f4610e8fcf872609ca7e6cf5306053f2e14c8fc983660b327e3c0a700493f160d9820c9f870a641684fc18e6a1f4a7dfc60102820c0a7dec4d50de53eee2338fb98932103a7dbc3690d3e12fc33a4fb5839e0ba273dc3571cf6197a7d9c72b0df93ec622081209f5f180c3404fad86ba12e42b686609f5706cc7d38fa98cca09227d3c1b3059d3c96302829503a21a0479282e89f4b17041684fa383a20ba27d0c0b104993e7e1c086811f3b39140be4f9b812e15b41264f978c0a18445df4e7b9cf60afa7cac7db0f9a1d1a7c4c33b04913e1e25885c70cbd3e162e3846c9eeb39b432f4f718e6a1f7a3abc6110d011bce1bd84af8c0a1a02156c2ad0ddd0fee37983fa82e70d4c25780a3025a05ca379c7570de53d6e12382210b113c1629785f70a12162273fc1410c020c0271ac1d904d9071e29681c69c6714940194e2980820722713c5291ad1384e02987c29bfb03d40354dc989d2075222cc02d01de1c14768400388b2107c0014da18a7e14642a54d698c86156a691c4d90d191b4e3cc854a810300ac0408c910da51b8e2298e7e88b3384c7ad8d691b42014c22c8dfd1a46372416f86e29a47056c6914db58daa01aa6c3c02b1ed1348e6da8f5b1ad2384c22c8dfd03de00ac6d080531a4613a46c38e2701d6018436587451cdd37d615981aa9a47348c7138d87882a000a691cf5b1ad236d401584591bfa384c0f78da100a603ac03086cd1d22348c7148f691c69348e6da84591bfa3d6c6b481f3005636840298d2181d21c343e244599e0a38a471a8f5b1ad23684074805308b238cc7098f5b1ad200bc0ff8f950d9a3a447ac44599e0a38a46d08e131a4208246fa8f751eb635a40178da100a603a47828e2900c61b3475b8d21041237d42928e1303fe00cc22c8d869a4314a47b844599e0a38a46918d2108b214947cb4459854e3d6c6b4802f1b42014c0748f051c52018c3668eb71d22348c69082fb1df2111c1f38f691b6a01147b28df503ee3bd41138459027d3dde2db82a49eeb3d6c6b481ff005a03a402980610d9a3adc0d785251c693dc67c4855a9e0b3c146d04f63808a04fa783c539009e3d8a782cf5b1ad2080c074806b060a1e647bb41cb809614dc16581ca9da314640194e318a72013c1e04e1f860a153e3cc855089d71c74147441d8a3214ec7ba803281c700a402980e2822b015c3b4400380060c143cc8e31022a38a429d8f851ee2153a001c0031b0e3e147ad8d69083703bc03543af87ce3be2001c0031f0a3d6c6b483af1b42014c03383af1b4238c408a8e290a763e1436583051d761e64275854a875f03e471881151c52105c7138f851eb635a407a895f01ea01ac36783050eba1e64215847d1da1000e7ad8d691a4634840008027000600b4017802b1bea387c6da83c31c4e3c141d78da11c623e147ad8d6904be033436e86cf00d50ebe29c808b1d82046420d841d114a0ebc7834f059eb603d46b442b18a960a463cc830500d504567ad8d69022a03d47138417052104561488f851eb635a46918d21082e389c08a800100aa015c6e48dfd00d61b3436783c51d221d7470f82b11bea3d940238f871b0d0ac620b8e27034236ac7828d871b6a022c1584f9984620a3a08ace311f0a3d6c6b481151b6a00ac03086cb0e8a1da46fe86cf0eba1b347488291082e389c6918d21078a387c7c38d871e0a3e5e6fa80471ec93c167ad8d69005616862928f68822b3d6c6b48115005e38d208ace310522105c7138f851eb635a403286cb0d9e1d1438e875d0ed237f40d08f051b0e022c02285a1004a04546e44f059e0a10a27b2c2091ec93c161f98e35878a387a2d0c1411c623e143b48dfd03420a4420b8e27011601142d08e9f03b60094104829f06020ca419a824908520f9c05e48a5883622923b4c5431e09168602282911f0a094c14782270b3f03e479d429185223682291c4290eba1b3a148cf5b1ad203a47c28e310522000c29186cb00d5148e7ad8d6901d2097c029876889e70ad429142919f0a3d6c6b4805301d23e543658e3104be1b3c3ae871d1d761b3474883c9078a389c70f8f5908560a4471984e1072e38d432184f30cf61aba279c59f09e616827cacf5b00c235a27c9c3e71f23149477c45238a4606ba6d5c5251b553e3e09d82d09f1b0f7c2b54f8b85320c027c4c6431c693e1e7ad8d6901de0fcc2144f859c263d6c0ff8d68806700cc1188ef49f0700e415981ae9f0314dc0e54f7f85320e2c1804f0b851e3c2c2a84f7d86ca399a7bdc0b108193de629681c89eef3dc42a84f759d6e1e4c2a54f73807614947b482b31ed71d4436081ae9ed3113c17d4f5b9ed23dac709863b078e387c2a887931d22352c7ad4f718c76384a7b7c29f06013db62928ef51d1a0bea7b5c2011c253da61e68e289ecb14b47b1cf5d03b6072c64781c89ec314e40e54f5f8a7207227adc1611b691f3e29f87ce882714fc0f981d4881b103424684129e2f))) (q (q (ReplayFast.packedGroup 6 0xadc6528643193d06b60d68209190d06b608080ef02ce05a47a98c871d8230fc662819787f23a6a08ac32f068209342508491081e042400683f51239040608a81ad03fe306c24884a120360d0419b8101022a06b40fb81ff03621044139832f049a03bc0cb823701aa24720d8c04f190d06b608a901b035a06c41d3872d0d8307d45f541b1835a2f6c11b832f0682093419b810104e61284248841117e20fe406a8779123906b61a08337020209cc07e901b008604540d681b10e5a07d466241b186820cdc080901b0082402c24884a10086104401f8115004e0cbc12681b118260fe448e80f31d5a00320d8c1f503620fe460d41b18a3a157c2bc87a10f463ae436081d3036204b463141ad94b607d466a411586820404129901b004e0cbc1268115035a1c0c39682330a3e3bd4383879f14de30040218cea94df1cb428f823306820cdc2af85790ef2010c75690148ef30d0419b8a6e8e070cbc1a0824d04a606b419b8273094212441d384110e061de4537cbdb01e63ab45fa4779892212841d384110082402c3bc8c1294b730040208c9c8e07147401382331dea1c1c3cf8703185630043bcc3f900e62802381c51d074e157c0cb8578835b009c38181ad17b6010c0208c1d2016304c28e828f1dea1d2675b871a835b08dc147871b0f3a3adc3a481ad0e5b1cb4027804317c51cb65f8804119151c0e25084911856300411b8043082233ac1fc8a0100de247208ac341066e040413982532036009c381900b022a147c77a87070e3a0a3c1a083370e591c0e1a083370202406c381872d81ea03bc7568c208e07012c129816902ce3b0403586cd0d9e3a4438e828f046e3074607851d1b0d075e20b8d02832f105c80a4115804e402c60980ef051e1c6c38f86d7060a018400580a507ea105c006410183ae40240cb8703022a2f8c077832f0682093480d872d201605a40b2841b0d9e1c743ae90331872037c080800d07ea10a20cbd00903ae065c381c1e103b6404a0cbc51f022a40241978341049a406c0eb872d0abe402c0b48165035a1c1c3cf871d0af240cc1fa870317ea065c5ef4703822a0cbc1a0824d2036075c396855f2016147c0d687070f3e15e41fa80ef0ef21c0c80a477981de402c3bc83c5083a33ea3bcc32f06820934381c4351241065e08080de822b40241978341049a406c0eb872d2016124424b84a1093a1de40138c1317b6147c0fb8ef50e061d140cb8115182d065e2af8c130a3e009c0fb8ef50e0e1e7c2bc8eb70f261c2418287031c96309474f8197200e4052423ce131819065e60d8c13032e0074197833d009a14ac60782cd0a1e0acc2d6884714b61acc2a085991862187c5375009865e0d04126901b03ae1cb48059009182640ac0f081e3205d40ae28f80430abe009c77a87070f3e15e480a80ff181a097c03989fc81ff05a40b280fea0131244250901b008610441978341049a075c396855f201605a40b290092056147c0d687070f3e1c743a48579202a40cc07f8c42a067097c072828ea057010c0b4816519160fe452e8a0104be01bc06f8c38a013010c804902d191540260f0804303c640241fc902aa0132974140806d12391cb680584a1092230ac64e900920663004021841119d60fe450081e30e5940ce8048c2b004e03bc0fb8911035a1c1c38486d9206540d61fc8a00a0670c1461580ef206604047098c52a06740d461550098a3e30ac01381e1035a1c1c38486d9060a3ae48198043180203bc80490359a060fd481a500983c2128424b8491093a384c8045035814a002c03050339856009c67583f91df1402620b8c5483af406c1978341049a12840b38491093a05a47608041009610440eb8ceb1856300463b83f9046e40240dc8a67206304b42328a8aa01328040f5872d83b632e20ebc491094205a40b38ec10822406c020832f068209342af81d720122f6c396902f83b6305a396c1eb0e59402611b9009205b0fe45475009846e2fc4804902b83b632a2804c25d03d627f20ebc04102d2059c760802703c2402411b902b17e203bc8168ca904ba150c02b828f03ae0752816c1e102d2059c7608209198a338c29d87810472106a815c3f90a3a40a63a487a11d723be2804c1e10abe01040b481671d82009c60e8bdb0a3a1cb460b82091836309429d90090f0230843c98e911e391cb612e854300ae1cb40ea501ba03e406a813c065204b08e43df501b865e0d04126900b02ce05a480d500ba04a402c6135025846208dc64c5023a046097c12d8cb8a047128424b8491093a30ec12e8c54a04332a412d8c42a03f059c80ec1692031406e42c8024a033067c012501786e60e6280ad01507ea0fc460e501598420fe466f5013a026078c0fb8be6a02732140f58be2a02340440fc81ed1909404664a81e3196103fe07f80dea01f0684012500d82ce05a44218024a01708cc6095009804e01045ed854b0f320c14803ce13082e30323b8c4c306ce1dc2802c0a302e1400e0ec8212a00304ec0b147418e561d027ffc1a3034209b27fec4cd0ca212b43924ffb844609ca7fcc5dd0bde143a7fbc4ad1fe112be1bd84ae9feb12b47f88ff39d1e138a7f8c359013a05c213ac5a904e309d419a8270860707641814fef83b23fb6128826e9fd703ec1394fe98702135434143e587ca02527d2c1231f493ca63288605052a) (ReplayFast.packedGroup 6 0x102c4238c1d00ca1b343658e910e8a1da461585650b1a1624123819f1eb200942878c2d036a175479c49ff9f32322a014c6cf0836071c005852709420d040b3832f09220cf424e81690d22102c01485650b1a1624123819f004a143c0da8f390baa16fc3208674805300a40b3816913fe067c012804b1412015c03286cd0d963a443a287691a0633ac63b83f31e2d28266568ca907e6148c03549ff805227fc6568ca9190a38cc7468daa93ff00a402b80650d9a1b2c75b87450ed232747198cea8d230f140e3c6cf022a0d040b3832f02d230945fc8cfb196203bc0f589ff1a261a446718ec1048e32541088231038e2442348c9ff1a26015c0f580ef00520fcc03286cd0d963a443a28ef909d21166348845893ff015c0f580ef00521c343b4491d882e312a367c11507922fe41a08415066e105c139891d184a312c0418d1304be014c0778029019a1b743678e12923b07840f581db1961211e014802f18391f660f581ff194d1e8e49789490ef309ec490470383ee07fc64346eb83d22faa368c16702d200922a6c1f71c65116620f8c4a883b028c48d40618096319c077802919d60d0419b82731886020c029825f10f2284443a81b9157e049435a86cd00c1106e07a80ef184106b60fc8ed0822b002c1a08167065e05a40d6811517b62fc42988ec1048e2f8c0fc8ed1083a3adc60087930aca106c31a8c05181219942c5441b82d2059c7608be303f2154208ac203022a116420d8c1c88b3080c0b381691d821534609802d0aa21e6418284588a9b080c20dce1f0835116680386d6822b002c1a08167065e05a431d86350c5e3314760824708b2045466b4459840630c46518459083a014c694841f18b504560b481671d82080c08a82e1186a329422c841d00ae1b4208ac16902ce3b04101854d186a0454652454d8cca153236bc06b083603d4610454d8a62059c0b4858b0b1e142c72c41ad8a9a18ec5f582030016153431d86d70ef23a443c98e4d1bfa06b236bc62f0c6a1b341828e910f323934812853f005e145c17d84471df20f9c38186d70f7a30b22a6c6eb0406387c37582030a9a3b743bc41ad8f46308468180e303591e8e20a84171856038c62947798406306c07187bd187e105c66446eb97d6153628b816704021de42a686eb0f261e647488eb7060a1cb45ed8be1006a38cc17d8f5917c6111c602804b059604fa3bcc2011d9e14fc100816702d23a4475b8d4b0aa21e64182872d17b62f9c5f08e3303422f8c02580248e5b00bc035841b01ea401c6104703805e199c77c82fb07ce111c36b8d25082a341236bc52f0da234a46f38d2e8da314bc2d982e11a56330c31fc5651e25164e3328341065e36342c985cf837e091a28fc16702d238221e7c44f14690eb61d386d11df63be2080c0f307e62472019c417189d002e005901b00662ff40208c990202339c1e78027201600fc1d68c72879f07d466843ad889e3db2019c00b203604046738c270066326402583cf1a1e080c28f841f1a3614ec3ec83ac8a3f002c80d810119ce309c0198c9900960f3c687820318e6313c0298080879f0f3c28ec1ff19a10f3e20d86cd1d2231cc6738f1707e60f2467f403383ee00cc7194101984e009c0278043009a402c64c8bfd18e607dc080841a875b105c67f410183ee1b3475b8df519a1002e80d832f0682093425084910202002c1d68237079e010c20880710a3a0f2c66f901501e6247228ec23720590f3e1978341049a406c080800b075a105411b832f068209342508491081e2fd41fa8a8e875b009c250849117b6010c020803f082230748058c13075a30941ea9015181e3074248849d08ca113c54543ad83f21dd43848eb91e3a1054610400b8202002c80d802702ce05a420a8c2101ea0eb47608c1d202a14746f48ef8875b002c080901b004e304c28f81f7075a1c24182841f108d0eb68058ef51825002e08084150016040480d8027075a0fd480a8cfb009e080c0068ed10e120c1420f8e13188d0eb62508491081e03bc11b805f02020cbc1a0824d123a071e20f8108822b3b44019c709060a106a005c101203604540e381f70a3e00cc38483050e0e1b640778237004e01840058053014a0fd40d641c7882a04020d6c41f188d045607782372036009c1978341049a12840b38491093a05a408a81ad03c20f3c760804b0a5a06e420885cf038e0fe46628ca900ae01843658745075a33cc2d9863f08ca17ea0e3c1e114ce1b446308c6700ae071a368c491093a40c22e7c49109421044197849d0cf211ac3688a6715262a2c2e7812d18f11b461fc8cc519de319c15b8a6a879f017c10641c78a3a3be40d8cc9100c906b608a823700be0cbc1a0824d035a404c50341ada0360cbc1a0824d0942059c24881691d82012c29681c7082206b411b8ca7198a07ac81a41ad846e0cbc19e81ff079d045611b810120360cbc1a0824d0942059c248833d02d206b40ff811503623b04025852d038e10441e7c2d1140235a41fc8cf68363076c1298f5d1ea607fc0778237065e0cf461c841b194a020c3678e2703621c741678a09051a0c544ff4115835a0404077823700be406c0138209083e30e408a80830da21b3436b80a507f20f3c64546d183fe009c70941b18c5607fc0778237004e0b6420d86cd0da21b5c76180a507f2322c0268c5d0636)) (q (ReplayFast.packedGroup 6 0x922105c51d0416309c20d842306820cbc124810309d5147620d8c9917fa00b40fb8523189e03ac02980650d961d141058c270a3a01243758cb50f8a0f1468746eb82ce05a480746d7808a02f228ec41b1932339c292803b0846124425084090a46313c1058c2702d21b5c07086eb17fa014c28e80650b261b341138e91017a01146c38c728dd70d041978169007a092405e46d78846106c1058c2706820cbc368c24909d5164e292803b0e0a3bd2291c41b0416309c2118341065e092407c84eb894212440b480bb016a0124204441b84160eb46134419833e011c0124205840a01aa1d6c047203d082e04b800a838f13540be41ada04e337a09ecd030ed232b2080c4b906ba198207fce49073103f60b2819480ef0e5c0ca407184ba1ccc3b4403f8f1604ba014c02900fe00fa037c417186d018602d878e807f148c01f802906820cbc19b8061033e06841239011105601bc118807101fe106413740718342305c19b8fff181a096c416406f833e304c051809d107210c43f24061805201d4368404d82c20b4201fc0290016013407e803f00c233ec105813c80c300a402681a102ce05a4037803f1842013407e81011ea6311c072802903421bac250849108160d041978247083600340fc859300c100fe014804d0342059c0b48077007e002c02684a1092200a40d086eb081603f409e807101e60d040b3832f02d2009402082471e7a01040e38592807f002c02684a1092200a40d086eb081603f409e80710682059c197816919c60fcc01a8025008200fc1238c9518de08c429283ac80e3013407e800b020201c409e8c2480e3013407e81011ea600a40d0816702d201bc0d08c0d01da059c0b48025182607e401f8c0f18260cbc19e8c1b059a0acc0388912820300a4080804c81fb00a402680fd020306840b3816900ef01dc01240fd8a4612842488029009a0684375840b0682059c197816901fa04046108cfb03b600941298041048e00340fc81ad14021c1c04f84ea820300a402681a102ce05a40378029009a148c07e84a109220684375840b06820cbc19b82470da200fc0ed825304e61b5c079872d01aa0402396cce31916071c4ff874903591b5e36b8c1c838f338c0fc8c8a81fb071c20d81a10dd603f40b38169004a009c01f86d701e608c41f98c951bd23bca36bcc13184a30ac60781f90d9f14ec3e34523879a00a220dcc210462003207ec523183901360268115009a03f4014404d865e0d0420d8247009a00a400586cf0dae408c39687d90462211c0d687091d7224443de90209223216437548479896096c65847d9990a096c61c472d8e5a13c236bc6cf066e0d04136832f0836091c01486d71086028c433872d878e3bda36bc0290dae1bae0b381690086009236bc04d0d9e03cc1a0832f0836091c014800b0942059c24b849102d2102c0128593202213c421046cf86820cbc20d82470052002c2508167092e12440b48c17181a304c0f184210d9e0094021840b183a13c43e78c248d9f00a40268337068209b420d8c13182e078c60680ed04b620b403c87e88d231a4c33a459380ee01c448a80a31221153603c87f88a4708c4645441b8052071e0b38169038d0136014816702d201340e3c19f00df0104012404d809a32b4610802906820cbc19b8247001a08c40f180fd04da311c12d89fd00de4032026cc21022a311c072804c822b0d0419b816902ca037c20f826e80c3059c0b4882b004901366568c2100520d040b3832f066e05a41368c4704b61fa40128041048e0034118891a80531b3c08a816702d200a40d08025004e01846128bf9038e3b040268c9518de07dc11886d70d9a3adc6fa8ccc838f0454367806117f2338c6128cfb07e6106c66681ff038d01860b481670052068401286cf00160d04197852700c2159409e8209048e16341db8ef6827b149c2b28f130942124419e849d1eba0f1479c861b081616fc2ea858880c31b3c291841b094212441e2840b0052018461a8cdb03fe01ac68586cd1d6e07fc67b83f30a9a28e41048ca480c3148c25086cf09220f14205816902ce00a40d08025004e002c24e8061183630740ff872d0d9a3a447ac8c2d0c8619942c98f05027a1192030c523078a002c293816902ce00a40d08025004e1b3c0308cdf199207fc39686cd1d223adc7ac854d1a0a003432182090ab5018636785230836128424883c5081605a40b3802903420094013800b0d2233140ff86d70d9a3adc375820900c23d5448c46eb86820cbc1238c8b0b1e13cc3328cee8d230fcc248849d0d222e6c2ac86431472118c0ff8b8b089a335a348c00b0a4e0d04197862b0ab608241238a8f0b1e08c43328c870c72327a291c4a10d9e12441e2840b0016149c0148341065e2f6c5fa8bf117d603cc1f9895302123024291862b0c72156c60282090cca091c2c74523973615647aa43cf89aa3e7a0e3c5230dad00a634886cf00522fd45ed81c70016149c2508167092212740b486eb0aca1f640cf8ec1004a102c5f8804b0b1a0fcc5f081b508ca0f3a3ecc00b038e1bac2b286cf0a4e12841a0832f0922091c1e2840b0b191bae0148be70d9e071c1a0833704de300412e83c517ea2f6c250849108162fc41f98ad28d2300a43758be680531f64367841b038e002c29384a10682059c197849102d200a460b80570d22) (ReplayFast.packedGroup 6 0xce0828032805b00ec2928ef4800b059c0b4882d0049000600083c90052001437581ad000a1bac016805700a630ea016c337000a1bac1a0826d03ae05a40b38025033e147c0148001078a1afc038813d188632a4645825b005a20b403285590d9633dc3a2814f1cde1514679413d833e00041e280050dd61afc01780650d9a1b2c7488745027a06641f38f911df21f646e441998d7e00143758001078a067c09e802f00ca1b2c3a28337068209b40b480bd044e164c3ec882d03aa06642ac854505b21894651413d82d232140d882b10b2501c60eb845900e2337c09e802f0e1911660b48c9d19d600b42c98065044e1b3405e8e911f2501c60b48071044e02f41f381b10ed2375c38741b1990a32a401681b11f2101c60388c850b2632a220cc2090a390ebe0b4816504d6037a0ebc0f503ad0e9e77c8e8d1de90ac61f3873280df00a41a0833700de107c13641ad81f20452037c01d0a4e0cbc24885650a1e16ac35b802b8b1202cc2c5400580020f240148047008a012435f800501ea00aa002c0010052011c02480270d7e001403586cd1d223adc0378cc50b42321a037c02900920114023832f067a0b3424e849108ca009c005806f19161b8c78b8c9f07ce329432186651e0901be35f800b00de37d4279822719de3c4467b406f8a4a3e0a002c029008e011462e804918ce149401380010d7e002c250849700d61b347488eb71f223bd41f3822709e2001405d402b99be31ac0068f731991001607c842080030004014816702d2001420c8c94800b00a40d6800119621afc02b800519c600bc03780650d9a3a44292802b008a3da463741ad800200a40028ce30d7e1bac022804718de3254292806f00d61b347488d8680df03d4074891d19f500ae0028ce30a4a00bc35f800b02d200ac03285930d9a089c74883af017900ae07080f5006633ea002c6bf001605a40248405017a3c7c1138243192a00143758cb0800b00b4070805700ca1b343658eb70e8a3bd43b484e908b2344a000c02900be002c0b480010056009c017802d0dd61cb438180bd0786090c002402b800200a4015806f074e1bac024841519bd01be014800100561afc03786eb0092011c66f82b101d2105c621406f8052000401586bf02ce05a40378ec1078600346818cad0a3206ba037cca9035a015c62180e900ca408c230402b80de000401583a7882a32b402b86bf082a107c6908c46805701bc28b83a7000200a435f81ad204600ac02987c308c31b2c18287450f32104c360402b987600ac0d7c0570e6106b606081150056038407d853b195a015c0d6406f800200a43758045035e03a4230806f18d5118623086bf01d21b3c0154461883e10540ebc0e9188d06be01486eb008a000435f8291035e31ac726841518ed06be35f86eb0052011c1488001001601ac3668e911d6e1dbc37181af0aca10540068d050eea14bc34441af8dd6011c02f8341066e06bc139821503b506be0608e4d0057128424b8491093a075c62a400180521afc000802b00920114023846101ea06bc20f82b10522393463b87491a950ac6645851919d614ec15841af809203d402380450d7e002c3838c8b18ce310c28c805300ca1b341828eb70f3206bc2a582b90a7a14ec6778cf30e0a33aa383c0f5008e011435f87070e9336d43a847078d7e1d2435f82911d6e145c17d84470d7e002c3df85510a7a18ac6a58c5d18fa06bc15385cb18f214bc79747058aca16cc2978f1288c303d435f806b005200ac02380450092007400086bf060a1e642308705060a1e643668e910d7e002c65486c118c2159437187bf197a14f42978cc10b66143a382c6bf060a1e646d044619916321428b853f0a9500ae00080290d7e002c0b381690dd600ac1f3840501ea118438280650d9a3a44779901919151c160b3816900ae00940cf8c8488c300a4000802b01ea1bac02f86bf034e0844382806500a611840324705801610141f386bf0d9a0c1474887991de63684654446182ce05a402b8025187603e43f2402b8dd6000401486bf02d202f478f822701c200ac3ba8709060a019402b805301f230ea015cf1f01c2002c0b480bd0486089c37586bf190a015c29f807100ca327436583050e8a1e643bb87bf0e0d0006014805f0d7e002c0b48001004e00bc016802b0dd603d43818531080a0f0405e822704863174642846100e2327c38286351bc61c1e20f87068e071c0c645476f87ce3bcc39647498d9a01aa399c22701791cb6200840519bd1c160b48ceb0e0a3272383c169188630e4382c405048602f2381c2130a391ade38287030d6d1c1624b8337067a12742df86650d191c0e2b28f188d8332c465c8e4d19511afe005806783c2019c014851d808e1472033c0670e061b045f1401180220532291c6bf0edd147629982430391019e1e680668417040c014406780ce020601e802880cf019c66686eb03d232c2033c6eb040207b4653403388023c7a005c20b19fe148c28e8ce70e0a326401d820b19fe0f2468781fd0066019c0408c730e0a32641058cff0792343c0fe851d19ce149401d81670d9a3a4475b82fb035e111c1538f63001500ce105803319fd02063828c99041633fc1e48d0f03fa147467380810067014c0194705a03e011c005452387962ff228ec20b078633fa20dc341065e05a405b80bb008e)))) (q (q (q (ReplayFast.packedGroup 6 0x143a695c5eb1a5304ec1694d259932053c169424f86ca093c1664d218366017268dc6930bf1305e2d28c169a2717a40dd82d29a1f19e47fc8d0b844a3072682c3e30b4615aa681c3671f5533fe02480b4997332e45ef4cfb83720b32673c1b905a532e661a8cb919ce038467b8bdb179615f42c1839301fa305a67bccb9179133ce5548689175533be2f887aa99d719941694ce78caa194c5e8441983b21062671c1370599337e1a78198972f06645cb4cb999722f7a66dc5590c99335e50087e0994f329c53a454586660cec2a24cd58bfe1c12668c7051cfe05ea666c48b0932104264ac13b05363252664c15f027a0652662c1a5183532e661a821d06a232e2652c3751949330e0ae820c99833fa475881c6997b31540ca4cb995162f6c72d856d0972025c1584cb58f9a397425c82ef0cc2025c2b68f7c984316a46104cb18f9a39741b284b90e060bbc330833b1f3532b632c8221068d32a61b281c10bd20b3a653caab1f7a263a5f8c4d517e132963e587d50b422802651c61d1861327e3e18aa8987730ec5724c9d8bb20b4264cc1c10bd20b4a64ac1511f6132460d9820e991703840ca4c8789721982642c2930ddd2826504852498fb0df40be4c7982ce0a6c7294c7789720d74633816e98e706fc09b82d298df031c1be89fe98d70a045654c679ce611b262ecc6718ba2922633c319061a2d1a59cc1991671318e0df8f2098c3394c14e862498bb0c3c5104c5b867609ba62ac15505892f862608be098a70b4c397845e989f39240be4c4b8282058a623c37106e6266a621c36506760b041234c3b818e27a261cc0d9004930de2ac8f78986b0a0c5724c3189b61a32616c33b065a0d046044c2b86760cb41674c2781ae0092291c5230dc53096474850e98430e4c7534c1d87c615aa60dc29b0049305e1b28e531cd20a742874c1389820ecc3e38462981f303c376420b86b612e410587c2981f391c0be45b9850e28aa275cf5d04dd128632a8ed3094616e4312440f89221284275840e981b0e4c32a861f181339a47a48346980b0dcc1b789b29803011c79d4bfd85160a245024bf995960a045154bf5853a0d1a5f8c0c702f905de0a58176971306645c44beb849e0b5251bc199146d2f9e02483c097c70a2c1418a0e97c30ecc2044bdf85122aa25edc36505062a2c57281b30ef12a4e26f83951d892a2e1458a4694df187c287491189822442533c43f08c5296e1108f8c941318742344a018d8e0e624ffc4d302f927f61b9817c923b10b4775491b885a1e9248ac5a51f19244e1c6834692230ecc7874847829620e6269817a8fb30ecc3e247c7893210223e2c13b08bd1f0e25c8ff08f7f0a640aa83008f570ecc22f479b85321dba127c33b049d1e3e30d850e8f1706cc10a4779843a0922038c6510f5500de01b80708eef14ec781477585061de20cbc0e5032d1dbe1b28fa6887b0e9421e4717833a1c5a38ac19d0e290a5e0ce82968437066c10d46bb83361aea391c3a30e450f6e1d183da8eaf0d6438e470589aa1c12360c37b0d811ade26b86b68a33135c28c441386ce104a177c35d05dd0bb625e82ec807700ec7c8473389623f5a371c0390dc51cc62af859c8b2718bc70a42c589ba164a097c533025d01be162806e8e5f013c7af472d809e1e6a38ec4b720091c3e25b83991cbe4012386c4d50f96391c3eb817d0e0f097c7f4470587021a02381c35d097239743e6816f1f4a11b2367c367027617c416846cb83b23882360c4d10ead1afe26c838f0d191ade1ee842f08411a262598ff08b43135472387d702f60b8c3404199896e06622c9c39101ba06122a2c29b074d149635885f88a3312f421784e689e7137c1ca8ec502aa3f3409e403f810600c401f44979daa1a02230c38b1c69116626f83950d1910660aa838d05f9104e2f28672875f0cec19581b304910e9e139808b00490cde1b28f89059d0c961b281b31f123e9a17dc3511f0d0bbe25c817085db0f74217840e856305c4105c6f70faa19820ebcf31084107562c386768363168c28741ad8d9205f20ccc09f02e1053e2ec850e827b0e546e7412f808e090c0e641178a5e18fa08ac0f91e9d0416177832505d901c622882b9025d01be08b8f768067015c20940278a2e199c31a8e8080171cbc0ea40058bc619d2000c027022a0414038800b02ce05a40379019000200cc082800b004e04545ef8be704b601c403786bf066e0d04136820d000901be250849700de108208ac00100660414014800b078a2fc435f86eb083201145f18be11ee62faa082c001006601c45fa8bf9004e2f7c07680290d7e002c0b481050dd62f9c12d87cf0f8a2fc438784050e3a02f4113828e820b00a4040c04907ad01c61e48071000200cc01486bf17f21054600853b0dd60f0c0228bf10f8e2f82038c0010066009c5ef8be700b62f9c1e1841517e2300403883c917f101c628b8730804f01c408a8071075e00cc0008c0100521afc0058491093a1bac0138049008a011c5f88be108ca2f8c22785251eda0bec09e82271d2230143c98e4d17f23c44604407181f200a2019c20b0102059c0b4900f022a1afc0058081005200cc0cc8f1f07ce10140b480b5044e01c40b387f9004901c608280710a4a053a0ccc169048602d20a7c03b074d04f637182b91ed5041666f80ed188501c600680ed1871) (ReplayFast.packedGroup 6 0x40c211ac0e1029e02ec616902d1ee640d46c18235168a27a467990379f561bb281acb4513d233cc2d0c37b0b421bb2818cc2d06ce053c5468ca7096e1f6c72e8dcf02463fe4168502f89aa0e040bd502d86ce17c42618678a0570e042d0446b82c2409a0e3c381038d10462608411093211aa813d00900820b32812ccd10e79408e7ae8276a04315dc5ca501f89be03741ee85a9203b10b42104bfd97be2dd22dccbfd0b722a0280dc595018209c280ccf5d04e140562848624a0270ecc75150118a5e162a807ccd70d0509963438264a01b088c1f2500b834606841374d8d84c636327cecfe9070213547ce5009859a3e0c0e4500784c60f9401250058a66162a7f3cd0b0a1d3f665a28bcb1faf3eac4f44fcd8c221a12786c6591e19099613282fe9f77169c2874fa59f4a3eea7d5c7d7096219441bc8e470fae071c17280c11f561bba7ddc38506be3cec67d82729f57085c1394f9f82ae0092661c0dd1f2530b66168c60993f0a6420c4c2d9ee6053c64f8f99070a0a640ec82ff0d960d7c1cf8f9f0d4e1954343861f04de30b40dd8cc31f053e7e1c2829903b20bfc365835f073e18f432082d102ba084a6c6cffb0049327e0a78d8d1f563e7c5e48b45178e327c2e085c70c9e0d6c10586ed175608b41af8189027627a4168837919093eae0a78aa89b1b0d7c7b98385073e1a6c0a78bc917962d146c68c9e85cb0dec26a870505ca05ea7d3c18913d13d3e7a78fe897eb195c5fa4fa5808a011c1694cfb8676088c05a804519f53e7e6338bc89f37053c7ccca47050e2aa27c9cf5d04d91a461b385e50d213e4604e809f1519334626a83811c8e1f5c6684f89871e3f9a7c1c2cd0a6e0b420c0c1810cd1244e14c89129ef3031c1e74f73829e3db67a48ae49ed71f5c3824ce7826e339a7b4c0491e753d8e30e83009ebf393c2364f55898210227a7c6c50fbd3d2613e8aa898cf319c3e14ef58dee3bd279cc37d06fe27ba798c49b091e119278cc6ed06fe391c5f84a5f94be09f41408a0494bf283c1438a5e9e23397c1cc4a8b95162dd25edc79f0f29053e0a78bdb029e2dd25fcc33b058609225f1cbe317f1053e0a783651e2206cc78c8385043a0e7c7d58e5b04920a742c185870cca0b4c08a8f2f84e63c7e31f826c9e330d940a78f111e5e0e7c78c82990ede3eac2ee85ef0442309278cc14f1e220d94797839f03663c7c3328f1905a53c7e0d98365075e3c7a797c1b306ca0ccc1c18f1f859a3c6674f816104193c5e1e08e310092091a788c14f1d1a08741b28385073e3c5c3298c791e22323c000856d203a0922788c14f1d1a0d941c2839f03121a5c7ae8f109e2f0d940df8fa918e53c464f48dc9179538261b281bf1c113c1634b839e9df7136c347868d0b4629ba740c3650bde160c3394cd58c02050466a4dcf813e05b2635c28115c90cd61ae8198829f373c0a78335070a2dd261dc1ff040607ac6fc44b18b2a3fa219ac14f06660d9463581b30ede0b342e08dcf029e30ec1c4833517920d9409d8e8116c21bdc258835d0faa0ec42b6824898d7373c0a78c3b071228ac6e7814f18760e246354c3b829e0ccc5e48365187606cc3b78ef7859a3b0674086f70faa3f7261dcdcf18762fe274dc603079d3a060918dd786ba394261dc14f07063a7c61d4da7983a143a61dc14f066630ec1b281b31bae0832692c6430d4d30ee0a78387187634947408aea9a4b2f240a7838706da3a044cd8df5038d053e0a78c619b9e2dd22ffc38109aa17fc7f4414f9b4e3b040a78365073e07640d08d2518c13856169852702c20852630c365073e08740d982490ada0004353865518c211a26f4cb470c062d020a7cda71d823a6c0a78365073e068435386551bd132a62d484ea829f3b046d381a11d36053c32c8de8829f0a6465483651c2a0c040ad814f05a13a6e7ae8da69beb391c74d4da786ca3b041cf8da71cf22f246fa85a90d4d37261c08dc89beb0d941cf869b179639e42ca8e9b0fae3fa44f44cb586ba32d26d3cec1043a37d26b5cda701d235aa70fc0971c3d0ac61ae84b905613bd63ea83b09d83373c7608b749da730e479f4ec186ca0e7c7608e8d03663a7c14c876f06ca0a64166815b026e04ec09883011e360b841244ed197de08045fd4ecf8df605ea760ce8d03663ac603f820c9d3712e41ae83650dda1f2c72882ef1fba1984091809705a215b419d824c9d1b2b94740c281148d39fe30283ce9cdf39741774e158532385272cc35d1ca21bdc7ec4e4b888a128a724c4db03621a3a722c4d307021b040a585fe9c6b0dfc7d74e3385820d1a713c12302c51ea626e8c390f52108270fc6c505dd3856654878e99630d746584e09807a091a6fac0dd04d937a60708c8f18f205a40008029004a15b4059841a9b9308741368e79018216546e481c69baf05841664d25870a087472d81b31bae087472d803d03660d941248161059a34942b285449bcf009405585889baf0854321876f05a60a7414d80451bae0e9a6f1c6570a1d375e0d985550c86143c2b283369b9f0e5c5ed4dc99c8a3fa260bc393182d36ae30e84589b4312d41fa86609a5f0a646548c8f0cae34ba67bc4c11f7532e61a8865e97b72f7c67b8653197230d45ed856d0b0e0d3c0008b95191e06645a28d8d8dda1f5c3608bb69b0f056c1624d69896605ba697cc8f0cb2)) (q (ReplayFast.packedGroup 6 0x2d141bd90450d820c1c5b5406f843a0e4413681650ca60d1c3bc81b50412081c0378407016e007c15285bb0c9101be7bb806f0236058a7ebcfd717fa2d5c10e8247036a06dc0cf8e67072205947f38ea504da18fc803c2a3200d3f9e06e8b569faf273c47486ad16ae0e445fe821d1fae0374752826d058a169c0af8fe70ef208542aa85889fcf06dc10487af1f753f5e5ab8bfd016602ac7ca42a38cae0a8c1a34f9584960b125cbc01f003602da4e7cb5717fa06247eb83611af60e140a78f950d4e2c6410e83551fce273c81f86ed172e3db459c503f9c8e1f5c66049cf86aa26cc4f589cf06f60a54185860503321bb43eb87290cfe0ba42ca81cf1cf13f9e329821d1cee161c7338779016602ac0cf83ad004a0d1c1518fbb1fcd3f5e1b0838520ba053c7eb8b1d1f3626a27ebc38506c241747ca903f1fae27b47228bba9faf0d541b083851fae3cca81fc9b31f362d227cacfed13d13ce63bc86731d2606dc2db903e96af2d5c5e54e51869641625abcae516ae394406383cf178e180c5db4e51a0be27a25abcd0f17fa394482f8ae51e723e54141835513862fc437d8e5d03323bd45ab906b16c13e5679c83690d4207540028f9517130d5477a8b889f9b13447e64e519796343c82f8bfd1ca22b92836c0e5038d3946070819506c20d5479c8bc91ca23e563768e4720d90ec62b685c1076139461778e51012e3e54836cbf113d141ae2f18406a0d33bd47398732a0cf055479f506186ba4182832c1b500e60852831c5c50f0d41863ed87e114033854500420f833e0684107505f831230d45ba40058986001282ec6a1073d0afe09682bea0b700f405b505986ea415e18a8398a0ab1cf43eb8fae9edb18147b65053860e0c3c58d5051862a2d1a827c07f02c5413611786ee98633d0411e4bfd98622ff27a0c4c51e81411e2f186469f33055409e4f6d86f60c2c14a84d50e0a0f3c79487dd0182085c3958fb504d930c67cc8c31208e3db40c4869713d22f2c7f689e920972d14824ce45176d411e7b68c3106c635ea822c7290dde0b9c10b81cf04d93d062c085e10ce119de26286770cea15ec2c08f40a0870e0c1cf50418bc619c26d5c6931b551c7614a86f50e3940fe26185fa986330c45e4426583b21184138833b04c940ee2ac82129fdb0e2c0ec903b0dfe1f7c3828fe90c0216547f6503b870213540e3817b1fb303047a4c1411d1b41042304c5b82f2050418186cb0d0e316a618caa9207630c4070807699470e3c6514c31a07630c47a48b750f861bdc3ea8fd920623a327ecc27d15c93d267a48b7515ca0e143e186ed06ba3f62618cc31207d410619d86ca98632dd43e186f70faa3a341c7861d0d3630c281fc7c30dda40ec7a489e915ca0e2c7d28bca9c2b0d7470a503d853e1b2a81dc18917f940e611486ee9d1b3a3468750318d3617e2793c37b0c223c9c3604e8d9cc62f1a279c61d09e516e652381890b712f8e14f83468b732f247cc8be3073a3a342dc8383043a40c432a869b20713f462d48fd0a073053c58c8bc706ae0c5c73185c90fa21f4c39386c505de025c0148e74a0633a345f1839d0b720e0c818503582c20f5a818c9e91f362f2a5f1c5b907062f8c1cf4fb399a21f2c7314fa59c8e1f5c668833b19813e6e10e8e710fb61bec6604f9586ba12e432786fb0dfe1f34330846d0ada0abc1268217064d3e0680984991dd5297e37b87d51cc516e62dc8f8101c2065452f832d0652330a7c8c5e70bae214a7c0c5b917c70d847cc4a5f94be2f8a7b0c5e70c99297e2dc836114bd3bd61aa84b3025a05ba73dc4b9025a39ea2dccf6101c206547468ef50b713dce39f8f6b86de0e62738c35d097239743e68e709ec33d845e44cc1870233027b0ce8d1a1e06247cc8357070a3ccc7ec821d1951211e1bc88469e771f2c3a34f3386ba12e437687cb1ce30bbc73886609e3f12e47ca8fbc9deb0874741c391198538e672e816e8de3013c7b042bb8de21c9c15d4e159cba1f347288de9856e11b2175c14b09a60bac7d9817a9b07360c57a8313165d360e184830d160135ee1c2839e857f3a0c15f4d0f829e2c6267dc5e70a1d33ce25c835d1dea0bba671c24d0492011c7c04ca78042007405b4c6183f207dc6ad4c2d808e01141664a95952a37a45a54a95951a2f3c3038bbc951b18143088bb890af3dac39e48538b4a143a2a2cfbb0a89053e0a78c608e130b4402582ce829f3dcc616814f03571a5c2fc414f9ee60e1461683671f36053c14c86cb03b2057c0ad82ff200638e4168414f81c2053c7b98c2d06ce3e6c1c28189073e1a840d5866519ce1c2442986530ada0004734885706760a6c80348579ee630b41b38f9b070a06241cf86a10356199467386530ada000473482d1068e04c4111802490a715b400083851f4a33ec79d8bf51e3d1c260dd8e1483572f2c616814f0356025c4298f90835730b47b981ab098a1c240d283670cf217bc2ee8fbb1a1d1c2661683670ca63dcc0a780e1046a1c24429c4c512351c2667d80b502d20d1a11ac1b919c506ae616902d03c20d9c3298f73029e0a9c07080bb005239a411a885710a6263c53a8aab151a329c54a8605096e1f6c1e78e5d018203140618dcf024e04ac35e8709035633cc19d829b200e09cc0dc8ce71e6635ea679cc2d06ce194c070814f017600a47348f731e1a) (ReplayFast.packedGroup 6 0xcec14e8da6a14f12642468466a14b0d640b7499986ce19e2493c927214a13344cc87de892f125c2714a8984fa2a22852c927214713347ed4927924e4286141828914c9419e1c69066a13f0ccc19482cea127067c8494c6386ca0924631824ca13b1f9c13c87e8a1370dd403850999c8a25ca275c33b053213aa543c35d150d3a1e2208e86a10f0a74843491382ca244a387c3590e1d3b4676881ff0406333a84bc6c9038d42561a78170a127068c12445918a661642848c56d00012dbe302861116dd24d65ae809f129d249e493893504f6253a6adc383070a3a7a699cd3308fa11fc4ea4d3393b611e44f24bf99a6603cc6ac4bc586ca2fe25dac29b02b12ea65da847d08fe2ea25dacbc508f22ed26aac3671ff219e261dcc3b1aaa07b41008d509aab30ec6aa81e91ab5423e1a79016a0f7067c83d405183720142057c0af0049423614c838f05f93a1e14d8e869c5314cc714508b88aa2292844ced704e1421e2ef8784a10b2d6c3ab8a84a0f706841064be78a622f9a4e3c9c720f6260c1878976a1070e3c30f8a8c9d573aac0bd4c4f86e6313a840ca6f1d893c2632a82991e1105fe0bf8162931304dc0988c389207240c4c4507586760cb416a4529838214a419b4b5fa0ea2dbc23f8b5ea0ff04c409b826282430a6c0988120a0ef12ac65c4c1b9cd2306c1a349998e76138a4c5c4cf09c526264c590771331241617d83511cc1240e48289890506240a482c27b0512241283ec4cf06e606b283dc319061a26da83cc36f05d141de13e8906938f25e44e3831113613e8e1bb8fa2a0eb11f423c8b6499831f5c723821d07163302839cef520e33c8c4234cfb8bae33ea837c421094610fc7dd505f89863b6c7738670a083130c8204f2589b63c942bd8edaa0a70dd41b989ee9e4b19dc61883290d193b2e1848f249a1f130c7738674990f10c46f545cb86ba39743e682ef190e025c68742bf8b960afa73ec1d901aa09b26c1c29519a931ae1c4839e9443149c73e45b99d960bca128c1d904a2118217acd831442285c1838a2a82370bd408d406f80de16e42fc8c6a862f0c4c18b8b76a0a3136c20a8712a043160c2f0867285d70de4184829505d5046e08d9020a07b06e4039820ca04316ec1524fb5852a3e9e1bc82ea9e4f054c81e4bfd8bd63e3a545c14b1e4d16e65e5814f16323ed42dc8a8a97e30d547b645b997fa16e40d58b9506aa06643768e4717e208741c2903f1f4d2fc6572837f17e116e67da85b897e32fc47d34fcd86f63f32807c37f17e13e961c58fa4a00f0d8c1c1905c9fcf0a5415f4fd786c600127dac1e100dd379e23a817a85cf0d44330425584aa0b9a66ac21906a61c8217fc38b03b20e0426a86cb19aa0bfa0eacbc920422aa20d5c36903a901be0d580e100de06523a0c29506de3dac3a082e880df2ff40378c211bcd2d5e0da8b569f370da42ea86749f2b0da41a34f398a6a17ea6f3cc351bcd3cce29985889bcf06ac5ba42bf86aa0afc77a4cc38042037a5a3c38f09b6143c2d18ec4967315f42c18a6e8cbb187476241ab80de330c0d58bfd00de330c6f38a47029e2c6473a838906c228dc10e865506aa2d1c32e8bcd16922e644f68295061606641bc86ed0e5211a42d486011f6a39e232ec355178e172473187d30d8a2ce4177809700520c2c32e4b479e722d1c5e6830b16912d1e73b821d0caa3ccc7238b470fa61b1417780970052399c1238e690afe06d4803850e968f398c5a34f399792087432a8f390b92398c3e986c505de025c014865c9e733ccc7238b4793d62d1c4238bb89ceb16a43554de797fa330c610806e998701bc1c48bfd19861a5c6b5c361073d19761ab8e75049a1c9c2b687d10cb9343e2b6805c9987343c0378bfd03122f241b08a3715ca27a45e38e630f96391c6378bb696af02cc1234a3787121a6c1cf49cf9ce21cfa037cbcb17fa2d5c10e814f00de285c1aa89cf198625fc6b58a2b1ace28dc3768e5d0e7e40fc1c58a211b3b0c1c7b54d6b998625fc5fe814f142e0d5410e83851ace28dc81f86ec99870e445fe821d18aa330a6b3c3690b0e338c20349cf80de2d5c5fe80e11496273c0ca897f14870e141b08f9a939f01bc5258b570312053c50b8a2b06ea418462a8a210d82290a037c9cf00de322a5c4cb891602414c57a4b899712414c8284b8996ee0c2c5974a8d85420bfa474c1d907163722355c1d9071639e22dbc375201d0f96830868280df0f945ab8bfd139e01bc1b480dd043a118435682c502be2d14313906e87cb2d5c5fe85b700de087435588e9036a3f9c1f28f9491d3417c5ab46ab847e417a2dbc39101ba3ffa103cd9d01d2359a037cbfd16ae273c03786af043a16dc123819f18aa06dc1c882068b6f05945ab839117fa08743558653068e0a4c03789cf029e1abc0ea8f390b06315406e8ea504da18fc2dd85b7058a19d40a0815f098635ac5c48a8d15e91aae5ab839117fa23a4355877901ba3a942b282c502be054410a85270056379a355cbfd16ae273c03786ab072223a462a821d036e081e7f38ea504da081c7eb8fbb0b762d14837ca8d1ad53f5e1c881651e1a378c1a3406f96ae0e440b28bfd043a3f5c3298e6900de399c123857d0b0606d406e826d200e3c4a037c14f01c2315406e806f025e417e162815f208b156410a4b898ca20d545c486ed0fae))) (q (q (ReplayFast.packedGroup 6 0x14b41e58bfa80ab14b40138007006a0d0c19c806500aa015c65940658a5a07ac18e8cb2804f009c03290d319d90196013800700ca0f2c86a406580be151c00386590cae067c768850f0a6e0ea474880fb00ca15421d4c54700be3b443c9855101f718d431d8cd880cb1e64182802f0cce384c291876880673a4431a87930eed009e00383cb000e14ec0138513006a0d0c19c806517e6080c2a587910e8a00cc02a8caa806709740194065800e009c28983f90a8e00d47688e4d0f223aec03280fb04a609740ed8c1881f714ec398802680cb151c7688e4d0f223aec003853b004e157c01a80650b3a094c12e81db17d1019601a8007004e393401785950f320c14032891901d21e4475d853b0abe0d0c19c859d082e3ab412e83a880cb0d0c19c80e101f6355c032827300a60ea60ed8c3c804f196432b819f0a5a1d2c20a803506860ce4013805503da080c1e58be8804f009c122c19f048a33a2013c19f004e09143c04027833e009c68e82458a66378a013c7931d22145c29d83cb004e14cc369871107ce00bc77c4027806a2ffc6a5802704890c7601a83430672015675681da800f196432980b90db20c740cf86570cb2143c0e0852d19fa332c10085231a0e18d467080350aa21e4c3cc8e91060a1b8c63680070a7e14f46578d091dae320402a816117ed001e6838ce11d2233f428b83a1091e194c24d84631eb2113400383a9147e28542b790628a47196432b819f0a6e143a18ec52d19fa02e401a819f0b223404291831d1a0d148e2e085228b23196432985908a471ec46838ce1091e194c24d8463089a28d45018577147d13d628b86e30a463a4427a8f428f6308046654749989a07b461e46d99e663402369c6590ca63cca359c0650e921b32204c537081118de32986550d4d18c62278c7a881300d432b865303963cc42fa424598ea072c68f40b9806a127c247840b0a3a1022052c7b10f6a1acc36c8013014901ae3188cc6806b1b4c8678245006a436410481e1033e378c2998537036e06f405c806a80ab01547a840b9817233f407490d68173038424f848f01de03a431b8409184602e462446378ed218dc20b8c408ed3105c62c46378c6e15443c987499d22199a035c1e121b2082401a819f1bc614dc369806b005e345c3a48f5880d700bc0358cd90c6a3b747ac406b80d60c143cc90c68da7433c122803521b208240f0819f19c2331c6728de30a6e33c431b85510f320c1403580e9082e3112122c19f048a0c7629b8de285230a442a84245806a4364104819f063a09148678de30a22078407a8761085201ac1f883050da633923b0cdb50ec114560178f1c848b1da418e803503c21e1c2998cd3048a14523c3c19f1bc51da686c820907ef196432b819f0e950c7601a90d90412196432b819f219e0c741fb874b8e9634421fbc1e121b2082401a90cf033e0c7432c865701ea0fdc3a5c5330a1d0fde66983f71a3d0c760f0831d09d3331c6728cf101ea0fde31b85510f320c14102431d89d2041e01783f11df21d2c3ae80f5085100d686c820900fe196432b819f17f6433c28785110a6614dc0db81bd17fe07845f78c070c6e15443cb876b1d861e4c7488bf3074243342268f5917ee0ea4003803507ce0fdc5ee8415180614ec5fb81e10caa16542af87870b5e1da474f82d9063a0e5c2428107124d1da61a1833904e63fac05c47118cb2194c802858904860f9c5ee80351de5150e32b86550c41091607a8290847318d467840618a9608e46ab405780ae105420b8d15189a150c3b480e90e2201841828244a1b301fc109852d833e14b46f1c6591bc533d632c849f068a12542478efd19e9435e20b8c4ca1a7433c86950d5882a300a869c41519c143465588aed04f62df2867c6590cae067c29c850ea19b146c22683f10751431e31d85508f0334747268ce88a2b1e0428a8d1e80b70d8c863400b80b607b412d800aa19725ac2bb8952a193248448c82851291002e29f800a982f195460b41ad899e12ac0d65081871642027f1c367097e3f8a814c73f1d7b39743e68dfb8f1211b26edc30f1ed5374e1ee8ebc91030b7c44044f98ba613e42bc4d5d88a228526abc05703d601921fcc3f9006a40a26a7ce5d1bad335e66b8fda891b048c22f41fb899e138c76a870483df1264246846283cf124c27341e583ce353c6ae81e51aad079e0f381fb03de374a0f3cddb03ce37ea24bc4cd092d431e351867497d70d940d98beaa18b375c791817a9f1f0a647c74545853a15124ccc5e5133130c6349904108b215ec6184f258d263c927ebc6a11fad3e362bd8f8ca18716042f68678a1830e047d750578696415a85fc35502dd373e25b8dce99df04ec6774ea787223a9a3e7c1ed0f9d2a1e1a78a86a0430da4810417786f205da48ac2251229403606d900c9a17169c6854f29868200042b6832f04990e9e80583a686f70dec7944f11869e3c42151c16705451c361b8870ca17b0d6c32f50bb86b205c285cc32906012a1e1ac8a86a16f26c436089ca9e233c440b841198232058a85ac4cd099e132c4f350b39ce61dca721c70305de0cec72150b184be071a63ec0c718f934d607480e501da34d2857c77d09c534c607a80f31a613aae75584e2a15b2d9c23c8b70a157133c3768e5d1c8e1df4854c17d01da138a6d3c1a51b4d2f9e2028be69b4f) (ReplayFast.packedGroup 6 0x5847684a0b98ee282a60fc2990efe195c0038537022e0b3a07fc0ff02f5306625b809f1e2130561a787db0fbe397437f906d02e1301e1128f8c980710c43d24bff8b523cb25fdc5610d192fde2678c7c8a670874752826d1cce14cc1234bf387ba40721f8c34f07e201825f7c1231a9d2fa62ac8e2297bb391c71d46178866185a5edce5d0f9a375c72b865e947f10cc0f64a358d2a0d9c33a4a1589b212fc34685610d1d280e26d8ee892a319d424484910d1a39a411e441185a61cbc20846bf86d23e6c8108e930afa143a2b0cee31d250f6e30e86be852f1594287411182220b6c14b86e5029902262b0808901da0fac21483db0eb1249e3ed87df1cba1bfc0be803f9bae00fc17747cf89aa1ef23e2c6ed0f961f123dfc4b91e221efc01347c585de04043dfc0970ada0bb23dec3811c8e1f5c0e386830182165435b45fd867e194c1988007059a17f22d9c5b30c7a18923dac4db07c6168c21047b18c4a3c2431047a18d4e01ba052c0a50ba50a4607a82908b3f01142cf454f8eda153a15accc7056a33c23c9c0070f262fbc0fa8be48f27001c0fb81ff19110ae600382b91912328415b8c5e85733bfc15a82b918c91e4625c8f108463001c1188791193508c6119823118511e4611b8c148f1b0dcc1a784ad215605c23c3c24d0492022c75947818ed209223bfc38b0532323c63c81691e5230b4012477786760cb416640af815202ba31fcbe71e7219e2299c5330c7d1da61d680288ea3420c429474b886a0f5a190c32107311d261a78dda8e8b0a6466847318e7a405a389c6af0ee101861a780608e231a840d546e387063e2a36fce3704ba380236cc3611af51b4e26682648d671a5c38946678d42104a318c4ab217918be3c681f503f2078c6fc4591a07e3aba29bc3430a6d152e6e681eb1a91151e1198d7c8a7f03047ce453d8182025c084453b871235aa29bc007049114b6091809702d9148e1b38fe08a2f0d6411b81708a270e242894515800e0d0c19882488a270d8c78245118d26328a27ace47108d13a61c687be893f0a64226449b9c9e405a1fcc37507f1123e1af8fc288a71314348444d8bca10261b382d087f70a641c78f6287f30d2c82a905887ef1abc03743f3852a0c2c3038fa687e3397c0b742fd87060bf21d4c1b305a50ce61af8c6a863b1ab43234265884a138a122c1411c7508e62f587c483e7180485141f18d420d8c1cf41ed897e136434a84e683a739b417d41cb852a39ea0e4c3851e0107161c28e78835f18f405f4197871e09920aec0d504a1041e26783791d55015e02b8dd681f70a641b28fc8817342cc3ab408186c228da032c065066901ae0cd819d0e41019604f83fa80c30dd41cc405b86ba39743e68da105dd015e739810080ab025c158405388a6074a026c03d010101062b2856904e500d62f88f8e806712fc02d402f809e001c3758f06800f433c003402786ba3984080400b884a2e6a003c19f1bc61444013852d0016001c017810719c900be013800b000e00bc28a87510daa080c6fe402f800e067c6f185370a5a002c10184e8804f14b4005800700aa33a4688802f0a2e009c65b81f30a7e03d4030402780aa067c32b86590066347428785371a3e002c674802f000e00d47a9802718a203d402986b2806701540058007006a0d0c19c8595006632dc0ed802704e603d406a891880670154674852d1a22145c0d7800a804f14b40058007084602e410186d31a21002e2968007084602e4005802700661b4c5ff4033800e108c05c80350cb2195c0cf8041048a013402a850f0a6e347c0198c2901f6314407687cf196e076c1298057038a089c785820119a5015e15384f502c231d2019c24500aa067c32b86590a1e14dc68f844d0066001c21180b907e62e2a02ac007084602e4369404d800e108c05c862b081218d43698d1e806700d4247849b1e62072c231402787ee002e00386590cae067c0058033004e339428785371a2e43343a68e9702be05846418c71199e0adc36f4027804e33b40cf86570cb2143c29b8cf1006a123c24d8463009a32ac66381f10efe31fc0ae8cc706620cfc6348f83056e3572026c19f0cae196428785370472001c01a81db1ea6094c62280ed008200d4198833f198e08047858227009a0712013c19f00aa378c29b800707e2108c05c8035091e126c23180271a4e3d4c62c819701da30bc08181610c622542013c19f1bc614dc24d848f08c6001c1f884230172009a02ac00707e2108c05c80350cb2195c247849b033e015c287853700ca015465f406583da14fc1f885130a961e4c3ca8e910eba107c866842901da316202bccbb03da28e2019c033000d002e003800b00672fcc1f88423017200d47688a388017001c21180b9006a010402b851300160fc41fc806b01f6019429b8033185d01ae51c859506860ce413981db15a6097c3a4400b8a2616541a1833900d603ec1398c4503b6002c65540fb81ee3c82035c56d06860cc41268c1f07ea08dc547403380664332032c041006a07241138513000e067c0328cf5183e01ac1fa877717b60b72032c041006a07241138495033e123c32c849f068a3bf429d8513000e0fc416e87a10f3a3ae43c987bd1e0618bc6194057800e33941f88ce5000e108c05c848f09361e1c29b8d1700ab118c013c44d1715001e003802700aa)) (q (ReplayFast.packedGroup 6 0x86439c87d50c623092011c00d070e008c1c2880d1016203c10c83530706204413c880906da0a541c488290ca22f143f1819310361bd47fb4023801a0e141c4802310c221fc13c8841178a09f44024023801a063c26a838307120db4286819f004602f4311819302e606a4118900f0ffa08a43f34231852a194437d86ff19aa1f7c42e84af10a902f626a818f004600341c18173017a06a6424827d0fd905ce422827d0fd502f60c78651001a0db414a80bd0df6403c40087e71fae08cc3f840bd801a0e0c1b680bd19aa3f5c1184023801a0e14010865107060db400e8023033e210c43e886310ca1fa41a9829502e63f5c435813f016a1a2404e812d056505ce1c1838510ca0e24286819f0c4608a443d40bd914e217c6c1888e806700341c2838307120e1c1b680bd0066217c480888f104a229c43e82190ca20d4c14a87210df6403c0c78800806700cc006838507060e241b6864f055a05cc4498861115621fc1ab8219052a1c8437d8bf7031e20120b9c2ad006612ac006838506da05cc421818f0fd242ac3e14173855a05cc0068385070e06840d48fe904ba063c661425d84be09746c741a9855a1f7c37f900f075a1f7c37f900f0c9e00341c181a9031e1fb20d4c7df0dfe403c3ed800d06da0a5466a81a8855b00341c3881e82e70e6c0064033817a00cc2c4800d070a0e0c1c4836d10aa23c444e8873111223bc10c829506ae194437786ed0f86063c3fb40bd8b8200cc350801d004200341948675098a02f40118fd7027e0e141c1838906da08c41568893115621fc46688d906a60a5410c8173014604b43768c110ddd0ab6011801d027e0ab4431827d07590ab61a98651055a21ac44c88c104321c72156c3530ca2067c17e8865112a08640b980a3025a1bb41568d6e85fb0d4c328819f052a08cc4338ef5025a028c159c6ed207235ba119c29506a6194410c86ef0dda3bd2118c00d070a0e241c38861108a202c421884d1dea1bb4723900f0353063c3f340338b8200341c2838307120db40d0819f185200cc0d48861108a2174424884310aa13347658eb1105506a6614850d001a0e241c1862311e60e1c1c48383070a170401981a911f62284266819f111a08a6302835306160dec1148dde835323c440d889d10e622241a984d504320dea006c00d10b2063c28386530a16007401080b50b1608c2006c1a3034a00341b181a883cb0f4422f400d90b2079400681a3034a0d1c1198028801b0e740f2800d0466067c11b854684670074010810301690796006907b03ca20ac0c783af0fcd079683d801d004220f411b81e5031e02d20f2c1a1033e08cc2a581e91aed06a61a3818f186500360008e69001a06a2069c0d304d906a61af82b3073a0eb40f2818f033e1f9c0af81a905fa1fb41848de083cb0acc0cf81a10a16141c2c581e4875b063c3f542b3875a153415943ad8342067c10682b3831e1f92006c0011cd2003483d83af107900361af81a1033e01fc006862f10790036070801d004202d41ea816102be064c0c482fd075e0eb441f88331076202400682ef06f2133c0768c0e801b06840cf800d1afe36046b98d7105662202619c01d004202d40144c2f834606941b0909321220d1a614c88d11e6172447b4c238b0e0da48494c1b851221625e2c07920f516260c9858911ee22e40c887f9111a0a24141828b107a0d5c0d081a5033e41ec0af885910ee388445083070b963dca17ec1a1034a0bf2505c5590c911a2e00e8021016a06ac653464186d2091a2fac141205d162634f8537897e185a275c6af1d251006320855a875f0a1c42c43ad813a20aa19ec3071f690b06537868a841f0c1c7f3418d80e606d410641159a6a34c469e80ef1ad9011e8658920805700ac794835f067a04541d682cc805706341c2821d06be39a4729820f0a6e0e141af839f022a083c12182d30cca08745fa852f031a394c02384e11e5e00ac63c83a7016638241608c8f0b121a9c80a846885830e141af839f0c861e2c275402b8116090c169852f0cca08742b2802b1835011e1078115070a0d7c1cf82c1008e090c6754047870a0b04107818d191e394c10e8e41075e2f140238407031e1002160c20f070a0634729835f1cd2087416085379c820704023854488033c847c942c1841e0e1410e835f031a0b0405580b318350b0608a820f04860b4c29785c10ada025c1c28589008203e41608193029d0b060c98cf312cd083e0c68c8f070a394c10e835f1cb6091c0df8cc501b63e4a08ac21d031a0d7c1c2811518863ca41a34115831a0e1410e835f022a390416083ad068d04560c6856d0002323c1c2821d041e161408a826d1eba083c29381610f15080e2008203040207fc6a64203880237641018d48880307d4630420f870a06342b680011ca60d7c73480450a8906361c2835f073e0cfc32986570686196400382cf059a083c29b82470a5e06342fa8be70c8616242009034831b0d7c19f8007059a0e141a1820f048e30b416785370a5e048c2e0839f0cb2195c32986550bd604d41d38f130d4e063414b8c77104a3724480420f83260d7c19f8007059a0b3c32c83430cae194c32a8385073e083c2cf826d1e2617a4353420f867e0d7c00382cf0b820b3432c86530caa0e141cf86a71a4a40442f482311416196432b820f0a1d282e09186531416) (q (ReplayFast.packedGroup 6 0x346aa47ed801a26223f5c00d20fd1fa60068d0e8fcf003479247e5801a41ba3f1c00d20bd1ea60068cfa8f1f003477e4741801a2ce2125c00d04951c7e0068b468cef003433b471d801a3eea383c00d10a51b7e0068f908d7300343d4468b801a3922344c00d1da50f5600683d484c70034131467d801a30e232cc00d184d19060068d2e8c630034537423d801a08f230dc00d0f1d17f60068ea88a7f00347fc4533801a3f1a294c00d1fa5143e0068ee6804b0034287401d804a0036006801c86f707a40fa8d46803b22e41bd8285003900360068227003914367ba90c0892b391c3eb902f1f7e1c121f2c39107a10cc60db877880971cbc025845e863706645d242fb8d420d8c33b42f185ee0bc41a3408380b2020c35c4037821a3a5c01b42a18c360a8418042b9887e374a102c5531ec106160b38fc71e51040e0c38102822f0dd426683e482070e2c7ff821d0c6200b40818f29068e0d8475285950c461184129811712f23f3c51985ff146228cc514838109aa20dc41a80e1028205240a283010c021a143ed87df1cba1bfc1778dd7038e020c72a4117822e0e2c7ff821d02063a942ca862308c206141028fcf14b20ae40c88a4a857312b484d8423056b01ec08442059f9e0e2c7ff821d04da3a942fe86310b2a1184102837305b217fc7f48cd10fbe4184376873d0dfe20bc41882ef1bae01840e38083021a00c418d80591cc9081610e846114a506161c58fff043a09b475285fd043a11844ba838b1ffe188c4c28ea50b2a3f3c4c3837520c21a0c268897c822f0e2c7ff821d04da18c401681031e520d1c1a48ea50bfa188c2308117030a26144ba85c9062a09641ba8fcf130d06161c58fff043a09b4318802d02063ca41a383491d4a17f42ca862308c20dcc7e78185040a2874417883109aa1a0c2ff8cd109721f7c37687cb02de1bfc17d810d038e0164493420586e6172418a8258830b286c52c90251ca1045e1c58fff043a09b4318802d02063ca41a383611d4a17f4311846112f228c45098fb31f9e28ca081c38b1ffe08741368631005a3f1c0b3834706c208fc1a480ad014e02c404b8ea50bfa16543118461020626047cf813d0602061430084c914a2172c3ed867d14a5040e51681031476286c25b81710dda0dcc1c580df1f4a0c5452c8a5502a63d8a081ca1920d228f4099844102a637ba016c5150cb20e2c10e826d0cae3c4c29383310a6600b40818ed0805b0e2c7ff83310cae14cc752821d04da145408b856d0bfa188c230802d04090a367cf82c4840b025c24a82050572056c0c282b1130900b6198838b0cae14cc04b85150cb23a9410e826d1e2614c429381170ada19547ff85fd0c6216543118461005a08141a582b90246056c1808601051a0ac452c428d86e6135434287db1cba05aa102c2b1143500b632a822704a600b450e8a1b1486284a016c0e1056a040c146871b0e3e3adc182802d0a1a14a4102853e8c630e2c195829f05423f1c29946238716087432983690c463f1c0b38be28c470da4329838b043a3ca476485328bfb0d9460f450b8696142a283c38b0a0d151e32b85fc856b0ad42a340538072014a2d5c38b1cf9162e0038f648b1312ec30b403586ce00d22a6c4c521850f6e34c83da8a9715fc52d4547800e323229fc00717c914a60038c968a1b001c644450b860e1d02283d00b1b1914061c98ca88937149c29443d5871e3bea1d7c3630712096a12ec2a10b7d096e34b8bfb0d65091e3498004834b3e9439e41a3945a0a2450341a1888211920cfcd2b0e5e08e207ccca3149d034e34a8a1480430da42c38fa0803b216428581a1034606940cf80d3075e0d8484982470ada000424d83d5003a0f442d5839b0a02096c07c802084b709746d1825b1bfd14060c787e88937068c0d2865507120d1a1eac8f70346067c1b08247012e424c2b682b0875f034c1d788b887a3194c7ca43af90ee09fc1bd41c9813e0ac2069c0d3117221640d081c5083e0722069c0d310b10ab61c9834683c703e412340d386f60a2c3fc834f01a6207c7e788fb0342078c0fb838b061a22820fbc2ad202d078e0d081a304de09b42ca853e83071c1c0e34173852a2a2a06fc4b71e2102de2a581e303ee354200ec01d01c2194c0b98369016e39a461780fc816f038405b839b0d160eba05bc0df072202da06fc01d191502de45c828310ed0086010818301bd008e1aa8198803b038400e868b07a1007607086a3003a00841e88023184602da1e8c1a3033e0ebc3208022875f068c0cf8363048e00321d6c34f096e05ba1cec5cd0b8a14021c3c5cb0df50dee41e81a1033e3ac21b6cef7059d0bf60918e38856704ec16642ad8e7a391c3eb823084f30d4418a849b0e8d09667af839884670d3c1144231838e406c7f44229899e12b41cc8f110e7a1d0c04b8e470e7605f427180c108460422069c1a103460e4406941a9899a1a0a0b9c0e1001a008a05ec85700c1008e45c8c1b0ff100360d2819f001a0ca401182cd017a00341c2818f02e60ebc84e4173905a20ac13e87e4817b058483d40338fae1bbc12c8682804700341c188a10046196c019800d070a0e0c1c4850b0a0e14342d580bd0c4617dc47d887703421b7c30288f2817b008c019800d06da16240b98859017a22320b9c00d070a21da05ec29506ae193c28585070a1a) (ReplayFast.packedGroup 6 0x2392006c85f095a0054009800f074a0e8c32884cd1ffa228c3ed86fb0efa138c335800d056e1b6c4098fe9109a0e040e3902f0e0a050430088e1095e226c0a68383006a0c04373888505261b741aa8739106609840664813801a19ac40981891045204e335885f08fa062440c46db8cd61b6c0c488128db7003442f84cd095a0e941d18ffd0ca21cd43e987db0e0a213443d86db11c1204e15b885f099a12b41d283a31ffa1df427186510e6a1f4c45186f7104e0d743c282ef08da368409185c10f56205236dc62d08d90ade006886b10bd003633586db03120adc0c7800c856f0adc1d283a310be3ff43ed86010e0a205a006c66b0d420adc42f83a50746228c37b8ffd0efa191c2f2800d1026159c3fd481391063bd446146db856e0e8c1d2885f095a133432887350fa6228c37b88d311f20d746fd42b78cd6217c26684ad074a0e8c7fe877d09c6108c32887350fa6228c37b8fd7056e05bc0b88123012e1b6c23686611b4217042b690a710263b1c42a481387460e9442f84ad099a194415b866b1ffa1df427183811066063c3fd46db9026209c1c086da9027062433546db90be12b433584cd074a0e8c7fe877d09c6194441988a0856f19ac7eb885f074a0e8c2668ffd0fb60c7c1aa835d0d0222443008239078a388a052c2b70a2e0292335c8af1026208442f83a507463ff43ed90a3095a194426683750e7e0d3c1cc8633109a20fc36d866a9027217c26684ad0ca2204c42688b2915f061c45d885f099a12b41d283a31ffa1df427188a30dee425407987fa915717047c748a786be3e3a338c4c30a1e19c2451c85f095a0e941d18651099a121a421c843118922860c78802840b0e2450182050d15227665188a290b310c42724785874a0e8c42c4631898619d4338832b0b0215ec31882c10f0a1c1a44cc34f0296134c07f489587ba2472185c38f0c3e3b1215fc29506160afa449c5830cf1223e1dd83bd03620ebc5f9488d8c5a197a444c6b100dd218626d8860910301cc793801c90ff10b45f0487d8bd61f622b0c6870ac107be1d9843903de102a43dc8e308fa23fa43cc6fb108d21de2fc887890e7133c2558373215120fe00a800f074a0e8c1b98737107e1cf40a682e3073121be472847911b521ae43588e108fe233a435c47d08f22352426c3a507463dc41c0884c8fe71fd423c87f2902f206423c881690cf22cc23c88ae8cd70e941d187250cd521962c38e6690c70c3c18a889b006a2212430c6b10d19217e04e88ea875f374c220867c83a3136c1d7410583a2041242ec6950bf101961d083a300c921666eb84b91ddd21560c4881488cb17f400e83bd08c9214e3e787c490a317c4203484d907e212623a8704908b1a6428c480991ca221434888e08fff0e4c0694055876620242e08c1303de15b402a8eea813b02740c5882089071704330856d182502762418a3f013a23f229bc3b317c2143c2c08a67052d02763ff8433090614dc34f86a309aa237c45d88f508f602723ffc7ff119114de29b84828fff120c25f861709061a7c42284d50ca20e941d184b70e4a1f6c0c887ff21821fd2422c483097e185c351865109aa0e941d184b70e6e1bb466f88ba90871d5c428483f874a0e8c243870102f520ee1a89016906f40bc0bd8373117d20ae1ee856d17c1120e47c883b032220fc24188370d320dcc32783a5074612e439b8725106a1bb437d882b0ffd20de32783a5074612e439b87250dda1bec3fd833518fa14642fc8868890723e441f819110760dcc32783a50746120c40384b90e6e1c9437686fb10574254072817c890723e441f883b06e6193c27083a5074620ac39284830fb61bec6f38fda89070d4432783a507461c9441b84830cd52106141886e907f134c46f483d9c8e1bfc39e87df202e18cc7ed483b832622ea41bc64f074a0e8c39b87250f961f6c65c862d0e0920d61a8864f074a0e8c39b873d0f96405c31c8cb88cd70dcc27e84f70fb61bec39f870502f619ac80b4833874a0e8c24387010dee05f407381709063048c417c07b02c520b626c869909cd20ae25c88f890530d7c78a482585323e0c30d8f8a903f053c4a3481b87160764137881186760bfa407ce470fae060a204c299081120362b3880b9d1e008a369c4b50da51ef61d183a50e49027634a809d0f7a2ec204ec34f06e61a540c887bd12da0a0c578880b202e1cf439f8e471cba05f406086b70b4e143c2038ab5013a05ac09187aa90170c541878b23006a2d423dec191069e0dcc3de880b0dda05f40bd80c10282203435b80ed01ca05ac0918163079a381c76f8d9e901b255c4af8df107f200d449c480b86ea391c37f873d0fbe1d247288faf16862c4c01a8ba69013130463b846d02461f4c70f8dec88c713042f181ef08c63d5421f88058af6009224dc4bf0cf10cde0d98e4109360cdc11085d900491f061c58fee8edb0dd41a884ab073218cc31c8f752145159e25486d284b70e241b184c504b5120e241876d0f810bee29785670049003600682fa8c4700343114185801a061212dc00d04b50ebe00683ae851b003414642c1801a0b02400c00d1e8906c600681b0852f003414b4561801a158235fc00d0d7d034e00680d28eff00343bf4787801a1e1a057c00d015d1d4600687508a8b00342a247fd801a30c23fcc00d21011fde0068de28fe3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b60ad8688828f257c0c48147099e278a0a3c4ab13c6138c3be835d177e3fd472e87cd0cbe11fc3a3884f1bae17045348123091e29cc1bc81070286051c01f81ac8ec712ac738877d09c6133c6998447085a1d8a391c36109560e9473889e30efa262a2e8c7230ba11d9636c81890d36278c5218bc28ec701544ea47559cba390a3a9c36502ca0a640aa838d20ce32b43f688248e9f2efc23f8ba70e8710b402a473b98fa1cd67918ff68e0306c454946e79e320cd2364c4cf0d922fda335c5410b5e16762ce874f0cd51b961458a448dbb0ed478745d38a36174c3db85a08db70e440b2821d06ca2fd473b80248dab195c76446bd8366390235ac6ed19bd1a2e0e0802481071e7c33540098012020a1cec009073900fe004803e802f002400b466b80121d4a2e8c0090ec5168600487548acb002435e454980121ad227fc0f31cdd13f67a3844104c513ee34c85f889ef0a0c56f44ef8b2a16da241c423084a2a845d38b8f1056082a22dcbf50f6111662118054874b10945c743a38906197a1d0c78d01ca03cc83e436d85321c0a0cbc1d9032e030462d42558df61bf4390872b04a90c8e26d832286931a4c81083228037131420383dd0b0e128c2da8ccd0f4a116c29a8ebf00361112191c68d0c321a2a182c36503660a641b642e59d820b3a0eec1ab03ba101a15bc73d0f960e64073c63920ed03361c086511c8e1f5c17286ee814b0a6417f409d86a21bcc71f8dda80cb12e437687cb0a2e0402031c4b70702037c2d09094802b00242e480591cc631dc3e9810d02521b140a682ef1ba21b92006c6fb0fb61c14817860102821b8a004c85f00ca11f403188b3001a21ac00a8009095a039c04e813d20ce056c44d830f06de3c4460c8097118a10b47c0409d90be019423e80e700c622cc00480dd1081019600688f4801f025c788400d802a003442f88df08f2234a006c00f00ca23e4006800900c61a4c1238dab0ffa1dc41a48897115a3674441406590be029442f84ad074a0e8c04e873706460adc3be8e5d019a066403242b790be12b400484e3084a061c3fd406580ca002204ec00910be12b4376877b019a138c2128064801f217c25683a50746193c1ae809d1192003c265873705231bb43bd87cb05de3684271400f801e039e00481870fe9027642f80a506ba193c42f84ad074a0e8c39b87850dda1dec3e5812305de138c2368661012e108c2e0856d19ed003639f8e5d0e7a1d94004885f074a027407382910d2602fc22c8601001a132c23b8141083e04f2006c0090d2602fc1ca86550c56018c006885f119e22cc77a8e3d110a202409185e508260d9c26282d30aca25440e088428523217c46b847911c5039e39e885f095a0e941d180e6813b1cfc72e873d10be12b41d283a3019a0274073c64f0e6e029626588de813b1d0c39d873f1cba0024031885f095a22f4471834f212a38f426580970246138c2118f8111960664032c18710050026004882080c700240c48820801f217c256842500c9002642f84cf095a0e941d1800900c6193c1ae84870e6a1bdc3e9846d0f12234a004c0090c9e018a004c00f07460e9442f84ad099e1cd43e9809d0012170423688f8813b217c26784ad07460e9424386f7001e048c3c290bf02762242004c85f095a133c1d183a5090e1c040078009069e0d541ae88bd1122123c454884711c5002600483a3074a217c25684cf0e6a1f4c2b6810100c7003c47c400990be12b426783a3074a121c37b8171012e429c3de877d09c6108c39a87d3088e003c7638009020223e2004c85f095a133c1d183a5090e1bdc0b880970f7a1df4271800f07ea232c00488ad013a0df44348e8b10961f0c031409d90be12b426787bd0efa138c4198063831e1fba004c3a3074a217c25684cf0e6a1f4c23687bd0efa138c24386f702e20fd40b786c70e0213fc27e800909ee13bc27d837310e60e6441a80a4802b003447e4013828220c2007c85f002a21ac2e8869301ce003c433818f0fe641443f38d0d084a2322007c01501ce004c0ba809d072e065442f886b0ba21a4c03d8c0b01c2003c0048063060a1e641d08cf909ee13bc2a482b681cf0a44073885f002a133c25683a50746121c3de87010efa138c33583731c7620cc0a0882f0fe519ae42f84cf095a1ef43be84e30522005443585d10d26219c0c787f310660de444e429190be005443585d10d26133c25683a507460c8c1a7848710ce1c040c787f317ee21da073c85f002a21ac2e886930026133c25683a50746048c148831f06460d3c24387bd10ce1c0437b877d031e05f40b684e301ce1fca148c12310be133c25683a5074605bc3768e5d0e6e1df4271829119b91746006886f10bd0a461d08cf902c2302c0ff8291056f0f1468c4015802a004c47a401590be133c00684ad074a0e8c7eb8015090e1ef438086f70efa138c06688bf106e0d3c1b98e3d028220cc091882f100d03362f184c310be12b4349824720820ca41a4816f0246117c233853109261a343478565047900560098175001a23f42f18fd7088e196c04e84fd0742003c00484ef0d2633e469681950ba203843dd86d500c60f1c605401390be18ac435885f099e12b4009801511660d3c1b9886307323c4439e87431c8e1cec0be84e301ce1fd403d8228802b11f442f40138986217c23e800d03a2) (ReplayFast.packedGroup 6 0x21de0a08ece90e727cc3b9899090df175401241c38a661c8c126805d04423c6c0e1802490db1d5c490486b884a25b220ec09f083920c61ee883090d3002c4b4484b86f222620f7c4c103dd13b601c84ec9083212c0708840906f3d9c41b47c3858e1f0a3b2c6930ec9169e1c585a690cf0d947ea434989b60d22414c38310510ae632b82b890270dcc4094865843a1182290c6eb0b15014e290805284b30d3c12c40ff86e603fa431c35d20511dfe1b2877e90bf0dc41ba83731341215e1b883731339215671f84ae909f0a4c180484d8a66396a425cacd04fa2a0a421ca8915a121063ba883f8512298241bcf37052d106e000841b1e511d563be85658f9a3eb43aa42078a5e0b52062c20701ea03b46a040c3818a030c2b242a3843a39dc5ab82a304c5106e2b6841a906b36440748d58906735840748d9890431ddc72d47b783661eda0f5c1eb03fe2082418c42d0fde2f82151c2a3004920ae08089f2904f3af437d470b82ce1c2a412cf5b00b9208e0d98c2b1cb520860f48d5290331b543f74817884a2b4a3e3c48b0f8d2056141828b1421204e1ba836f13751ff63fe864883e707cc32443a1895a0e82404c0b30f750f9610e83e4900f109436447ff8ffe2572401c9690ff62df2400c50f0cf11ffe49d906912e517861b485e11125072e18381ca8217042c0b147fd86d2190c39186788f771eec055801c855b195410e82ac83d735640f58df68ff70a0c57647f5884a2d623f9c80102c51fbe2c2857f00491eee3dd801c8fdb179420347c3800e38ca3dfc55300491eee78d8db68e8b0a0c56942319c8e1f5c7ae82308db30a2c4c046d385062bc2312c34b1b390f461418aee874b0a7c1e8439b850626720d5c017022e06ac0a3895f029a0e6c36c84ad09c20e9485a84e30ef6391c4f1853b97ee2b7a1cdc147002e14ea0a6c189028d005e08b81470d462edc00b8117028e257c34b84ad03122a845e189e30db63fc200bc117028e1a8434b86a312be0e6c00b821d005606240a68b1113c22ef45dc8355207e3db43768b41004623a46b38b8c829b00ac10e86a10d2e1a8c1b1814d0c4a161c6b384611e4e1e1a312c4ad216a0e94271877b0efa39743128fa5134e20344e646259726008c58b414d93c62f0c5898bbf17e22d0a00bc1470736045c35086970d46257c0c48bb7216a1d1426285870f7e12b431289e305b2005c27184231e1e2efc1d987bc802f12b43bd877d1c8e39743698bf7018a030c4368ae3157640bc85f810d029a04a400b4625976e42d44f187bb0ef61894271842312211efe3a28587176e40b45df87bd88fe2e9a312cba915be18947bc47bb9c8e1f5c5fb8ae115c612bc5614745976e42d41d284ad13c6138c5c7877b0efa391c3eb8e5d17ee008c5708ae3157612bc3a28ac28f6f1ddc7d482d28f4b06cc72d805d0cca30aa3cccd0b0a1d1b4e5fb81c715c50e961d28bb68b4f076454644f79ed23c3a241d041208e15ec30d414796da1e644f181470b4e045c329895f0f4a2f0c2418bbf0f9e1cf47288b1306ce13dc3a48b430efe1b4a3d2c42f03d9120e0a381170b4e1a7c28c41478906169c08b865312be051c42e8bc3171e0dd43d28bbf18321b4c18a830f06d22c4c3bf8b428f4b12fc34f86bf0da51e7e1b4800489071e644e0814712be169c08b86d316aa0da410e87ff16e6120c3cd88e9165a2dbc1e7870501821f6c72e8dcf0046048c57f81b305a6390416685ef0bba0ccc797479b897e1a7c35f47998316169a3b2d02104791d3e2a580248d133a3c2b345a78b4e2eda00dc4db072a0594329801b1ba602cc055844104961a222d3c1170ca6257c3b28b6d0b4e1d3c0b2879b08460e941ee84dd098a161c2038be10cd20b143cc479b86d212b45e184cd09ee138c3be8e5d19be42545c7809710c91e2613182728ecb257c0a38b6d0b4e30843a745a7895a169a374c14d002f1ba400b47638d261afa3a7c28915411c8e2c1857d00491b962f2879a8db70e048554117822e2f022e3c8570e91045e4af81170b8e064c369c79f1541171e08b81930b8d18965e18f971685182e25c8c150e09171e0a3811712be120c0c585c716da2efc4f184b90c162f0c60a88e91f7a2d0a305c3730c1616a43df86ab061e2d0a305c37312be08745c7809f18320ac418a856d1fa2318c58945c78316120c1298b6d06a223744f184b909f62f0c4748c1516861c147f48ca50c16183c1738cb90abe146c2ce44838dca2db20a3c79912bd045e5db811712be189436986db0e46051c5df84830b8e1e22391d03113c603945e146db8312045a369cadf04fa2a82312cbb7022e257c312818900560d8439187650ec603cc5898bbf14be0bba312c11712be06241b089e301ca2f0c51b8adf13c612ac1be874f21560cd45c740e5899e12ac1c090ab05de03cc0729096822f045c0ca45bb86a2385480b45a78742278a179c2f30b76189220cc3351d1e1b4a08bc95f0f320e443cf8aa1043a2db41458bb7148a106461080dd178609cc36985950b4e2e3c08b86db162510661a8877d0f0639c4363832b06ca10645898b431c2a3daa3cfc28916d91e6656f828316d91e361aa817084cb2fdc723877b099e12a4132478998ce2a82282c5051af113ce2b68ccc809b0134790430382aa13cc30e83028f0b020c16e448f88be195426f82b9111d)) (q (ReplayFast.packedGroup 6 0x4ac58c8b4517560d940d982990565028e5ba81870136028c0a289e903870d3c523828515520ba45a2830d03863daa174c2e9068a0c841898b1885d32f1c174831906422d120e1c2310e7905160a28ae48147061c04d80790386028c44c89e9168a135425b834f05d213bc58c830707e209d407f42e989aa0ba45e344ef8bca15241d4801f05c9073e0e78fc481470dd40c38aa913d2028c26a84b721761bb4723902f02fa05040608e8d00c62d12174c2e9061e13ba1d3c8110b55070e0c3809b038623844f48ae520961b9458c860f06d20eb477a81231756130c2f18ee108ce10fc39141c3830e238447389e915ca2f1c28588cf061e2c645a2836903660a643b782cd0bba04c40e141b78aaa06dc10a424986d208741248e670726195463c81c1074e169460b84910fe10d2634983488ac3130c33c850f04430884682425180f2094219bc38f0cb9094619b878a837b187403c825103b23c9c10685a70f82033c0de801c862f0c5c18a8a488a9308744264387871e076c70542e5826204dc00e42758282389a103c693082617942be87650c8d026e5ba8187013609d45e584b7030e3f3c1c389e910ae2b941728b45176e2f24327834f09a6211c0a586fb218a397409186e904fe025c523820716320a54183825485cb2f2465183d5178e09e458c8365053207041728f82870f3f3c0c386b113d2215c5728bc9070e2eda296c0790a073a7c7e2438789a6140c5a2884710960e1c1868307148e06cc58c45038a062eac8348b1906ca0fec1b688768a07187426d838f1d8a168c3d48f4b0c921c7c2aa814484eb09d45bc80b9150109d60ea88e1179617e425b86ad11c228245a2827501722f2213acaad131e2a7c173821f8df2211a0a4c1b31041037e10f8fde8137026c06f8187029209d45e58349a0420da41a487630666140c76d886f0ce5140e245857d0e4619b43b285be84eb2edc0c38bc713d22d1423d83f317561dc458c4149976e2aa44f4814916890416554827b15c9037e04d80df19462f2a06fc09b176e037c1b48bc717960f5428187e908f62eaa06fcaa9179617e446f409b81361a4c5e5409b830e1abc04d80df1f9e09d44e18b7716d62cbc56584b70296181c42383f30df61bf45808e5d0e5614b40828a2a8a5b0da4296427581362f1c5db818713d2038c5a240df830e037c4e18a8116d62cbc0a4d0710ead037e35781870292238423485a901aa0e4c60280df171231741b382731ff60cec2d9823505a204c400e414984ea05240518aaa84eb028c54041498146263c54f8a7501c70c3c425409b84ea026c5e386af16ea3f3c0c380e3069e1ba472e873f02920c6452340e39f9e061c071834f0dd2397439f8149062a2c620a4d01707320dc44cd40e3913a0a641108d0281371abc13a8b7506d2061c1a78bc7176e27a4269809b0282056c07f831506322c643db8a468137061c5db8bc71f9e02841a788710136038c0a2c27f148d038e0c389e909a6239c1b8834f012e0da4113838f03c201e43d28b19062a405c07f873d0e7e05240a28e471cba15244ff8ef50d9a1c6c5d580e32066095c2618bed1abe1bbc2b0884e90e3025c0708ae710e2266c56e88e3062a0c6455e87a5141d238e2698373202e03fc39e81451c8e00244ff48db8632285a0cec19b033a1bba13ac6af11b6061c470827511c62a04555898f140a0dcc18c80de91c70d643ab8e5d0e7e2f1c5ba89e9148e0c6480b48e19552237e572827b16e9236e0518aa891b317241ab850c837f06fc00e48d79b420fb47e041d386ea074c7d740d386ce034a38fc61d0e3d23567918c7c916712ec23347dd939e20ea398c8b3108d0c86660873085d313541b98605061e0f3c7ed80c10fba1f84138872b0d8e073c19082e891a70d745ed412b86ba39647c3812b0f96391c3eb81c70192032a35dc3190a151a160d98e5b10463b043bb460f901e1bb2285c4b706ea037c050809b00c20fc439e8e470fae032e71a80ca873b1d5c7d286ec83ef097c342408786a2094c183862503ee1cf40e78e47019a142c0e380870c1e1aec1ce48cf896e0dc418a83f91ca2037c1f8873d0142026c72387d7019514b63d2852d0f6d2336183884a8dd312dc84a40cba05e071c382810d0196181437445c78c0a171a465c71d203123261b485830661209623a8dbe874b08741c583a4840f0d940d98e5b1a42209419d8206807f043401f48c58b920c5412c48c386ea41847f485bb0df642c2460c09f00c522fe40b89288ba712ac173455f8abe174a45ec223003922ee2fc8abe91733c8c84248b38dfe1f7c7e648af850625aa456c27b13211e8e42087a2915327cc6108aee914717ac1d448a18eae298a13ac0d503b209d20dec1bd0e0d227614c853f0edd1d062c186650afa1d047a5802491371a6c821488f8446223a38ac33b065a0b422d0c7150b41226610e85aa912f2c347eb8b1e91271654753488d8d8226da320c06506a23294066822d02010d1632083450efd1db61a883750eda0adc39f87d70f9a2234851485590aa376a291c6a10a45005673187cb1c8e40bc00a81c6825304a409280089123342c012488f87163c52442c0cf0039220e1428a1880fb076403e903a90f70354311429186ba12a41484311a07e3cea082c311020909361ae90c505de048c04b82d10762093237ac6f51fe1) (ReplayFast.packedGroup 6 0x165439840e781ce19142df80e7154209f40c7895e808f0f9c0238e5d0f9a1d5c0808924902f09f44c84765807e05ea036c06d00391a161ae88268acb025c44a4207932611fc4c640e781ce16fc0d8814716da278c1b884cf0d0a2e3c25482071782193c1a8827b15420d941488e47101e15940be8e3b17861cfc12b814107f6423c37782db1685081e2f2834f04f62a841038bc30c1e09fc0b88a45012e208a342c765178209ec55080b10d0a09fc52247658fda09ec550411182221bba13ac7cb0fa6391c362817b04ea375a39dc4cf0e762522073c7650b7e205c267837d16da2efc46e84ad069e20c40738bc090630d3c5df837d08fe2e9c01a807b10622d0a3aac3650ea9213e71d807902824002410c27f1479205e0d889e28e3722b44e245bf83f62afa1e4c5e30f5507ee41081b10b7e213c0c7899d15e20f240fd835f03561c6c408c36d00191c6e7228ac48dc70a645fe43c983f612b4408899d031e06ac438871b07920e042668e45092e138c300877b1c8e40bc0a086e3158e3f5c560481195e63f5c56d847915c519160c781aa83f707ec4ce818f0c8a2bc453080b91022108c45f805515b119160c7864490230d7426784ab09c61dec3be88111cba1f3456282ef020208bc06646458cb6107623c81168793205c3f88aee83f7063c4ce892f15de12b426786a10bca1fc405d88171fea299452e81fb083a18046c283c90c89213e2df833910411c6e4998fd712550ce634d83388b7f1c6c410884f10ae21641b2865b09c21ab42df8ad890ef0c3442548578362208438d884f133a2b341b28877158a208438d81b1109e2674566885915be2b6442b81b31a5521de1fd81411c760db437d487188f206aa42bc351099e052c42b80fe909f1c6c41081b1133a133c5668373109e34ac11c872f0f4601e4800814102f6391c0328a6090b311e456f471b904206c438d8aef040e26745668af110b2127c0918e3d10df1bb472387d71c761c1423a8ade90b32b147228ade8e370d4c41081b1109e04ec69582390bd61cbc03c9001028221644cf8acf1c761bec72e87ab0e35216611c8d2b0e5e01e48008035176a1b3a42bc30d1421213e56f884d88f22b6241fc47d022d20c6187822886a706c476640e7856e11fc7238e3b02fa00fc72e86f70e7e1f54073883a807f016401f816e8287133c723902b1c7605f478883f102860d4a410caed08fa2b7a408c77d06be0db21a9c031001106c60d8835303122b323f8c4c50a4506c60d8835303122c0a3dbc47d163d1e962de82a48ec7109458441b1830e06243d283530ec6051c23e81b08d731dc409d83650f6d06c63f48b7d192a04ec1b28bfd0bd608e464c8c73053a06c41e186b88fd3051c3e0c47916c51e960c487a289e70bbc080809709e51dd615c8830870f18741c34763830e0d4c3b1818916fa11f43b2c1ab0f451d8e0c4835317021e8c0a3875312920dfc2568b310c22125c23c87f510fa2d8a208c7cd1cba0d741778dd70cc2025c091856d08211cae1b2836c8b4310947fa4353830e0d4a087c10f0b41174e72e87cd0ba51c6e4508ad68e030d942df41359d0e04d408e87ac8dfb09fc52746f988720152372c27b15651b365a8830d14a5174e28b85d28d7711f43fd46319fe6337a275c4c50b0e13aa1a9c63106a611f40d546318c621aec57646778cee051a35dc63105061dd40d5867788fa25a2339cff7156d197631e87008c6318c432e8abe8ce3397407990948cbb24bc32e87531d3e0a2c50885591921197641f892e8c6318c414189388c630d4c0d582830c0e06cc69585d48c0f09fc48c45d588f2255a2dfc5eb17fa3e3c323829d0c510d4e1cb87a283ef1354328837d04320d4c3ab86ed1c8e1f5c377902f038e0a4c0a083010c0207da2dbcc8519a116ce25c864f00ca009c8268f1088cb130423245ab8a0a1112285c38f0c3a0f7e0a98f6e874f0ecc77583df081a40440f742a1871633420c2c7a9141505163298185191d04160a28b74810f041414f818f010d0a7e0588587098a300a0c1c7db0df6060a146c0cf1ff504ce14f81331f6106963968214820b04140c78b7482af10e46094105851a04145a2850b20922f2a082c105034a2e542628157020a142c5e58aa913d20a840528285148d0a864f481a5172a04142858bcb15522c641508313074e291a150c34d0b562f1c26a838b211e16dc07f873d0e7e16540a08cd11cba301c150832b1dea00942a68baa8b570fe45db450b820a06940e18b948583142c318857b0b02176c38382c0851b061c4f44157858a10c40ab80af201a37ac1db828c88170ef420544eb86ce2664275450b922a19c2277c6931e82091c2f1904106560ca476c880489073d042414317872e0c5a0e1c4db01aa070a25ac3930d263d0433b832b096a1c1c6038024896b1a4c2ea8ed8862f0c5c46d8b1a864319d4749852f07a9070e2d48858834b0e5c1f38086825709fc4bf40a386660cec14e8f2e813b06941cc409b830e26a2043cb9516ea061c4f4809b014602740958227043a239c5e481c306a212d44748b4500c6329404b866108da396c2b7808716310ba62a482b38262219a095cbc901722aa204ec09b0cf6028c35688e1013a051425b8bc915ca1c3465c85c119b5027604e88e7148e2b9435d8bc6813b135425b88e717922b945e38279013a))) (q (q (ReplayFast.packedGroup 6 0x66e1b38653021a127a0a1c651095a0dcc1a680cd0dda1cf485d90a5202e08ac091844d05261ce419387e10dfe1c141718e3a819b12b41d083730286066c066446b88ca0e841a6845b099e04441b3865305422eb45d88957107a171c71d8b3d028201ec086816288cb116c267811108ca11ac5b1818f0fe2255c2d08b8a88d70d642568b631762063c1c2895700a23fc405286ed1f562cf2232c11108ca11e4235895f031e2db225ac7bf0c9111ae2678ff5084a2db43f88b8e88cb0d64256845b08fe2d7c5ea818f070a01444b480a51fe240dc5a6445b8222049c22d8bad08fa2e9a22dc111024e0a8623f82a0824f0e4c34985e50d2212d420984890d1e13c43264009824e0022088c11108232a5c1cfc47915410446088801913b20064088831d88f2278a11ac1c3139906e60dc801c845b01ec18e82751fb9044611a841107c60e7c088822c84df00fc817422d96c62ec4116806482230c0c26788630d0a11e4153835916da2f0c03d837300ca38ec1cc81c704ea0164088422d8c8209bc59e41118c9e0d6423681010b8608b40884411846a063c1a1439f873e0f8e5e08479175d0e7e05c834303862e2c23c8b8e8687255c181c47912bd0b365d682a188f22efa139c823032908d60708303046a09cc07083a10542045c23c903114f90a861d080e1022e11e453e8a9d153639144088a7084e708d41399031046a09cc2568ff11cba1bb472380e1022e211c23c8bb1001a2cf2139c3a101c210745b1426f85320a8211ac0e1003210744ec421b8ba23ff209ec2e50599041e292899680a30144083813d027640b42f88e2905a504f6270813d12c204f4103c47d12bd00268178009038d04f602881070ca60d9c10d8207027a08d47fb86ed1c8e2efc4238b4c846b0b0c551413d88fa1ef2083c117068609cc09e84ad04de006423e896f121a252c05c823512aa250c02a814b0846041a139c13d09c209cc08b413d860604ec1a1839f027a08d462985c1022e11f4633867320e22d4a1cfc343060604ec00c8c530b8220fc63389f686870c0c09d8343027a08d462985c1022e087e23e8ab714f2087c2364343803220fc4c94303822e0b4623c847d17590b0e23c847d153108d61af82c300a1081e00c8207050e08d2164c7cd1fba104210dc299021a409a061c0c304350b0e14c846a84e711f44b0426f872e04f2104c5c118a50606520847f14ad035e0a580fe80a3006427087b9032a0e141cf84e10032060402886530f72043409d80d70412005a0c0c4e100321ee4028819504de06040b1426f870a194c14c8fc31e9a3e0c2ee8769181108d64bd847f1305014627080190f72035c09e838500a108265d48d3308f211f47228b3e830319bc5da9008827b138400c8194821b010417240d781ae04342d487eb2031043606b84e100321ee41c981630b5211a476b826f067619bc80440d789c2006414c87b90caa01041728f831e9a11a43b48c0c80a31a9c1cf404182d2223a00cc1870082006406e805106060e4409e815b05a61c547c98d13017f09cc13685a5041208f432440518bb202fa020c0190082062427080dd1991010600c80d706ce0144020813d02a2056c08681811526169429f82d105a60a744564181827a0d9c80a81810a7e339a0c0c39102ca092c111845a821b04f41b38391114217bc2ee87071061035e0c48525003101460aa813d008305fc06b82e48033315400c80bb00820b14806815f049606e48228041058a006405d900d0496361c0af805103120ee426240419b0e010438a8e82808308d41628d8709c20064020819f098e17a42ec854703020f8c012404b89c21ab2020c019017606241628d87201a092c02082d300961312020c1891b0e03741c884c510ae01043bb90228083062426285df0be60e440b2800705920b0c6044019846a06241c8816509c2006406e8d870d5a043468980410e3a17643d782d30e2a339c2c5826c821b361c1c88165033e3a0c19d832d06861ddc38a8f831139014e08680531d3213b200cc1890032361c313804108ca0b4c0dd871d210e1312232c18910ae1312020c4dd01ba2fca00cc3910032037416281511d060cb44504019846a06241c880dd058a361c0a8804110b23e4c00c833b065a1ddc616872f199a119426242358ca60d9c11a82991226088c17282d0846b08d42f2866d19ce0b146c3824b089a344c2a2900c919f2d743608b288cdb08d42f28367072203741628151114113160a384e116be11f423c896105122a6211ac3670ca6062427086af0ee2233c26280bb058a40341258ce7046a17bc2ee871d1b4e0bec3368180898b1dc41b386530989233e1b3839101ba0b146c38e8302a20cec4508f830bba232a408c35f102110567228b8087c3105413840958446033c1f080a9012922fe21c8eea917b0f7443f463d86ce091a205c40b003902fe2f480be88271a4c20940bf8c7a1c1c05f489d8bb20b2444e482789163ee231ec5e90bb218f441348ad83761c1a450cf9310b20cec384489d9d6a302242cc8bd1f2513162628675058a0f740c045578aae009242bc5f30bbe1c720c0c16503010b461c881651e1a14fc1684831a1122a4a413c7071525208e1af8d7a8083010480845cf843a0d942e7452589c21492205c2231b6d02be26083dd01a202bc205801c8f4f195426d87a68c8b) (ReplayFast.packedGroup 6 0xa9c00c81fb06fa01dc07384cb0222049c1fd861d028205ec37d87cd047a09cc372827f20ee281c161c5c1141509ce24f8be9033d08f61af889a824f044408382a7003201dc073812708f213843568a97046b17ac66d819e824f0a6408382a700ee0064073835f17fa11e42628811153504460888107054e00640fd837d00ee039c26581b109c2066c093813b0bd6067c54181950b4a05040bd8e470dca0a443d58a8e83370ce403b4111854e00640738ab51c8a29da083c2a70032039c0fd8077017e041c23c819b022200d410fc27b16c5066e2f283670d26114c34884130c9a1224278868f0666427c3848c368223041c1ac82a70032039c0fd8077017e11e410c811106fa132c09a819f0d9e1694149814102f61bec390865104f62e0209ac27b03362caa083c2a70032039c23c8107006a2a5a083c2a70032039c23c8077020e18f454b4107822201dc153801901ce06c409a819f020e1b3a09ac4c709890446153801906a602fe03b8523092212243f886a10cce179432986470c9a154c27886b30b1a14242b488290c5101de1538019036201dc02880e680ef0a9c00c80e708fa04d405f81fb00ee044411a821f04f608f211ac47d046908f605c86f916b508d613d8b82826b063c05f8077054e0064073847d095a0d7c0fd837d0276111c26581351f1e170410f8ab706ba1274236413588fa04d410fc0cf12d104d623e84ad043e248c2e088070f562a4205fc2a7003207ec03b80e7017e044413d847d006a2ccc67788b9108d044615380190372039a05fc18f054e01dc2f8801903f60df409d80e7099611f4629827302f6391c3bd84ad00ee0a9c00c80e70996138c677886880ef02fc153801903f601dc13d818f16bd033e39a8c6e817f01dc153801903f602fc270827d12c102fe153801908fa039a03bc2a700320b0c073403f854e00640d889908033044405f819f1a5606ec09d85eb214e1c5400c84e1046a00fc0c785a5019e056409a855919b6388c356858f047a1864383856a807f006427080770032044405f819f007e16844e24235833e04ec01a8547089a041e5da85a4817f044405f803f003212b416a810705ae033c11a89f713ca02e426589d305921df422dc45909c508d605f810705aa12b422d803f003227cc05c876d08fa08d44f342d7807e00644f8810705aa116c01f8019095a26d43a4873f1cba1f3428b882a820f0b5422d84ad072e00fc00c899513261db408342d588b6044401a902d0ee217c41b384c3017e0e5c09d84e105ae0b5222dc03f003202fc070845a817f00fc00c8545022e014623e89f0807f0444028803f033e16940678d2b037604ec2f58715031e00642e8815905362ff41948cdb09c21ab406a80be8ba32ed422645c3974211f45c845a580f2400224ec7cb0fa6391c362866c8413397431b403f82220a9c2e8849d007e00d4104834f088e1a1415bcbd308fa2f02104c4ad069e0dcc26782a70276111c62985c1056e197c104866f0f950ade552847d156d00fe24e85d1054e044422385d9069e00fc2d2873f1cba19cc5a78bd301c62f0201fc49d054e04442ec834f06e617442678447095a2acc2e18e3b02fa08241b984cf0c6e00fc15b885a8bb317440888051031e04ec27084c306ce17c43b8902d05ab0b5435745a5850a293c3a48a2285ab0e4c22f84670e5e14c4249843f05aa1c1c76290150b1a02543318cc4893b0444028818f099e127414c8035071612b454185a509c617bc21185f30f961f4c66886c508461d5c02a852516b916960888051031e127414c803507161dec66885250b4912760888051031e133c2ec84ad093a17a427185ef084602e402a8b5b08fa2d5224ec4e100a2063c08887710d5e17c41b384c30ba204ec22f84670e5e127421f90750f6211a2342c2090ce712ac1b984cf00ca19be31b8bdc841304ec37b87d5041241da336c17b0c6f391c327817d033a00fa2e8c11100a2063c09d84e100f20b5c06786370cde17440b181411c76391c03245d18ba21cf4723866c8cdf0dcc2e1866d989638ea067c1d91e4e40f400e80cf0446118231bc4ad099e17642f484e30846058c0a085ef0be61f2c723817b06f22cb423e8b328be70d6c3b983a316b117be5b8847d170517a63bd8e470bbf2cc44238b6c8bbb2dc40a58b348bb32a1423e8a7e85af063c2f887710d9e0b5c69486af06660a7414d81bb0e0e0a3400e45d1969e1d245e945c39c8e1cf41a785c3056e2ac22e1cab70e9229ea028c4e100320444028819f032a168669581bb027617ac38a82d706be0e145fe829d053613b2139c141209d06e623e8ab080a301442d08111027613842e182730c6e1ac41af81170ba23d340208f270371174623e8b4d108e1bec72e8ff712d109ce00c84e104e5170e2d0883f1561169627086a710462e022d0c111003213842a285479fae06522a2c1110be204ec02882d70d9e34a438a8333053a0a6c0dd84ed8e3a1e22235c87313a1066e722814388f22da2093c479152d044600c8143132204442358127022211ac0cd8143098a2a84263c4791c8a29c2262ca9d08f22a9a24fca7d08f229fa235c143156211fc54b41438032050c232c31d13b107ce2ac81f283e30e140f8445b938a063c485414388ca116c088825308d6066c24f8b3d02862ec224fc19b04a611e45e181431685)) (q (ReplayFast.packedGroup 6 0x14445774095898210c41ee84db0f6a025421040a9815209ec5788ad310de1d5a094c27b15bd02a62188895117a02a441b8f47035d025603d83b3043101f610f809502522a8400c8a6b069e0dcc23e88cd156229dc03d807d140e0c4c114412986e6067c0d68129037a08945c78151177d089668d823d00fa08d20dec373060e1c3c5c74129835a094c0948b43171e0e745e1412986e60c1c094870f173d067e00c84e108fa067c4668225037a346c504823d967602e45a741bd88fa2e6c0de8757050a1bb45278e47048a3a32112c01908fa067c267807b086a08945cd8bd5073a06f2112c8cd034a01f411e822506260e7451c4225869e089211ec28514a5069614281a51445067e5848b1f0eae1bb40cf8e4700fa211c57b4095843e025403441bd88fa23345a64095812a06f437c8bc0846b0a1452241bd812a08d41a7837300f601ac5df83150451025611a84ad06e611f404a807b07661be421c83a707ae2f4c04b85591e220c4c5284095812a22f42c0857b037a06ba11ac019162611f458f86f900d62c82112c0ff08ea02f210fc04b02ae01a402580191356264410f89d101721d5c4f98e5d09861cfc1428625130226d403c81d908c2400c138832d044a13c4400421f843e1be44f9421f93c611f403589f0843322f41eb8537144106f621f8024835f17f4809406980d22d8c034816f88f22db2066ce470fae0166424902e80230d3c2568373099e3bd409686ed0c1e0fc472380cd062638ec0be8479051e0164008871882a30c543874129869e1894066873c817f0d3c14a80be81af0c1c06b4069882205440b781af06e603840348b8b050a09ec3878a3d15b20c541838129175a2cf40de8bb080d309ec23c8adf06e612b40d7827b050a3bd472e873f0c4a133c3be84e30dda391c71d814101c211e40be8069084611fc10f82190b520e4c146823500f2042436b8162846b11a42d490190c3a293a10fc39d1685070e5868479162505be0a881af02de2a5c1a784ad099e006477a847f1cba1cfc3be901709c60c4c2118a07156201e40d2416f82a206bc10f8235038605ba11ac151035e087c0708bb1025205be13d8ad8825323441a784ad06e6133c12982350e7a1cfc7238e5d1c7605f40b7812902e108d61428625147a2cf417f833b08c1087e25683e706e6133c0708ef508f21bb472e8e470e7e1df413d8e3b02fa1894271806980b210a43ac80118ece01a4008421996a2294c03e8bd4835f00645868479035b006458941a58ab20694744419f910629aa0a8c04b003226ac4ec8ef508fe397439f899102a218941428981136a01f44f841578e3626720a8c27b1339053604b878c827f04fc0b3861282370e2c1ef801c8097062402541078d26178c3f183230a62117a025c18709c20064025810702ae1e8c23485f91b0e315416280bb02360544806801d029a405435883b90a1e117a0a6c3950caa0594349814d0c320dac22f83bf181105360a686df1525055e0c481568337059426f82b9072a066c2f3865d0645066e0b284c10f4e11041ca848f019e06b20abc107203e061c3d1414d8dbe06ba09ccccd1d45041e08381870299049e40584e2821f253401f8944820f041c26581870032043c0c48111024e20342128ff514d5049e547828916b104465cf8ab510d63fd2087c187003206244b689391242252401f827b1282315449741078312041c088810f14ee0a24598410f830e043a088c189020e061c4a0810f98aa1e8a083c1870312043c0838111024e04d623e8b7c824f0a240dc411188fa25c401f894a820f061c0c4804b05b20064083410f82ca137402582b905b200640d882c502a20a943db82c502be0e440b284dd05720624087836b1e1a0ecc21687bf07ad041e08387a2821f059426e82b90ca6178c06783af021e3cfc194854d100a3b82087c5e302b61eaa083c189058a361c087836b020e1eaa087cd87058a03741ee84dd0982059432985e3019e117c12583bb201a0ffc3f24107872205940a88f771e1a1ea2067c139077a117a05fc3070b6501ae2f18157076610e42c084628097012c035804b030e255c1448a9680ef0064535406b83122d8a025c18708f2053201fc6c11c7e189200cc4ad054e006401f804b036201aa01fc18f06be01dc51b835f054e00640fd803f0432012c03b81b1017e033c5fe89f30526193c1ad89f506fe1bd448540cf854e00640738479009606c44ec406b8e3607ea01fc03f009712b4088804b00d60a9c00c80e708f2041c0fd837d00ee132c10f819f0b4a05040bd86fb1c8e1f343bd827b09c62dfc21185f280d70a9c00c83530097066c08880cf024e0b6409a82a70032039c23c81fb0432041c1be84cb150e012c05c849d08da19842e085750ae209ec3278107150e0a9c00c81fb06fa01dc07384cb046a2d8c0cf85a5028205ec75090c50df61834304806b021e1c8211acb690fb22d72025c2a7003207ec13d810700ee42b42f5819f0096336a09ac2a70032033c1a94127854e006407381fb020e0444067847900ee138435682350269033e0888107054e01dc00c80e703f6049c23c818f06be0a645fe80cf12b620444ae4127854e0064073847906be0444083807703f6049c5fe8293031e08641be823d0c9e0d6c39086fb108e31bc4a0423d819e42645a74127819e063c4ab4111820e) (q (ReplayFast.packedGroup 6 0x10d4124807d04520adc11a8b1f17362f4c0738055054908d611a828d099e092458f8bd301ce0a4423c86fd1c8e213c5d642b7845208d41248047163e039c23c8bad006a0adc4258b4c856f00d435c8b4d061a293a114c235051a10d4124807b04520adc164cb9b17a601548348bac856f0d3c1be84cf095a2f4c32782911c8e08cc12d817d08da095c15586ee845308d4124804704522d344668bbe84530744166407d869e0a3411a8249095a1384357822905922f5403e860f05aa0adc5e942d78e1a368216acb1f17362f4c07386f905490b261248b1f01ce1dc4152c479175908a627086af046a0a341be8435099e092403d84ad01c2096c164822917aa0a9c256800b0c1e00445cd8139175908a61a78175095a2f545e982290c1e0a92164c04706d208d4124800b01c22f540088bad058b130c15cce930cea15f428742b78e1a0a966d090948543133c5938b25162a0a3e0668290851b09245764235849208d2139c3550efa28043c14249849211f40734249849211f45894249831e092403d824708fa2db212dc7cb0fa6391c362817d0a7a1e32123c373048d09560738b128497061c4d5424988fa061c4f1401588fa2dc44588014848f0c541194245935a1db44d7420984121cfa11ec37906e62cca11ac18713e108ae26684ad0b2108a625689f116fa01f4576422793f632d44d7422585ca219a019c37f0ca200ca10fc0a70039086630e83370b461ea4105cf4b09690276189809c840b142c00e41d186d2130c190874106d21582051c6550726074463c8249110a15b42c180a30002394a0fdd0a1108501a62a1806883a302b42e741bd82ce0e920dcc16507c9067e2df8abc8017089c00540e7854e039a08fc11f0f49037e15381fa814f029c06f41978726065a0c2c37704a9054626a883c80d30cec179404b884a3fcc19a40478096002c0c2806900322644267819f02a21df472e8047066a06e20cfc00b033e2a3a0dcc02314d9067e034819f001610b402a8ab282730ecc85f878d0246025c10587ab0a5e04e20d7c42309c61df472e87cd037901a60058aa10016067c0348fd7037104462b2878c802b3c7c00a400b830a07440d78111099e08147fa800b084a11f45c7420592be11f4434820484171eac809843f0bed0746088819f03a210b402a82b683a3067c2608185035e12b4088806903a2225404b90bb0dda082c10c847d0db62f0a10ccbd5019a2efa105c95f08fa03344b84205895a133c271877d1cba1d5c5cd411180d2067c0f88110837b13cc4694111835e067c0348fd7099e0614102820b1fee3fd4376842300aa06f4088420b835e067c0348fd7030a081405c874312a508164b58ff717ae06f437641f18d3608120dec0cd022d06be0cf804b030a06bc48589f3041602e42b688bd13a106be034819f00963f5c4f8847d13c5067e0cf84108187391c1c081c701861bba0d6c4251fe506961cf819f8032067c0d781a5161a06b42568ff70dee2ebc5d687d50e8d06b60cf81a5009601a44ec84cf035a3fd421284db04b62e2a0d6c04b033e27640d28bb11fee06b437641af833e0614034804b12ae27647fb86ed1c8e06b45fb8bb120622b620d6c0cd174d06960cf818512ad067e0c2841d0542061418181a5033e129c7f886ed08f2391c29d41a580960c720cfc1f100d106160c7806882af27e444689e482a715dc5bf41518952138c212892082530c4c1838976823711e44ec40d1819a1cf205fc47d13b502be30d811a81532d9c23f8b8280ef2e1c5b49069160d01ae57e847f160901a603580690182012c03b80bf01aa27142678acd06fa05f437d8e5d025101de0358069009600640548a83138a2c0c5bf84cf20d22d8c03b894908b23fd2054c06b00d2030402580191506271458180a916c601dc5b6873b159a11f406d8b7d0bfa0f22054cef508fe1bb45be8e470fce071c5c040778862034405785fd07661104751406b809613840ca80690182054405480d5099e0dcc0be86fb1c8e1cf40a98e5d095a41f403b85bb1dea415c0ab8a971562130c72e8e3d024612b484a85e300d6119c21d8a8f156a0fb47fe41539cba1d5c13d8ad28153133c060837302fa1bec723873d0dfe03540a980d506e6133c060817d1c8e1cf437d80770b76415c0ab80a91561055e3728a628153133c060837302fa1bec72e84ad20fa01dc77a8e3d0246108c54b80af088202a20a9c4ad1cba42541b9834f211e38f40ab827b045616fc77a905705520c9c32890d115de2b642778af08267054c0994157895a174a0a8c069009603540ab41279fd2165440d4107884a049a05fca83138a133c4a487f51fe901a602584e100d2065204ac36f017d01f683e825f213501a603e8095099e05440348a83159a2d641be80b90eae2dfc3768e470fae05ec5b6847d108e11d45be8b310e0a14445c0406b848e0ca4083406980fa01ac0344151812a01f40348a8300d62d6405c875716fe1bb472387d716da11f45be8d1b00b22e02035cb6d08fa2df403586f916fd04a6541875716b102a62f187ac812b012c4e2807d80d2087c03e809514c202a455a8aa1003229ac23e88cd156229dc21a861d0f6a061413f8a0681532984256860f212a025c13f8a0700f210d4084409580d2087c03e80a9012a04a423e807b086a09ec00c85bf15a62bb446681a50172) (ReplayFast.packedGroup 6 0x12b409484e280d7011c03b8013801e04b40358013173a2e2c23c906901ce2c22009c12d002601ec1b984cf095a0f8c327805b05221bec71d827508da0b9c1f5873708e211245d3406b801e04b400a806b01120dcc2678047173a2e3c5cf80ad1676052c42588cd061a43145848a390246228a056c4db0431022602384e10cf61ab43808ad316122e745c780d1118501ae00a800f025a004c03d844708460dcc1a784cf095a011c0a8806b015a0604327805b093a0a4437d846d05ce08cc71d817d0112095c39b86ef08e2044c2d8843d05b61c5a0c0cb2117820d9409d85eb1f1e0ea45a7887714a102b603d8373069e133c00a81810c9e016c14886fb046602b40be418197ae2f0426d88cd04322d3a035c07b06e6133c00a84ad0b7e2bc45778adf119a2b1412d806b0c3a11b41618a1082a3003c0098015025a01ec1a784ad09c219ec35681510c1e425471e82d7024609fc52885592076192c0ef882e82a3133c577828f15bd02b612b80ad0ddd04b600a80470692004c0a88423002a0384005807b008e028c0c0812d01ce11e4410412d86e608cc0f1860f036e38f45c5812d1611078e591831314a506de2118373099e12b430790951c7a025c1f68109018205f437d8ffd04fe112c51e418195e216fc0088ad882a3011c00a807d814e17f403e4013899e12b400984e282531df472e8e3d0ef6391c71d87cd06e60d3c26784ad04e611b42288636814706dc8228e89036a0f02009c77b0efa391c72e8e3b002638f203ec5e3098601f2010c439076607bc45f840d0bae0bea007c187138a011c01080d5001e018605884310569003e0308021008e3f3c0c390b5095a01ec06a84350212025c84a86f70faa39743be873f030e138c00789f30c9e11b417389d9089211e424383eb1399003e256807b008e3f3c43d800f136a189418689ab05d2260203bc0b1112901862708047002a008406a8fcf030e12b403d84350212025c84a8e5d0dee1cfc3ea80770d5a27cc23685c119b6018438089aa80c327d44c0831300c101de256807b01aa10d40848097212a1bb43eb80471f9e061c00a836910f6003c7708813048634ac8229019025216540d489ae80430084023829f030e01da010c187138a061c23281870042132c4f14021802a011c0c380a3014e05444ce8021008e26ac09d85eb075209fc4c04021808e196c01089d100b609fc39f89810c4a156483282051369054600a8047030e028c32d84e10d5a0544380824a82a3217c4ce89f5095a09cc27190610c9e0d3c4f190a313a211bc46b81031e2105161b28bfc82070d3c05680330dda1f2c6f48e3c815b0aa41558c768147061c232818713e6005402381870692178c26180a30dda1f5c4ce827f13ea07cc4c040a39c7a048c03ec45f08ce0ee4220821e80ef27cc37c8464804312b4271802113e61d544d5402186e212b4271827313e50056256804700f601f40518015086a3f3c06a8109031e025c01081e305d240642ca8b7d212a1bb43eb8fe917a900860c7801516fa01ec0518015008e10d403e80d5021202c40c78fcf00ee2d3411e802104660c1c1508b0a80ef011c21a807d00f6035408480ad031e029c00e813316be011c053843500fa01ec06a8109015a00740998097031e3f3c0108015014612b484a86ed0206330403b8b2681530b2458f407780d62e0c8348b6480d70dcc18982328043063c023807d1f9e01ac023807d043a00841b48015014601ec27086af086a0354084809700ee05445a680a9160a2c2c0318b26815312b43c68e5d0e7e18945af407786d20b12035c04710f601f200ac18f008e01f47e7806b00ee02a45c0804700fa00541748077086a035480c859500f60424058836500d602a405182270bfe1f6c73885dc802b01ac03b80a90146133c03d84ad086a051400a81808153028c023807d00f612b41b9824704660c3c18c80a905d2288a113c4af099e2cd45948231052106065c38b371cc60de412d40a995f21db457d407780d6028c023807d043a01ec1c5889903c6060403b81330152108c14640a9899e12b4271822b0efa2c1c7358b8680ef01dc054847f15f902a62568311015106062568373048e08cc18c8a1d0eda286a035c04700fa3f3c023807d043a00841b4807b09c208a411386af00d605140a8ce811e2e0ba42ad874a828b0914051406b844e08a405184cf008e01f403d8899028a188c060806b069e0dcc119817d063205440c04245964608d658185c715ed08a6051807b08fe091c5b18227808e0da427084c3044b1abc15c40a3831e061c4f8804700fa3f3c023807d030e089405189c9045226941b2807b1396089c4d884af1ce21f6a113c187113225e43c9877e8147011c03e8187045208944d284e101461c4c23f89be844b011c03e8fcf044a08a4023807d030e12b41228365044e078e1b2821d0efe001c0f1802c844b011c03e8fcf069e08a4023807d030e01ec256887b046a029c00789c7044a152211ac9af10aa268a113c2270e9226ec3b689b8844f1cf439f87d71ce2089c25789b88453061c4e2807d008e3f3c114847f008e01f40c3807b095a08d41248133086a0a3606a8533021109261aa8813118a27ec42a89b8846b277c3b689dc8453011c03e8fcf008e01f418a818700f612b4007c43501aa21ec0848813001d01f60c7824916fa))))) (q (q (q (ReplayFast.packedGroup 6 0x11c0d584cb002206c406f818901cb003c009893516ba12b40d6878c81bf06244a740118026004204cc4ab0096274a028c1ab08f2242200ac00f08fa25c2008c011002a267407280df00a227cc25584c107ce003c4fa837f099a207402381ab08b2138c24b80990efa18444d5872b136902661ae84ab06fe13342718071092e1df42cc85970c1239743e688d302e211b421d80990b9a086a028c0df002200544ce80e5102e06ac835805081cf046c0d540e58022003c4fa801513a2039406f801113c6003c4fa801501a226741bf89d10952125c30889b5006a20344d540e5883227ca06fc01108c9005648580118022006406f80e706fa00545fb82650df61bfc72e87cd0fbe11e40728e451f5e04440d2885110fa04b45e941a584ca2fdc37f87df08f21bec72e87cd01ca39141be8faf022200641b28b3d175a1fb41b68bae822300641b28b3b17161b8c5cd40e58032003c5cf8bb1027621441d9901309e62f5a00ac01101ce003c4b68e4512820a6400c836508fa25a45fe85d4802300540088111034a04a423c8ad9037e039457741bf88fa2bb48358046834b07bc088c4ad00222fdc08880c7079e1bec00a86c9034a108c32884cf008e06ac237872507b206fc2c38be0837f108c3e681bf16420d741d141bf884639740a68eea834b2fdc37f87df1fd2165c2cc80c7079e1bec3e683e70016011c0d5847905a2182458688d1034a2ebc1ab81be834b1c441d0807a8223004400a800f164612b45fb86fb1cba0444086c00f176221c40d24011927204a40568015002225ac23c874312ad004623e89690016011c388906b129200444ab4015802a04340f78ad3101a16fa0f7c00f15e104360078bf704ca031c37d86ff0f9a1f7c086865b0956045c5cf8b09118e0f3c7f483570016078e304860d0b2e06fe32f86610b9a1e12086c0c704ca04341e78b9d171e1804308860308f2011c59d8b9b17160da40a8c0050bc6130c7a587fc821b09940078b9e802b24bc4a9895f021a0df40a884cf015a3914327893912820d5c1c18015052105464af847d12d2196c00784e112921ab4056870d20ee170413f8cdb12310436497820712d625a408689491fae0d0a086c04706d2257c0568e4508f2255c77085e30afa09fc4a085830c36282c48c40ad801e25b2034c74912d1016e4a082051661003e007805b003230840f1404186ca010408681bf1e99003e009804700b6003c49c8069074230844d54069801e01a4581408986ca3f2c1c3405b8026003c0d88150801f078c00781ee803709cc271400f80d2003c02381ab0996006c61084ad03e202240cd805b00961d1202dc047003601a400781ab0996254c497837104e6138c02d80ad0e7e18944a0408980d2003c02381ab03e211e46108957050602220f8c04700360d24034800f02ea22bc45441ef83c601a400780470356006c0f7819b0f8107be034800f008e06ac0f784cb03a107be034804700360d245bf41d1895625240258b58826b0a244c8401b8026011c0a88227026a006c1138151008e01a40f78107028e12b409a84c3054e06143c186c70c4a07443fd81f1169907460348147026a06143c186c70c4a07bc0e84107828e132c256894b020e2d6a113c06905a2051a10ccb6510e2011a0e8c1d11285081666f8b3a83e7337c56941f1843a0da41ca81651f3206f436a87230cf21e1c67141ef802611f409441e3802605420e2c8c9030105460348ecc826b04d40348524826b04d40a88069001e051c23e84cb095607140f1828300962b520f1c0690ced071609a815100d2003c0a386bb08f211f426584ab126225641b881b784e6116a09ac069001e04d40a3415197a601a4007847d028d01a6009806881030e240b74069808e02046108081008e0d8481884690b5205440e2841b00d20ab20c2c4cb08fa21a427141818d5607643a8416f843a0d847458f291031054610e83610712195426d8bff08d216a40e2854b054614043fc85b90b0a1e02040c513010104a60d5804681030624023808106c228dc009811708fa2bb2040c0810252004c023811706c228dc028812d899612ac02586c9084611f41688055173502060238013022e11f404089688253004c08b847d08f22f4c0f88bae822711f448640d1884a2742051c355054e069c378848d057642fa03ec32b21710086423814b06960c1c14a8184802b391c3eb85b702fa09847f44013831e003e009807b008e003c05880210029003e009800f00f705bc5b1406183b61252007c0150026003c26784ad008e018403e8b81015a17a42718b7f0bbe1bec02d8b5880ef211c598406180260054023807d00c22dfa035ce451651018600783810cf6005426784e1045a1804750870502821f6c5f7882e8027003c023801301aa01ac0308047002a03547e78373095a01ec21a82330212025c05190950dda1f5c03b83451982078a03bd01909621b32035c013001e011c06a80a7095a01ec21a8109012e42543768e471c7605042fe882e8027003c009806b002a011c14f83e7099e12b400580e107c601dc214875b0ebe1e743d9876b01a241a423c825481a30f9c1b9834f0c561204068849d08da0b9c28d84f881a301ec21880b107ce0dcc4668b3d04ea11b417385c10b9a15b42bc8c031ef6157424583b50c36097401240898b7e41a456c4077899e) (ReplayFast.packedGroup 6 0x13ac59d868900b501ae02884ad0096004400c800b043a0104023804300d61b043ed8e5d212a025c72d8e8280d70044021847d0032002c10e801300820e440238365128a250c32985e518f231cc32c8d8707522282028c0110032010c005802b001e1384028865b0d5a11f403d870116f901460088019001600ac5bf8051095a012c0088019001608740208391008e059402184cb0056003c27084eb0fea138c3bd877d0fae397436088cf1b9e0664091831f08fa01c424b80dd1666165430085e504ee1924639858b05a5014600880190016004c01589488097004402180190026002c015800f09c2012c32d86ad08fa04343808bd48097003c5eb804b095a004402184cb00260064005802b001e1384275812d173e21ac318404b80220064005802b0285011e1b287531226150c27440418022004c00c800b00563b3200dc653037a0102008c013008e014400880430996012c04c841900362c22023c011164201440238043088e004423e8896808f004402580991642010c2658047095a014400881a50ec6138c3bd87d700d61b0457b4099802224e2035c043008e002c0358c55002226aa035c3690fae004438290c1074218040a88b0480a300440e1404b8022003c59140118026004200dc4c1095a0262008c0110016011c02184cb08f212b4025806b00360d840c48051148639c43ed877d0d82138c2118055015d01464f9800b070a12b472280cd0dda2d3c3c6809702dd006e008801b009601ac02880ab008611e400580ad007e0e8405480af967a31544ec40ad815201ea055c04300162dfc01f83a113e631545a74051808611e4023800b015606240568a4301520142056c4ad08f2256c48780cd02522252055c0ab0152255a055c0470086002c4ad810f117a22542c2857f016602ac057406b809612b402184cb008e0044005806b015a02fc1b08a431ce206243be80d109c502fe02580ad101a12b402180470016037c01f83a11676315408140ad8022012c0358047001602b45218189121502b6008804b00d6010c265800b09c2074465e810680d725ac4068b9c809701ac025810d015313042568043099602661d981af00a901ae008800f17ad012e1aa84ad0086132c008800f00d602b40258b9e80d7003c5d28973035a0c6a00dc01b0022002c023804306c2132c23e84ad00d602fc04c80a902721bb4066818913ed0266005804706c201ac021847d0996035c52180e503120262072c0430312044a06bc5c3101a25ba05fc04308f211f4023800b00222ecc5218189017d01ae021847d095a132c023800b001e2ea40358bd9015301547388423215d006e021847d099612b400880d707ce03945be8bd301520dd4211801a81af12b40c28b7d00d60dd41398bd280d7003c4b8811b17b10046009801106c6002c1c2905d01ae010c23e80110016011c00780e5095a01ac2c38e8b0312025c3c686ed0fae03340ab406b8022010c23e80470016039410e8385031201aa06bc04308fa00440058047043a0e140de90070312039403584070222359c2ed85ed03b20634276406b90d208ac486880d13a5004600980e7002201ac023804308fa11e401f80d7167a41ac083880d1675041e01f894081af00fc5a6406b820e0044073800b008e010c03d84c30bc641ac03581b9023e05fa035c14d101a01ac06b414d927a391448340e78026039a094c6ed0299039e0238369025206ac0aa800b008e010c23c89570742315407341ab808e0da403d815589863b842f185e10afa186c10541298086011c16884c306d2003c2708224820f010c23e80470432069408340118026010c0aa847d08f2004423c847d02aa002c02380e5035606e408f81290986178c0bfcd8708cd04a60078bb081cb003c5ea4011899604a4023801120d605fc0724011801e00445b4415582aa002c62a81ab801e27d20aac4cf008e010c23c815502ff0e840564155801e03940d28b688253003c5c283a112e104461b1800f008e087438884070b0e338c198859b0b4e17ea081c0d106ea002c038859505161aac4c040d7801e26f485b8ed50acd00561458a3c8023132c007834b01ae2d42005c111002a05540948011001603840a381b102fe00fc0818ac482ff002c566412981c204a4005884c82ab002c009892e8087004c094401583de002e08880430506010c0bf8011002a06c40aa81bf07ce12ac07080470356002c26688b7036e116a0dfc04301c21fa20dbc35706fe1dec3be87d70f9a1a0c0f1868082ff0a0c0bf80e1008e06ac3e08b7f034b003c27081dc82ff0a0c0aac015002206c406fc80d16b1010e06f80428207419c0aa813301b217f43f940df802206c432d801506fe004c02381ab099a003c27089490d5a00fc4a0906102aa1a040818824808700540098047035611f400881b1129225ac4b4803f1282419c06c847912ae178c09985fd02fe19f4021845e802b00440c480df002206c400a814306e20a0c00980470356132c255865b054e003c0db87fe8287003c5c0411b801e004c32d8117099612ac0258ba281cb003c00980e5129d005606f8047002606ac0a1811b0506003c4b9906b0029046e08d81aa828700440a18189008e003c27081dd170d050e0888013008e06ac007814281bf037c141812d802602b208dc283001e11e44ae41118312004206fc00f0026)) (q (ReplayFast.packedGroup 6 0xa6c03682990a05006638187db0df63fa40e3825f00320572016c0ff06ca035417487dd046600b43bf4009810e08640728187047a04a407380b109720d3c07f818f0066048c004860f02e2025c13f81490309002607f8365031e02c4019812300f2326425c82a701c200242b6801104a203541a288ca80131354327834f05ce0ac43e5849d0062391c0ce8008816302c407fc18f007d02c605380b1020603540c780ff020b05240824103886204240af806d0242122c1e38c8681ff04dc098821e80f30a7464e405780f2076a019c0d1010e375c63b80571cba17042b681d50e7e145484780ff020a0c9401940ff81fe02fc174877f030a0c340a640ff8c4a0c4c0a68899030903de1d6820a81cb063c02340d1810e086205fc0bf021e26aa05fc0e502222c0c083810316262c7c34c8b231c8a2bdc05f8b0d01a224e407b828305123fa455f8a6b0b2a1aac07f40bf817e041e58980d112720444581837304922c8c125900f13fe211c0608af7020e2afc43280fe8497044458180d112721bec72e8cdf16121464072424989a6034449c81111606039426c82490df6397466f8b09049612f4273424b8df6397466f8b09085e0392124c0d1127231f445d400b8016311a123c00b062d04160058104810f002c043424580161e82121c00b07ed08f6005905283ab002c0ea423580162e22119c00b18b908c600586e0845b002c74a422b801623b2114c00b127d089e005892c844b002c574421b8016239a10cc00b179108460058bcc8417002c5cc42098016251a103c00b08550816005848483e3002c59741ef80162d220f1c00b1695077600589d683a7002c5b041d1801627820e1c00b16d506fe0058bb68373002c5dd41b7801626ca0dac00b138506c600589ea835f002c45a41ad80162dda0d5c00b123d06a60058aa8834b002c525418d801629320c2c00b148d0606005891682ff002c213416f801625920b2c00b12cd05760058adc82af002c565415580162b9a0a8c00b1729053e0058baa829b002c5a2414380162f1a09cc00b13d904b60058b7a8257002c4f7412980162f2a08fc00b17a1046e0058bce8227002c57541118016064c58c40bf81a2002c2238b19111624e408789ab002e134c0888b0302060dcc1a78b1f0d3e1a6459080bf164612e4305849d182a1834304846d0abe3fa2088c00b09a62c6444586a30d3a1a945908b23163e0d7425c83810c063ebc1e787db0fbe397437f8764821f002c0c58b18820703440058b031632040c591869512720a24535828b1432043c0868283157d043e5818af701c62c4a086c05d03023f9473b4107851229aa081c235160624e41418289157e29ac47480ff8516286207bcb03127212cc60a40a3827617c423340738c921aa202ec05d10ca3c9c131405d8d56028c0ec81b500ba324c29380730421028e43280a3047e076410680df811603dc82d40b986ea1e42051c6ab10ca076410e80d501162e5c790905b0f0e06d4649852704210276005819116f1026e25f869f09cd01861c98d22807f002c5ba8033801606440438bc9001600fc0c880870136061c5db8b1913d223345a2861d0066136c50483370b461ea43248f4b0e3e15540824033801600cc58c403f801606440438bc90016064458c800b0322003c019d0691755003e0058191010e2f240058191001e1be45ca400f801606440438bc900162f2c00581870066414c25b834f0172039401f82f507e20e6412c82af0e7e170405185cb131e003c54f403f8016061c829834f007e27a4523809d15c900fe0c3800b0256094c46180610e7900ce0058bcb001600cc06f8bb7001600fc5a240338016414c07280e7176e002c830807909a23f6c300815d00662b92073c00b13d100ce268834f04ea183c461846d1bae1cf4157803281bf002c58889a91c8a2bd205fc34f13562c8425c849d0201026e00580df0016026c0c8808716222eec18a80be8137026c0c881870016021c07280e70206002c60288c481cf002c04380e501ce0c5408389ed0016134c1b98087069a423c07f873d0282391c4ff80c11d1a0a14525410780160c5473187d50d8e423c4f4410393da0fcc5a440e78016021c073827b15d1039e0058c47118903960058b188137002c04d80df83222f1a05fce630faa1b1c847818713c1026e00580bf013606445e4409b81a2026c0c8818700160c5473187d50d8e423c4c789ef118a3f3c62340d7920a0332068c00b03222c62066c37309720d3c84780ff04121cf204dc00b017e064404d8bc700160dd41fc88c51775026e00583751622221c58d8b1d0c0613447d781d30fb61f7c72e86ff01360d7425c83750eca0f3a05fc00b0322021a057c0af0b2638343198e2a815f170431685930c72383a056ce8d0f4502ae0358b7c815320d407680f51a7502660058937128e0c544b2406f801601ba03dc00b186901c6005888880d70a24558405b89ae128a007c00b14ea28140078aae80a30dd47d7404b80162f7a023c00b16e9010e005814e8083002c40f402b8016258a00cc00b15d64304573401380162a52008c00b15c9003e18481728017004400c800b00820d94025805106ea003c73887db112606a2007c04b00a20dd402184ad00d6003c36086110fb619c424b400f809601ac0088019001608740098041008e00ac00784e1169e) (ReplayFast.packedGroup 6 0x860c8847b029d00361ba8cd6800b0014485818b005500160158193001a2524010896d000a25a41fc895e800b00ac034896b0d3e00844b68949001a00144a0830702e6257a002c06912d600844b68949001a00cc4ab80050f3e120c19583291242254c436828503ee1bb448c892f1c8e17d43654033805601a44b584bf004225b40068ef50dda391c81781c70282030435f80ad219100864af802b12920dcc006802112d2231418a83f308f625ac4a089570d2a14a449087a305821c3c4a940218056136400683db0d32250419e90730c02255c3468061065224bc00280210c9e25aa006c033001a25b4036896900ae246418c80bd0c06257a02bc079124202fc006896d00da25a42e389410532015c4b5834f014a1dbc07d892f0be2048c3078d6912ad01e6006896d00da25a42e38941017e0a1448c80a504f624ba006c02b0326252400680bf00f201b44b485f112ae11ec4af4079806600ac05f8079001b00344b54079897e28d2036c0bf00563f8c02b896a80d300344a44057801a00ce4a48193005500360198373072e003432d802b20d223144ab896900da25b426c8f891282233408b403389720d7405f80331cba1f341778dd708da198404b8237024617042b689211efa2fac303892e806702fc1b983970cb600ac37d873f0066423c4ab805702f605f40a080c100d225b46f883db12d20c6472c8919024603ec05640698df60dcc32d873f00ae05ec0a087db072e01e40c1868100d224bc3008f7f128100ce32d803300af134c08b403386e605ec0a0802b0976111c05f800d09720d7424e813b08da00cc0b185c103ca139a006c4b906ba00ac006896d0d321a744b4894904f202fc04486fb0e7e376c8478941063224644af84d3032e1e8c02b80fb0276255a044c02b001a25b434c896909721a744a48279017e0d7472e87cd05de198411b8cb11241003632d802b001a1a9403cc06d12ae41a405f894900f2248486487a30c8202944a0407986ca01e441d87dd0e7a203c49740798702135465887db0df6060c340902f125e0b8c1a2894080db252425c895f1c8a250403680bf00f21bb439e87cb217e37a48474079901e3e94497406d92be39144a08299047234ac0a2872f014a1e8a006c67b12d612e41ae86a912d200344ab895f0a1a236472285c10222229c4a0400d86ba41a47c380bf0f961f343eb800d1f7a250202bd069017e00ac34c869d12d2252472c8373120a048c18c830f123203ec4a0404b8096011c10c86a10285012e0258b7d0d3e2dfa025c6a50d462f4a020c19316b100ce25c844709261324233849d1fb900b60d4802d03162642016c02d15062a840d48191124201040198a7680830d3c0d488470df639740cc8a8f1c8a211455a403392422a0c1b981a907b62ad40198ab31fc61a7c05f828b140e010437d8e5d1dea008c54b8483151d010626989ff201e05ec0608f4914c100ce4908a8309720a0c60a8a61024e0a2c503402d832606a2014c8bd0889006621784bd09ee0bb2009c0290ed20d0419780010ada1b42005c00b008600aa005c0470026002c04c824700e20a0c00c81c50095004e11a8041046a00b401982348017004c11a800b0067010c0b7400b8016004c11a802d861e010c11440138026090c04c401982aa0c540cf40138086002c0b7831903020a6407e8195071a327c113827b03560d940d9876f195a3d342e0853f024631dc0b2400b84860822004c0ff030e063c05880091f9e002c00c81230112004c073802d006606fa016c02d02a100ce423814c805b1bec72e86e9012e0412009c1b503e2070c00988788033011c01980e68017061c0048fcf00ae002c07f8365031e02c4043834f00321f4c3ea86c50d8e0e64016812300da3d340e0809c80db3f3c07f852d046500b66eb80f68033061c0048fcf00ae002c07f802d003201b423685c1014101b603c808703710066016805700123f3c07f818f014e021c14983330536218403686010032084411281ef0e920c3c39e87291f4641e40e781a48033002407f802d00ae0d3c0c38fcf001611b408085c10ada0c941198019073101e6016818700123f3c02b800b01fe029c043807908da17046398cc501430d3c1b287030e7e1dbc119839880f304e410880e303dd00b602b834f030e002407f8365031e02c4053808705320e3c430861f00f2082c108809d027200b425b8f8305fa1cfa04ec6b107a901e61b2846d020217042b682cf04421a2a02bc0091f9e03fc1b28187031e021c0da809d035a055c1be80130df601e40e184d302f60504846805704ea3e1423688ab03a501e60c780ff00261bec0c381b503e2211c0e14013810e32c404e400981fe0d941538187031e021c0048013035e06d404e812d035a12e41ae84d500f207c437986050fb61f7c1e78e5d0f9a1bfc7c2826e80f30e0414c87030fb63ebc0e14013801203fc0c380b1014e021c1a78013045604e4105811f042212dc2e381ef005a1cf439f8e470fae330472e81c7044a05c41d680c90142032a016c29906ca021c80b831901aa0692009c18701fe002411e8365002606c40958079036e0a6438187db1f5e0742009c0ff00120d94053802d0026044c08d807903c60a6413f818d01ab06cc09e40798e920066658873e8027002407f802d06ca006414c80790466004c05e4079814e))) (q (q (ReplayFast.packedGroup 6 0x24c017848b0926209c2bf87ef0482161c3c785b50b7a0d1c324841f1ab6099c0058e9f00420c2c03940698dd60f1c1e18115003a01a4017c02b0011009e070804f0dd614e4003802701160074017840318022294034c443083e1d3a017c0e11e41009e003804f0dd60f1c03480e1005e0ecc0b1802708ae1174047806f094500be0038539009e0f1c03480e11c62100c1fe807b1c6200bc02786eb078e01a403c85210f16025c0b18123058e0b941658043093602340c581930f861adc070859504d23a7c4818f09150e07ec7a7816a80f707343dd823f0476058c385813f1ab62c3c7ab4079825e40045f3406d8d6e0022034c02f009e1bac00383c7078602a40f0852100d203a407a8d990c76056c6c4806d088e11447188d9b08060ff4038406d80f63662034c02f009e1bac0038539078e0f0c05481e10a4201b4419863b02b601a403c83c1088e01ee2a7820480f30f0c1d9840307fa15443cb876b040a11446b180718cd201be26b800880db00bc02783c7078602a40f0852101da34fc31d85510f2a1e5c3ae876b040a111c71883e702fd016e02d8bf880d3350c0768d3680cb0a2c1408acc80c312fc004405b81ea03bc6c0405783260022023c03f000901060c58008807f064400440338fae43040a3402390723f644ff40218916079a008c21d0a01003e45e856d00021dd2004c009001e0534010804706de0044070802300e2002c32d8c19001a00cc144822c8067008400880e10012008c0388043008e002c05f800f029a0dbc60c800d02860afc0a7807b051224540d4850f080d008e021802301ce01bc3498219001e0534023836f017e0a541838e7b1832053c0cd800c80470384007814d008e010c05f83071096051a008c005030e008c01080e7006602fc0688047002200fc0c2828503520d943ee403f8022039c019803f017d00460108011008d008e01080e7006602fc023800f029a0c340c2803f0023004413d8022807f0344007814d05d206a40328e47108e06fa019c021008e003c0a680d1012a008a010c0210012144c10c84b906ba193c007814d00de1a6c0a18043017e0a5473185c90fa21f4c3ea87270d8a0af40d3818901ce0de47f882ef0e7206a404b821705f10026007814d025206fc00480050d821f843638033001e053402380430c4a02fa019c129037e0624007814d1c8a039a004c18f001204a40df84d1001e053430880471fb603443eb80650351008e00481a88043063c002400f804600840ca8023001e00fa011c18f000a01bc01080e70066050c01180c7008204a41e78603002d010600280230066050c037802101ce003c05f86970432398c3e58e4718de06fa011c033028601bc00780bf0022010409486970432398c2e487d318ce1b140d4802305de003404b808080830044019802101ce003c05f867b1f4a3fb412286ed030a008c0068287035208746b3403380de0e5c01080e7001e02fc10d862b0d36012c09484b9006600447d28a430dda3fc40d44033a01e031c13e86e70df63e743e685970b320404236851b05ba1714041402198aa061c002801103120a0c023400f808600140c780470532003c0738373008200cc010812909aa40bc0e387050d0605043008f7f04be0042007c043001d00ce021800501a21f6c3eb80328083010c002804101a100860218005031e011c0688299030e039c0df837300420fec0a0883900831bec72380338e0601941b281a88043010c00280d10972061c07381bf09a6063c023837306a2021c15381430d62008422380cd093a0c6423681850b8234a40dd83d4806307d40fc8e02805712f41ee805a804f416c085401b8b022012007c18b030e00aa004c191001100360a880890322001401380bf16b22e3c006800f00622cea007c151000a2e3c0068b5900ae054401380bf001e0c3451c836f1fc62e7425c834f108e134c0a586fb218a39743e681231fe20bbc547809703660ea41d8824e801b2d645cd800d173e006c0308151004e02fc0c5838f13a2034c1b984d301ae2e7200dc00d173e054401380bf061e0c6459d8a39071e034c1448283151e0174569400d804e02fc1a784d10c060034187831905120a0c59d8a39151e2b4c00d805c804f0a9c013804102a1009e05f8151032205440028b8f00d2062c4e8837300f22e6c00783131472009c5c58ef50dda391c63789ff15a60304432806c804f1d140a88027006501e65c78151031627441b9800507f223141418b9f173a21745694069872e2cec183800f00c100ce144800f151e0c4c02e8a3880630a0c1448ad3068a2a3a007c08916b205440078b9d0322001434f84bf05121afc54740278d3e1e7c036400f82a2064c01980bf02a22d6400783db167601a403c8b8a801f2d645cf8033017e0dd41ab83990e7e1f343998b8b0e7a391c32788c702a212e405c83f104b2009c0188125055e2e3c0078721031613440028085045e158c4e88c7d018500ce044803316b102260c9815080f305440e5820f173a17047db8a8f05120222019c1511fc62e74019800505120a0c5478ad306ca062c3ee89d080d32d64034815100f202260c8800480d30dbc1a78b8f00d21f2203cc307061a02fc51c813b0bd60ea4036c289151d01a67238151108e015a030cb3b173600cc0a8805716b2038c0a3405783162742019c19102a1) (ReplayFast.packedGroup 6 0x22409a86ab073500e64408162806f00fc67f4025944e0154512401d803a0662002c03f006e0012010c657004900761a7801c801300fc03f8009008600ec01e84750796293c020806f0136260407b814b01f2288a004c043007600f42398471079600841e383cd03c2058407080410012025c2fc84a50092389468c8e1d1b6600e4227807900ca0fa4392805917610126024823104023812024c2011b61010e01d803d08ea18ac02180490c6a18ec0048e191c2e17e42cd40498c560f3471780091c2217e431c859b1c59010e01e847b079600841e3816100fe038451e403d80ae051a01dc03b010a371201dc03d1b8200ec6e3803d1b8202f41e38d4501a238c46dd81fd0086372c5f38d7501e20242021c0bd007a37041e3803f1a8a108c006800507ea03ac6ba804d1b1500f602183cd0079010e05e8dc7007e00f40218d75000a03b406f8d8a808703cc79e403d807e351407a80048077108c03780a307a614ac05b8d45009235d40788046806f2ad41448b80806300fc3d1401d86ba2dfa004c03f00ae010a003c009078a0f1c0038c3a8013001c0f0801d0c5e078400e8007079a024a003c007078a07840038f5d03b60e2c056806f0016039c6f585270132019c01780a30802156c1ef809b0c86002428380cf016616aa004ca21083e2022003c1e1000e3d740ed838b015a0f74037800b07ce080c1e380e71bd6019c01e803f02c2057c00480a3010201f41708053006203ec01d81f90e9a36bc6de80371c1903ee6ec8ddd1b5218d4118405383ea08046f28db91b5a014c6f94007800e0076073851d011d0026005901308be068421f84930f8e00742978009052e139203ec07d06020f7c36a833f1c9503de02b800513022944529860b145903be02b80e9807e051a02cc7db0df60162073c00b015a3c3a018c0311ba903961b98cdf18321bb45ea902b16990236109800704290026046800881c33b9400440dd91660022010c0210011006600c80088137026c00440db90a6002206cc85d0011035e27d800881ab126c00440d3905a0022068c589001103361ed800881971f1400440c98f9e0022061c1ed001102f628c800881730bb400440b79e56002205ac695001102c63518008815b10bc00440a78d3e0022052c6990011028e27380088143002421784bd0b021b7204ec3311121026629387f6812f185c0044093816e07fc1bd40918ec2081a046c09301163a72043c51f1de10216219800880f705a40b3801c80eb01ec002405f989e423a02dc8d51fe1013e432821d0b0e0da40de8786804f03a40768d648023013c013801100f5009e048808d0012021426b809b00be036c02d86010082038403a807b028e0224043821d09a60a2c5988b7f06f2211c0a582eb09721bec05f8e5d0f9a3314013409181c2051c0428f5d0082021c04881ea811b189c02d405f808203840a3807b009e3f44043828b00f6013c0448b3120323f442ca87311701016e00480990866016c070815f1eba02440f581470082021a02dc00909ae10cc02d809b013203840a38041009e022404b808701820a2c80c8b810c8a2cc202dc0090866023402f83cd013a03b46cf805a813b364c02d409988d2013a046c0e1028e02640608041009e022402d8e9b08d20104046828b1701026600484d7086603840a380c101360024219804f08d2025e0208089010e0a2c5988b8116fe052c0bb86110df613fc6e140918846017c02780dd0112013c03d821d0a020384048409582b2058a048c147010e0a2c20a8b3081131b644e2405f815202240278f5d00f60874136839300be025c02081e901220232044c04f1eba01ec10e826d072609c42ca805f012e010407680a903d6025404889c7011217fc51940979a7203b46a9409583d20b7c5114091809e3d7403d821d04da0e4c020805f01c202a40a380911a7207a404340918082013c7ae807b043a09b41c9800901da07ac048405f9eba017c05481ff00ae013c03d821d00120104074826d07260234048c07b01c21e6c0438116811f10dc004408580ae013c20b8084811b02244bc8a1f146639fc517408994a6288c4c085c7149d021e5298a231c8a2602042cf5d07c1020e04186330c5a3652041cda50c72365a040c223043a02d2027c0e1102a013a03dc1a305160a1c5414015802a2d8a03cc2051d0a0eaa039ccb10fb50196032890912f601cc14589be80e7064c0ee40658322077202dca4f00ae0a2c5be404f945a010e0328004806b136c3ba402b8986028a013c3650499001e0038046804b110c017400b897a0022003c007009e1bac1e18539078e009c08a800b078200d4015804f001614e41e080070dd60f1c1e18027022a010c74f81331e3610fc22b8025083e058c60e824105e1010e375826b09fa00d645284bb001100ae0058539009e0f0400386eb078e0f0c01381150a421cb480080431e56135c2738193005609ac845813b09fa119a015c02b1d3e077c01a8e23083e3b14354402b84ce0bdc74f400b800e013c375800b0e5a010c01583c700b601a608e811880b7013c1e383c3004e045400e80d90a72013c37583c70786009c08a801d0122209c005872d00863cac26b83b30326016c3e182671081016e24c800702c611140ac86690a121024802400b800e013c3758539078e0f0c013805b022a038429080690122)) (q (ReplayFast.packedGroup 6 0x15ec2b680a107ba02140618061001e001c036855b052e005400b85a70002019200bc09f0022189c04d8633004d005604f8011002a189c04140158022169c0328c3f0c72315a003c01101de001c0608e9b14a6155c0108263076e339c047812f008a00540ec820c802b05d404a400f8012002c0508085001e01b400d802104c60edc1eb400f8e3a008404283d7083e0edc202840a8017004404f8175017a002405080850186194c00c805b01ce01b400f802f076e0f147768029015d002604f80570012007405e86a90016006403685a90061002e04f80090ada015c00e80bd0d52000401f809f009a10ec042808909a63cd41ee800b02ea01fc1eb8a2100da00f4060808b0b3e11a402e80390c02050423b86c302f10026008809f00ae02242698009112a034400b86a88013022402b8a87001e02e4011800d00861bb472380b900ae002400a40238022027c35484d3002f005407180171c8e00dc018803f032e29da00ac00d16fe01d4037400f813e14142c780bd011e1aa41db83c700f6013403484448007015c0078003002a008c0068b7f159a018c3768e4700b20222011c011001e000c00a817516fe003403380630caa1bb437b8e470faa398c05f80890efe01da001c061002a02140618097016200345c0801100c2025c0588085018603bc0128b6309a6008c25b86510066180c74d90c10dda00b43ed878d02da048c04f8369005610ec21f87250c421c8c00180d507d60fbc22a8e1a8057027c058802b01ba2ae430a8798804b11ec0084015802a009403080b5012d00960448015004a0dcc4ff80c11fa200440128847072e012c25c8279013a026418280be801302141b9808909a627f441c80c10282002404940259c8e005a00ac011002a005c3eb802521820222012c011004a00545d8847b0111009604f8397002a1aa406840178dda01f400640158022194c00a830f062a003403e86ed017e1f5c00b90c101dd005e03c877f16a100561b980810019003e05e8057013e004402386a9004a005c007801301c611ec00a8ad900a62cf2012c035212222f2007c025001e004423d8b66804b00442698007015a0f9c065874308f6391c0128087108e2b2473a8b2a808f027c1ee8049016a028c02380550182027c023801700e20044269801300be0c540718b51017e1dfc5784071802211ec5b44055813e002c2c3891b01ce0edc1ee80490142101c1b4806d00520f1c7b3807b0f760154038813102c5028e008809f07ba001c005867b0d52161c1b4840701ce246c29a80b310fe005c74d80c1005a01b40148f6708f61eec02a82b31419027e3158010813b2b140098b30802301040084075801a054c54140478caa194c354403b8076011a01fc03f00e9009e0138046802b00540234033807e00ca037c1c9008d003e037800e803300fc00c409b8152011a04cc815008d024e062804681230a2c023408d8736011a00bc03f002d022601f8116810f31f402340819832011a03eccdf008d01ae69a804680cb01bc3c74063866a011a02ec06f0941016e01f840e80b331bc02340438332011a01ec03f00de075a01bc289008d00b606380468047027c023401d807e02ea009c283008d004600e8013010a00fc0238043072e004405280cd01ae02f40a3800d19be0a0c37684f515890046037809b008600b40118011001a001c52980db14a1004601b8047072e00447d286b4806f011c1458a52805b010c025803d005a01e4023800d09aa0a0c01b887503e6072430586f70ade15cc2a087d50b3a16bc236404b87a2011a01ec0db00f1008e03780470136010c0258023007a036c1448ab4807b011c1448ab2804701bc01f83970136010c0118bd711d200f45a740238096010c06d8022807b39140a34023807e0dcc1cb803d00b22d44011814680b300fc1cb8847028d012e03780470136010c1b9800d005a087402e804b00b22d4460c81c9060e15b435e80be80b301bc04d805d001a011c26a821d04a6337c04f81c900c6182c01b86ed0ada15bc2b9889f0a8240fc2ce83290b5a0272025c04717ae23045a7402d808e0a240164043808e0e5c04480850ab201fc04683d6806f0dd434187db20c232c405f4013808e00744f8801317aa0a0c57680370086003414580e511d2293a021cbd5072e001c05e80c9149e1aa439e88e906d2161c5a687790c4a010a01bc06b008d004e023801d072e02ac01f801d072e004c01b8bd28027011c00e8397002600343fd828b039216a4527856d0d560192009c047007e01bc1cb800b015a001c1ee80bd149e0164141868715da1aac00984a0803b015c01f804716fa2714025800d096e01f45c080cd01ae051c5988acd09a6211c02d86fb150639741a4801c80fb19ec0338061014e025a025c9c500162df405680bd01a6012c06d8b8080cf011c5bf8b8100ce271203cc6d3008d019e373804703920cd445b8b81138a15bc2b986ed0dee13541c087d70faa1a0c340866b08d90196023803f19be397439f87fb015627c45a6821d01ca18947e88c63017d0166023865b0d5211a43fd403781b2200a014c06f015a0f7400584e5010e1c7200fc06f007e02b41ee80b9005e039c0eb80371ece007c014405580c218fa029c0b50219013600587a68043059c01040498b0e21fa021c1b3017d00f6723873d0df616ec6fa80be8077) (q (ReplayFast.packedGroup 3 0x15c008800101d2000c00280ad018627cc3a1847b13b100160008003001a01f472e86f70e7e1f5400289b5002602444ce89810b520364355846a800b1d24008400380ae03a400880010006000402b89c5000a004400080070b2a002439e87d700a2278a004c01100ae00043a4803b1369001e0088001000e02440048037000a394433f87db1cba26044c880bf0e920d3c0218073011a26d4006804f13e5001e003800986ea0012003c0010e7a1f5c33f89f4800b00044fa40038c0627d2000c0030012000402b801d010a030c0038005002203a40358e9a8003015c000800780fe00fa000c031013e02f4004800b0cca) (ReplayFast.packedGroup 0 0x1040008057138a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31957 : (runProg 6 (evenMask 217) (s31957,get4 s31957 0) p31957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h56 h64 h76 h80 h92 h99 h100 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u107 := (R u103 (R u100 (R u99 Z1796 99) 100) 103)
  have u115 := (R u103 (R u100 (R u99 Z1797 99) 100) 103)
  have u67 := (R u103 (R u100 (R u99 Z1798 99) 100) 103)
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s31957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4042,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1007 24),Z5318,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1966,Z6014,Z1966,Z1966⟩,⟨Z2999,Z7630,Z2999,Z2999⟩⟩,⟨⟨Z194,Z4422,Z194,Z194⟩,⟨(R u24 Z1207 24),Z5459,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z6264,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z388 80),Z4730,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1409 u92 92),Z5603,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2505 49),Z6612,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3467⟩,⟨⟨(R u80 Z757 80),(R (R Z5204 u56 56) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1569 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2777,(R Z6984 u92 92),Z2777,Z2777⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4239 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z5358,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2027 103),Z6070,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z3046 u107 107) u115 115),Z7805,(R (R Z3046 u107 107) u115 115),(R (R Z3046 u107 107) u115 115)⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4498 u56 56) u120 120),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1293 93),(R (R (R Z5495 u56 56) u107 107) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2326 109),Z6392,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3303⟩,⟨⟨Z455,(R (R Z4809 u56 56) u120 120),Z455,Z455⟩,⟨(R u29 Z1469 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2530 49),Z6682,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3555⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5234,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5814,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2812 u39 39) u56 56),Z7165,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4310,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,Z5402,Z1139,Z1139⟩,⟨(R u109 Z2116 109),(R Z6128 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3083⟩,⟨⟨Z300,Z4594,Z300,Z300⟩,⟨Z1341,Z5525,Z1341,Z1341⟩,⟨(R u109 Z2360 109),Z6442,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3328⟩,⟨⟨Z512,(R (R Z4845 u56 56) u120 120),Z512,Z512⟩,⟨(R u93 Z1496 93),(R Z5693 u107 107),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2586 49),(R Z6747 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3616⟩,⟨⟨Z927,(R Z5262 u107 107),Z927,Z927⟩,⟨(R Z1763 u97 97),(R (R (R Z5858 u56 56) u107 107) u120 120),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2946,(R Z7361 u64 64),Z2946,Z2946⟩,Z3856⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4366,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1164,(R (R Z5427 u56 56) u120 120),Z1164,Z1164⟩,⟨Z2182,Z6182,Z2182,Z2182⟩,(R Z3182 u64 64)⟩,⟨⟨Z353,(R Z4683 u107 107),Z353,Z353⟩,⟨Z1369,(R Z5574 u107 107),Z1369,Z1369⟩,⟨Z2435,Z6540,Z2435,Z2435⟩,Z3417⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4891 u107 107),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1528 93),Z5733,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2687 49),Z6857,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3696⟩,⟨⟨Z989,(R Z5298 u107 107),Z989,Z989⟩,⟨(R u109 Z1906 109),Z5962,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2983,(R (R Z7521 u64 64) u92 92),Z2983,Z2983⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4190,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1019,Z5324,Z1019,Z1019⟩,⟨Z1971,(R Z6026 u64 64),Z1971,Z1971⟩,⟨Z3011,(R Z7709 u92 92),Z3011,Z3011⟩⟩,⟨⟨(R u1 Z207 1),Z4450,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1215 24),Z5463,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2313 109),(R Z6360 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3243⟩,⟨⟨(R Z402 u88 88),Z4777,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1415,(R (R Z5621 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u113 Z2515 113),Z6624,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3495⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5208,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1583 93),Z5797,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2781 u120 120),Z7045,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4250,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1096 24),(R Z5367 u107 107),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R (R Z2053 u36 36) u39 39) u56 56),Z6084,(R (R (R Z2053 u36 36) u39 39) u56 56),(R (R (R Z2053 u36 36) u39 39) u56 56)⟩,⟨(R (R Z3051 u107 107) u115 115),Z7835,(R (R Z3051 u107 107) u115 115),(R (R Z3051 u107 107) u115 115)⟩⟩,⟨⟨Z277,Z4507,Z277,Z277⟩,⟨Z1310,(R (R Z5499 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u45 Z2331 45),Z6410,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u14 Z476 14),Z4817,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1484 93),Z5654,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2550 113),Z6694,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩,⟨⟨Z894,Z5242,Z894,Z894⟩,⟨(R Z1733 u36 36),(R Z5842 u107 107),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u103 Z2833 103),(R Z7204 u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1143 u88 88),Z5409,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z2139 44),Z6140,(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z314,(R (R Z4607 u56 56) u120 120),Z314,Z314⟩,⟨Z1351,Z5535,Z1351,Z1351⟩,⟨Z2382,(R Z6502 u92 92),Z2382,Z2382⟩,Z3341⟩,⟨⟨Z530,(R (R Z4855 u56 56) u120 120),Z530,Z530⟩,⟨Z1500,Z5700,Z1500,Z1500⟩,⟨(R (R Z2649 u36 36) u56 56),(R Z6795 u92 92),(R (R Z2649 u36 36) u56 56),(R (R Z2649 u36 36) u56 56)⟩,Z3633⟩,⟨⟨Z932,Z5266,Z932,Z932⟩,⟨(R u100 (R u99 Z1850 99) 100),(R (R Z5864 u56 56) u120 120),(R u100 (R u99 Z1850 99) 100),(R u100 (R u99 Z1850 99) 100)⟩,⟨Z2959,Z7390,Z2959,Z2959⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4387,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1192,(R Z5437 u107 107),Z1192,Z1192⟩,⟨(R Z2186 u108 108),Z6196,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3197⟩,⟨⟨(R u24 Z359 24),(R (R Z4694 u56 56) u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1382,Z5579,Z1382,Z1382⟩,⟨(R u49 Z2490 49),Z6552,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3427⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4898 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z5737,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2714 113),Z6876,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3726⟩,⟨⟨(R u24 Z994 24),(R (R Z5303 u56 56) u120 120),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1925,Z5980,Z1925,Z1925⟩,⟨Z2987,Z7541,Z2987,Z2987⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4206,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1038 u88 88),(R (R Z5336 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1975,Z6035,Z1975,Z1975⟩,⟨Z3018,(R (R Z7722 u64 64) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z232 65),Z4463,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u24 Z1226 24) u56 56),Z5478,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R u109 Z2317 109),Z6371,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3263⟩,⟨⟨(R u1 Z420 1),Z4784,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1422,(R Z5638 u107 107),Z1422,Z1422⟩,⟨Z2522,Z6656,Z2522,Z2522⟩,Z3505⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5218 u56 56) u120 120),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1593 93),(R Z5805 u107 107),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2785,(R Z7120 u92 92),Z2785,Z2785⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4263,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1107 24),Z5371,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2060 103),Z6094,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z3061,Z7844,Z3061,Z3061⟩⟩,⟨⟨Z289,(R Z4529 u107 107),Z289,Z289⟩,⟨Z1319,(R (R Z5503 u56 56) u120 120),Z1319,Z1319⟩,⟨(R u45 Z2335 45),Z6426,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u76 Z488 76),Z4823,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1488 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2554 113),Z6713,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3586⟩,⟨⟨Z908,Z5247,Z908,Z908⟩,⟨Z1737,(R (R Z5849 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2901 49),(R (R Z7247 u64 64) u92 92),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3842⟩⟩,⟨⟨⟨Z87,(R Z4347 u107 107),Z87,Z87⟩,⟨(R Z1147 u88 88),(R (R Z5413 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2152 44),Z6152,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u103 Z330 103),(R (R Z4657 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1356 u92 92),Z5541,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2394 45),(R Z6514 u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3355⟩,⟨⟨(R u76 Z539 76),Z4869,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1504 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2654 u36 36) u56 56),(R Z6807 u92 92),(R (R Z2654 u36 36) u56 56),(R (R Z2654 u36 36) u56 56)⟩,Z3641⟩,⟨⟨Z941,(R (R Z5281 u56 56) u120 120),Z941,Z941⟩,⟨(R u100 Z1857 100),Z5868,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2967,Z7495,Z2967,Z2967⟩,Z3876⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4401,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1197 u88 88),Z5447,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 Z2193 44),Z6212,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3205⟩,⟨⟨Z366,Z4706,Z366,Z366⟩,⟨Z1400,(R (R Z5583 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u49 Z2494 49),Z6560,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3454⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4902,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5741 u107 107),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2743,Z6909,Z2743,Z2743⟩,Z3733⟩,⟨⟨Z998,(R (R Z5307 u56 56) u120 120),Z998,Z998⟩,⟨Z1936,Z5990,Z1936,Z1936⟩,⟨Z2991,(R Z7545 u64 64),Z2991,Z2991⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4231 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R (R Z5348 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2013 103),Z6052,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z3026,(R (R Z7732 u64 64) u92 92),Z3026,Z3026⟩⟩,⟨⟨(R u14 Z249 14),Z4486,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1281 93),Z5491,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2322 109),Z6382,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3296⟩,⟨⟨(R u65 Z441 65),(R (R Z4795 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1431,(R (R Z5643 u56 56) u120 120),Z1431,Z1431⟩,⟨(R u49 Z2526 49),(R Z6671 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3545⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5224,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5809,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2805,Z7146,Z2805,Z2805⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4278,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z5386 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u100 Z2069 100),Z6114,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u44 Z3068 44)⟩,⟨⟨Z296,(R (R Z4538 u56 56) u120 120),Z296,Z296⟩,⟨Z1327,Z5510,Z1327,Z1327⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6434,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3321⟩,⟨⟨(R u76 Z500 76),(R (R Z4834 u56 56) u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1492 93),Z5675,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2558 113),Z6735,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3596⟩,⟨⟨Z923,Z5256,Z923,Z923⟩,⟨(R u100 Z1753 100),(R Z5854 u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2933 113),Z7314,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4354 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1152 24),Z5417,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2172,Z6160,Z2172,Z2172⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u103 Z341 103),Z4670,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1360,(R (R Z5568 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2411 109),(R Z6524 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3375⟩,⟨⟨(R (R Z564 u67 67) u107 107),Z4886,(R (R Z564 u67 67) u107 107),(R (R Z564 u67 67) u107 107)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5721 u56 56) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u100 Z2674 100),(R Z6831 u92 92),(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3689⟩,⟨⟨Z967,(R (R Z5294 u56 56) u120 120),Z967,Z967⟩,⟨Z1871,Z5872,Z1871,Z1871⟩,⟨Z2976,(R Z7516 u92 92),Z2976,Z2976⟩,Z3881⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4407 u56 56) u120 120),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u24 Z1202 24),Z5451,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2243 44),Z6222,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3209⟩,⟨⟨(R u80 Z381 80),(R (R Z4715 u56 56) u120 120),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1404,Z5596,Z1404,Z1404⟩,⟨(R u49 Z2499 49),(R Z6567 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3460⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5197,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),Z5745,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2757 u56 56),Z6951,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3756⟩,⟨⟨(R u24 Z1002 24),Z5311,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1943,Z6006,Z1943,Z1943⟩,⟨Z2995,(R Z7582 u92 92),Z2995,Z2995⟩,(R (R Z4034 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4043,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1008 24),Z5320,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1968,Z6016,Z1968,Z1968⟩,⟨Z3005,(R Z7691 u92 92),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z195 1),Z4435,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1209 24),(R (R Z5460 u56 56) u120 120),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),Z6272,(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 Z390 80),Z4769,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1410 u92 92),(R (R Z5604 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2507 113),Z6614,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩,⟨⟨(R u80 Z758 80),Z5205,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1580 93),Z5750,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2778,(R Z6987 u92 92),Z2778,Z2778⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4243,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),(R (R Z5359 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2030,Z6072,Z2030,Z2030⟩,⟨(R Z3047 u115 115),Z7806,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4499 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1299 93),(R Z5496 u107 107),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2328 109),Z6394,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3306⟩,⟨⟨Z459,Z4810,Z459,Z459⟩,⟨(R u29 Z1472 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2531 49),Z6684,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3559⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5235,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5815,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u103 Z2827 103),(R Z7169 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4314,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,(R Z5403 u107 107),Z1140,Z1140⟩,⟨(R u109 Z2128 109),Z6130,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3089⟩,⟨⟨Z302,Z4595,Z302,Z302⟩,⟨Z1342,(R Z5526 u107 107),Z1342,Z1342⟩,⟨(R u109 Z2361 109),(R Z6446 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3333⟩,⟨⟨Z524,Z4846,Z524,Z524⟩,⟨(R u93 Z1497 93),(R (R (R Z5694 u56 56) u107 107) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2588 49),Z6756,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3618⟩,⟨⟨Z928,Z5263,Z928,Z928⟩,⟨(R u100 (R u99 Z1845 99) 100),(R (R (R Z5859 u56 56) u107 107) u120 120),(R u100 (R u99 Z1845 99) 100),(R u100 (R u99 Z1845 99) 100)⟩,⟨Z2952,Z7375,Z2952,Z2952⟩,Z3857⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4370,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1186,Z5429,Z1186,Z1186⟩,⟨(R Z2183 u108 108),(R Z6190 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3183⟩,⟨⟨Z354,(R Z4687 u107 107),Z354,Z354⟩,⟨Z1370,(R Z5576 u107 107),Z1370,Z1370⟩,⟨(R (R Z2459 u16 16) u64 64),Z6546,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3422⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4894 u56 56) u120 120),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1530 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2688 49),Z6860,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3706⟩,⟨⟨(R u24 Z990 24),(R (R (R Z5299 u56 56) u107 107) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5974,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2984,Z7523,Z2984,Z2984⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4194,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1025,Z5325,Z1025,Z1025⟩,⟨Z1972,(R Z6027 u64 64),Z1972,Z1972⟩,⟨Z3012,(R Z7710 u92 92),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4453 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1218 24),Z5474,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 Z2314 109),Z6362,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3259⟩,⟨⟨Z406,(R (R Z4780 u56 56) u120 120),Z406,Z406⟩,⟨Z1417,Z5622,Z1417,Z1417⟩,⟨(R u113 Z2517 113),(R Z6626 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3496⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5211,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2782 u120 120),(R Z7067 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4254,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1098 24),Z5368,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R (R Z2055 u36 36) u39 39) u56 56),Z6086,(R (R (R Z2055 u36 36) u39 39) u56 56),(R (R (R Z2055 u36 36) u39 39) u56 56)⟩,⟨Z3052,Z7840,Z3052,Z3052⟩⟩,⟨⟨Z283,Z4510,Z283,Z283⟩,⟨Z1311,Z5500,Z1311,Z1311⟩,⟨(R u45 Z2332 45),Z6412,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3313⟩,⟨⟨(R u14 Z477 14),Z4819,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1485 93),Z5656,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2551 113),(R Z6698 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩,⟨⟨Z904,(R (R Z5243 u56 56) u120 120),Z904,Z904⟩,⟨(R Z1734 u36 36),(R (R Z5843 u56 56) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2835 u115 115) u120 120),Z7207,(R (R Z2835 u115 115) u120 120),(R (R Z2835 u115 115) u120 120)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4335,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),Z5410,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u44 Z2140 44),Z6146,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z317,Z4615,Z317,Z317⟩,⟨Z1353,Z5537,Z1353,Z1353⟩,⟨(R u45 Z2383 45),(R Z6504 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3351⟩,⟨⟨Z531,Z4856,Z531,Z531⟩,⟨(R u29 Z1501 29),Z5701,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2651 u36 36) u56 56),Z6798,(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩,Z3635⟩,⟨⟨Z933,Z5267,Z933,Z933⟩,⟨(R u100 (R u99 Z1851 99) 100),(R (R Z5865 u56 56) u120 120),(R u100 (R u99 Z1851 99) 100),(R u100 (R u99 Z1851 99) 100)⟩,⟨Z2962,(R Z7391 u64 64),Z2962,Z2962⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4394,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1193,(R (R Z5439 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2187,Z6202,Z2187,Z2187⟩,Z3199⟩,⟨⟨Z360,(R (R Z4695 u56 56) u120 120),Z360,Z360⟩,⟨Z1383,Z5580,Z1383,Z1383⟩,⟨(R u49 Z2491 49),Z6554,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3430⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4899 u56 56) u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1552 u78 78),(R Z5738 u107 107),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2731,(R Z6883 u64 64),Z2731,Z2731⟩,Z3729⟩,⟨⟨(R u24 Z995 24),Z5304,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1927,(R Z5986 u92 92),Z1927,Z1927⟩,⟨Z2988,Z7542,Z2988,Z2988⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4211,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5341,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1976,Z6046,Z1976,Z1976⟩,⟨Z3021,(R Z7725 u92 92),Z3021,Z3021⟩⟩,⟨⟨(R u65 Z233 65),Z4466,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5479,Z1254,Z1254⟩,⟨(R u109 Z2318 109),Z6372,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3291⟩,⟨⟨(R u1 Z421 1),Z4786,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1424,(R (R (R Z5639 u56 56) u107 107) u120 120),Z1424,Z1424⟩,⟨(R u49 Z2523 49),Z6658,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3506⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5219,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1594 93),(R Z5806 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2786 u120 120),(R Z7122 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4266,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1108 24),Z5372,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 (R u100 Z2061 100) 103),Z6096,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨(R u44 Z3062 44),Z7846,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z292,(R Z4531 u107 107),Z292,Z292⟩,⟨Z1321,(R (R Z5504 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6428,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3318⟩,⟨⟨(R u76 Z489 76),Z4824,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1489 93),Z5660,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2555 113),(R Z6720 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩,⟨⟨Z920,Z5253,Z920,Z920⟩,⟨(R u100 Z1749 100),Z5850,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2921 113),(R Z7282 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4349,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z5414 u56 56) u120 120),Z1148,Z1148⟩,⟨Z2156,Z6154,Z2156,Z2156⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z334,(R (R Z4659 u56 56) u120 120),Z334,Z334⟩,⟨(R Z1357 u92 92),(R (R Z5555 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2395 45),(R Z6516 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3357⟩,⟨⟨(R u76 Z541 76),(R (R Z4872 u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1505 29),Z5705,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u100 Z2668 100),Z6810,(R u100 Z2668 100),(R u100 Z2668 100)⟩,Z3661⟩,⟨⟨Z957,Z5282,Z957,Z957⟩,⟨(R u100 Z1860 100),(R (R Z5869 u56 56) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2970,Z7496,Z2970,Z2970⟩,Z3878⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4402,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1198 u88 88),(R Z5448 u107 107),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2196 44),Z6214,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3206⟩,⟨⟨(R u24 Z369 24),(R (R Z4710 u56 56) u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1401,Z5586,Z1401,Z1401⟩,⟨(R u49 Z2495 49),Z6562,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3455⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4903,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1556 29),(R Z5742 u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2751,Z6924,Z2751,Z2751⟩,Z3735⟩,⟨⟨Z999,(R (R Z5308 u56 56) u120 120),Z999,Z999⟩,⟨Z1937,Z5992,Z1937,Z1937⟩,⟨Z2992,Z7554,Z2992,Z2992⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4234,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1065,Z5350,Z1065,Z1065⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z6058 u92 92),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z3029,Z7746,Z3029,Z3029⟩⟩,⟨⟨(R u14 Z256 14),(R Z4491 u107 107),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1286 93),Z5492,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2323 109),Z6384,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3297⟩,⟨⟨(R u65 Z446 65),Z4799,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1437 u12 12),Z5644,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2527 49),Z6674,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3546⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5230,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1642 80),(R (R Z5811 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2808 u39 39) u56 56),Z7149,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4294,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,Z5388,Z1127,Z1127⟩,⟨Z2083,Z6118,Z2083,Z2083⟩,(R u44 Z3072 44)⟩,⟨⟨(R Z297 u78 78),(R (R Z4539 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1328,(R Z5515 u107 107),Z1328,Z1328⟩,⟨(R u109 Z2356 109),Z6436,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3323⟩,⟨⟨(R u76 Z501 76),Z4837,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1493 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2576 49),(R Z6737 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3613⟩,⟨⟨Z924,Z5257,Z924,Z924⟩,⟨Z1755,(R Z5855 u107 107),Z1755,Z1755⟩,⟨(R u113 Z2934 113),(R Z7319 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4357,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1154 24),Z5418,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2179,Z6162,Z2179,Z2179⟩,Z3158⟩,⟨⟨(R u103 Z342 103),Z4671,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1363,Z5571,Z1363,Z1363⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6530 u64 64) u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3382⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4887,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1509 29),Z5722,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2676 u115 115) u120 120),(R Z6833 u92 92),(R (R Z2676 u115 115) u120 120),(R (R Z2676 u115 115) u120 120)⟩,Z3690⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5295,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1894 u39 39),Z5954,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2978,(R Z7517 u92 92),Z2978,Z2978⟩,Z3882⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4410,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u24 Z1203 24),Z5452,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 Z2245 44),Z6224,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3211⟩,⟨⟨Z383,(R (R Z4718 u56 56) u120 120),Z383,Z383⟩,⟨Z1406,Z5597,Z1406,Z1406⟩,⟨(R u49 Z2500 49),Z6606,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3462⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5201,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),Z5746,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2768,Z6957,Z2768,Z2768⟩,Z3758⟩,⟨⟨Z1003,Z5312,Z1003,Z1003⟩,⟨Z1946,Z6008,Z1946,Z1946⟩,⟨Z2996,(R Z7583 u92 92),Z2996,Z2996⟩,(R (R Z4035 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4046,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1009,Z5322,Z1009,Z1009⟩,⟨Z1969,Z6018,Z1969,Z1969⟩,⟨Z3006,(R (R Z7696 u64 64) u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z200 1),(R Z4447 u107 107),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1212 24),Z5461,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z6350,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,Z3237⟩,⟨⟨Z392,Z4770,Z392,Z392⟩,⟨(R Z1411 u92 92),Z5605,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2508 113),Z6618,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩,⟨⟨Z776,Z5206,Z776,Z776⟩,⟨(R u93 Z1581 93),Z5751,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2779,(R Z7015 u64 64),Z2779,Z2779⟩,Z3765⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z4246,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R u93 Z1083 93),Z5364,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2045,Z6078,Z2045,Z2045⟩,⟨(R (R Z3049 u107 107) u115 115),(R Z7807 u64 64),(R (R Z3049 u107 107) u115 115),(R (R Z3049 u107 107) u115 115)⟩⟩,⟨⟨Z270,Z4503,Z270,Z270⟩,⟨Z1304,(R Z5497 u107 107),Z1304,Z1304⟩,⟨Z2329,(R Z6398 u64 64),Z2329,Z2329⟩,Z3309⟩,⟨⟨(R u14 Z465 14),Z4811,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1473 29),Z5650,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2532 49),Z6690,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3561⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5236,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5816,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2828,Z7170,Z2828,Z2828⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4318,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R (R (R Z5404 u56 56) u107 107) u120 120),Z1141,Z1141⟩,⟨(R (R Z2133 u97 97) u107 107),Z6132,(R (R Z2133 u97 97) u107 107),(R (R Z2133 u97 97) u107 107)⟩,(R Z3100 u92 92)⟩,⟨⟨Z305,(R Z4599 u107 107),Z305,Z305⟩,⟨Z1343,(R (R Z5528 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u109 Z2363 109),(R Z6494 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3337⟩,⟨⟨Z525,Z4847,Z525,Z525⟩,⟨(R u93 Z1498 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2590 49),(R Z6778 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3619⟩,⟨⟨Z930,(R (R Z5264 u56 56) u120 120),Z930,Z930⟩,⟨(R u100 (R u99 Z1847 99) 100),(R Z5861 u107 107),(R u100 (R u99 Z1847 99) 100),(R u100 (R u99 Z1847 99) 100)⟩,⟨Z2953,(R Z7376 u64 64),Z2953,Z2953⟩,Z3861⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4374,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1187,Z5430,Z1187,Z1187⟩,⟨(R Z2184 u108 108),(R Z6192 u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3195⟩,⟨⟨(R u24 Z356 24),(R Z4691 u107 107),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1376,(R (R Z5577 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u80 Z2477 80),Z6548,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3424⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4895,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z5735,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2708 113),Z6861,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3716⟩,⟨⟨Z991,(R Z5300 u107 107),Z991,Z991⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5976,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2985,Z7525,Z2985,Z2985⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4198,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5333,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1973,Z6030,Z1973,Z1973⟩,⟨Z3016,(R Z7720 u92 92),Z3016,Z3016⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4454 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1222 24),Z5476,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u109 Z2315 109),Z6364,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3260⟩,⟨⟨(R u1 Z408 1),Z4781,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1418,(R (R Z5634 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u113 Z2519 113),(R Z6627 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3498⟩,⟨⟨(R u80 Z813 80),Z5215,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1591 93),(R Z5802 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2783 u120 120),Z7087,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4258,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1099 24),(R (R Z5369 u56 56) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 (R u100 Z2057 100) 103),Z6090,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨(R u44 Z3055 44),(R Z7841 u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z285,Z4519,Z285,Z285⟩,⟨Z1316,Z5501,Z1316,Z1316⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6418,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u14 Z478 14),Z4821,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1486 93),(R Z5657 u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2552 113),(R Z6707 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3582⟩,⟨⟨Z906,Z5245,Z906,Z906⟩,⟨(R Z1735 u36 36),(R (R Z5847 u56 56) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2893,Z7209,Z2893,Z2893⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4342,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1145 u88 88),Z5411,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u44 Z2150 44),Z6148,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R Z323 u39 39),Z4618,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1354 u92 92),(R (R Z5538 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2385 45),(R Z6510 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3352⟩,⟨⟨(R Z536 u12 12),Z4857,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1502 29),(R (R Z5702 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2652 u36 36),Z6800,(R Z2652 u36 36),(R Z2652 u36 36)⟩,Z3637⟩,⟨⟨Z934,(R Z5279 u107 107),Z934,Z934⟩,⟨(R u100 (R u99 Z1854 99) 100),Z5866,(R u100 (R u99 Z1854 99) 100),(R u100 (R u99 Z1854 99) 100)⟩,⟨Z2964,(R Z7490 u92 92),Z2964,Z2964⟩,Z3874⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4397 u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1195 u88 88),Z5441,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2188 u108 108),Z6204,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3201⟩,⟨⟨(R u24 Z363 24),Z4701,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1384,(R (R Z5581 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u49 Z2492 49),Z6556,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3451⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4900 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1553,(R (R (R Z5739 u56 56) u107 107) u120 120),Z1553,Z1553⟩,⟨Z2734,Z6893,Z2734,Z2734⟩,Z3730⟩,⟨⟨(R u24 Z996 24),Z5305,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1928,(R Z5987 u92 92),Z1928,Z1928⟩,⟨Z2989,Z7543,Z2989,Z2989⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4219,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5345,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6048,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z3022,(R Z7730 u92 92),Z3022,Z3022⟩⟩,⟨⟨Z244,Z4478,Z244,Z244⟩,⟨(R u29 Z1255 29),Z5489,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2320 109),Z6378,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3293⟩,⟨⟨(R u65 Z434 65),Z4790,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1426,(R Z5640 u107 107),Z1426,Z1426⟩,⟨(R u49 Z2524 49),Z6660,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3524⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5220,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1595 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2787,(R Z7125 u92 92),Z2787,Z2787⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4269,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1110 24),Z5383,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u103 (R u100 Z2063 100) 103),(R Z6098 u64 64),(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,⟨(R u44 Z3066 44),(R Z7848 u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z294 u78 78),Z4533,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1322,(R (R Z5505 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u45 Z2337 45),Z6430,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3319⟩,⟨⟨Z495,Z4825,Z495,Z495⟩,⟨(R u93 Z1490 93),Z5661,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2556 113),Z6723,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3591⟩,⟨⟨Z921,(R (R Z5254 u56 56) u120 120),Z921,Z921⟩,⟨(R u100 Z1750 100),Z5851,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2927 113),Z7285,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4350,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1149 24),Z5415,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2170,Z6156,Z2170,Z2170⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u103 Z336 103),Z4663,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1358,Z5556,Z1358,Z1358⟩,⟨(R u45 Z2398 45),(R Z6518 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3359⟩,⟨⟨(R u76 Z544 76),Z4873,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5719 u107 107),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2669,Z6812,Z2669,Z2669⟩,Z3668⟩,⟨⟨Z959,(R Z5292 u107 107),Z959,Z959⟩,⟨(R u100 Z1863 100),(R (R Z5870 u56 56) u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2973,(R Z7512 u92 92),Z2973,Z2973⟩,Z3879⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z4405 u56 56) u120 120),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1199 u88 88),Z5449,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2199 44),Z6216,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3207⟩,⟨⟨(R u24 Z372 24),(R (R Z4711 u56 56) u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1402,Z5593,Z1402,Z1402⟩,⟨(R u49 Z2496 49),Z6564,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3456⟩,⟨⟨Z724,Z5195,Z724,Z724⟩,⟨(R u29 Z1557 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2752,(R Z6931 u64 64),Z2752,Z2752⟩,Z3739⟩,⟨⟨(R u24 Z1000 24),(R (R Z5309 u56 56) u120 120),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1940,Z5998,Z1940,Z1940⟩,⟨Z2993,Z7559,Z2993,Z2993⟩,(R Z4027 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4237 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),Z5351,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6062,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z3032,(R Z7758 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u14 Z261 14),Z4494,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1287 93),Z5493,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2324 109),Z6386,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3300⟩,⟨⟨(R u65 Z447 65),Z4804,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1438 u12 12),Z5645,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u49 Z2528 49),Z6676,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5231 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1648 80),(R (R Z5812 u56 56) u120 120),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7151 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4298 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1131,(R (R Z5399 u56 56) u120 120),Z1131,Z1131⟩,⟨Z2107,Z6120,Z2107,Z2107⟩,Z3079⟩,⟨⟨(R Z298 u78 78),Z4547,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1329,Z5516,Z1329,Z1329⟩,⟨(R u109 Z2357 109),Z6438,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3325⟩,⟨⟨Z505,Z4838,Z505,Z505⟩,⟨(R u93 Z1494 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2577 49),Z6740,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3614⟩,⟨⟨Z925,Z5259,Z925,Z925⟩,⟨Z1756,(R Z5856 u107 107),Z1756,Z1756⟩,⟨(R u113 Z2939 113),(R Z7347 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4358,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1155 24),Z5422,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2180,Z6178,Z2180,Z2180⟩,(R Z3180 u64 64)⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4677 u56 56) u107 107) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1367,(R Z5572 u107 107),Z1367,Z1367⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6531 u64 64) u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3385⟩,⟨⟨(R u76 Z593 76),Z4888,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5724,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2681,(R Z6834 u92 92),Z2681,Z2681⟩,Z3691⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5296,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5956,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2979,(R Z7519 u92 92),Z2979,Z2979⟩,Z3883⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4414,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u24 Z1204 24),Z5457,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u44 Z2248 44),Z6226,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 Z384 80),(R (R Z4719 u56 56) u120 120),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1407 u92 92),Z5601,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2502 49),Z6608,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3463⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5202 u107 107),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5747 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2769,(R Z6958 u64 64),Z2769,Z2769⟩,Z3759⟩,⟨⟨Z1005,Z5313,Z1005,Z1005⟩,⟨Z1957,Z6010,Z1957,Z1957⟩,⟨Z2997,Z7625,Z2997,Z2997⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4047,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1018,(R (R Z5323 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1970,Z6020,Z1970,Z1970⟩,⟨Z3009,(R Z7706 u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z206 1),Z4449,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1213 24),Z5462,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6358 u92 92),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3242⟩,⟨⟨(R u80 Z394 80),Z4773,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1414,Z5607,Z1414,Z1414⟩,⟨(R u113 Z2510 113),Z6620,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3491⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5207,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1582 93),Z5752,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2780,Z7029,Z2780,Z2780⟩,Z3767⟩⟩,⟨⟨⟨Z35,Z4247,Z35,Z35⟩,⟨Z1095,Z5366,Z1095,Z1095⟩,⟨(R (R (R Z2051 u36 36) u39 39) u56 56),Z6082,(R (R (R Z2051 u36 36) u39 39) u56 56),(R (R (R Z2051 u36 36) u39 39) u56 56)⟩,⟨(R (R Z3050 u107 107) u115 115),Z7810,(R (R Z3050 u107 107) u115 115),(R (R Z3050 u107 107) u115 115)⟩⟩,⟨⟨Z276,Z4506,Z276,Z276⟩,⟨Z1307,(R Z5498 u107 107),Z1307,Z1307⟩,⟨(R u45 Z2330 45),(R Z6406 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u14 Z466 14),Z4812,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5651,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2549 113),Z6692,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3566⟩,⟨⟨Z883,(R Z5241 u107 107),Z883,Z883⟩,⟨Z1712,(R (R (R Z5839 u56 56) u107 107) u120 120),Z1712,Z1712⟩,⟨(R u103 Z2829 103),(R Z7172 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4319,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),(R (R Z5408 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2136,Z6138,Z2136,Z2136⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z308,(R (R Z4605 u56 56) u120 120),Z308,Z308⟩,⟨Z1350,Z5530,Z1350,Z1350⟩,⟨(R Z2381 u78 78),(R Z6496 u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3339⟩,⟨⟨Z529,Z4854,Z529,Z529⟩,⟨(R u93 Z1499 93),Z5699,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2628,Z6793,Z2628,Z2628⟩,Z3620⟩,⟨⟨Z931,Z5265,Z931,Z931⟩,⟨(R u100 (R u99 Z1848 99) 100),(R (R Z5863 u56 56) u120 120),(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨Z2958,(R Z7387 u64 64),Z2958,Z2958⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4386,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1191,Z5434,Z1191,Z1191⟩,⟨(R Z2185 u108 108),Z6194,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3196⟩,⟨⟨Z357,(R (R Z4693 u56 56) u120 120),Z357,Z357⟩,⟨Z1381,Z5578,Z1381,Z1381⟩,⟨(R Z2482 u108 108),Z6550,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3425⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4896,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),Z5736,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2713 113),(R Z6862 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3719⟩,⟨⟨Z992,(R Z5302 u107 107),Z992,Z992⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨Z2986,Z7540,Z2986,Z2986⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4202,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5335,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1974,Z6034,Z1974,Z1974⟩,⟨Z3017,(R Z7721 u92 92),Z3017,Z3017⟩⟩,⟨⟨(R u65 Z227 65),Z4462,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R Z5477 u56 56) u120 120),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u109 Z2316 109),Z6370,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3261⟩,⟨⟨(R u1 Z414 1),Z4782,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1420,Z5635,Z1420,Z1420⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),Z6654,(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,Z3501⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5217,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1592 93),(R (R (R Z5803 u56 56) u107 107) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2784 u120 120),(R Z7106 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4261,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,Z5370,Z1105,Z1105⟩,⟨(R u103 Z2058 103),Z6092,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u44 Z3060 44),(R Z7842 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z286,Z4527,Z286,Z286⟩,⟨Z1317,Z5502,Z1317,Z1317⟩,⟨(R u45 Z2334 45),Z6420,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z483 u12 12),(R (R Z4822 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1487 93),Z5658,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2553 113),(R Z6710 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3585⟩,⟨⟨Z907,Z5246,Z907,Z907⟩,⟨(R Z1736 u36 36),(R (R Z5848 u56 56) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2895 49),(R Z7242 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4345 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,(R (R Z5412 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u44 Z2151 44),Z6150,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z329,(R Z4651 u107 107),Z329,Z329⟩,⟨(R Z1355 u92 92),Z5540,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2386 45),(R Z6512 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3353⟩,⟨⟨(R Z537 u12 12),Z4858,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5703 u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2653 u36 36) u56 56),Z6801,(R (R Z2653 u36 36) u56 56),(R (R Z2653 u36 36) u56 56)⟩,Z3639⟩,⟨⟨Z936,Z5280,Z936,Z936⟩,⟨(R u100 Z1856 100),Z5867,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2965,Z7493,Z2965,Z2965⟩,Z3875⟩⟩,⟨⟨⟨Z179,(R Z4399 u107 107),Z179,Z179⟩,⟨(R Z1196 u88 88),Z5442,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u44 Z2192 44),Z6210,(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3202⟩,⟨⟨(R u24 Z365 24),Z4702,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1385,(R (R Z5582 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u49 Z2493 49),Z6558,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3452⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4901,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),(R Z5740 u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2742,Z6903,Z2742,Z2742⟩,Z3732⟩,⟨⟨Z997,Z5306,Z997,Z997⟩,⟨Z1930,(R Z5988 u92 92),Z1930,Z1930⟩,⟨Z2990,Z7544,Z2990,Z2990⟩,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4227,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,Z5347,Z1042,Z1042⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6050,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z3023,(R (R Z7731 u64 64) u92 92),Z3023,Z3023⟩⟩,⟨⟨Z247,Z4479,Z247,Z247⟩,⟨Z1278,(R (R Z5490 u56 56) u120 120),Z1278,Z1278⟩,⟨(R u109 Z2321 109),Z6380,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3294⟩,⟨⟨(R u65 Z440 65),Z4794,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1428,(R Z5642 u107 107),Z1428,Z1428⟩,⟨(R u49 Z2525 49),Z6664,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3525⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5221,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5808,Z1606,Z1606⟩,⟨Z2802,(R Z7126 u92 92),Z2802,Z2802⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4271,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1111 24),Z5385,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u100 Z2067 100),Z6102,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3067,Z7849,Z3067,Z3067⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4537 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1323,Z5506,Z1323,Z1323⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6432,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3320⟩,⟨⟨(R u76 Z499 76),Z4833,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1491 93),Z5662,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2557 113),Z6731,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3595⟩,⟨⟨Z922,Z5255,Z922,Z922⟩,⟨(R u100 Z1751 100),(R (R (R Z5853 u56 56) u107 107) u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2928 113),Z7312,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4351,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1151 24),Z5416,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2171,Z6158,Z2171,Z2171⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z340,Z4667,Z340,Z340⟩,⟨(R Z1359 u92 92),Z5557,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6522 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3373⟩,⟨⟨Z550,(R (R Z4885 u56 56) u120 120),Z550,Z550⟩,⟨(R u29 Z1507 29),Z5720,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u100 Z2670 100),Z6813,(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z3675⟩,⟨⟨Z960,Z5293,Z960,Z960⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z5871 u56 56) u120 120),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2975,(R Z7514 u92 92),Z2975,Z2975⟩,Z3880⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4406 u56 56) u120 120),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1200,(R (R Z5450 u56 56) u120 120),Z1200,Z1200⟩,⟨(R Z2215 u35 35),Z6218,(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3208⟩,⟨⟨Z380,(R (R Z4714 u56 56) u120 120),Z380,Z380⟩,⟨Z1403,(R (R Z5594 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u49 Z2497 49),(R Z6566 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3458⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5196,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),Z5744,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2754,Z6946,Z2754,Z2754⟩,Z3741⟩,⟨⟨(R u24 Z1001 24),Z5310,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1941,Z6000,Z1941,Z1941⟩,⟨Z2994,(R Z7580 u92 92),Z2994,Z2994⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4238 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z5352,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6064,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z3038,Z7761,Z3038,Z3038⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4497 u56 56) u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1292 93),(R Z5494 u107 107),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2325 109),Z6390,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3302⟩,⟨⟨(R u65 Z452 65),Z4808,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1468 29),(R (R Z5647 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2529 49),Z6680,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3550⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5233,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5813 u56 56) u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R Z2811 u39 39) u56 56),Z7161,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4306,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1138,Z5401,Z1138,Z1138⟩,⟨(R u109 Z2115 109),(R Z6126 u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3080⟩,⟨⟨(R Z299 u78 78),Z4551,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1330,(R (R Z5517 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u109 Z2358 109),Z6440,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3326⟩,⟨⟨(R Z510 u78 78),Z4844,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1495 93),Z5690,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2579 49),Z6742,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3615⟩,⟨⟨Z926,Z5261,Z926,Z926⟩,⟨Z1758,(R (R (R Z5857 u56 56) u107 107) u120 120),Z1758,Z1758⟩,⟨Z2942,(R (R Z7352 u64 64) u92 92),Z2942,Z2942⟩,Z3854⟩⟩,⟨⟨⟨Z141,Z4362,Z141,Z141⟩,⟨(R u24 Z1158 24),Z5426,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2181,Z6180,Z2181,Z2181⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z347 u67 67),(R (R (R Z4679 u56 56) u107 107) u120 120),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1368,(R (R (R Z5573 u56 56) u107 107) u120 120),Z1368,Z1368⟩,⟨(R u109 Z2424 109),Z6538,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3413⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R (R Z4890 u56 56) u107 107) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1527 93),(R Z5732 u107 107),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2682 49),(R Z6835 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3692⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5297,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u109 Z1905 109),Z5958,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2982,(R Z7520 u92 92),Z2982,Z2982⟩,Z3885⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4418,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u24 Z1206 24),(R Z5458 u107 107),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2254 44),Z6256,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R Z3233 u64 64)⟩,⟨⟨Z386,Z4723,Z386,Z386⟩,⟨(R Z1408 u92 92),(R Z5602 u107 107),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2504 49),Z6610,(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3465⟩,⟨⟨(R u80 Z755 80),Z5203,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1568 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2770,Z6963,Z2770,Z2770⟩,Z3762⟩,⟨⟨(R u24 Z1006 24),Z5314,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1963,Z6012,Z1963,Z1963⟩,⟨Z2998,(R Z7629 u64 64),Z2998,Z2998⟩,Z4039⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31957 ok31957)
