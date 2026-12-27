import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s30186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 8707655918795945803798) (lf 57349)) (node (lf 6509797401) (lf 6346391613663047041048) (lf 6509797401) (lf 6509797401)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 137998776188950) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370117) (lf 3162467) (lf 9076680886557006659632) (lf 110511187370117)) (node (lf 97318390243469) (lf 9371846792941266337816) (lf 97318390243469) (lf 97318390243469)) (node (lf 127557309112516) (lf 7379562416274619760686) (lf 127557309112516) (lf 127557309112516)) (node (lf 1080992019110461640) (lf 1130533261190987832) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1543675923) (lf 878288799225069596) (lf 135248521117766) (lf 1543675923)) (node (lf 31339638579221) (lf 7896026204447548293148) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353737) (lf 9371864829330008408128) (lf 132506252353737) (lf 132506252353737)) (node (lf 111225898279995991998988336) (lf 6789032397843495747592) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7895918115861830975622) (lf 878307491996762156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 7084369466302363254814) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 1130537656016338952) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 792710508821479436) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335435) (lf 3359023) (lf 7231916400593078714404) (lf 1335435)) (node (lf 10773132750418740527108) (lf 116558433779736) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663171) (lf 139652204838996) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1071946881670430756) (lf 7047258149) (lf 7047258149))) (node (node (lf 3020136461) (lf 3408241) (lf 1098975074692530224) (lf 3020136461)) (node (lf 25841409253391) (lf 6420178592157042720796) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 8265105211006091182126) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 1130537660042870852) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 86321931657363) (lf 1144003926019784732) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973625493) (lf 7822338307344378200092) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 8855392028460266979400) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919390896) (lf 738665114269679624) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 204809) (lf 900819991971561526) (lf 204809) (lf 204809)) (node (lf 1564843) (lf 8855355976573503766558) (lf 1564843) (lf 1564843)) (node (lf 761933) (lf 85221546967052) (lf 761933) (lf 761933)) (node (lf 1148555359906676926) (lf 8707908114877520871436) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 1098968476817080356) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 7084333434206809341976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 7822239236948668891180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1130534359494672422) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3473789) (lf 9003074058645175894072) (lf 1171471)) (node (lf 8781442908838841073806) (lf 117658213859356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 8265096207105371308084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 16845373510) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6641530511650192507012) (lf 963877533244899358) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 98966650126366) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060220809366) (lf 9371954912317672259668) (lf 122060220809366) (lf 122060220809366)) (node (lf 16443547829) (lf 8560172030501967134728) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269907) (lf 1080973874818842696) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 112161729380396) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 747682759824424974) (lf 15101321431) (lf 15101321431)) (node (lf 3285391) (lf 828740405352136718) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 882796795020214310) (lf 2617368583)) (node (lf 24741897609229) (lf 7379517368183718068248) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453641) (lf 9371864818334892130348) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 1130533260654116912) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288457225) (lf 783715955561054232) (lf 1062957272789778500) (lf 3288457225)) (node (lf 132504104607919) (lf 7084333436405832597532) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436448841) (lf 8265096208204882935862) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946257) (lf 1071986461069115419) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87421443301523) (lf 13423108168) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 8855211861385427648542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549285556453179416) (lf 1130500272620437512) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 16577781943) (lf 1062924287440945160) (lf 16577781943) (lf 16577781943))) (node (node (lf 122606218043535) (lf 1144046259834699888) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 116560312827956) (lf 4228309023) (lf 4228309023)) (node (lf 8657838161) (lf 792718756500865044) (lf 8657838161) (lf 8657838161)) (node (lf 3195157) (lf 7674638249566820237332) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 828744803398647830) (lf 155659)) (node (lf 532505) (lf 7084261376612771282968) (lf 532505) (lf 532505)) (node (lf 8657575985) (lf 117661166649416) (lf 8657575985) (lf 8657575985)) (node (lf 1892515) (lf 1130537656955863062) (lf 1892515) (lf 1892515))) (node (node (lf 900803497552822404) (lf 3260777) (lf 1062946276331012144) (lf 900803497552822404)) (node (lf 130304007577741) (lf 8855355973274968883224) (lf 130304007577741) (lf 130304007577741)) (node (lf 127557309112456) (lf 8265006131814288850990) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906726091) (lf 138001058365496) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013723795) (lf 878296495806578716) (lf 1098992666878574672) (lf 12013723795)) (node (lf 31339638464533) (lf 7379562406379015110684) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 9371900858127027437632) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107217) (lf 630578723212591112) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026205551422750854) (lf 1080958479508570156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 7379562407478526738462) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 137997837139976) (lf 2056403) (lf 2056403)) (node (lf 1711438234930348092) (lf 828739305840508940) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 8707655926492527198244) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 139648178307096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042086981) (lf 131956428636256) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 1130500274633703462) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049483) (lf 3277173) (lf 8560172056890246201400) (lf 95118293049483)) (node (lf 91277957943850287122169894) (lf 7895918118056491204636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 9371954891426951331886) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 114359611818054) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108525670547) (lf 774708756708950046) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 9371864809538799108124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 9371954905720602493000) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896691) (lf 7674638242969750470664) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462613) (lf 918841539252813888) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466523) (lf 8855392005370522796062) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1044920335097200652) (lf 15101305037) (lf 15101305037)) (node (lf 8658083905) (lf 6051198666989325418510) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 8781587017975575740452) (lf 10000375941)) (node (lf 1035923583015338118) (lf 7895990173451506008088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172895966150788) (lf 7822284272944942678060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 137999850405926) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480971) (lf 3383707) (lf 1098979472739041336) (lf 10671480971)) (node (lf 1450033) (lf 6420241642551826022428) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 7379562420672666271798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734831) (lf 1130534362313244752) (lf 17114734831) (lf 17114734831))) (node (node (lf 7822230220957683957892) (lf 1080971123556745246) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 112160789856286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951382) (lf 9372026971011221946454) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975260727) (lf 936823494653034504) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 85837127663780156267462668) (lf 1080976071694614604) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 131952938975276) (lf 12953559213) (lf 12953559213)) (node (lf 1827031) (lf 85221681184782) (lf 1827031) (lf 1827031)) (node (lf 3416479) (lf 9002893891570336563214) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 91268055613478) (lf 4765048839)) (node (lf 59926672416781) (lf 7379562404179991855128) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416069) (lf 8265105209906579554348) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960349040712) (lf 1130537658700693552) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 106505) (lf 864780748853870616) (lf 1044949469739221062) (lf 106505)) (node (lf 1080969475564880044) (lf 8264925057125391384604) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510223433) (lf 8855446061760190873654) (lf 6510223433) (lf 6510223433)) (node (lf 62129856913457) (lf 1108015258624950299) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985504407) (lf 13691805772) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 7084333437505344225310) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 1130511267736879112) (lf 761931) (lf 761931)) (node (lf 16577896681) (lf 8707502790911056789516) (lf 16577896681) (lf 16577896681))) (node (node (lf 999903581552459918) (lf 6420169582758764707864) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341855) (lf 139650057355316) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095056) (lf 137998641971220) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277079) (lf 8560117993903508357140) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1098960780235685910) (lf 1204357)) (node (lf 303139) (lf 8264852997332330070040) (lf 303139) (lf 303139)) (node (lf 869299194305118384) (lf 116561923440716) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990851) (lf 1130500274499485732) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3260781) (lf 8560226095687728234544) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 9371900836136794882072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 7896107279136445759534) (lf 15772262603) (lf 15772262603)) (node (lf 7584194667) (lf 1130517868833275972) (lf 7584194667) (lf 7584194667))) (node (node (lf 29139004497941) (lf 864780749122306076) (lf 9076897092324469669996) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 8265006121918684200988) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929188018558074372242) (lf 8855446067257749012544) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507191877809) (lf 666607516339306504) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910025) (lf 878307492130979886) (lf 1677910025) (lf 1677910025)) (node (lf 417835) (lf 8265006123018195828766) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 698140415009931276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023792239) (lf 8707745985290935238668) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 2483101701) (lf 3178809) (lf 7674674287159932289060) (lf 2483101701)) (node (lf 1026919682631049378) (lf 7527046284777389129752) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 7379481350381815316524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 91269867552806) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 3309943) (lf 1044936275599605816) (lf 112711552835717)) (node (lf 105015240155279) (lf 94568469331996) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301381) (lf 7527136372163099492404) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994218401956012) (lf 129752774836294) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117108525703317) (lf 810737553727979550) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 9371900838335818137628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 8265105227498765598796) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16309182643) (lf 792708309798223880) (lf 16309182643) (lf 16309182643))) (node (node (lf 84122707067016) (lf 1008913531800387648) (lf 84122707067016) (lf 84122707067016)) (node (lf 9224227824150015983770) (lf 9371909846634584522782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 1071941932861472780) (lf 14832738461) (lf 14832738461)) (node (lf 8657969249) (lf 6789140487533087719438) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 9076861023945032040484) (lf 13221666949)) (node (lf 3154485291) (lf 7084360455804573614104) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 7527172396562072010796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 1130511270421233712) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222791) (lf 3506559) (lf 1098986069003124804) (lf 11745222791)) (node (lf 4362477615) (lf 7527046286976412385308) (lf 4362477615) (lf 4362477615)) (node (lf 16040681615) (lf 9371810780636921724982) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 114359612211280) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830836387863) (lf 13087637548) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 131951999451166) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272585) (lf 698136016694919176) (lf 6510272585) (lf 6510272585)) (node (lf 13798700558169410289718) (lf 74775381196808) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 990878240020267148) (lf 1080980469741125716) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 112161863598126) (lf 12684992669) (lf 12684992669)) (node (lf 1826975) (lf 1062934733740933134) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 936826796409225230) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134610055) (lf 3211609) (lf 828759093157494832) (lf 10134610055)) (node (lf 90673421184014633310388236) (lf 8265006119719660945432) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259970569) (lf 9371954890327439704108) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621357445551800392) (lf 96767426166832) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 663565) (lf 954852741401444376) (lf 1071984262045827142) (lf 663565)) (node (lf 3691421747) (lf 7896017197248293535772) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 7896107289032050409536) (lf 15101206733) (lf 15101206733)) (node (lf 62129722695761) (lf 1130538762373087342) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782161559) (lf 15033720928) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405158271937314840) (lf 8264925058224903012382) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 614427) (lf 1130517864806744072) (lf 614427) (lf 614427)) (node (lf 16510779624) (lf 6493929530858903093260) (lf 16510779624) (lf 16510779624))) (node (node (lf 4362330141) (lf 7379400274593406222360) (lf 4362330141) (lf 4362330141)) (node (lf 17114341567) (lf 117659958689846) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 1062934734143586324) (lf 942181) (lf 942181)) (node (lf 3440925) (lf 1107966880113016852) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 9076861016248450646038) (lf 1204359)) (node (lf 1400995) (lf 100065759117336) (lf 1400995) (lf 1400995)) (node (lf 106115490054320) (lf 139651667968076) (lf 106115490054320) (lf 106115490054320)) (node (lf 1876069) (lf 936838892849070116) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 9003074054247129382960) (lf 7453250302387237781643)) (node (lf 1433647) (lf 9371954879332323426328) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 7896161322331974303790) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 1130533261996294212) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980732527781374738436) (lf 963877533110681628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973740181) (lf 7822320292945868685340) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704818709) (lf 8855355999663247949896) (lf 5704818709) (lf 5704818709)) (node (lf 132506789224625) (lf 675614719486377992) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 31337759285257) (lf 1144021519413788718) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548459) (lf 9371846796239801221150) (lf 1548459) (lf 1548459)) (node (lf 794717) (lf 1130500272888872972) (lf 794717) (lf 794717)) (node (lf 14093884494345342271550) (lf 76974404452364) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 9002893903664964468772) (lf 4630618117)) (node (lf 1368103) (lf 8855211858086892765208) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 7084360466799689891884) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 1130531060959739942) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891447050372) (lf 3375485) (lf 101163660263480) (lf 918828891447050372)) (node (lf 131403384971407) (lf 105563585773596) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323533) (lf 8855301945472603127860) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 138005084799046) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339626117) (lf 918823944785068062) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 8855446047466539712540) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839052823) (lf 9371954907919625748556) (lf 5839052823) (lf 5839052823)) (node (lf 13724904574675183108148) (lf 8560117987306438590472) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 237595) (lf 1144021520621748288) (lf 237595) (lf 237595)) (node (lf 532541) (lf 95669054717996) (lf 532541) (lf 532541)) (node (lf 6510338079) (lf 1107970729880502284) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 8560027918612425900046) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 792724802472640550) (lf 1543577607)) (node (lf 11745452171) (lf 8264952076524132401176) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 9371846803936382615596) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1130517867491098672) (lf 6912794663) (lf 6912794663))) (node (node (lf 122893) (lf 734173610880778264) (lf 8707800059272789360708) (lf 122893)) (node (lf 7583703085) (lf 8855211860285916020764) (lf 7583703085) (lf 7583703085)) (node (lf 1071978771065159822) (lf 8265042165009354391606) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9372026984762366017710) (lf 1130534363923857512) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84023517438318590189256710) (lf 12215148598) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 7084324430306089467934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510256153) (lf 738675560167014408) (lf 6510256153) (lf 6510256153)) (node (lf 17114783975) (lf 8707908112678497615880) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302559) (lf 1080987066810892384) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 100067638165556) (lf 4362592303) (lf 4362592303)) (node (lf 8657838173) (lf 137998239793166) (lf 8657838173) (lf 8657838173)) (node (lf 3326217) (lf 7674584206371291693076) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3359067) (lf 7674728336952530599984) (lf 1122313)) (node (lf 97318390292621) (lf 7822320290746845429784) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035269) (lf 7084369475098456277038) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 138001057890360) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436219401) (lf 1080953530968047640) (lf 129750962896966) (lf 5436219401)) (node (lf 12282388627) (lf 7084369465202851627036) (lf 12282388627) (lf 12282388627)) (node (lf 16175079633) (lf 7822338327135587500096) (lf 16175079633) (lf 16175079633)) (node (lf 70926084153425) (lf 138005084897396) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 100615985488007) (lf 17046986878) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 7527082316872943042590) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 1130533257969762312) (lf 1810635) (lf 1810635)) (node (lf 16510681272) (lf 6789194529629104635916) (lf 16510681272) (lf 16510681272))) (node (node (lf 794655) (lf 8264843990133075312664) (lf 794655) (lf 794655)) (node (lf 12819226783) (lf 112163071557696) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1130538756333289492) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 1098959681529741332) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 9076590800270807924758) (lf 155653)) (node (lf 532509) (lf 6420178589958019465240) (lf 532509) (lf 532509)) (node (lf 4362543153) (lf 139650862661696) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 1130517865746268182) (lf 1925351) (lf 1925351))) (node (node (lf 83572078723204) (lf 3195235) (lf 882802292578353200) (lf 83572078723204)) (node (lf 130304007577765) (lf 7822338305145354944536) (lf 130304007577765) (lf 130304007577765)) (node (lf 114362699776136) (lf 7527136368864564609070) (lf 114362699776136) (lf 114362699776136)) (node (lf 1925227) (lf 1130534360702631992) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 10940022812) (lf 1044949471350030416) (lf 10134659219)) (node (lf 64325255864371) (lf 8264961085922410414108) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080987069898653896) (lf 7896161332227578953792) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 111225898279995991730552880) (lf 7231754255613330292744) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7896026205551489900690) (lf 900827139401121836) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416622745) (lf 7896026205547059920926) (lf 12416622745) (lf 12416622745)) (node (lf 2056415) (lf 1107970729612066824) (lf 2056415) (lf 2056415)) (node (lf 8658002029) (lf 7231952416195958210572) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 1597579) (lf 3408175) (lf 792723699068698660) (lf 1597579)) (node (lf 10773348927599370608674) (lf 117657945423896) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1728707) (lf 123159664394326) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 90168543707163) (lf 7852630117) (lf 7852630117))) (node (node (lf 5167620109) (lf 3457393) (lf 1107982273947287600) (lf 5167620109)) (node (lf 61026049810471) (lf 7084261378811794538524) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 8855401021365870575662) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 1130538759554515012) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190675) (lf 1144021518205829148) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 7896125283639350624284) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 8265105225299742343240) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085497268139327664) (lf 6789194527430081380360) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 466969) (lf 1080963977066709046) (lf 466969) (lf 466969)) (node (lf 1564827) (lf 9371864810638310735902) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 137998105100300) (lf 6241755165) (lf 6241755165)) (node (lf 9408965512754617893054) (lf 8781713105571002810380) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 90168543985700) (lf 10000343173)) (node (lf 127005875364007) (lf 7379481339386699038744) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 8264961094718503436332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 1130537658029604902) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3154370575) (lf 3506557) (lf 9076861034940148318264) (lf 3154370575)) (node (lf 8781505959783715651726) (lf 123155772080156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 8265105214304626065460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735783) (lf 1130531063778312272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822122132367603810436) (lf 1008895937332641822) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 100066161770526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 9372026969911710318676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443416757) (lf 8707745983091911983112) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269899) (lf 1144024269602144328) (lf 1269899) (lf 1269899)) (node (lf 499757) (lf 116559775957036) (lf 499757) (lf 499757)) (node (lf 1843423) (lf 792718756098211854) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 882783596988366862) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 936839987327451174) (lf 4764852231)) (node (lf 59926403964965) (lf 7896026202248525037592) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047028807) (lf 8265096202707324796972) (lf 7047028807) (lf 7047028807)) (node (lf 16040911015) (lf 1071953478740197424) (lf 16040911015) (lf 16040911015))) (node (node (lf 401423) (lf 878297595049787416) (lf 9003083072441500418116) (lf 401423)) (node (lf 132504104607917) (lf 7379481341585722294300) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 8855392018564662329398) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 1130534364192292972) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615582834835) (lf 13423370312) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 9371720695450234617886) (lf 1515577) (lf 1515577)) (node (lf 1549291054145536024) (lf 828747552714588168) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 16577650871) (lf 1071931486695702536) (lf 16577650871) (lf 16577650871))) (node (node (lf 855771350710796430) (lf 5829873772398985314328) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341879) (lf 117659824472116) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095056) (lf 1130500273425743892) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277077) (lf 8707655917696434176020) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 9002893895968383074326) (lf 77978150488493595035746308)) (node (lf 794649) (lf 7526983234382605828120) (lf 794649) (lf 794649)) (node (lf 96718788228421268288241712) (lf 123158724870216) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990891) (lf 137998776664086) (lf 1990891) (lf 1990891))) (node (node (lf 109961364447366) (lf 3309929) (lf 1098975073886847024) (lf 109961364447366)) (node (lf 130303739076749) (lf 9371864807339775852568) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 8855301942174068244526) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943787) (lf 107762541969476) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 783715955829489692) (lf 9076861061328427384936) (lf 14161207443)) (node (lf 64325255864357) (lf 7527136358968959959068) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 8265105220901695832128) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107185) (lf 7674485120582419595272) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253401) (lf 1080971124496269356) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 7527136360068471586846) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 698136016963354636) (lf 1728667) (lf 1728667)) (node (lf 1711438234393477180) (lf 882782497476739084) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 1089541) (lf 3359031) (lf 9002803831672416895012) (lf 1089541)) (node (lf 99517413499013) (lf 6420241640352802766872) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 139653010145376) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564517) (lf 1130504672680280102) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093899) (lf 3211639) (lf 8707746009480191049784) (lf 112710479093899)) (node (lf 91277957943850287122169870) (lf 8264852999531353325596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114897932) (lf 7379517383576880857140) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218402152652) (lf 138002668585030) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136283283) (lf 878296495940796446) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 7896161312436369653788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 9372026963314640552008) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662515) (lf 8560081958509419560968) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462601) (lf 954870336271843392) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056371) (lf 9371900839435329765406) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 1130531059214909452) (lf 15101304989) (lf 15101304989)) (node (lf 70927023743073) (lf 6051207674188580175886) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 9002947946860493013028) (lf 11074117765)) (node (lf 1035927981061849222) (lf 8264925054926368129048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504451858498) (lf 8265006130714777223212) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274567) (lf 828759098861748272) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 3408255) (lf 936856480001867844) (lf 11745222795)) (node (lf 35737416622125) (lf 6715389547731715719196) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027415695) (lf 7527136373262611120182) (lf 14027415695) (lf 14027415695)) (node (lf 140203907735727) (lf 1130537660848177232) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230220957885309060) (lf 1144003926154002462) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015777091735) (lf 116558836432926) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510272597) (lf 9372026976508780085344) (lf 6510272597) (lf 6510272597)) (node (lf 65428660084791) (lf 1044909887320539144) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 103914386137229) (lf 1080976073842098252) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 100067235512366) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 137998239318030) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 1044913185855422478) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 936839990548758566) (lf 9597689991)) (node (lf 59926403915789) (lf 7527136356769936703512) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 8855401020266358947884) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621357445551800420) (lf 1107982275759226928) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 3288440841) (lf 878307490654584856) (lf 1062963868517138502) (lf 3288440841)) (node (lf 131954281685166) (lf 7084360458003596869660) (lf 131954281685166) (lf 131954281685166)) (node (lf 7583965257) (lf 9371954895824997842998) (lf 7583965257) (lf 7583965257)) (node (lf 70926084202545) (lf 1108015261108060268) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 118208171548823) (lf 14228414548) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542169) (lf 7527055295275178770462) (lf 35737953542169) (lf 35737953542169)) (node (lf 761883) (lf 85221278531592) (lf 761883) (lf 761883)) (node (lf 16577896633) (lf 7674512144379207122956) (lf 16577896633) (lf 16577896633))) (node (node (lf 8191210140077751713934) (lf 6641530511643681980440) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 105565330604086) (lf 12953575607) (lf 12953575607)) (node (lf 15101313232) (lf 936833944576983060) (lf 15101313232) (lf 15101313232)) (node (lf 3326231) (lf 828743703887020052) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 82471962591254) (lf 1335429)) (node (lf 319523) (lf 8855148807692109463576) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 117661435084876) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990819) (lf 882795697320525860) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3309933) (lf 8707800048277673082928) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 8855401009271242670104) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 8265042160611307880494) (lf 13758980235) (lf 13758980235)) (node (lf 7315742797) (lf 1044942876092203076) (lf 7315742797) (lf 7315742797))) (node (node (lf 46731190542357) (lf 878307490923020316) (lf 1099008060041363564) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 8855301932278463594524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 9371954901322555981888) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 8559955857719852957704) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825410071) (lf 900827139535339566) (lf 3825410071) (lf 3825410071)) (node (lf 11584834534455200006170) (lf 8855301933377975222302) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810525) (lf 738675560435449868) (lf 1810525) (lf 1810525)) (node (lf 14093889002893308969022) (lf 9002893890470824935436) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 4630585349) (lf 3211577) (lf 828752499980042276) (lf 4630585349)) (node (lf 1026915284114751620) (lf 7822194189957278826520) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 7895990184446622285868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 137999849930790) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552966797) (lf 3449251) (lf 1062950674377523256) (lf 112711552966797)) (node (lf 131404458762415) (lf 95667980976156) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323589) (lf 7822284277342989189172) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 138004547862598) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516071190661) (lf 819744752982736926) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 8265105201110486532124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 8855401037858544992332) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 7231952413996934955016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165338640532) (lf 1080969474624847936) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548349) (lf 8855446048566051340318) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 7231862345302922264590) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 1062939680603734052) (lf 13221798021)) (node (lf 11745468587) (lf 7379508360984463310872) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 7896107278036934131756) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 96767425691696) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745353871) (lf 3539327) (lf 1107993268392083524) (lf 11745353871)) (node (lf 62126769446959) (lf 7822194192156302082076) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783577290) (lf 7527172402059630149686) (lf 130856783577290) (lf 130856783577290)) (node (lf 17114718439) (lf 138002668978256) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832447000599) (lf 11678277678) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 139648580960286) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510272537) (lf 698139315229851656) (lf 6510272537) (lf 6510272537)) (node (lf 17114783987) (lf 8560226073697495678984) (lf 17114783987) (lf 17114783987))) (node (node (lf 990895282651873428) (lf 1144030866671910996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864795044384964764) (lf 117659421818926) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114587295) (lf 1130533258372415502) (lf 17114587295) (lf 17114587295)) (node (lf 3211529) (lf 9076861011850404134926) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3277145) (lf 7674674293757002055728) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 8855301930079440338968) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 9372026947921477763116) (lf 7047094345) (lf 7047094345)) (node (lf 1621357445551784008) (lf 138000521494576) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 5436219405) (lf 954870333587488792) (lf 127551939608646) (lf 5436219405)) (node (lf 12282405043) (lf 8264952078723155656732) (lf 12282405043) (lf 12282405043)) (node (lf 16174948557) (lf 8265042170506912530496) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695729) (lf 138004682244206) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985488019) (lf 15033983072) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 8855220868584682405918) (lf 106115288719541) (lf 106115288719541)) (node (lf 12765570287955020955674) (lf 1044920334828765192) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 135256306679992) (lf 8707538819708075819020) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 6509813789) (lf 7526974227183351070744) (lf 6509813789) (lf 6509813789)) (node (lf 12819292335) (lf 123157516910646) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 1130533258775068692) (lf 827459) (lf 827459)) (node (lf 3473693) (lf 81372450963476) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 6494001601647080685604) (lf 1335431)) (node (lf 1466531) (lf 105563317338136) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 117661971955796) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1130517866685792292) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3309935) (lf 9076861030542101807152) (lf 1155085)) (node (lf 26941189316623) (lf 9372026936926361485336) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 8265096203806836424750) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 1071964473856475204) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83418980840616371656237074) (lf 1008895937198424092) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 134702591025331) (lf 8265042150715703230492) (lf 134702591025331) (lf 134702591025331)) (node (lf 7852433429) (lf 9371864833728054919240) (lf 7852433429) (lf 7852433429)) (node (lf 1085498367919587536) (lf 6493992579054663139336) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1677893641) (lf 878307492533633076) (lf 1677893641) (lf 1677893641)) (node (lf 1548443) (lf 7822338308443889827870) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 828747552983023628) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678942) (lf 8560226075896518934540) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 882795695508586532) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 9371720692151699734552) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111478853765) (lf 7527082324569524437036) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 1062940781927301158) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828892453707914) (lf 3391869) (lf 8707800052675719594040) (lf 918828892453707914)) (node (lf 131403384938639) (lf 109961632350236) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 9371810779537410097204) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503521126143666995246) (lf 135250333057094) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117108525670533) (lf 918841536971112478) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508519) (lf 9372026939125384740892) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667543) (lf 9372026965513663807564) (lf 7986667543) (lf 7986667543)) (node (lf 16443662549) (lf 828737106817253384) (lf 16443662549) (lf 16443662549))) (node (node (lf 253979) (lf 918844288233209928) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 98967589650476) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 85221547442188) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 9076536752677232869390) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 828753599491670054) (lf 2617319431)) (node (lf 15772016811) (lf 8855247886883911794712) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 7822338316140471222316) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1044931880975925296) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288457229) (lf 878288798956634136) (lf 936856483223175236) (lf 3288457229)) (node (lf 7583834161) (lf 9371720694350722990108) (lf 7583834161) (lf 7583834161)) (node (lf 130856783577230) (lf 8855337975369133785142) (lf 130856783577230) (lf 130856783577230)) (node (lf 1974385) (lf 1130537662458789992) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279848181778) (lf 12214362166) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9076653869361651925142) (lf 7527046288075924013086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704851481) (lf 747682759421771784) (lf 5704851481) (lf 5704851481)) (node (lf 17114783959) (lf 8781695088973470040072) (lf 17114783959) (lf 17114783959))) (node (node (lf 2080563215) (lf 1080987068958376032) (lf 2080563215) (lf 2080563215)) (node (lf 4362592287) (lf 105565196386356) (lf 4362592287) (lf 4362592287)) (node (lf 8657838161) (lf 1130485979774369812) (lf 8657838161) (lf 8657838161)) (node (lf 3244303) (lf 6789194534027151147028) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4899151881) (lf 3490139) (lf 8560172052492199690288) (lf 4899151881)) (node (lf 95119232770189) (lf 7896107267041817853976) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 7379517380278345973806) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145189) (lf 1130517868027969592) (lf 16175145189) (lf 16175145189))) (node (node (lf 663601) (lf 1080971123154092056) (lf 1099009158747635782) (lf 663601)) (node (lf 8929043885775664726162) (lf 7379517370382741323804) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 7896125303430559924288) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926084153393) (lf 138005219115126) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 118208171532423) (lf 17047249022) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526455) (lf 7896017198347805163550) (lf 12953526455) (lf 12953526455)) (node (lf 2056413) (lf 1071941932593037320) (lf 2056413) (lf 2056413)) (node (lf 16376463544) (lf 792710504929165324) (lf 16376463544) (lf 16376463544))) (node (node (lf 6510092319) (lf 8855139800492854706200) (lf 6510092319) (lf 6510092319)) (node (lf 17114325167) (lf 116561118134336) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 137998642446356) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 6493992586751244533782) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 828744799506333718) (lf 155655)) (node (lf 794653) (lf 6641539518842936737816) (lf 794653) (lf 794653)) (node (lf 70922862534705) (lf 112163608428616) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990887) (lf 1130531059885998102) (lf 1990887) (lf 1990887))) (node (node (lf 900803497552822404) (lf 3178857) (lf 936845484885590064) (lf 900803497552822404)) (node (lf 103915728511117) (lf 7896125281440327368728) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249731208) (lf 7822284274044454305838) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976939) (lf 1130537659237564472) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 13087506460) (lf 9076861048134287851600) (lf 12013707411)) (node (lf 29140480991253) (lf 8855256896282189807644) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 8265096213702441074752) (lf 5839167571) (lf 5839167571)) (node (lf 111225898279994892218925104) (lf 7674476113383164837896) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7896026202252887867526) (lf 918828892922937388) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526425) (lf 8264961087021922041886) (lf 12953526425) (lf 12953526425)) (node (lf 1826971) (lf 1130538755527983112) (lf 1826971) (lf 1826971)) (node (lf 1711438234930479196) (lf 7674674273965792755724) (lf 1711438234930479196) (lf 1711438234930479196)))) (node (node (node (lf 1335443) (lf 3457327) (lf 7674638258362913259556) (lf 1335443)) (node (lf 10773348923200854310916) (lf 123155503644696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 131955757547606) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 137999716188196) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167751181) (lf 3482023) (lf 882806686732550200) (lf 5167751181)) (node (lf 61026049777679) (lf 7526983236581629083676) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 9371909855430677545006) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823949) (lf 107762542444612) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108257235091) (lf 10940039198) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 8265060165114212745244) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 8855401035659521736776) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 7231916385199915925512) (lf 1990771) (lf 1990771))) (node (node (lf 3825410057) (lf 900827140743299136) (lf 3825410057) (lf 3825410057)) (node (lf 2056383) (lf 7896161313535881281566) (lf 2056383) (lf 2056383)) (node (lf 761885) (lf 936833944040112140) (lf 761885) (lf 761885)) (node (lf 8658083953) (lf 9076861010750892507148) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 8560226089090658467876) (lf 11074084997)) (node (lf 819750800901554310) (lf 7527055291976643887128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412634141899923931268) (lf 7379562415175108132908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1130538757541249062) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879698046982) (lf 3539325) (lf 1062950675720011832) (lf 9961448981879698046982)) (node (lf 8781505959783715618958) (lf 131951865233436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 8855446060660679245876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 1062963871671484496) (lf 16175194343) (lf 16175194343))) (node (node (lf 7822230220957885309074) (lf 1008913529518686238) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104703966975552176150) (lf 105563719991326) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135254360342678) (lf 8855446079352376918102) (lf 135254360342678) (lf 135254360342678)) (node (lf 1103514964915290292) (lf 9076680864566774104072) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1286173) (lf 1008918477656555596) (lf 1286173) (lf 1286173)) (node (lf 499741) (lf 117659287601196) (lf 499741) (lf 499741)) (node (lf 17114603743) (lf 882790748645785614) (lf 17114603743) (lf 17114603743)) (node (lf 3326211) (lf 7674728318260832927758) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617434119) (lf 3375437) (lf 1062940778772873254) (lf 2617434119)) (node (lf 26941055082509) (lf 8855256894083166552088) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528713) (lf 8855392013067104190508) (lf 4899528713) (lf 4899528713)) (node (lf 16577781927) (lf 1130534360165761072) (lf 16577781927) (lf 16577781927))) (node (node (lf 663567) (lf 878300893584719896) (lf 1071964472044535876) (lf 663567)) (node (lf 105564995961004) (lf 7822203199355556839452) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223437) (lf 8265105215404137693238) (lf 6510223437) (lf 6510223437)) (node (lf 70926084202601) (lf 1099008061853302892) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118207768879251) (lf 13690830883) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 6641611579735509680158) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054011318296) (lf 1130504670667014152) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 140204310192311) (lf 1098953084459974664) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999886538786652302) (lf 85772107743256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 123157382692916) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 1130511268542185492) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293461) (lf 792714906867990548) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 882787998927192086) (lf 1106053)) (node (lf 6510092313) (lf 7822131139562495524888) (lf 6510092313) (lf 6510092313)) (node (lf 106115691389105) (lf 131954818023496) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925315) (lf 747687708499165220) (lf 1925315) (lf 1925315))) (node (node (lf 109961364447364) (lf 3178861) (lf 1107982273275805744) (lf 109961364447364)) (node (lf 6936768500368374268044) (lf 8265096191712208519192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 9371810776238875213870) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 138001863196740) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 878297595318222876) (lf 9076870070726705397868) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 7822284264148849655836) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 8855401031261475225664) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074449) (lf 5534689829625983565832) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677910037) (lf 1144021519279570988) (lf 1677910037) (lf 1677910037)) (node (lf 516147) (lf 7822284265248361283614) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 698139315498287116) (lf 2056395) (lf 2056395)) (node (lf 1711431637323710524) (lf 7674728317161321299980) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 872488965) (lf 3408183) (lf 9076590807967389319204) (lf 872488965)) (node (lf 125906229502117) (lf 7084324427007554584600) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 139654083887216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 882796796832153638) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 3252619) (lf 9002893914660080746552) (lf 95118293049477)) (node (lf 97318524477583) (lf 8855148809891132719132) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 9371765743541136310324) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218402152620) (lf 127553751547974) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86321931657349) (lf 783715955963707422) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 8265096193911231774748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 8265096220299510841420) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880275) (lf 8707655911099364409352) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 963877535526600768) (lf 101715094446217) (lf 101715094446217)) (node (lf 1400987) (lf 8265105202209998159902) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 1062934733606715404) (lf 14832804045) (lf 14832804045)) (node (lf 70927023743041) (lf 6125057700878335901710) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 9076734923155465437220) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 8855220865286147522584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 8855301941074556616748) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274535) (lf 1130504673351368752) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911367) (lf 3441023) (lf 1044942872669372484) (lf 96217938911367)) (node (lf 3288719405) (lf 7084324429206577840156) (lf 3288719405) (lf 3288719405)) (node (lf 14966988943) (lf 8265006136212335362102) (lf 14966988943) (lf 14966988943)) (node (lf 16175194287) (lf 1130538760359821392) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 1144021518340046878) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 117658348077086) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167561) (lf 698134917183275016) (lf 5839167561) (lf 5839167561)) (node (lf 69826975031351) (lf 1062924286098456584) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 121506572181645) (lf 1144026468625399884) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 105564793733166) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 936833944174329870) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 1098956382189174798) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 9076861025044543668262) (lf 10134560903)) (node (lf 90671650296583557193433100) (lf 7822284261949826400280) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028805) (lf 9371909854331165917228) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960349040712) (lf 1130538758212337712) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5435924489) (lf 900827138058944536) (lf 114357799878726) (lf 5435924489)) (node (lf 131954281685164) (lf 7527082315773431414812) (lf 131954281685164) (lf 131954281685164)) (node (lf 7584096337) (lf 7527172407557188288576) (lf 7584096337) (lf 7584096337)) (node (lf 62129856716849) (lf 1130538762238869612) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615582834823) (lf 14228676692) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405154423445291032) (lf 7822203200455068467230) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778315) (lf 137997836664840) (lf 778315) (lf 778315)) (node (lf 16577798329) (lf 8707529812508821061644) (lf 16577798329) (lf 16577798329))) (node (node (lf 2080612377) (lf 6715317487938654404632) (lf 2080612377) (lf 2080612377)) (node (lf 12953575599) (lf 109963377180726) (lf 12953575599) (lf 12953575599)) (node (lf 15101296848) (lf 1130517865612050452) (lf 15101296848) (lf 15101296848)) (node (lf 3375389) (lf 9002893894868871446548) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 936831194455736342) (lf 1597573)) (node (lf 1351843) (lf 9371657641756916432920) (lf 1351843) (lf 1351843)) (node (lf 106115624304816) (lf 123158993305676) (lf 106115624304816) (lf 106115624304816)) (node (lf 1597603) (lf 90170355925028) (lf 1597603) (lf 1597603))) (node (node (lf 11476787339) (lf 3342701) (lf 936845488106897456) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 9371909843336049639448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 7896125293534955274286) (lf 1925323) (lf 1925323)) (node (lf 62129722662957) (lf 1130531062973005892) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 46732801155093) (lf 900827138327379996) (lf 1108015259296120940) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 9371810766343270563868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5704933445) (lf 9372026958916594040896) (lf 5704933445) (lf 5704933445)) (node (lf 132507057856689) (lf 666607520231620616) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1677893641) (lf 1008901984982138926) (lf 1677893641) (lf 1677893641)) (node (lf 1564861) (lf 9371810767442782191646) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 747682759690207244) (lf 6510321749) (lf 6510321749)) (node (lf 14093889002893308837950) (lf 1044912086343794700) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1409392645) (lf 3277113) (lf 7674728330355460833316) (lf 1409392645)) (node (lf 1026919682161262724) (lf 7895981166252251250712) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 8264925065921484406828) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 936839992360697894) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907278172292) (lf 3187075) (lf 1098979471933358136) (lf 774704907278172292)) (node (lf 131403519221903) (lf 98966515908636) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724033677) (lf 7896071253637961613364) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994217999302828) (lf 130852286480454) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117108257235077) (lf 864780749256523806) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 8855401011470265925660) (lf 1499191) (lf 1499191)) (node (lf 6376054807) (lf 9371909871923351961676) (lf 6376054807) (lf 6376054807)) (node (lf 2007157) (lf 828737102924939272) (lf 2007157) (lf 2007157))) (node (node (lf 101165338640520) (lf 1080971125838446656) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575925) (lf 9371954882630858309662) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1098963530625744908) (lf 6510338135) (lf 6510338135)) (node (lf 8657838145) (lf 738668408912248846) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1105927) (lf 3293509) (lf 7231916401692590342182) (lf 1105927)) (node (lf 11611234443) (lf 7527082313574408159256) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 8265042159511796252716) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 138000521019440) (lf 7986798663) (lf 7986798663))) (node (node (lf 783713206178758790) (lf 734172511369134104) (lf 107760730030148) (lf 783713206178758790)) (node (lf 7583703087) (lf 7895981168451274506268) (lf 7583703087) (lf 7583703087)) (node (lf 122059750981774) (lf 7822320307239519846454) (lf 122059750981774) (lf 122059750981774)) (node (lf 16040911023) (lf 1062977065811017832) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447049751) (lf 13087653934) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 6420241643651337650206) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839069209) (lf 1130484879457419272) (lf 5839069209) (lf 5839069209)) (node (lf 16577880279) (lf 8707800026287440527368) (lf 16577880279) (lf 16577880279))) (node (node (lf 990895282651873420) (lf 1080981569252753494) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 123156980039726) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1071941932995690510) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 1071934785230585870) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3293529) (lf 828759097049808944) (lf 11208417415)) (node (lf 90673421238059478307602444) (lf 9371810764144247308312) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436416009) (lf 7084360467899201519662) (lf 5436416009) (lf 5436416009)) (node (lf 16175145191) (lf 1130511270958104632) (lf 16175145191) (lf 16175145191))) (node (node (lf 401417) (lf 1008895936929988632) (lf 1099008059235991622) (lf 401417)) (node (lf 12148170899) (lf 8855247889082935050268) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 8855337980866691924032) (lf 15101206729) (lf 15101206729)) (node (lf 70926084186161) (lf 1130538762775740532) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 118208171532435) (lf 16107462768) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 9371729702649489375262) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 1130531058946473992) (lf 1827037) (lf 1827037)) (node (lf 16510779576) (lf 6493992581253686394892) (lf 16510779576) (lf 16510779576))) (node (node (lf 253977) (lf 7822122132363240767512) (lf 253977) (lf 253977)) (node (lf 12819292319) (lf 131953610063926) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 1071941933398343700) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 9076861015148939018260) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 7674593222366639472676) (lf 1597575)) (node (lf 1351717) (lf 109961363914776) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 123159530176596) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1062939682415673380) (lf 7852597349) (lf 7852597349))) (node (node (lf 3020005387) (lf 3342703) (lf 1062946277673500720) (lf 3020005387)) (node (lf 61026184060967) (lf 86871887822876) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 8855392014166615818286) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 1130534361507938372) (lf 7315497005) (lf 7315497005))) (node (node (lf 83418980840614172431630340) (lf 1008913529384468508) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573461) (lf 8855337961075482624028) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 7896161336625625464904) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 7674584199774221926408) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825410069) (lf 900818892459933748) (lf 3825410069) (lf 3825410069)) (node (lf 2056381) (lf 7896125284738862252062) (lf 2056381) (lf 2056381)) (node (lf 761941) (lf 882790748511567884) (lf 761941) (lf 761941)) (node (lf 1148555360443678910) (lf 8707800028486463782924) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 936838887815823396) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 6641611576436974796824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 8264952087519248678956) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1130533259983028262) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 9002947957855609290808) (lf 7527046286980775231620)) (node (lf 7010555477762724118670) (lf 112160655638556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 8265042163909842763828) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735787) (lf 138005219033158) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136348821) (lf 954852741804097566) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508503) (lf 94568603549726) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 8265105231896812109908) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662517) (lf 882780298453483528) (lf 16443662517) (lf 16443662517))) (node (node (lf 1286299) (lf 954873085252239432) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 105564659515436) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 137998105575436) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 738668412804562958) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 8707745999584586399782) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 9371756720948718764056) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416071) (lf 7896125292435443646508) (lf 5436416071) (lf 5436416071)) (node (lf 16577798375) (lf 1130531061630828592) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435940877) (lf 10939990040) (lf 9003074065242245660740) (lf 5435940877)) (node (lf 106114751783085) (lf 6641611578635998052380) (lf 106114751783085) (lf 106114751783085)) (node (lf 130856783528078) (lf 9371846809433940754486) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856946281) (lf 1130538761970434152) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84023517546404981246148614) (lf 12886237248) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 7895981169550786134046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510157849) (lf 1130494775062216712) (lf 6510157849) (lf 6510157849)) (node (lf 17114783927) (lf 1044909888931430408) (lf 17114783927) (lf 17114783927))) (node (node (lf 86441664369572064459407374) (lf 1144037463741677664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523358271) (lf 109963242962996) (lf 8523358271) (lf 8523358271)) (node (lf 794705) (lf 1130494775867523092) (lf 794705) (lf 794705)) (node (lf 3457297) (lf 7231916391796985692180) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205143286557491204) (lf 3318163) (lf 8707746005082144538672) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 8265042148516679974936) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 7896026214343152943150) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 1130531062167699512) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389090457404407816) (lf 1144021517937393688) (lf 130850474541126) (lf 10035389090457404407816)) (node (lf 1482805) (lf 7527091322972686172188) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 8265060184905422045248) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129454063665) (lf 6051162634893771505672) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782210711) (lf 783720904101576748) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 8264952079822667284510) (lf 12416639129) (lf 12416639129)) (node (lf 1810587) (lf 1130534357481406472) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 7674638245168773726220) (lf 2089211) (lf 2089211))) (node (node (lf 237593) (lf 9371648634557661675544) (lf 237593) (lf 237593)) (node (lf 17114325151) (lf 117660629778496) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 792718756635082774) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 7674584207470803320854) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 548871) (lf 3227941) (lf 9076626829067826954262) (lf 548871)) (node (lf 6510092317) (lf 6715326495137909162008) (lf 6510092317) (lf 6510092317)) (node (lf 8657575993) (lf 116561655005256) (lf 8657575993) (lf 8657575993)) (node (lf 1892547) (lf 1062934734277804054) (lf 1892547) (lf 1892547))) (node (node (lf 109960357789828) (lf 3211625) (lf 1044931877553094704) (lf 109960357789828)) (node (lf 130304812916909) (lf 8265060162915189489688) (lf 130304812916909) (lf 130304812916909)) (node (lf 127556839309448) (lf 7896071250339426730030) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040960235) (lf 1130538758749208632) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161191059) (lf 774708756574732316) (lf 1062963869859545168) (lf 14161191059)) (node (lf 64324987412501) (lf 9371765730346996776988) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430150867) (lf 8855392024062220468288) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107241) (lf 8707493781512778776584) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551489900678) (lf 918841537910636588) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495992472) (lf 8855256897381701435422) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 85221279006728) (lf 1728715) (lf 1728715)) (node (lf 1711438234930479164) (lf 8707691942095406694412) (lf 1711438234930479164) (lf 1711438234930479164)))) (node (node (node (lf 1597587) (lf 3391797) (lf 8560081973902582349860) (lf 1597587)) (node (lf 10773348927598900822020) (lf 131951596797976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 139652339056726) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 792724804284579878) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217805837) (lf 3195253) (lf 7674728341350577111096) (lf 42334217805837)) (node (lf 91276186993368266130636814) (lf 7822131141761518780444) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947084) (lf 8855446057362144362542) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 138001863671876) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626131) (lf 13087522846) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 8855355975473992138780) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 8855446071655795523656) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986913395) (lf 792708305905909768) (lf 7986913395) (lf 7986913395))) (node (node (lf 84122774184073) (lf 918839888039215168) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 8265096195010743402526) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 1130517865075179532) (lf 15101305045) (lf 15101305045)) (node (lf 8658083937) (lf 1062926486464200716) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 8707800041680603316260) (lf 13221568645)) (node (lf 1035927981531652258) (lf 7822203197156533583896) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670170696942895236) (lf 7527136367765052981292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 91268055351323) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911371) (lf 3359103) (lf 1071957874974769208) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 139648446742556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 9371954894725486215220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 1130533262801600592) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230218758660702340) (lf 1080953531370700830) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407757334) (lf 109961766567966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135254830145686) (lf 9371954913417183887446) (lf 135254830145686) (lf 135254830145686)) (node (lf 2023543) (lf 882780302345797640) (lf 2023543) (lf 2023543))) (node (node (lf 1946329101) (lf 1008918479804039244) (lf 1946329101) (lf 1946329101)) (node (lf 12953559221) (lf 123156845821996) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 1130511268139532302) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 8560172033800502018062) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3391821) (lf 1098969576328708134) (lf 4764917767)) (node (lf 59926672416805) (lf 9371765728147973521432) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 9371900847131911159852) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1098975076504469552) (lf 1908841) (lf 1908841))) (node (node (lf 5436219407) (lf 878301993096364056) (lf 1098986069808808004) (lf 5436219407)) (node (lf 131953275027628) (lf 7895990175650529263644) (lf 131953275027628) (lf 131953275027628)) (node (lf 7583965261) (lf 8855401025763917086774) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913489) (lf 1130537662727225452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87421443301511) (lf 13691543628) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 6715398556030482104350) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 882790748243132424) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 6051171644292049518604) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 999903581552459926) (lf 6346382606463792283672) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 131953475846196) (lf 8523341871) (lf 8523341871)) (node (lf 15101313244) (lf 85222083837972) (lf 15101313244) (lf 15101313244)) (node (lf 3162391) (lf 828743699994705940) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1044917583901933590) (lf 1138821)) (node (lf 794689) (lf 7895918115857467949080) (lf 794689) (lf 794689)) (node (lf 869299194305118384) (lf 139651399532616) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 792723704772952100) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3244397) (lf 96765613752368) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 8855392002071987912728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679563) (lf 7822320302841473335342) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 936856485035114564) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 878301993364799516) (lf 1071986462277091436) (lf 1220629)) (node (lf 64324987297813) (lf 7896071240443822080028) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 9371909865326282195008) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 6789068426640514777096) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 204823) (lf 864786796906020910) (lf 204823) (lf 204823)) (node (lf 516139) (lf 7896071241543333707806) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1130484879725854732) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 8560172032700990390284) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 792723702961012772) (lf 1409359877)) (node (lf 810742502000967812) (lf 7379472332187444281368) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 7084333445201925619756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1130511269750145062) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 3277175) (lf 882806690624864312) (lf 112710479093893)) (node (lf 131403519221927) (lf 9371657643955939688476) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 7379562419573154644020) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855504637150434525356) (lf 138004279394374) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339658901) (lf 878297595452440606) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 8855392004271011168284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 9371900864724097204300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 9002803816279254106120) (lf 16577880243) (lf 16577880243))) (node (node (lf 828746454143238280) (lf 1008911880586788928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056363) (lf 8855401012569777553438) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 1130533258238197772) (lf 14832803997) (lf 14832803997)) (node (lf 70927023611969) (lf 6493992582353198022670) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 936838891037130788) (lf 11074183301)) (node (lf 1400875) (lf 9371729699350954491928) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 9371810775139363586092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 882802294390292528) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671480967) (lf 3473791) (lf 1062957271447289924) (lf 10671480967)) (node (lf 62125695688749) (lf 7379472334386467536924) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040730767) (lf 8855301946572114755638) (lf 16040730767) (lf 16040730767)) (node (lf 17114718443) (lf 114357799878683) (lf 17114718443) (lf 17114718443))) (node (node (lf 47830433718291) (lf 11544059948) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802102669479) (lf 123155906297886) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167513) (lf 1130480481410842632) (lf 5839167513) (lf 5839167513)) (node (lf 13798732086116386390102) (lf 1107960283043250184) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 846763051944411276) (lf 963886881576763476) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 109962840309806) (lf 12685058205) (lf 12685058205)) (node (lf 2089183) (lf 1130531059349127182) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 78073916080142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3178841) (lf 7231952435987167510576) (lf 11208302727)) (node (lf 90673421238059478307651620) (lf 7896071238244798824472) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4899512329) (lf 8855446056262632734764) (lf 4899512329) (lf 4899512329)) (node (lf 1621353597059760200) (lf 96765613572123) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 401421) (lf 918841536568459288) (lf 1062977062656868422) (lf 401421)) (node (lf 1466419) (lf 7822230220953321111580) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 7822320312737077985344) (lf 14027432137) (lf 14027432137)) (node (lf 70926084186217) (lf 138004548026476) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118207768879239) (lf 14362894422) (lf 118207768879239) (lf 118207768879239)) (node (lf 1405158271937331224) (lf 7895990176750040891422) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 778267) (lf 936833943771676680) (lf 778267) (lf 778267)) (node (lf 16443580601) (lf 9002677717688710758412) (lf 16443580601) (lf 16443580601))) (node (node (lf 253981) (lf 7084252369413516525592) (lf 253981) (lf 253981)) (node (lf 12953575583) (lf 112162400469046) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 1130531059751780372) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 1044916484390305812) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 1044917585512824854) (lf 1138823)) (node (lf 1368227) (lf 98966247473176) (lf 1368227) (lf 1368227)) (node (lf 106115624272048) (lf 131955086458956) (lf 106115624272048) (lf 106115624272048)) (node (lf 8929278100447367282850) (lf 137999715713060) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3162479) (lf 1044931879163985968) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 8855446045267516456984) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663115) (lf 8265060175009817395246) (lf 1663115) (lf 1663115)) (node (lf 7584194637) (lf 1062957274601717828) (lf 7584194637) (lf 7584194637))) (node (node (lf 46732801187861) (lf 918841536836894748) (lf 1099009159552991342) (lf 46732801187861)) (node (lf 101716973740197) (lf 7527172387765978988572) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852433477) (lf 8265060189303468556360) (lf 7852433477) (lf 7852433477)) (node (lf 132507057660081) (lf 7674521149379438624776) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 204821) (lf 1008913530592428078) (lf 204821) (lf 204821)) (node (lf 1548467) (lf 7896107270340352737310) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 792718755963994124) (lf 6510321741) (lf 6510321741)) (node (lf 14093889002892771967038) (lf 1098955282677547020) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 8707745998485074772004) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 8264916047727113371672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 8855220876281263800364) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 1130517866820010022) (lf 16443613413) (lf 16443613413))) (node (node (lf 918820095354028164) (lf 3219847) (lf 1107986671322316856) (lf 918820095354028164)) (node (lf 96218744414351) (lf 100066027552796) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960662733) (lf 8265006135112823734324) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 138004682096710) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 878307491057238046) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796967) (lf 9371909845535072895004) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986667591) (lf 8855446073854818779212) (lf 7986667591) (lf 7986667591)) (node (lf 7852433461) (lf 7674674271766769500168) (lf 7852433461) (lf 7852433461))) (node (node (lf 101165338624136) (lf 1144019869408149568) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362575917) (lf 9372026940224896368670) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 1130537656284774412) (lf 8523620447) (lf 8523620447)) (node (lf 3162371) (lf 7674584203072756809742) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 792724798580326438) (lf 1006706695)) (node (lf 15772000427) (lf 7822230218754297856024) (lf 15772000427) (lf 15772000427)) (node (lf 4899528773) (lf 8855337969871575646252) (lf 4899528773) (lf 4899528773)) (node (lf 7986798631) (lf 936845489918836784) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739465) (lf 878287699444989976) (lf 8560226106682844512324) (lf 1006739465)) (node (lf 4362477613) (lf 8264916049926136627228) (lf 4362477613) (lf 4362477613)) (node (lf 130855844003982) (lf 7896107283534492270646) (lf 130855844003982) (lf 130855844003982)) (node (lf 17114718383) (lf 1130533264412213352) (lf 17114718383) (lf 17114718383))) (node (node (lf 84022336846697872777953286) (lf 12080930868) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 6715389548831227346974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510256201) (lf 698140414741495816) (lf 6510256201) (lf 6510256201)) (node (lf 16577880247) (lf 936823497874341896) (lf 16577880247) (lf 16577880247))) (node (node (lf 8117414155484147122316) (lf 1144031966183538774) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 131953073193006) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 1130534357884059662) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 6493992585651732906004) (lf 3293449) (lf 3293449)))) (node (node (node (lf 747680011046158471) (lf 3342681) (lf 882802288686039088) (lf 747680011046158471)) (node (lf 97318390292645) (lf 7527172385566955733016) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028745) (lf 8264952088618760306734) (lf 7047028745) (lf 7047028745)) (node (lf 132506789404873) (lf 101165472202808) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 663561) (lf 1008913529116033048) (lf 1108015258624950342) (lf 663561)) (node (lf 16308936883) (lf 9371756723147742019612) (lf 16308936883) (lf 16308936883)) (node (lf 16174948553) (lf 9371846814931498893376) (lf 16174948553) (lf 16174948553)) (node (lf 62129722499121) (lf 134149009473563) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118209782145171) (lf 16107724912) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 7084360459103108497438) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 1062934733338279944) (lf 1810643) (lf 1810643)) (node (lf 135256306679992) (lf 7674584201973245181964) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 532511) (lf 7895909108658213191704) (lf 532511) (lf 532511)) (node (lf 17114325175) (lf 109964048269376) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 1130537656821645332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 1071938083765469204) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3506477) (lf 6789194542823244169252) (lf 1204363)) (node (lf 55528894341157) (lf 112160387203096) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 131955623329876) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1130533259848810532) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217674763) (lf 3375473) (lf 1071953476928258096) (lf 42334217674763)) (node (lf 61026184060943) (lf 6346391615862070296604) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 9371900848231422787630) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 1098986071620747332) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 83418980840616371656237060) (lf 1080953531236483100) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916265447573) (lf 9371846795140289593372) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726246480931749908) (lf 8265096218100487585864) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8892402629997261095088) (lf 9002749773083725561864) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410057) (lf 878307492667850806) (lf 3825410057) (lf 3825410057)) (node (lf 1564851) (lf 8265060166213724373022) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 1130511268005314572) (lf 6241820701) (lf 6241820701)) (node (lf 1148555360443547838) (lf 936825696897597452) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 1062939679261245476) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 6715398552731947221016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840311429) (lf 7379517379178834346028) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547813) (lf 1071947981182058534) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828892453707908) (lf 3441021) (lf 936849886153408568) (lf 918828892453707908)) (node (lf 8781505959783715651750) (lf 116558702215196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 8265060178308352278580) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194347) (lf 10402922566) (lf 16175194347) (lf 16175194347))) (node (node (lf 117110136283269) (lf 963859941058854942) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633258023) (lf 95668115193886) (lf 65424633258023) (lf 65424633258023)) (node (lf 135254830145746) (lf 8855446078252865290324) (lf 135254830145746) (lf 135254830145746)) (node (lf 16443547861) (lf 7674728314962298044424) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302683) (lf 963880284506996808) (lf 1302683) (lf 1302683)) (node (lf 499765) (lf 109962706092076) (lf 499765) (lf 499765)) (node (lf 8523603999) (lf 738675560569667598) (lf 8523603999) (lf 8523603999)) (node (lf 3260675) (lf 792711608333107214) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3260743) (lf 9002893904764476096550) (lf 1543626759)) (node (lf 1417261) (lf 7084369463003828371480) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 8265060173910305767468) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 1062946279485440048) (lf 15638257831) (lf 15638257831))) (node (node (lf 122889) (lf 13087473688) (lf 9076861041537218084932) (lf 122889)) (node (lf 132503030849709) (lf 6715398554930970476572) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 8265060179407863906358) (lf 1712209) (lf 1712209)) (node (lf 70926084202605) (lf 138004279591016) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 84023517546408279848181766) (lf 13087801408) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651826838) (lf 8264916051025648255006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054145634376) (lf 792718755695558664) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16577781975) (lf 9076861008551869251592) (lf 16577781975) (lf 16577781975))) (node (node (lf 105014031999119) (lf 1144046257687216240) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 112162266251316) (lf 4228309039) (lf 4228309039)) (node (lf 1056865) (lf 792714901499109396) (lf 1056865) (lf 1056865)) (node (lf 3178773) (lf 792714902975676436) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187370119) (lf 3514795) (lf 9002893910262034235440) (lf 110511187370119)) (node (lf 103915728511141) (lf 8855337958876459368472) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035209) (lf 8264961095818015064110) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145161) (lf 1062950677531951160) (lf 16175145161) (lf 16175145161))) (node (node (lf 1204243) (lf 734173611149213724) (lf 134149009473606) (lf 1204243)) (node (lf 31339638579237) (lf 7822239228152575868956) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353741) (lf 8855355995265201438784) (lf 132506252353741) (lf 132506252353741)) (node (lf 111225344864161882050265136) (lf 6493884492663606050824) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 6715326495144419672198) (lf 878297596391964716) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 8855247890182446678046) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 1098963530357309448) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 8707655913298387664908) (lf 2056435) (lf 2056435))) (node (node (lf 4362313753) (lf 86871619387416) (lf 4362313753) (lf 4362313753)) (node (lf 9371810785588483047582) (lf 123158187999296) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876163) (lf 1130511268676403222) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 792716002487304214) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p30186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2199c8990fd10cbe1998397065d49d62e4853ea4e7169c938c5c10bc949be09885af0a5549b627c91dc915717dc3a78883116e22aa935c5cf0d921e6a36bc3fb0dad49a63da87a91855061e0208083002e02e20c1c1870032060a8d4c75d2351499e10a804b045d499624784d4a4c7040c0a052618a0217aa35ac01f015644fa358c6b50bf61ac292fc5a1014a472c34e827324bb230440ec8a51039496e325866ea4b314842c85257812202d292ac0c90051494e0528f9ca49f493c53981f71425494634c912691b3494447481f711b149460fa82091269493e0fa8209172549360818180a49717e42fd86d8a49318e425e86b4a46707e45015133a2660aaa40dd2331035491e33792458f722212831c64b0c9a418a112c211006e09ac112524381220352920c5c90b2148fe04880b8a47b454c1d8872f05f548ce45e88caa29f06fc8a78590825304a4919523ba4762a5c0fc8a12a47707d41058bb2a38b47140fe89fb03de284a4fcc57513f148e62e185e513f315e426941e78ba2079a2f6d1c113f117ae2f685750bd548de2d591dca46b234c41fc393109620fa555c34314232334417c8b3105d27e655589f903de2842555c1f503fa2aaa919c5af223548c69189233041e07e45045233a46228440fb8a70a46307d41058209172107a61fc81e8a45f14dc20e86490cde221445a885908a107560de81d4a45b0fb436c51bba37648ae107820b040a27ba914c5c70bc9489e913820903ee080c4f15227a44e27bc0f78a08a44f07d40fe8aa2a44b12f43555223812202da910c1c3037a02da90fc85b114f22dc453521d84320954014521b867608fa90cc3ed081d485e3e887b98f72216490852158036185a909c65924231074226520f883a01a422748a9913222a2906c2170cc6185a3e1c8150f862184228520ba26a1f42904c66300de0922903c06b23a148163369203847a480689a8884a3ff216445a87d090db22cc43651fd9576081460551fb967207bc5d94229842245a411451f987b2102a8fbc5990f0910be20d842ea3eb107422551f3900647c645a8858a3df15f42c784c0a3db0cec5f651eb842208928f4c06d0109479e07480f701ea3df28f2c06b09a9478e1df8786a3c3106c30f846b085d477e24784c0a3bb170c2f251db8612188401d8226a3b3187c236866ea3af084c0328339047a47561b691d3901e22d441851d184a6025406a51cf8206050a05fc5d307fa1e8205dc0bb001e02fa89cc3f5227147362d684350981472e1e1869d0f1515a60df81e6895717148e344a5894a15a425551c98b421a5c89351c78efa0fc43d051c593f607d455651c3841608143d889faa383082c10281f913c546fe8df8d130f4a34428dfc7b30f52352a8deca970f6629c28ddd1bb13f2080c53851bb83fa0824588414b892a1e042e786cf0f420e843464145828a00440a54419842a011431f83230469105e20c8395082d0236046800d011546e6036808a8f7b014422147bb80161ef43dd44af812612bc05c51b78efa1d4c3cf857f0e65456616e9158a36b18cc22051b38c6a1a028d8c6e90c8e19c28d7c621044946b610b8248a357085c1a6824aa3530fdc3ce47e58f861f928d3c65f0495469610b865f0491462632386e50ce1001e00380012311468e3a18776a3430bcc1ac519f80a2051a8cec8051065466e45a88848f831f044398560a30b06f48c25199820606123d1c77d0f45465e44c8834848b085c1225191883e46428cac41f042a014c01451938a0e16428c8c44909de111a25dc639097611228c7c5ad0b21458e8c7866e9baf001400091628fc322dc3f04897916a225a6eacdd71baa16428c7c805110d463632080530889215643e8854a3171c641755163823a458c2b04805916e2012406c365142d1f1e3e3880c8133070c04c51898c3e19bc8b08430a30f226443951858b220e740eb51838cca092a126c21704994606081817ea2ff13ec2f247f58b561fd28bec3d103a545ee09d8129005145e60928135005145de06982530585074e2d781d2a2eb16b429441e98ba206fc06981e8a2db06f48b646d78efa173c36b87a0a2e70f2c20a516b837a45aa3f1c8990fc5223e456888ea2c7458c3f05171916e213a8b7c8bd103545b62d8916b879607528b4c85510fa202a8b3c56122cb213c8b1c8b710e144762d8911c8f3b1df43ce5161909e22dc443515f8d0e1ab2451c8a30e01457641488b3117d231e12982be91771f3446147c991761a643e488a10e09228e46388c9113d1f2e3e588a2a2b7448445c4b9983de2e628acc3c9081d455e1bf911ea2ab02bc0ea51538432086c1d847ef917a1fba8a8d1450815453e08581e6904f22f4413514d8842108c2c85125a24a1c128a5c69904e54526179914784a60f341d85145a24621128a1c3cf025e446a8a0c209040627c289fc1d503a20f3c0a3513d85560e441a1513b8b4a1e2289cc1bf02d2079a89bc63d088d44d645a880e9093234c20587cf8f9e2122440c7b9110217da899c7972263233c412c8a5104944be155889f10432324410512d820600a2895c1bf03d144a6283852aa24f1c043c591259142448e45e88ba8ff323243fc48d191a2200643f8800a2432324463511f878e103a88ec1bd01661fd61e881d48f9b1f343fa41d3837a04c40e9511b837a074a88cc49509a5) (ReplayFast.packedGroup 6 0x18cc340870f20920a943e148758e4e1d4443a88ae913b40f4232808a8fd7136c037901d00da3ff43f5903c89b7136c81e47c38f86090226dc08b08ae40d4229846525163c7226bc4d70b02136a441c33b23aa195a43ac89910be114241bc2690c4a128c96d47eb80d20ce40c9833d101e22d4418836e8fab1aec40b884111391956464883707250c7e41a88990fa9022e0458055208a40f432a87eb00da01bc7fe901d0cb21db43b7904d209614e4953872706820c7a427c3f108291fae822808b0caa40f478e876d209e4134961853710b222d443792c88fd3084c957474f82a6113a32ad03d083a0154818865500da01bc0358ffd203a3edc19c8659032614e4227885f11321fa40ed815e8cab40c481e80550caa4074298929b1ff914c629c85308cab3c7403992968be317bc9084531883a1964950833d86724ac2125c41b033a17c2045c33d1e3a411481e841d0116092c04180110a6246ac70d901d00d21964227885b116e213c458876f209514c619e8f1d208a022c125808300863f6481e8ffd00ce0634441424ba07a0cf478e9045011606ac7fe80670316220a045d03d206219543a78ffd0116020c23e8043206a3f640ce824b0a6240723a7c0670116020c43a847d008640d47ec81930a721faa32ad031207a062c65e847d206a491c0d38fd90a32092c80e874f209a1da482785eb20960cbc29685df061a3302125c41d042e197c125833506aa413432a85370be1491e81e8cbd03163ff403385390cf24b9c3289049248e196480e5247a09e177c2f5903d1ffa14e4818821704964b7c9238417204a101468552e7883a4b8e963844e90eb0cd419c8874997b062c9718ffd034e021c0208f7701de03648128fb7234a407465e92e6a55301a495492b0a5c7062c03380870026011c02190351fb24b8c80e85390cbe092c19a87eaa34f069c04448b18056011c2a3903490eb407410b91a68a6340d48188fd90a3221d4826876920960cbc1868a570a5b14b42bb853090eb196420e8537067617c628c803d0ac221c443a88b710fa213c45884310be21d42973c74f20994aae03492aaa5534aa440b474f80d21d3a65ecfd920621da482785eb20960cbc2ef830d19794b1e42c88b510de4b1c82748778086020a3f5c1010a3205742b087eb108221da972c04301114b8e81883390cb2019c20e8539089e217c44c87e902ba04047ec92e18086021a96fc7630a894b660cb8fd89c3714cc29b8e1b0309046601c81010a32071c08c52d5883e111a950d2a1089d4b4e2d781d0a59f161c2c0853ea577213c45b806925754afe9218fb6a50b0e6415e47e7916a1f9a19ec33d208917de19c823e867b068419e45f38b0e14fa19ed03d00ba220c81e833d1eee4a0c95f433da06240f402e85f7067a3ff407a81cb25090cf630c85f30bde14e419e844f209a21643b488b5209621bc31186290ac2411c81a8513083e0134965c4bd08914afe0759285a50a409293fc41f009a4b4a19ec5f30be217bc29e927f067a0c7e43092bf0ea10c6618f831907614a1602e807d250a1f6480e884110c64b3a955d2a72542195a942c05d255601f2441c76d209a1d3e82792a70a6e216445a886f258d136624784d88bef4b2c96a928520621db43b7904f209a412c393903d083a4a9c29b865510b6218445b887d11062054458874f0f1e1e44824865b248e1c3c80e8213047a17dc14c86830db14b5602d805725b24072942d2852079195e1098656a50b4b2c02e9285209a4b5480e833b2562205c420886325854a160d292df0cba017410b824b066a0d549678ffd10b2217c29c88b511321f443f49284a5bf407402d92ab2426218443e881525620ce47fe81a5039601f296ec84f0a3222dc4388564a5b71a1434f41e783ce490a96ccfb7234b0ab48d252d78c0e182401452a1a542218296ad2cb234a0ab494b52d3897a1112968c6510d754b3e9239049259b194490852cb81ea4092964c1a1258f177c2b152c58ea6185a961c05d254d4b0645b88830bed4afe43e88b0a57b085c12552bb90b6484a90dc21300b6195e32b921aa5731a1c35752b7869e092a8ccc1a923310dbe201836ea56b096c1d852b38066151a958c2130cb208fa8d5c65f23554abe14d823ca55b2184950823ca5571f64954c84110c6484a953c41d0caa14dc2275247855e4692831d06308c640f2831c055248e3c740379062a48f015406f8fb700e6418e831924720794a961fe85d30ad10a16377904e84f30a1413c83b0a54745c442d52a190fa2052949c861252619a294fc00d002e186c823861f051240d425e80b8a53b186c337529b80da3c7494cc071252f037c7db5295a52219ba949c87d11154a468f888849c370d4482641cb805e3f640818033206a107c941802b1c36386407a80df204a3edc0488029043608640e583b103be0ac492141cb850a072c92b528f853a08f22a3c41b0c52145c21845458a8a15fc2a3528d8a0e150a945c047010d4a26394863d0c2d4a1e28c8430a26f107c89b528580b20574001807ca50700c40168f7682b3107422781590666217a940c1910a7229ea93fc6550a7a113a93ed25b00ba222c3ebc07d06bf21f43eb435d86ba0e7c1af527b808248fa8edc21123b522b6109833b047e480433847db915a1f6a93cc011001a05fa93bc00d0301482e109823d2416)) (q (ReplayFast.packedGroup 6 0x21fe1e1914a850b107c142487d8082020a43dc06b010521e62318cc08f87196c3e148378dc620da19ec069067921ae10891ae909716c48aa42238422088a110c2110441089e1088226839306e40e4442b883610aa216c41b085910ce20d843283bb06ec0ee42418426090211dc2130475113e20e844e847b084c11e4451883a114240bc46d102d1fde42587f6907721fc41d484190fe21aa3e2c8410f891f6642087d890c321f44304869914a21a23eec8a50fb920a645988288f7f22f43df4867917a219a2b9c8c90ae520ae464882a907b226445747b7916a1eda2b9c8790ae520ee43d8572872720f41c9483990760e4a3dfc8390725002e3df800a8f6f1edc00547c58f8a002a8eac1bd25a546e603192cca36b16ac91451b380d24ac28d5c4652585469610b9208844b189c112519b8efa49aa8c6c06924251ef620f87bca2b30fb48ac5183883e46d28a4c65f23651fd60de87f4821b070408647338efe1cca12ec21904b91e6e3be879a8f3f1df43cf47a18efa1e820e7c1bd039d07460de81d083af06f40eb4237842a08da11ac215046908c610a8230846708541194443883e110a224c41f08911a363c0868c85f7086c17d451188461442117c215045d07960df81e483d706fc0f541e3837e078a89dc3c52275111620f84448883107c220504d80ea460a7fec07523553f6603991a4817f1df405f4f1d883e463242cc06300d23eb2142c4b50889092601486070491022e42c82851e3a3ff4036808b0cce3f64240444b8c96107494a844aa07b141c29f4859850a216280ec16100510a1681e828500d240747fe8f1d0116118c0c5864b083a01b48c1904d0a6e4b1c225506385fa498a70cc1ab00da3862827c46d2531412e0d591b8847f19341099287047d41260378217055a092214bc4970b210a461488399052d3ff67fe828500ce40f2823c54722ca159236ec6dd0cd1111e236844690b3023478e4817807a111a142c28525b221647fe8f1d008601b440b50358aea40c62bc84d48a63192c298919b24b521660c78284901f18e493f474f8426192c20e925b110a22d440788590e9e08fa812c3f3229138660238088902f0a140c5808289770bf40a3444d80de32f21b7c841102d0a1678e844d050a40f40d38ffd0a72022c231864b25cd0a16045903d08c63c7422680430c9610743338e1906de40c47fe8539089e218442c887d116a222c43785610a2640d4812808d0106120400e8019028e050c19283812096187433486db050a0bb48238289097644fa81ac08b23aa413a818cf1d089a010c41ac06d010517de2bb853e86df20d4045903d08c6192c20e903106de3ff429c92a10bed0dbe81e808b08c620d478e844d0086192c70c806d02060dbc8128531116a22148ec8cc1253a19c481a904b208e1b6c20f90630a4a12ec89f91ce8a63084c20e880f10b2481411f436f889a040c78e806d206240f40458463106a4aac82680430c96107433392032092022446e88df0cc212041b78530a40b113c19a8533030920d680e8f1d00de21dc226436f910a222445a889910b220d4227853306de0612901c21323620a749014fd9808e020a7bbc48f098921ce109829d0dd24812226d03d0116118c325841d25c6022c231929f1eee113444c887325353dde04584630c964a748238f1d1fb24a6481a8047083e3864289854b252e12ec7bb81d1038e17ac561529f8116118c922c64b24894a6e2b285df209d4a6601e91d922c2111a947c06f01054a2603780868caf195c943d2010cdd460e10b835523051136045864b083a217c2264247842e0d3c3328246a4b31744924c48f09a51ad62d886b4997b085c65e4f1d9e3a022c23b81ca888f106c30f92868397072c2998f1d0116199c81e8489083a192c02e844f10c2216443e88b511161f4466088b120963f6492d91d90c3240d420f8051088d072e04581cb209a199c81e8489248f14dc60441cba48e072c1a892491fb24a6c8cc52499e3a40f402e928f1161491e7fe808b0cce40f424485391811462620e9246a0c70a249245045820e1642291c52324b114c6045866f253a1874823904b25121a1c8249189209d072e78e9031034a40f402e85311ffa4a3c03e9299039514c678e903d00ba022c3338489034a411481285310a7240748318c91055a4a7a218c41b08614a0e109823e8bef084c32685f6a0c70a64045864b083a3c7402e844f10b222d43e8807d00064a0c0ac906303b2030c95f5297809a4a5a956c213259a0a94956529f855e135a90bc64b242d418e822902501164a7c8315297883e022c325925b253a18649659046a51f1f6442088630116192c90848b1805e22c2945c0cb0051491e29c844ea3ab1bec338504581ea3c727dbc213251d024e04985909c37187c32386e90cd9330630e925a997b199495b48b78d121642458c19500f922768b0925a90eb1a1c35547eb835a4b9226dc5ad0a55111e292844686df0cd41b7408ba08a40f420e84db00aa227478e806d00de3ff480e8659011640c43b6876f209a412c29c834110e91f0e3878680811740f426d889d1e3a01bc80e8659042601ac7db806d1ffa015420e90450672022c32d865d20924134152853d0f85022e26d889d1e3a01bc80e806d1ffa0ce481e8659042601ac7db8055083a022c229904508ae14e43f59035204a) (ReplayFast.packedGroup 6 0x18b424f90511f4a011437cc281046503fe338806d013e03fc7e94671a03243dc0048ff5031a0404062809f1fa6196429c81db02b1114641e8539060b1f0442f42a180da06ac04140e58c9a031404f8fd300123fd41509051008a413c86f864104660a0407242a18c9a01841648ee900761884228886b044e097c1dd83050cde221489a9283047a0f7c14c82a505420b9c88686550e22206488280f104e511463269162818b0314885846321ed0316062835da1be115c87b40ff810e0104072c0d91f49031606291050e32114c04f8fd300c2084c0048ff5008e18cc94982850d0201b47d2864521ee40640478035083a040429c87c510c61142062c45d21ed002602180092032017e03681a7010500260a68043013e3f4c0ed80e5220a43dc2a285390012442c23f9289011a41b40d690c306ba0ce49578b82801343dc29c814d0a8a0394882809f1fa6076c0c7805f0086118c325883d02b2217442f886101fe00243ed9187111619c423d90df0c3e1be43db92af018a24fc5078941175a0a6403f82e7005203647d2820501522aa23dbc5d50ac51be636d86688ce34abc5cb40e5813e03947e941198ba215a204fc06b0ce23fd437c910b1fb241b494990df007a146443d8045008241447d2862d255a02340c5809f21860c2411388090fc6071c08f409f8c5a146401e841b0426412c80c810100ca04643ef87e50fc61edc405885323d6027c21952ad88a610c495d90f690f701ac043845310f54a4e023847d010d1be637c8fa525ce19c47fa806b209e437c023808708f603c4882467180d6010c043808308a6062c0d3887b2032437c23d847d220a43dc338910a90f701ac43d929322163f64836808708fe43dc95692eb109a4bf47fa81a72032151429c930306c60d7419c8bf0a5fb00f428c842d08621264316927b05024142973c6450c9a412483652ada5fe4412949d0f710f6192c97391f1107a40640d393008df34ab488286f901220104035808708a64c24828862125fa437c20f90f70c9619b444291f125d620f48369019042e0ab49498244a5fb4c24828806b0082021c22992ad220a1be497e930520da1914824530980d601040438453255a44140488281017208cc2fc84372092437c97e906ca60f04bc1e785b122354ab60358041255a021a982c03f0c4219b44439171100a10bc8f5849904be49ea956c06b00823bac229847b21ee437c97392eb20da4124156860725594b9e30f92e6a60706b48615301a09e3fd297ec64d25fa109404384df0cce120297fc0f11f494bf60208fa523121be637c9114897700fc21882270a2612ea900c64d24014bee3e987d1100a44d411391eb047a4a0c1dd830504a20f7c3df88b1905a0d0a264c05b1161130e261857909914be632c8069053a4a62956c245042e024494992aca5ef1aa438f52c3a3be123c2ba84d2849b0aec331824ca35f0aec8d752ad848a490c1fa81e6a52700a40b980d4a3134ab4940434b8696022c26b8d231f5d20f603391888ea31c9c2a38751107a214a93fc379081d480e40e8838a27f0bcc1944fbd8cca46b27ddc25b0c2d3ee644386689f6b4a4c9084fb380de480a7d8c52508913eb630186aa9f5745843344fa987de10527b3c7430a4d23d62bf852890df0fbc89f48598b62484a339c49d23c10d2e7dc92c31f5a3ed442c8659069517c628c818d0ac10d2e3398fb508a6022c1a58fab0a723ef497a844e8697022c33985dd08fa3ecc7da845300da17c443e8f670072127c43781a3032e3ec47d491990696493493f835122563eec2ba85810a6e1304698486f80da36fc43785130a323ea4021927f0206050c47a88f7150e1ad4014486f8aca459421645f18316069c7d4803d0a321594438886f22e247c42f884309f7b17740c785629f734b0c7d68fb91f7a3ed297ad18710bd3ef6045867308a63ef2966d2a70a6e4b32979c6390d554bc61928526a5bb4b7440b529f8b4e14a2900d29f0dfa4802977d2110dce4a4a7decfbd25db2214975d1f123193ef62f786f91f794a5632592110c3e4a52974c5d322554b9e442925aa5c71874337528180724a0296cc62908614b4e02386330889484e1e5911a9c2f0fbc0f14673a5863ed49098fab0a72385c33952cd90be461c2b152cb85ea0432964c041010d4b1e28c92a09c2f022c70b92c381ca022a95fc2f9021946962d881d09a470abc8d24673811617748188d228ce3019c29c864b089e217c8c385dd0ac517be33985ef0ce14ade2e381e4a563149489b4e1788ba3ed2249c4930131385670a8e170b214abe2e881e4a427022c905804124254ab68b0929aa403480494d52a1a536187c01e888722e210c294fc0610536193411e529b8c3e19b2940c49f23c11ca63bd87290ef1018e0319280a53348148c652978c721112943c57f0b0e1352940d18d0cb20a6c902527f820649340c283f524fb171c895526b866a1d9a92fc5ab03a1484e07280f11ecd482e0368086a41315fc295520590c60dbc11e520389ae0abc8d7c663235945562e19264a29717441fe912a80171f8c005513f8ba244aa7d7c0e501f63eba818d1dd0b8640c20acc06702b122b632688ac9193016c90548bd88ce49f245ac1bd227d21ce32688729167193490146578c9a195a457c6512559220e02d88828233065c08c48a588ca4a0244cc3c324bd))) (q (q (ReplayFast.packedGroup 6 0x7e458d8c93223a1ae416a8d1709ce4ce29aac385267d4c961e482dd26494d4e2838540a6a34d2c99f81f91a4e4d3e171934d870a105a9a5d34503de2aea9a4c13706594d1e35c88a2a62317f498853458b564d0e2e185e6a683139c8e4533f83ea287299ec5ab24d94cee1c08416a6731a5c451c8a30f2d4cde43384a6a66b171c89c53278e9a0bc4993533387d60dec2095331a2ba0c4a997c3a7051d4cb62838526a6570e841475329827a446a98bc0a7262d4c9e91a8798a64b0fb420a53238e9a1e52990c2f10ca94c7e2e085e6a62f109c98e931709494c761dd859b014e4c6e08b81c8a633169c2f3531790d21fca98ac84111854c4e14682570d554c4630586aaa23f0fac1b9911ea61f1a747d3530d8c6a08c2985c5ab22d54c262d581d4a60b0fac1bc8412a3ff016c232865900fa47fc22753038c5a25028b3c19d0a3200f48b38430a60318d497fc04504654bf67e9830b23394bbe01f8fd322d2151a896c07122594b9e0838028a5b3196411e52b1820a0bea126c07304993ee62e6856890730aac41288389f57193431086fd0cd900060008fab099e3ee2956c5c50f3d4a8e28e92d8a35f01cc8d751db86be222c88ac64d0cdd444632691d8a21b0ce40ed8b42a217195440c8272a20b1c3434050f7809608ca86fc65511721e1a110c3090441426e32d8680829f19040a75051809e476a7fac5cd22551cae39582fa9f6b013c31f832704693ece02684429f4b18844a04f5f8c82014c224468b8d1609723ddc03300f9015e31086470dd21f8c4a0400180023d7c02b8fa48dcb0c8c11a414f80a64b5204ec41d042201640168887110a222c40291f106be21ac227807d029e02743dd405780ae442c0008f5f08ee43dc0008f5f00ba443402b910b0c8e3ecc02690df0c3e3ed402b910b221a1b9488a4fb3a21a00047af805d00ae442c3239211213644140008f5f00ba218c43087d911163ecc02b910b00023d7c0188033005e414486f8ff50c8212d4224852510f2444284dc0011ebe0174886805722164a8c30c862101f2414437c909aa547191c977405780023d7c02b80f521354a0e31984790509490602892b0850b01341424fb78ca63eda8edc63520db0c8411a4fd386163f4a80cc62d085d3f4e31582269f67068403e4fa581d23e92776c71908f21a0202bc0571f663e92248c4910d190566179835a80af00047af8057005600c4776905080af406402b80011ebe3f4c83681590fa2476c03e4159a21a194c02b91f121ee05649084fd3a032015c88680011ebe3f647e991db00fa1f448f891b921ed476e0ac90f6a33b46741b6405780023d7c02d805720da3f647e951638a320d72861ca270f4a28a280cc00103423d7a0acc0011ebe056422d804d21bd3ee6882800101ee3d7a7d9c00101d23d7a0acc0011ebe114c230845b02b13eae7e9800101be3d7a776c2810fc93ba624c9211254610ba5cbcfab085d250601b826523d524fe01e8309044d12ee01f84590976089a43dc16502190316022806f01891f9631a82328fc720147dc44bb900a221c92d44478a0e4902072c57f0bc9002642b87c7044d0006004909b21ee111c82880010056011c021804121be3fd47d284570a3209941ae400181ca43dc22380012216002484d84bb08a6117422b910521be18cc14280ef1f4912ee07290f7088e00048859051097618b43f244bb8002442c828806d10f61f7c3f190df020600fc7fa84bb10b921ee828800921360bf441a818b034e06ac7fa90c30076100c07fc0ff044d217628c84308fc701b43ef90df007e1f8c25dc8570f8e089c04181a7035612ea3f2c7df21bd1f8e01f84310a2614647fa81a7028d1f7e03692928977430c1848ff48003414432584630c421f7c15090c30cde221c4429171100a47c48ed8ff5034e040c25d90df00020bf418581470a4a4442000c227000248423efc009213600ac02380430082437c7fa8fa50a32099433847dba5da19b2223d0f701ca1f6c885864b008a01b4004909b010e020c0d38ff5209e437c23d84468fb70114072806d0012426c043847f088d1ede3a1852c8ce311b41ae42b78612476c07fd19d06e1039607f80e482b3441486f8633050903960728fd281ff03fc7d28041203201ac043808308a6062c15b906d00ca43dc29c8659089e218c1b7833d218606b47fa810102b20764921829904790ade15b90f6888f03ec88242b780d646bc88680ff1f4a01040438453012240640048eed1dd6019c29c8651089e151442d886122e2222c223910b08fa031432f90df20a246b4316803f085e0adc24c80b924460f441474447a21a01ac004909b0cce1ba4612929b0e3e1edc86f435d8c5a47ac8b4843081ff0024077909a81cb0024071909a818b197c31a92bd235a08d48128232813f190411a4009818a41b4037800901fe1edc1ae4009813e3f4c3388fa501ca0314836806f0f6e437c0048ff50ce23e9401a809f1fa6348c88690f72372216c8b88519088e10c488586190cbe1f1623f87c18e321a023dbc04708f6021a338c09f1fa603148368d23221a43dc8dc885b22e201bc0048ff50082021c07f847f08f6442c40b90de885b190411940ff813e03147d9906c81cb037488240c5818a00247fa80e5221619c4036929321be00f428c80ff08fe441487b918d10b645c4218842d0c32) (ReplayFast.packedGroup 6 0xa4c9e387e907360eb414981c10b0a0e8c0e182a512fa37044c28dd5057e085c0148e3f279236c4371898b12fe36a46dd87a1131a1e443c18db90ed236d29e4c1bd0146242271fcdc1037a24240518dac8493085c1244dd5a782163c2c284dc9b8337549e48dac92fb0a943f4839b075a0a4c2c781c1074615f40e184c7083e00a410b82bf278237044be8dd527a236b26eac26504d238726e0cdc1053e0a6c71f4dc18b1e16142be858b1b820a746ea53c1838606fc06a42a58fd20e6c1d682930b1e07041d1857d038606fc72f8d971cc6383c9e5826b098e107c0148217057e389c4be82a501aa370a3f4c39b075a0a4c2c781c10afa070c3f48e5f1b2e4f04707826b27964f3426353cb9c1e09ac0e081c3130a128c9e68e4ea7830e6c1d68293278d1fa61cd83ad05264f1c1d1839b075a0a4c9e093cb057a1fa42c781c10afa070c9e88269279e25f4014841f098e26142518e2d053637129e8cd951b16364c14d826712f94f3e3f4826907360eb4149894ea78f07040e193c6a7971fa41cd83ad05264f042c7857d099e131426781c103864f2c1348985278a128420f91951c6a3aa4014808b0cb201a43008225088a200c3dcc4530f714f2e26781c103864f2c6c98267130a4f149e6c41f129e00a29e5c4cf0382070c10a919500524f144b453c7846608542ff8028930b07040e18985130e00a29e2d3c5094212746ce53c59b4a128c74747e987360eb414981c1038636b43f48029042a3874132894e8fd30e6c1d68293278238ec6d6858f0afa107c2638e971d6200e432c8069278a3874132862d130e47ac24f88031d8a44d43f484cf1ba14f060e081c3042e00a42ff93c11b5a4f1c1198e1ca78f09944a853c18afa163c20f84c72782099c3138987278e36746d0803f279636a4379864b08b21f8c43553cb8afa163c20f84c704ce261c9e38d9d093a4f2c6d253c784ce107c01b84a309423a3c9e38e9327971c3434b898aa78f099c20f8e8b0c4e1bcc325886b0cd72014443866aa78317fc20f93c704d2261c25182331c2525fe1cd83ad052636b43338d971b621c7c9e0897ea78f08cc6c9497f9b6236b430d839b075a0a4c6cb81c10746070c6ca82bf053a25f41338d93232a36746d0806908b221ca4bec1c1038625fc4be8028a783186c36d81c10386085c014841f1b3a4f1c9e093c984ce364a9e3c1c30382191c10b823100524f162ff82328463070c0e091951b3a00ac022804f1a9a363423892a10cda14744458db506be18fc9e181990462366a9e1c07d00ba36829e0cda108b213dc4c143058a6e0c1495353af841e4eba118c32304611a8635086a50c2d4efe2118540a77b18e431b8526a777086410b82bc812f16bc04b80910b220e740ea47b7827e1eda9dcc17502f600a29dbc3f50b9a05f42b453b587ea05a40f153b38b9a05ac0f253b18b9a05ac2b44275815e075a138c275071609c226cc4f309b14ebe10281f915454eb61028910a757123c26353a9a1ae3d4c22d90e8a5731c2495c53a7825e0cba985c3b705964c2a9d2c6370d5a4e8e3058744846f18fc11b53958b921372162c75b0b961e7a160c2c507420b022a1c5c902ca150a9bec13123a94d9e1e79394a67f1d6c8cd530b84a209ca58dc6cb16354c160988528968f05bc0da4b1b87f61e8258bc5ab22852b8e5719367168d2b8e5a38ae3162e2c6c9b783cb26093da61f8939a96372c6c5a38ae31ed24c160f78b1c9ed32d1c9b78b1696372c6c5a3933f162e16ac88d8121025a4c2c1c2934d26a24c7c2f5930507da0b9c27f80b9002e021c0c481b4986309441668898963f143c0864ae3968e2b8c58bc1f918152b8e36d933f168e2c6c6188b1f09564e7434c93750bd616a405d86b10dae133c0f78b1715c602940618f68963f4df458f53a1a6f20aac4108818a6fb2c6c5a386db267e30c434c87a526fa4d0a9cfc3ed18b14df62d585a901761ac40f78b17014a3e9a62cc38526f9314e164934c986307bc56783cb0b564e7462c930526a230fc1f68c3101861ae43cc931f18a51e662df83e90e9a1e629cec5ab26e94e6e1e3837f08254e661f485bf0f2d4e5e24b8098a72b04bc0e753938c7608ca98ec3c1263a1cdc3fb88c526ed4e462d0878aa71f0944885434d869a01d48c0538d859e4d1a468c72f25611e660aa879911a207729c5c655103209ba99fd33f168d4e261c08412a70f173c8e35385882e104c1f682e6a70713fc2f553818b4e49b29bfc5a7263d4df61e58412a6f70fb41708414a6f309441678272a6ef1a742d0878ca6eb17142f351cb8b42472a9b9c2f10e6e4cc28d4c6cb23511a8e35386a30c2d4dc61ee8794a6df13e42f5527f87d649fa9b6c3bf0e6e1e2258dcb1b168d4cde45187010ada4cdc450536b8d7247229b4c1b30082482a427c2e3109d2c6e58d936783ee2fda9b2c6b90f2d1fe645c87f903b94d8e8a8878894230d0c5088794a6c304dc295535f8b561fd488d8049015204840145331877e4cc43c4535d8c7a11129add1210f2d4d2e2e285e48a17142c0864d17870a103a5ccc2931a2e0a3258dd33f07922c6c1f8935096374cfc58d934b163f2e649a28b1ea6974d2c9acc3f126a94d5e8928784a6ab0f249a8c38508254d2e0fc8d2896374d2c9a8935522b21e9458d4d178c7608d2649c12f06592c6e2df83e903de)) (q (ReplayFast.packedGroup 6 0x9346e440598066187c40b84310a8e144c02c80e91b35016607581bd1b1a36d41928145031606a403e80591b211bee0e081bd009e050a329c2a51a9a358c32986490c9a360c65e8d5a8ca700e430f81c1037a19bc82788871aa645c440284310a8e4c0c2898d7f1ab20c940278148854b187c0e081bd0ca619bc8278887111645c4402835f054a35346a98039260610c42a38d590a2635fc0278327864e0522329c64b031a17bc445835f1ad60a9601981a501d24f0a0c6c64b0df63afa032cd970ca60a9472d82310e9e019410a82171c1e389c310864d0cde221468d8e5280cb0194452839b0746103c0c648a5854a396c11887e30e9f11b471f91ee831b06f40df9227038206f40e1808100522414101895e80cb365c0e081bd038601943a7818d1bfa22946fa81ad1bc2071c7108029123214e47294e21837a240a6fac6531b2d23c620f8486914b365c032818d0b0a162c2a0474f854a396c6cb8e211c4e32f4735874f08c6394a3a7cdd51bea36ea0c6c1ab0ca501960e081bf00ca06040bf83510b1649d2032c1c1038637f4452818d083e019401482171c4d06360e0857d0b16070c727874f1bc214a428c818d11e623c4014474f838206f42be858b02864bc40a040659bfa01941528e5b046222948f781c10386107c8ca80291c1e188446e874f1ca547be229846d08e63aa67278e571d3718e462848a5854a22946cb4e219c4211dc2368d5f1c7f011c7274e218c9a37546cb866f1beb221c8b88df50ca522967298dfd1cb606f42c2858b0c96118c29c883d0a82216c8b88df51abe064445289f7090e10e40518a849beb011c0218e4f102e37826eac61f0c42393c0298e0e9b7719243374c5189661112152cd970b1e07042be81c3054a3144014841f1c9e36ec72b84c1093e395c2c2857d1ce2178c2ed89c69b77365c152897d046218bc3898dba9b83017468e4dbb8d0211fc3294db99ca6107c72785850afa162c3b7876d1cce149c735853f0a2e14dc4e74d1d834a01f268dc2171c4e01a432c81c1037e44d48f8883d089e37f42998189066a46ca628cd97042a0e6c1d6828d037a25fe4a780a1120525f60e081c325ad0a966cb82a50ca51fa627786808c4f1e4468d42a5854a08c47278045008637841cd83ad051a365c0de857d0b161464294897d1cae47bc24f87e90c4d25f631785850b161c4c23f86810cba394c735853f08ae14dc68e46718cbe1a02152c2311b2e0eb41cd8053051a19c4152488d8a6e47fa338c0471abe11e40768e56854b011c6af82a50e2612cc35842a59cae11d43f14231854a08c46cb86711c9e011c32946718462365c72f82a50b1e06f42be858b084a128c263867104d6383c0278de10a5214643f4c0a1164119c62be858f084a131c1188d971cbe128c152839b075a0a4c313865381d2357a313c1bd15a2010c0e38de0845308a42174231854a00ac1cd83ad0526163c2be82311b5a189c2638e970ca635dc02280431b8238746f887e901e63b1423f8ed50a3219c23f4ceb1037a115c56780a318a11f8e0df8ae28ca708c40758dac8c4f36b402380e91aed08c6152839b075a0a4c2c7857d046222344bf8db9008e131c32987e312fa375423f8e930c4e3a2a3f1c2690fd1194e2be80470086163c263897f04d21f8c25186531b76379a3f1c0470fc637560798e8e8fc7133c06d8dc48c4f189c379864b08c61f8a6ddc58f0afa109422b84c718a11f8e3f182249b730a94118888d07360eb4149897f1b62133c06d8d509b6303cc6b74653837a194a4bfc02b0b1e15f46a68047008a010c2638d9d1b82364c4bf8da91b624f146c68d9d0afa162c294851918b536c66c68d9d0afa162c23f870d1b4236ec29486f508ae1464690497f8c4a1bcc4358805110e368422c864b0cd9225e07c8da4911b03ac118888d01c2362a446c0f9099e3692403c46508ea3aa23eac89310aa10ba118c231054a00ac3ea880712fa099c31391eb1006225c4468d7b008e3a6a446c2990d0a1b8c35d86511ad6011c745480787360eb414982990b1e15f421284c7100e25fc34286e31b62353441b888d112e4b446b54db1808a26160778d9292ff35ec0228e20900f1894015826723d6200c4038897111e25fc3f48db092ff1a1437186bb106e25fa4bec97d00a6011c6ac497d9ace011470947d584620a94015897d1b821f5431391eb1006225c14c80eb1b621a1437186bb12ff19446d0497d84620a640e081c3232a03ac6d8897d0d0a1b8c6d0865100ba1aec908889b90c2226a4becd9d08b636823eac0eb1b2508c6118897d038606fc06d87d501aa35423eac0eb04630e6c1d68293054a08c43ea8dc107360eb4149897e92fb0e6c1d68293054a08c43ea8dc112fa25fe0de81bf2782362c14f8ac903de2d524bec57d0b1e0a9402384c707360eb414982310faa37040e181bf12fa0894403888f106e036c06a8dc492fb011c3f48e128fab37046d8858f037a15f455887d51bea014426387e91d351f560e38db084630a941cd83ad0526163c0e081bd0afa070c8ca804f098e08c474d8db11bea128c1348653838e2b42118c57d0b1e070c0e09195098e0a94022839b075a0a4c34286e30faa36746a686250ca636548d686450cbe08c46d447d584d21f543f4c4a317811f560758d668ca70a74329805b0faa08f2152c39b075a) (ReplayFast.packedGroup 6 0x8c423d8d77005a3ac402e84791daa114c0e081bd1a3601f41af888b10f23b9429283269a37014c06e8ec5046211ec6bb81c1037a062c0d28141064239fa04ec0dd1d8a08c423d8d77005a346c6f8805101ba3b14118847b1aee00b468d8df108f23b543108eb10c96114c0de8d4d1dca21e4443809d117a2014703818b20c6089a6a6cd1b1be20374762823108f635dc23c8ed50c423ac40e081bd0a4a050c0c588bc9a370374762823108f635dc23c8ed50c423ac40cd88bc846308c43f18d1b1ba201ac6a64d1b9a363a5c06e8ec51af603646d64d839af636b26bfc1db167d35366a68eb09a3706fc68d8ae28f8318d43e04d1b88ae3ac23e1c7c309b908c668d8ed504623a5c23687e2846308c46bb8d83010d08c668d8ed50386070420f8d830052085c71d864d1afe08c402d8d8b1ba23ac423382ac9b1735fc06b8dac855b070c0df82ac9b07070c68d8ed5008e35dc6bf82311b5a06fc758864b08ce017406b8dd1055b035414c82ad2422481471d4d7f9d62346c76a81bf1afe2b8a6bdc04d1af535fe06e8ec508ce11646bb8e97008235ee25a92209a373ac40df8ae31a3635362328d769a374a4c22b8e9699334aec80c40dd8b1e161426f80dd09a931f677287691dd5037626f80dd1cbe31f403580f71aed31f62c78585038606fc63e80d481bb326406e8dad09be0eb41cd82c9051e163c0de857d038602ec05a804d097d326606e8dad09be163c0e0857d0386012c68d91951931346e26f858f0b0a135406e8dad009606f40e18d1b1cbe0a0405a4d1b80d603e46bb4c99897e48824c2c585235e134a06ec0dd01da35da06ec0dd1ba2137c2c7809b0b0a01ac4c2823118fb0ad42694c5188d646225e5c6e5046a2e0e190852a930b070c0df806b01a9245e5ff8ac303e22d3a423c5a5078a1e2a375c81d108d04761ab83391795002e005811c88bf1d6c29f42a59706030c63e406580b201946cb80e901b2357c0358dc280cb03d407780e31a9a01ac6c5405984620164152806504cb18e4023847b18a101961528065075a0e6c1d1845f042a085c146894f0dd6099448b93c1099e0afa48bc2171b2a0e8c9dd8d8b0536254a375c1bd120608540508d9288bf01640328917008a261402c891707360eb4022828d1932010c032845f04ca363222fc39b075a016448b8045051a010c22f8065037a06fc3758d9d1a3602046b1c46d15c5346e6ce857d0b1614a40cb8519144132660de81bf167a07bc55846eb84ca1baa48bc1c10386245c014497d8a72273a48bc1bf124e06f40f7890488bf117c6d480ef00c9117e15280590462163c1d68585074618bc389847f0d02196c32f82bf27821372152c2a508be36944528065235e036c6e6445f80ca03cc03282a5114a46bc22f47e981462f023a8c04303650a96152875100ca03cc6d0445f81ce362a152c39b075a1fa4146875100ca08c4079858f0b0a36546c9845f1b520a94269445f88be4bb47d547e98b1e161426a8751038607048ca858f0afa130410a8059008a00a43f4806501e636746ca84550cb201a40e181bf01aa0a6494c47e980b20e6c0de83a3037e3684745849f122e24ec0e381ed03e2379c47789a9035a103a3a8c059046207040de83a3038606fc3a882150c7601140148235120a249c0f681f111be455c4af47519b4a016403283ad07360a3404582650ea207040e1894f12a200a23a8c1bd008637ac375c1c715610a9631786870e0e1ab202cc05900ca0a946c846538c5e0ea42c586870c2e1dbc3b68732854b0164152806484971c1c355405980b2366c329806504620eb41cd862f0e261fa41468d1b1a9a25f46b58d7b0ca2070c0e091951ace00e41d6839b0746036c6a893c1057e4af419a824b1b0641343b687631aae361c2088d630a721bac2028d0c84971a0422985370ea235fc3b78fb51ac6092c6a9497d9af6070c0e09195075a0e8c32f865d12fa356c15f804f053a354c6c18d6b1ace16142be858b0a7e14a428c8537193137d615f93c09b9318bc7d686809b6300b40198d9c8fd308c431787130d621ab430187e88ca708c434387090ca636c431786ac9b6b11942378e8a9b6301646cdc0651b5203ac6b94653846201641d6839b051a366c384863b0ca6070c0e09195037e121c5714d9b8cb608c4343870907360eb4146863b0fd21aaa335c51712d9194e0e181c1232a114c329909b1ae5194e229865308b6426c756465388a6426c749405984620eb40e0839b038601643358db11b36465414686529b37366c23884671d1536c602c806508ee36466d88d4c8cd7016423b8d9100ca35346bd8d590dd2191c310866b1f49364602c81c1038646546c88d9b9ace11646b54d91838607048ca806508e203ac6ce46538c72194a68dc0f500c922962c7858509a521ce03488728e9f103c20181c71571016603281c1038601643a78d4d1ace46546ac8fa5100a221c0e181c1232a3564310925b1ad51d3e3a780e91b391d3e03281c1037a070c8ca80eb1b261884018874f110e222c402835f044e4f0c17e818b0322066c6c88d8d112f0144931474f838607048ca8d930c42496c6d0465389664ae2152c0e9112d016602c8064831b0174227405980b20d7c44585ef031a476202cc653054a187c02c9171110e386c8ec8dbb24b6193473b8da11d6a3aec71880d7069e)))) (q (q (q (ReplayFast.packedGroup 6 0xfa43ca47d78b764c8a3e9c5c507ee1e7a3cec3f901a607aa341c7430a5515be1e8935e867f16a427885e2811f44843cb87930ade0cfc32a403595c60ff4341400b811e00d4005479b8ba60ff43cf47918aea15fc3acc74326c11cae0b483f506ad1b7636480be8d0744ac5714653879a4cbc19545db8da61d643cd458f8eb61dd22c2c75b0f3512e6367861688c30fec365879c871b1d6496243478066187c45e864b0c3e496c0198887110a45c48f884310a9e06321a2c347071a0d1215dc0310c4222f2082c1050e5508c60288fb08423186c36e40e78b5a123c22340df80da040c0d38184817b0c3c113409d89de4992031c4b30d55016605e805900c635bc6af809d01ce354204ec065013a037c0068231017a016406f8d6b00e2355c29c85850b1615042be8d6f0bc6361c2ed8c2281bf02f402c8065037e490c14c80631ade037c6ad8d6b08ba1b9206fc58f00c702f402c8065013a06f425c82311af602ec0158049009635ac6b3825f1aa6356422b916280b31f6404e81bd0386037c229806300b208c491080b50fae126425e825f0ca60aec2c7821085771f640e181bd00c6016405a825f013a488425e84990fae037c22981bf0576490c14c87910c5a1f4a15dc06300b21f6404e87d701be114c91084bd0ca6070c0de80b504be12641188211857618b4108406381be114c3ec809d0b0a162c037806b00da1504032846124421f5c25e80630695037e06f806480c7070c0de80b504be488424c809d0fae194c316806281bf1f6406f80868c5b18b434140df8fb2027411880de8fc706240d940098c5a00fc004458f8b1e26123ecc00d008201623ebc1bd03860a2c05a40639d1638b40318dc48fa73a2c3728e2c8f23163c2c2857d0b16385470686e580d21f62341c03f0f21194e7078e4f007e1f4a004d2a3061e002215dce8f01ce3712108c08b01ce36fa0ccc03f0c5a47aa05ec09d033202f43298db5075a201a0e5c7130d5502f60cc80bd0dca019205ec58f0b0a134c05e809d0ca6019431786870e0e072c03c81bf084a120c57141cba44a3a2a05ec065013a194c0cc81cb017a00c410882bb01f2022a15dc327013902f60188033037a070c1d68db11c2612e405e41cb833202740328231114a0194108809d0ca618bc2c286870e0e1aac356849909720a2c0e59265057603e471a8c990d050aee0e181bf057601cc06a41cb80f203e40e546fb803a4852108c09d0df608423e9c09d037a070c05b80b50932097c1458e0f0c5a1e46217916923d51bee3c880790906019404e81990df51e4604e819908c308c403242118332394c10887e2875b11e474d421188a6116c2308ea88333003402c804d01ea393c23780f51ca6003402c804901ea37840258e0f009a393c015809d0ca601740cc8e4b04221f4c7138e63075a22bc6e14211997a08420ccc79103321f5c40547d98cb24a621d6c3ad074637d23e9c62f0d0e1c1c35580b10d591e46316893e8ca7194c23b865300ca0274229880f08de3a4a329c65301ea396a37dc4bd24411b96118809c8ca7019407a8e5300ba02740de81c30ca602740de81c30dca02dc11880b5093212f472b825f0516393c8f08e0f10ae1f1c43546e58c9606f40258e0f0dca01347278dd50c963ba2372c0bb04be21ac8f992108d0712e425e8e8e8ca700ac01980311c9e383c25e80bd851602f2327c61f085d0ea62598f1c864f012c19342118746161432987a11ce2398c7fe8dfd0422197c10b862f0752162c735876f0c9e1e4472985491cce1ccc20e853d0e4e18ac34146538cbe085c6dc86528d0722ac4eb86830c2d12ee02780dc8737014c06e43278c760a2c11941fb864e07c40fd891c864f244c0f989b0855b24dc4808207128908c625c922081bf163c2c291e481bb0a0c9c9409d8462037476280df1aee3ac423f8ed5013a3a5c1938e1d0c5a114c44e823101ba3b1406f8d771d6211fc76a809d1d2e0c9c70e862d007e114c0e081bd086221742898df10086052417e84ba81bf3ac402e809d1d2e0c9c70e803f0462114c06f8e07032201f41188079013a121c7588e9708a61f4c3e8917123e24acc8d58c7c81bf08c403c809d090e037c6e8807107363ac402e823108a63f6471d865905590e6e193823101ba3b141d6839b037a0a3c02c84ef01750c9e19380451aee012c0748dac864f1b947da823108a60c9c76a80dd1d8a3ac423f8d7700ba1b946f8819b013a3a5c28c8769060a0002372c0dd1d8a08c41938ed508fe35dc758809d1d2e18d4229839b07523b94959884d23e246ac77586e5046a1db419646e5846203747628eb108fe35dc229809d1d2e3b9495988570fb2017401990511a3a39fa193c215013a3a5c11881c10b0a15f42c581c3064e35dc75886e51dca149c28b8d1b0df601fc0d380291c0e4efc4be4d1b84620c9c6bb86e5013a3a5c758864b0c3e085422981c107360ea40e181bf1be200f442e884d23e220f4703806d005217fc11a832d03560ddc0bf46e59d62192c04e8e971f6a413c6f84327813a01e433384870461027606e8ec51b060374762823108f635dc1938df10336027470e864100a6070c0e09195005a3ac402e84791daa192c22981bf00fa1f441af913523e2222c0c6883d10f214cc7038ee500ea38ec8d983350dca06dc0c14327813a387402980dd1d8a) (ReplayFast.packedGroup 6 0x124e12c80ab0925098e13187868953109425453c7885a130a7d2c5c91f49357e3588d5f1a6d366e6cd8c4b05b234428bac43522e94f168df9074a787125422353c187860b6434c887f277f49743c352b986524db411952b58c761ab2121c2f30e821cf412141798f024ad20b9c17902e600a2161c0d3063a0b0c03a82bca3270124025832e85874ae4161468b8b5a464a04ac0950d1509d62d883cf04e94eee2878590a72717448a68ed49ba322941e781bd0b624c1c42586b51ba2354a9c8c6b91dc54e360de914d0b62271a87bd36d21ee0ca29bbc4f3091e46229b6c3290c7e0cb2772c5d11dc94d961e78139065e012c0e753618d724d84925909ea6c31a6435c909d22be427a9afc3c304e649743c648018b421a5c3c6439390020e4a99bc25111554cbe139910b103e15c442084a6a5d3168c05192c490434ba43c5408f87ce2084047412b82560cb2995c3f11cad4ca67d880e718d14c8e33f877aa6070fbc89552f18b5a12fa974c5670f2d22ae1e188ab24ba356296ec3df07ce33aa96cc5d122714b5e1f791569d6b13dc75a52d38b1215ec29452d18ba64532962c4e705aa0f9c35c9336a577490c00692229b2336445ff4dfd874208646fe84b8a04b0104812416782ce4aba95cc6d5257a0af26d0cda117fd0a2e14581d6862f4cac208427d879a0c5c13e52b387de104a951c6630db14a6659c86b915d14a562c0928b8152026293cc7432321495672d92aea48b13cc39047338a1a1d5439e8732a44b1a8c3468616a44311647a4521585e60d5a7dfcf3100d63efa905c4e7094d09f613e83b0a40b1744900c56900e244aa8ffc3cd027202b40e751f3917247be89087d683cf06fc0f381e2a3c3396c0f151b78aea15e426e51ad85aa30a28c4c5c909a502160208084906b01ac41a8082a2c701ac0438835801e03522d9d279106912e62e785db09721e82155c6b90d2e139c45191c90e0216cc1c5889f225620841554eb18ba215a4758912aa28f01b40c24345905e0d1289ec3f10825429e0088184a1370b0c15e866320c701bc95e5025802e02da80ec4530cdd40663ae879a9f77145c8574fb18b76324a6a8c3f9228d1a9e3538d509b2716bc6c94f77816616c47bb4fab8b9a19fc27b84890902011c041806d019e3e9694385409d8b0bcc74590250efe3b12775ceeb03093bb6512836917e53bae17a810306513ba62e980bf0f3615a489586b70e8e0534060913c8557030415547658eca1e8a154c81f09c20aa2772c39f05ea3b5672d912a9d8b0bcc81283f30f02090a75fc16b03653aee3a18137065d3ad633f84889d63058472d4e6b87fa39aa12dc25b0d193aa61d082949caf1b2472b4e9b80d601c40d84e9782de151208fc4e1084e129208dc11f0006046a26cc5d10d9a034c26c46cb843637aa230c2df04a60fec365846100e619944634e9382d60c72747c4a3214d3a2e1e6822d0e820caa154c42710821292047c08f055139fe0b3901c9cef01ac0434e718d3209441374e6b9cb64ba26eac0b31ba9399e1168741065d398e17287209cbf05842854e5b819e495272bc5cf0f41394e0db920b03653876068928a86930a9c1c88348819b033470e4e4f845604cc1974e4ba0d6405419c90be84eb04e413a4e3f89fa4bda71dc5d3227138d60938139005136762d68d9c9c630f641ed8b709c5b0b4416d8ca69c4f198c03a91ac9c43093c1d84e1d818e00a270ac4890966121a709c569229e0612399c2f70e6538364ec89db0c2d381e34c8c5e9bfb0bdc39e91b69beb16842d28b248d1b12543464df1976635dc5cf4deb85ea00a23b9c7410ee5379e4528d049bc316b421a8d7b0a4d1c6e33f871a9bab16c40eb4dd1824e00a26e6c2d7178d01ce15f807305853716026848a9b77446c6dd81d49b87454c7dd83b09b830f6c1eb8b849b7f012c3f24db587b236d2039c073257936ee02480b89b73075488d8049247d36d61eb8c7e9b63107c2404d679ace0cc26d6c2570c2d365e1e68d969b5301342244da5803e06126d0c2d117a91cb639686169b3b10d425f4d9b85b60b5c6374d97851e0c5c1d84d958ba60ff43d14d93827a075a6c8c2db1851201e2d788069ab31a746ac4d8d89de47326c5c3d101660a4a6c3c6b7017d1be602586f8914b0f3c4524d838d2e139c8928d769af7161c25f4d778d2e4e426b7c1370a591d5e21a852c8487185c3ab824306b1359e1d382949abf1a6484e4d5b85220a5412982ea8eaf1d5c3b086169ab302941394d578d7e1b1430b4d53879e446a6a8c3cd05be08b4129828e8d831b0436386169a9b0f9c9c6445588aa49121a3c459068d347623f9288812f06f404b4d1b88ca3702235c46b240132f623692dc9933116494a46b5801e1ad2649c3e726c9084632382108c5718746dd40bd8c5602f22a1c50f0a8531f61e78c92899311dc2644221807608824ebc6331dd90d7601f835c90bb00f442e43e98b7e0fa23ebc3e30fad26162e1833e8bb7173c2ed497d80d24b624a2c59d26d924fe23792b2915f00f4951434d83520d32455c3c326ed22962d793288d770fbc93e429f8dc6194414f86850d75212e0de884a8f3b0f2c0e9431d8ba21e72082c31d020908c631e8230885b014c216489d88fa4b4a435c3ef2761215e2e385e6901f3c74407828c900f446c0ea809122f51f6609d81d687d3)) (q (ReplayFast.packedGroup 6 0x1e6c05f83d30706023c40c94350ba644e419b86d704991e4e5ff820315850f4e1fe85d3037e1df48a591390ad202540b083d2866f312c1018ad6849b228c34c83c3011e245c05f914b049a030435b8d9b05d21e4c5888ae9160636d43d982511cde41d482c833710711e4e10180a1199a1e4c64448a39a22080c59c43d387a648f2397c72f05f51e4e12883df2741023e0478c2a877b0ef42cf931a82b7045c7fb408f811e0d8c0ad91bf0f2648c448b899703ee0f741dc8bb327f2102c42188452242448c6f8911d260e16c45af8b7d0d3225143c591e3174e159c39a837d02624dc48948b850e9a2eb23ecc57724e91e4e0f4815b237e023c4e38363132e080c1ee83b905b6102c42188452242448c6bb87930fb2228c88e917d1a5a25141c18cbe91470ee48df836307ba102c42291231aee210c17488a31abe317a451c1bf260e318c5ea47d982b61f6488e88a28f27271c8dd8ae925323ec43c985d116661d1c0b5928d165a0e0c4a28af2938f0d8c688820304120f741dc8b39152e271c1fc93b1146e234c3e78d91081528de6a2837d19d1271e1dc83dd06c638b42058843108a448489185d1227233a46a293b1072a074c69f894507063312047c08f1092265a4e2c6370e89023e0f4808f1852265c10182db07724f74561499782b62ffa047c15b011e26565ff884983ee2d3a3c3c5b1025a5072047c1e9011d0aae42487d6811f056c6cd82ab185246fc63782e904060ee49e285d12272023c3c3909d0d62457c983909f0d72506a3c3c6990f0e4c9c9838c3c811f2b5c581808f15d10aae0ad923118520aac4ca82d503d2265a4cac15b23761f6488e88a3246246fc0f486970b42139c4cb92dd0d722652155cc2902b646ec3ec911d114648c48df83f503d248c44cb93f10555265e644820914950aae9f382aa914733f41048a868fb3056c91881e902b6366c8df8c6f05d2082451b9361149516fe1dc8365128a45148fc415ba862509c9928c2902b616fc96e88a3223a0e143d294290fb21ae416a84e70b421a5c4cad2c526821c0406c838b225d228e1c285ec8b7f1e941bc8373285217b48d686b907ce44743ec84e70d2e4d0445183bf0b7e2df23eccb9f03ea2a1a0adcc292862509c99283c907de1054164837b286e0e1488e92dd07de0d8c1e4815b0fb20e0463b47d987de1e941558381197d056e88e87a5077e50b417889c51496265c4ca815b1a96326c65087d90252173476a49c585e244743d282ab150e27144e3815b1a5a17443ec81291da950de1c28818a863509c61483c908260fbc992942b286e50c488e879d0f4a2f945ea8c1d182a4d9c2ce869701364b12a1cc743269150de992841705920f2420983ef077e50c49eed11d0f4a2f549ee8c14a85b1e9463f93dd19bd509ea138385082e50b417383ed08260f2ca185435a85a50c2a19c6670ef550c656181ef169d50be5b881ef15d150b6a13838528594b7e12892dea85b509420b5427a84e50ae51281f5169d50a65b881f51495509ea138819944a07f4561408f8d721a64128808f1032227c9bc80f10e0143de0b7806b03690e46097936727360e7c87b41af808206ba136c1b9072209b40e44dd587a23752a13cfa9284b07a41735423870e3bb483a47d98b5e0f4405687d8a8430fbc9a8411987de046286fc3c9266509861dd826106160bfc86f541f8ec606029f7c3eb27dd507605781d0a83731dc1b28c7ea6530ee49a04c63880246fc35c909f224239cc8af909d0f0e1a6461e8699128a4ca4631541987721e2aa0bc04d247d50563aa850d0a7d504e79584631e4d1a8e3aa875f0d45059e72d816700515046287810d07561642a07c25107761efa7d4c3cb1f51362e3548d8aa81b1cdc5d3540b877e1e32a04c00f003e051a9f4c0ad03ad39c634c83c3224639c42b5878aa2bf457c34393e89ce309441e1916f0f7e0bfc7384e078ec61dd2637cc4b1a2246fc6898c8905d24d823c3c7870d2e381a3c3c78718dd501e2e881bd22a616c4425848f229e4e4aa02c4cf0f41500e267914aa80318ec35553ff8042006c06a53fd8eb64a32990c3df26414fee02481408e631cc428782faa7f32e4416d8bb286230bc4188471d8d9a1c720afc01f002202da0adc7370b3a0454998400582be00140ad53f78e46133c38e53f5877e35da9f9c7630ef14fc671682d51a214fbe1bd84109a2f0fbc68b53ed808202da9f5c69725894fa62fc86d89a97054c5554d459a961f5c6a25203829a06ca3b2c0bf056a452a180c3f70ec909b61848301240609b21c8c3bb07214f9e1ec83e71a254b7696e8c7f07c632a29f2c3f70eba1e7a993cc4306ca312a15cc1bf0efa0ff42e9914b017e0b142b49201030a04241d880958572025296fc3df0d7216ec99343918fda1fcc32a881d07220bfc1364aab87c61d3455587d6a4cf0a3c02591cd8c6a08d2817cf8124ce40ba0b8c17125bd45d68ba858723994f8e39f877a813f014c04f53e18022006404153df8e7e185a9eec4e726d546b68d68bd4a7b7008400980b6a7b3108c20f8526a7af012c0248328a14f4f4c85380b884e70edc13946898d1213729eac00d02854f4e00b800d01714f46011801501694f3e0209288a79b0f3c9e552b9a572011419453cb825e43dc9b353c9894a4c548e54eed9dda2ffa69bcd810f0635e23c3c69d1a6d) (ReplayFast.packedGroup 6 0x289c612879d10d607ce56281f316a11bfe37f869717c62fa63d8809497c7444c862905321c24bbc3f7c45721f11bfe1d98c05182a30442ae8551143e304c3ce886b157a07cc5a443b387661cdc37f93f917bd1bfe3f786970dfe302c3d88bd18a2e438237fc4272846155c2a68c2b0eb6308a1d9c3b30dfe1fbe606855718511bfe34b911321ba1ec42138c0a876730142ab8c14814f430c9ef941b27ce029c5ef8c1718221cdc1d9869917820f24992935117a20fc460c86d90f4a1ae488b43b3a2261e942a68c190eb6304a053d3e70bd6137c9ef934d059216845f483f109564e743ad84130d6e0ecc1e48be3183e2f8455f8bc30d2e029c37f88a10fde45bc89181c904e20c3c4004be38a9a2f8c6128ac1178a1a5c98b4be9a7ce30842139343185a2fa434b873721b9308660f8c2117c21a5c3d290c520a60c2c8895343884e1534a118c25268621ac2d58b5103de2b12a11c6970f4a4382a0dcc05180e4ffca0d941d8ece4cd4571541b87e23da49ce841317ba2aec1e4931d177d4ffe4358ae2a187430c6068c050d2e4f7c60393ff18121d6c60787a521c2431482992ef22254ffe2a78a1ca7f30f1c9468412a1874f7c9fc90c3183e288434b855518361d6c61087a503464312861c4270ab615345138a230d2e1d6c86190e0a7f3287c2ad8c10a7e3289c60f85550b4e149c2838c24a7cf4a349cd53df8b4e149c9eec57f0bcd4f662d6932ca78b410c22b903aa77b169c89453a3870a4c8a9d0c00f001a020459c48b7a77a1aac3c088b6a71b13d48ee534985e60dd49a4536183d24eba91ac67909010a2e1289235192509f60de827d0af60a2a982c5af2609346e0188d1a8d6b06f435a41dd87c2077272fc3cb256537d60928e5e8da316646fa40bd8b4e215a01dc03b0179096e368825a8a6301a429852e787c631e27b3c7630a7d1ede3a193d90f6e3d9c973852c8be717242f949bf8bfe1834359479187861e2217bc1370e861e444df82f6a65316dc2dc8b52a64f175499349bf884213524ded329137e152c4de4ebb87063aea994c5510aae273a17ac12305e94c9e0fd8937040e2402926c63d089101d603a924ca63717242a04d2d8afe34b297dc017001a02d26d4c4bd1b513cd6826853e85ef0f348df8653065a08b417b4f339e66116479a50a9a152116c8585225a44a301c2a58c08a44b155c2a88c1a9acf359c22142578c2e095c91252dd841e4a661058a1a85170f34190828aa51b0e7c1ca832a85ef0bdc6ab523d803e004405c52198e8614ba8dfc215237d479e9d793071a951b2e29b844a8457160c2c684d2827f0f1c90c412b879a04ac195832f043604fc772412b879a033c06482150456396c365812a9b270f3c6c948df91be08344af51e39c6a446a8dfc219051d0166347805885eb143c17a4ac9a37e2b341688ac8a37f0b5c1668ae0a37b3c7422087bd0c7a0cba8d6c6310c6a0caa8bcc20b040a2792681cb1501463402537ca6f14da154c6814a6f8ab2152c5374d6780a6359a780cf011e4603cc79b515f840a07e454e514d9e0a3d542518f3ea28f082c8a2c1f913fd292e52591e701e203ec77f513d8b6212fa43dc0a3153d0bd617a887aa143011c222509f801e003406a5097841e08145845059841e081455c4e8f9d1e42ea2f9c5f309a540be31c84409b5318e46d45019814a02845524ff7808a39da7f2c20515f13f6e09981231cb5359e1e6804d00a2359a7bbc20312053b560b585409c5b028c5664dfd977237f26f5d1531bd60ec26fecbcd059a2ef26f8c6a909e63dda6d2cb4505a22cfa6cdc20f03f22d126c8cc311715357e6188b589a9717549184d458aee043269fcb3f05962cf2696c58709b92ee616b82d11771331600b8da498df29046188a6a83bb16f40aa81dc8e771cec9ef481ba6f2206c6494c638f4a324a59cd179036d2c0e1bd84168f271e4c7d449db9926456c6bb4819a2b61e2a1e9c63727461aaa04ac08f012a265219bccb703ee2df2047c08f070a0254a15424d877e4d02047c08f049a06561e5913c82134ffc40c8616812b023c3be824d0ba602fc35b83d31f5236444ed83fd0ad2452c0de8109012a0f3c09793670706454c0488e7f01d301040db4095811e0ff42e985690212058480c877d049a02fc35b83d31f5236444ed914b235e1e6c19b809507a2065482c80e905732fcc5f2836517fd03a6737814d0e8e41d43b6876b146e06a484b90a11e623f94326861d099203a402d802f25f640ba0cac24d07a63ea461487b317fd02560de915307622c0c04a4109811e0ff416290190efa09342e980bf0d6e0f4c7d48d9113b615a490081bd06a6271c0848103032a0f3c15c83b1039e37f413d874106610656776838728463c8c7ed819523792c462d78528950f094441c43d3950e0f4a581ce5b152f02b409681ce93b74e344ed89b12652276c3d989b086a70ff480c82c503090cde1a98336950f023c12683cb25660e043c9c79b07964acc1fe85d30ad20d44900914b017e06f43be83370762025413c81cf058a4662126c24d0f25292e8f38f0501de3ca21e9c3d3011d246e48d8203135d0936126808f07e20f24a1b8412946f06ac2b449c7a7c2451a4cbc0450105228e00f801901a91cb68a6872d0b21206637d802301a90f4e3b282ea866f0424397424da86a245c0478819286a))) (q (q (ReplayFast.packedGroup 6 0xa6415a82b304be01a44be8fc91022204c4028333044608948f5822105fa3e4c0018fed04f2069c958900b066a076c0ab40618dbe115c3c1904121f6348c17582ed20ce0a6415a825f1f9a06640308803226a08ec19c901100da4b2406c8f96862f4f1417582ed062e0a6412f83d708ae00fc0cc86f521fd0f5e86a90e70616088c4018809226a465c4be836d07ae41822ced0db08ae43b2053c20701fe00d404786330c5e19ec31a867d0c321db43b4865d014e42ac81b90dd0616433c04682eb05da062c14c825f0446200c4049135232e25f41b6905307af0cd483140a787ae081c07f803503e2023c317867b0c6a1db43b48457216640fc87a830b0f621ecc17582ed17fe2f6c12980a687af00d4319862f0c59081e3b4876d0c3218d4317863303e200d42ce8833100a081c1eb93c50dfe115c01f90b91fa643fa37fd0af21ce420c18582670445081e37f8457216640fc10390f48dff42ac83e903721ba0c2c16c82228b3b00d40f8808f0c6618bc31a876d0ed2167431686ff215641f481b90dd080a0c2c0d183708dff115c859903f21ea4224202830b06e21e942aa8c030eb62ff2316c7ef21c1167607f803503e218cc31a86190eda1da432e859d278a18b422b803f217243fc7e986f58a2e202c34b84328c5b435485790e721060c2c1338223100644d40d1837106da0b4c19a897d20c641822cec03503e218cc3b483d78dea0f5c3c1907e87af115c19fc783211508a60c5808c840f00fc7e940ff806a07c404786330c5e18d430c876d0ed2081c07f8f4308ae3d3207fc46f22d2438481b90dd034a1ecc018903b01fd081e103846508de435434b8228840f1a6434b8c27040e08a63d887b317f226145ff42079eca3d1c28b8199007e1bfa0ffc7832169029e33e808d0c5e18d43b68769065e0f349d38133034e0a5404380a72049048e1fe8568806b07c404786330c5e18d433e876d0ed2197401a8bdd02461da43b6867d0c6a18bc319808f03e22fdc3d98bed06ca45a486290330d2e1a6431641238cfa1d74607867d0ec6302432e87690eda19f431a862f0c66023c0f8803517ee1d1c0918bdd07721ecc2dd93711196448c4a28d77180e30149ef85ad1816149c106857f22722872091c67d15c500d65fb82fd0c321ecc01a8123040e28745f682f306560f3c0ff8aba840f0da450e4123a2d2431481986970d3200fc1144035865e4a3430085ff0bfa048c9d381331d7600d419a8ae3276239ac3b340358f6600d419f83d70d32081c5678afb05e63a2a1ebcbc3040e2c6219fccd91a3e0bcc5e18e8b0d32315201ac7b3006a1d8c66a8bc30d2e261466940358c0217fc19f85c515c6396c01a433f8bfa50720f8c67b0cfa303419f8be70ed21db431a867b0c66023c9468c0107ae30943b18bf506864e9c56293b103e22d421ebc54d0aa230a41eb93f08a6b16a49ba40a78eda1da431a928d0cfa17f432e85a926ea4c7c05392150ecd0f5e75d8c1e86870da4513433f8ed21db4317863322d20cfc22b90c322761e0c859433f8ed21db431786330cfa18d433d808f22d22f9c3a38cf520ca34847dd8f1f0f52349c6928d2b1842153c53f93a7163a0f5c7dd87a91a561714282859d07720cbc087851721820d0c19f8d18868706e434e849b0946315c0e48e8b0fda0bbc41585730a6a0d0a7ddcfbb219142b689d90aea0cb18cc5f387690eda18d4197813d1d7619f433d9117215a419491251178c662f9c3b4876d0c6a0cbc09e8ebb0c5e19f433d911725de45bc91252efa276489653f81ff163944ee22b90b897cf19ec89d8be6a38f16b4263513b8cfa19ec606913b244940ee88b830b20761e0c81b516f8eda18bc31987832156115c859513b8ed218cc3b6867b0c5e023c600913b238e2fd41b2916f0f6a4f7c61451c78cf6023c600876d0c5e18cc3ae8c2d0f52471c185916fa15e431422b916ea38f18cc31a93c4a27719ec0478c010c661da42968747238e0d941b58bf5144e1d8c3ae8131184a30b456285bb0f5244ec8ad9370a38f18cc3b68769238d48963b4876d0cf618cc0478c01183e1cdc9128bf506ca471e8568457238d48963b1854d1849471e3b4876d216945be3c190b8a2d342b488bd0af0f0642aa861d0ad20cb115c85a40a7a09a029c0da505da0d2115c8305053a0ba115c83250479e4a115c7934f1f8a961e9c692cd2b0eb63492613cf210f063c7a610c75d19b5304e959841707920b9a5f1c58904f12f4627484e51a312f0e5e8911290ab4bec964443390aa10ca3f9d2b315c51d462d685268bf7022c884830b217d0ece28b9046814f1d44944408f8c6618bc33d86350cfa17ec2fe876d0ed2197433380a7130a023a00cc01927a90c5e0c5808d062e069423790ae862f3d1c22b8f50811f199c32e87690eda17f42fd867d0c6a19ec3178633014e0ecc5f4808f062e15642898557143a4ffc912431797c61a640478bc307920c5c2cc82c905ba308404d80b3182616b42968527021e15fc2c3850725e2137c3f9855123f91fce5608bd3078a07243f987cb0e061adc35c91c7184d30869d585b10b5a304e1028abe97872efc5e185510b5a4cb45e243b38cce19743b4876d0bfa17ec33e86350cf618bc31980a7181a0ecc61446ffa2d210ca1d9c5570aa2307c9ec8c24814f029c1d986ff181a307c614855d0aa2) (ReplayFast.packedGroup 6 0xa967028e391b9e0e942c181eb0f021df41d585890bea1c4436c82eb0cc20dfc1b08edd0a9239f429e833b054917d62c1858d09b91586264806b08a616342c186350f850476264806b0b0601b4037858d0ac204742cec65b09b904761d283af057a160c0f58dcf1cba38e4702829b023a0dfc0ed8da4823b381471c83a50756047473e4561874a0ebc264806b00de0af400e87810efe085430b8635045a39748ab8dfc899301142298086898b16342bd839b0332131225ecd371b1112ee29b91f480c71e0494e85ef0db612ec25e91b11d92018c77144bd8f0239840318e5889771bf43738e6489231e0436d86fd0de635c40318d78886710cc02d8e55198239a490b86410efe0c8c3a285250992378a219c88525d63952025c04b050248fa1d9c717076510ae3c0877d0db20a6437243d7894610ba1d9c78105064ad21aec4710f750cf6753845b1b110c5e18b8d6908ca3a3218bc45708de35b217bc4631cf10b069d7891685671d7c29f429f88c611b474642799c6e01a475542658f021dfc10a841f0c82185a11dc64b0c9a38ca112c61f0c3a3a820a1c14327360522111c61f08b2496a110c3cb039d081e1e482e3082907fe2b48ae283e30ff49cd415d87e21e7a080c5c707de15a2032c48f231d001629c800480c3366c4ca403780da010c8d3400380c2000c01b8051008e1da43b68053065e013401a865d08a61a0408089d70e260a44032815d1eca3d84798830b04ce2eea0aec465211e03ac7cc41018202119423a90ec82033d5c22e8f50818b06940ce8f1480cb3c842329042806f019401b90ed08d24352032c0030016010401a865d08a61a0438c8713008a0a443b4876d00860cbc2968061278a0194062830906163fe2062cbe11776099c5e14065a11e115c841400b80160402001c0350cba000c062876900ca04067a8846f21a9031622980350cba1da400180651ea211d401a84450cba1a0427990ec80cb114c34086db0016107c96a84450a26126422e84651eca3d5c94183ad13ae1c347848f611e623d8c13486230d0a1a7c448889511521f1c4a08f21042a473411982fd079a1ce414987251b59002e22b84651e8d000e01a865d08a61a04030876d0ed2000c00580370e261c343e284572106439420b84030346115c8418ea51d4e439c3168065239a031417e905d06e201a48e98fb680cb4f14133830b177a194c5ed403788ba1672005c003006a1974005845321aa11a42ce87c52592423c03580e31f9d002e00180350cba114c340876921aa43fc7cc862908d2145c01c859d0f8a1c4c386908f21f243f441b84a30866224a001c4530006019401a92d500c21da49449293011a39dc8348fcf21fe3e6402a806d0316404c19c800b260200da005c0610672084c7cc80350ed2062c87f800b046a00de821803725f9002e0c5851305fa0f3409b93491fe6256c080800a80cb000c2298035088a4b5432e86810eda4a0c25e806520864c048e681990e42023473b82f680cb114c0018035088a12f4030876900ca097c9449293011a41a487f90f900da062c311830b2026088c19c919c80cb114c941803525aa1da40468e7710aa4a1c937400388a600d4030876d0ed20194941845d221207c49449293011a01b40c590151c9614e4001406588a600d422292d500f21974340876d0ed211743ef92892526023473b801b02ba1f14132870d095a019416081ff026e08d420b82911bfa3efc06c8f8083ff16b426d91290afe1624284872d09220e9c1d083570f421d9a0aecf9f01b23f42001c0671da23b4c1b688331062201489a87e7067a05748358003018a3f4c04541f185fa08d42fd4061806a1db432e806103e2114c10381ff1e7642e422e90bf0f8a4a0c83a8f891cee036c7e04207808e3cec0ffc465217107c63b6806103e23cec85c80350ed2432423e81ff008e4a2482d8659040e40241148450840f01843b681f10fbe3cea0f8c0610eda19740f88f8901da03ac85f89d720e907c63b68061250607c20ffc5130a364b540288fea83e303dc85f4199850210b2047c2811b7d01863b690af0ed243240478f3b127e214c8c3884d23e201847dd90b90332055c2b0905b0322413480441999e7624fc42691f10a724024826918d20b5023e03087690eda3eec85790c9006a1974047907503321f1485f41998c52066485c85392012413482d81f110b645c4215854710ba127401f8feb218a12ec81941f1a31a42e20ccc1990bba157a0ccc62910e245c42158547093a127c01f90c51f120c9c81941578cb2483a047c76d011e42fc0ab80f31f11055e3b6808f217e01843b490af0082055c86290c9064e40cc01f8547109a066482d92eb2171066682690090bba063c1d941578eda023c85f80610ed2432485786291f761bdc24e842b10a2214c44788a902ae1a7c2fa873905fa06648e6903283331da43b68fbb215e01841ae815784be099c9809032811f01843b68769219242bc31480350cba11fc34087130e1a431486380a7011e3e22053c4a300721f5441b408f808239dc85c8fc12372226c14f40618eda42b201ac76d0c6600d403090ad00c2029c01a86330c5e1db43b481ff08ae45a2030c0a7040e03fc01a81f1011e18cc33d86350cfa17f430c876d0ed2197418b86df00c21e0c81c8ea121a23a7c8718d23011a0bac176905f0316)) (q (ReplayFast.packedGroup 6 0x145c6034321800e0a7c00286f9050218d42428c050d3a2efa06bc0d7064208921ebc22f030e04bc05d4321800e0a7c1908ec71f6a3b2c0028517180e304424086970cfe307a1a3c03907ad0c86027863b01ba04741ce8583074a15ec3be8ed30822178c15740d7844a3ed4003829f0f020d1c24e849f01ae18d40ff86ab0e0e08aa0ffc635000a1e043bf82151dce36bc37c8e610cd6185c32f865b1c7a4be477140d7893e127400283210976301c21481ff01ae36ac6a7805d08aa088a06bc3271d023b5c06b8d7883ff00142c183a5006e07fa25dc00709010c867da8007000a0474190863b1dce12f419c848486db3a144b487810efe0e941d582150c6a185c32f865d06b2390c77a833b17dd0d1e003829f12d2001460287810efe0854240863504810896003829f000a37b41a38c0525a6089460884830a2e10646fb4347893a127c6f983271b1d08960038005073a0eac10a92d3044a18fc31a936d1bee120425e42258f021dfc2c18589044a14fc6fc853712de3024150d2350c2d08961508539044a376c32c904d1bb90a8696987810efe160c2c482a10a8241346ee834702ae37bc430888b22210d1e3c0877f0cba185c4b687690a2e37da150c96f1812185c32e8480844b1dfc3be85330a72376c8268ddd00d248449548861066a222c3b391110cba37ba047c67f1b61001e00282a10c96001c7da808f23b2413c44291f1107a376c1128df9209a46346ee42258c9612ea047c0070c7e1dfc7da92d30e8a0c8c1ce80051bca39d40ce82fd0542192c2bd911b011e3a6494e8889232e0dc42038ea6811f39d41ce83a5064e0ecc6cf874f1ca1001e150864b011e00143bf857b0efa162410a8527044a001c750866f110a22248f89197107a37fc1a3851b1bca14f42438d69097a46ac0c682fd06423a8c299854f1cea12fc1b685f924d50d1e75085890af6149c002839d0756301c243853d1bca0d1c2f88e74868f06ac0cb8a20800f0a841a3864b000a001c28b85191b0237dc29e91d91c1222148f8883c800f0a84002864b000e3262150c08f000a160c2bd85891d2a15842938edb0a2e301c24382a10bea14f42a08e050a72306a2face7d1db60e741d58def0be30cb41868be08ac3023c3bf863f1f6a4b4c3a283230ac1177e31f8fb506464b4c3a24561a5a63a546f785190ac116760ce85371bae0c122b0ce7d073a160c1d2857b1dbe104c2f385df080e341229ec06d034e265a150c629000a0ce46f7885d10a6461c1508e050a7217c2150c045054111460c98450855f49a415744c98e22072a25fd1f10f021dfc4b186170cca463471744bd980e1cdc5ee4339808a0c840d68333a7c2051a157c2af18050c7e2028bf6855f1e9c5ff429b86b247b20e5c7810efa0abc951411d809e41b206bc033033e22f2047c1cb011e035c2c185890e8e14fc31a87810efe15ec10a867f0cf2185c37d8023002a47343db811d1ca214dc4e785190a2e378c7da8e68823b0a6c1c0839d074a0c7a06bc08f0396047431a80050f021dfc1ce83a50af6085433f86790c2e1bec0118015239a1edc06b8e511d461db418fc4110535035e1ce83a50066035c3b4876d08220a6c3358e68853725dc16d895e81af0bf402e80d7257a0cd41bb8e87034a0db418f807c81af39b41d783a51c8a25dc21582d5057e2552047c08f0e320ecc0e5811d0c6a00143c0877f0af6085433c86170df6008c00a8233239a0a043db897706660a6c06b869712d1035e7718daf099e035c6e943338efa27344e986971d32146428b8df31f6a3b9a14dc6b70d7216342c184dd1fb20ccc4b441cb800a1df40e5829b07661c640479149181e303460286b906671a5c3728e3c853718d41528005075e0e943be829b22920c5e15f82f7981e303435c8bce853718d400287810efe08544b186750c2d072e08e8635054a3a74019805d000a2b8c07a8e6507661c643e08ee30c8a18940f4921105ce216c140917107ae36ca08ec29b0c6a072c08e8713076613bc6b08635000a0ebc1d282a5229235f46ae82bf053a2f3a0e5c29b039635e214dc6350b1a160c23f82a51fee13720e5cd690c4a072c25e42418cf2185a0e5cd69000a3ed46aa876f0ed235946c2853722cd04763c081ca800b090408e82650cba197c04f82fd08a6053c0028583074a0eac2c4829b20a204dc1ac853f05ee0c5c2328d84862f11946b28d5d0a6e068c19d8a6285ef35b475e8e331cf20af60d08882854b196c882408f853e16342bd83b3011e131a14fc58d0af6130419384be853715ec2c48682848309040028d7508ca3aba120c00508ee118c6b6411d862e00160228005239a027c08e829f1d5d0476002809f074a1324035858300da07ac037824108ae04746ff4241800a027c02291cd045e13240358281048211646e780d91b55090614f8e94800b132403585830b1a001426a41db898a3c72002c453000a023208ec3a5075e0af47178dc71ca20a6c6bf4005899201ac2c1801d0f0216343bf8215000a047475786350b3a185a08ec4c900da38040378e3300d6372c0c582fd0b060e941d5823b023a07ac1b1833906ae2d0c06191d6800b118c002411d88a615ec2c4829f05ee053c20c8b82800b1324035806d00de015408e85611b9e38e470282a5053200141c18e7c800b19640c583390482204c19981db0009) (ReplayFast.packedGroup 6 0x137c01e8079090a0a7c002849d180900ce01e80071d1a00cc03c803909be0a7c00287810efe085431a80d71d66189424e842f10a2223c053825f01b63adc32d8617090626ea06dc6e125b5029e0038e8d0072035c759849d007a00cc0028625085e213489a863508361e043bf8215261a1f9400a86170cba197c1258ebd1c663ae490d83231cf100f601c84df053e001c0028215014e18d4746803d01ae3acc24e822b0f021dfc32d8617030e272a06bc0071d1a18d401c84df053e00143c0877f0efa085419380dd0446368c75b849f1d82061c30b865d0cee189c75e403d800e00f472a803909be0a7c36d86f701ba3aca01ec0a7000e35b4980825f1d1a18d401c84df053e00143c0858d0b061df410a803d0df23acc6d18625093a0d1c428888f01b61b6c37080d71d6d036e3c0877f25b63adc32d870f1396185a053c039000e35b405380f11b45029e05380450072137c14f857b01e5029e01c80071d1a3abc1198eb3093a011426f829f000a0e742bd82151caa029c6d180db1c6611ac4b48dcb00d608b206dc03909be08ac01c84df03fd029e378861f014e036c1178eb7235e372a119c0071d1a187c01c84df053e0014193803d01ba368c72a86db250245c444380db1b9608bc8d78eb70c8e19a2117c23b18a108b60489223010600a4090911a807308bc1168039000e3abc12082328497191432d865d0cbe3adc75e8e330d0a1c9c10988808467001c1198679000e08cc31a8039000a1e043bf82150c2e0a844bb869709de25a2119c635000a1e043bf821506da39e41d283ab0cba197c75e829b1c6508be0038e8d049608b4117803904661bbc0038ec08467001c002857b0b1208cc75b85ef110e45c440b8de91f6a3ae42938517183e301c1ce83a50efa1c442808ec108220aba119c0390c36001c0028d6d046645c444386690c9208ec2268ebc845f092c1168039000e3adc117828304830a041204283800e3adc03c8667000a0e741d28e79090e30343888e5508220c7c760422f806600e430d8007000a1e043be86db0de639542648e330476016c1178e790cae3af433086d905320694464422f800e0014140822f1d71092e125822c85031dfc2ef424b8072001c0028e8d0422221c8b888171bd23ed4120ceb90f063b02119c0071d1a00142bd858908323ae44578de90a4e0ce201cc0071d1a3acc1938da3007208cc75783b31caa092c75b82411ada18ec0228235000a0e741d2877d1c36221c8b8864f01b612646e580dd00d63fdc0418ec10a020abc1bf841084970c9c6d1803904663abc30f83b31caa001438480dd0932193c8b8888701b6372c8d791151c6509061938da3076603ac72a4233876639541938da30c761c4c11980eb1ad908ce00283af074a1df4022847f1a3a0a9418b8eb6845f151c8b091d8845b001c75542238f02092a0ffc58d0b06088a0c3c67f137503ce1408187045e450c05d40dd8f02500206bc65b0db20ad426a403d8f0218ec14186b2800f001c01e8e9101ae03ec72840d7807a03746cf83271d32035c6f2804f000e0a7c14083d70641037601e80d71bca3ed4750804f01e6394406e8e990f063a9a079c03d000e03cc74840d7800e00f4748829f0f02035c74c83270c761acc6cf828301e6394206bc10f000e00f4748829f000a1e043bf877d042a1a3c06b8e950c96186c378866d110a08cc4b18c05181a1a742508bbf1b3e0a0438f822d097e483475181ff1c5d08b6002857b0b1218fc116852f097a3a82119c0d70975088e8d784d483ff47c489a841d042646cc0ab874b0e9a22043498c1881af001c00282150c6a035c3c0877f12c6185c0e5c65b0455035e31a8007007a3a4400287810efe085415080d70dc21bdc74e8e510cb6072c2158e2e81af19fc4bb8240807b001c14f80050f021dfc10a81ff007a18d406b849d08aa301206bc03d0c6a07fc06b810f000e0a7c002821504464b4c3bf87450ed21dbc17e8ecd1cf614642ce4223821e1e043bf857b0b1214bc76584290a3a11544b686970c2e19dc60f403d83fe035c01e810f000e0a7c002857b0b12088c31f852f0466192c29e8ecb0a3a304434b92a08a7b19cc8b0856084673b0c76d849d0a3a3042111c1ff0c4a035c01e8007053e107400287810efe1df410a823304463b0c24e896912ca30642178c170d22185c42686e10c8a44d476c8881241a198471c8edd0e9246ca111c23303fe001c14f8223093a1bc460b422383fe189400380050a7a1be46d38223068d14f611981ff000e001472c86f309023032119c0d7000a1b6c29e86db03fe189406b803d000e0a7c002877f042a3b0c24e8c0512d210bc2428851008a223c119825f25b6355c76c41ff81ae001c14f80050f0208540ff8ec70c761aac36d82a11d8614f632592c685431e043bf853c83ff035c0878007000a1e043bf821525a607fc31f8519180e25b4150453d8cea19fc1b6c9630c2d07fe06b810f25a6001c00281ff0cce120428c8c0683ff035c08792d3000e0a7c002836d0a7a1474603896d090207fc3c0877f042a0c9c31d8dab0c2e19dc355436d821e0e742bd809b093e075c6088abd0a3a045c0898edb17be287c1c1836c844b48341154223a2e2221c11140d78af616241128fb50a4e035a2b0c64b0de24a6a29ecee7064e36da0c3c281030d11564b482408853))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ca0e5c46508ee11bc866419988ae118c7a041878f4e25ec053855112dd050629385af0281053e2e7815c826f183430385ff0c22044470687a513b9046e2ff86070d0104463d887a713c1029e2e580a6813f044422b8465083e118c7a084530bfe181c34084f9013d044e2368f4a8223027c27c841f08a6181c2ff81111e7a11b43408f4a8223107c22986070bfe11dc2378681219903ce2118f6681b7170c2c8409f813e107c06d40dd88e2488206dc0db1e7a117479f40db88d2115c7a4409f88de027a06bc67f09ee36c2053c42308bd027e20f847508ca432a037c0411b89018e08a8111157d014e5f08ab50226285a01ec06f0fd500e61e186990b321e2a019c52926ba14aa003c1fb0559001601f8430800316242c1877f0f020014003841f085a190413280010066014c73d803d0a26053c7af84c51cb200e47618063241a19947558ec91c7e3b3429f86e90445018e71b8eab04f24aac4598ecd0cc23b2201ec0330002014c73d800704ca191404f82fd000a160c1d283ab0b1200f4761865d0cbe3aac766853f06b209e422883050b3a380c0d28ded01be35c201ec0330002014c73d800704ca001401e8fb51bda06740318ec90cc619847558279060a3b32031c0010066014c73d803d1f6a37b40ce800704ca191404f82fd0c82001435b80a71cb2018c444919706e2101476940a7800200cc0298e7b007a3ed46f6819d000e027c17e800503320e6c6d38ec70422221c3f081c7023500f60198001000e099432280051d964b8c0008033000a001c132809f05fa3b2c30e803d1d920e7402983ab065a199c73d8645110e221445391f10e721c9c76686651d5638dc13c8451047e21cc0ab8e03066a396429980df0912076a029c0010066001c04f82fd04ca190421680050af61624191811d1d9614ac6f68f5f0a36131472c80391d86187401e8ec90dd24bdc1c18197151d00f633186611d5609e40798ecc807300cc06e80068067001c04f80330c82014c93c4033800e00cc320811d0af616242958053232100ce003803300a619048c84033800e00cc23c877a80671dec003809f073a0eac1968137085a0ea41d78641050a0a4c04682650c8a0bf4002865b0cba197c38c80331aca39e47408e831d0e38ac20e86852356084c42d8e850c461c9c960403387560e9432e865f06b21df4019818717da287417b836905ba2fda019c5830b1214fc6ae8d851ada0cec29b8cd68003001c132800109be036a000c0330002029c33380072346027a019c001007a001c320857b0b12106401c400189be001c320841f0f021dfc11284df0456160c00386410b120994330853f09be3d7c26280a70cce00cc216800103fe072c7da811d0eed00060038641007a099433084df1ebe131405380330c8a027c17e842d083e00143bf8215000210641168d5701ad07fe2c18007007a162429f84df1ebe13140538667006610b428d81ff08321de2116ce551c9a38a49558e6c839737a46f18df3039637e20ffceb91dce39a477a81cb8d521bf4111400180023b9c73486a901ad000630e81cb0dfa035c33486a9110a3acc71e800123e201a495341cb9caa38a4736806901e71c9c953921f0e71035e37e8c1e814f00f4019800704ca027c320842d083e160c1d2857b0b12029c23e8ed71d5e0c9c1cd8dab01ae106408e827d1db614ac6f78f5f0a361aa407981cb0cc23b7429f8537038e2caa0e5ce391cba0ebc1d282bf1db21bb414e8c9c81e7137c3c0877f0449035e01e8007014e11f40198ed70736397475784df04ca190420f80050f021dfc73e80f3044a38e2053c03d000e027c029814f01ae137c2c68583039604dc05341cb873a0eac3a1832c81e74aac97c8edd0cc23b6206bc007029e3c7401e86410b12106406b40a7a3ca022201ec03d1ada029c01e8033000e0e6c759403d8066001c01e8199073635e40768dae807b137c3c08007083e1dfc3208225000e0994320803d014e358424886ed1aea196c6be403d800e099401e80a709be072c6ba403d800a00f40538d611aba4be46be40a7806603e40768e61064e366201ec03d014e03e471440a7800e01741328661000a03e473688ad0866393201ec00704ca198404f80051aba361403488ad1aca0c8c6c092ed0c5500ce26f800704ca1914002858d0b06029c07980331aea1bc430d8d6d09a6198c3ed8d5c8067001c216868f075e0e7401e829309be00cc0038265013e014c20f858d0b060eac2c4821509aa1b54035809101aa020c8ca8fdb1cfe0432079c00709be03760e58264807b137c00382650396137c2c1857b0bca001c04f819909be13147af8d9303b609941ce8583074a0eac01e84892872468c3b0875f132e271c03581eb0bd9036e330822a814f1a3c26f800704ca01e405380db03b619dc24440db800e137c13281cb000e137c320841f0efe08546ab871e814f01e426f800704ca029c06e81ff01e6122406d42238a6e30920ffc6f70dc2397432d8e64830f196c32e865f1de23a0c15e8e4081bb001c26f81db04ca0374079c65b0065037603c8488814f1bc405380db800a303206bc11d09b5029e333807909be122201ec0070c82014c2bd8589179500e608e852a8067137c1154007807a01e401c84df053e001c0028e8d006612140538eb3064e368c24f8c04814f001c74680330072) (ReplayFast.packedGroup 6 0x27c000877d028625cc4c180dd02361c643898e251dde099c7394405873a0e9438c841486a7107c74c8eb30efa050c4b98ed708b23bbc27b80dc8503005401180b8848325a434e89508107020c0a0c14312e5020e107814101060a04218408388621b34120841b0ba2027c0418323840a2452041c3ef0106050420f8323090628dc20b424181060f2c3ce824107de21ac0a089bd06461052120c43101061e740a085ff003a184401180d5206a450c120825d8e8a4e8a041c0830862005401180a707de097410380b884bb0de4306843106a6029c1f781bf004e0054011822122d615ec2d78147040e397c12e831886f3082c10288d6846b0fbc0df85ff002a1144129828f1b2e08d21a9c6cd08610c9e1bc9158864710c420f870f090108b627284e91375089634e9106828308b40a08371068e237a0a0c22d0282083c4d682250a96244c19189aa845b05041e384310e2208b41bf8416845b10c4388820d882a0fbc0534141864e10c4388870901060504107934d06a626e42db899b135217fc308841f0b3208b419087451356251439b88c32226439c77b849b0a2a20ea0a0c3270862020c1a986b7080a083447788fd0b2e16dc1ee81410f2d101619384310e220d4c35b8599041623ac47e85b702821e5c1f18b0311cd050647283bf083e232c89189450f1223cc39a81410a590c9e21883530f4e25ea041c43109e610c41a9832701061e9c25d40dd8f4e270a041c43106a60c9c23584610842107c202913d0e164d3400e8015083e020c06e848512c50c9e230849908621b6c210841f092210142d884b7227a130486d90ed2206117c32584bd064e022a248c205092112f630f803f172d12462188461083e12dc248870708be120448a44b789e610c2248c431083e130c9e8841b0416235c107849112251186210841f09be118489e84b68977081449144b789be10c42748205011e2452248c2e30792345a230c5e108c210c4354868f06a610cc24888cb224616643c583c303f224aa248c5b708621adc9cc879707ce1b34497446790324e62230c20508621c2c354868f06a611847d4846708d71e9c3da89b888cf10c434786a9040a11843858fa908d61664233878a88d7137c20f842108621a3c354820508c216c4260809b0e163ea41a988b91182448440e846b131a26e498584d9133111ae21886b70b6e1e5c1ee83e70d9a2642233c3b907862602230c43106a61adc49189090b6e1e9c2cc83c30d9a1e2c48688b907ce4d6a215c421083e471a214c60d0bfe108420f842b0851117e20f90db21da116488144558b6e16e44a6445180020ebc1ce82dd051d10ce0fc894c8863181c30684110db2050c4b981e9085f07e44934371841e0dc2215c6ad227910a630685ff083e4f4435684c2883b13b427289ca883708140fc890088330f2c2074411828625cc003c027003a001c20885d30245104600380a783f2082c46d4007814e083c00380d706e307e449b40a786e20d4c208820f014d10461c284170eca304a06bc3f118b1001e3c785d5000e0e140fc820501ad101e2768bd081bb107c06e93a908b2119c79f40dd883e432c06e90e8880b108420f870d0e0e44f21a9c5cf0809048e1a98122880b2c6c00e842100461b2426e86dd01a90dc60df8370864704f419143d787fa0b121d9c3ef27250ea61fa816902b10e6e3a18d6e86e31df4968432182620c821b6c6dd01290d1e21182a4867346a423042bd857a42a479c4323883e108c2d792188643107c2118b10863f1dbc29642a1878e0a8218bc3fd27610c166bb8697118221a425242bd9e66119c23890a4856b0ee49b142ad877e45444a242a58b9a3b52150c2f306e60cb214fc2f306e60a6e1f5835685070a6c14188d6853708140fe88f6850b0fbc9c44283841624720cac711017d03ce48789230fae246206bc901032a2532053c0d7136a050c4d88575083e108c3d8828313521a5c05389ad0a96154c4d588eb260a244c4239327117244e4890899f0fae0a144dc40a7828615d44d880d7136a1ec414189a90d2e18342ff86ab083e108c053853f01e626e43a3899f21c216dc1f187951196448c8fb88470a2e244c2d789aa850b050c4d8841f0846029c4d6854b0aa626ac475930504590a0e0a189b10b6208b2140c09f011e269206bc09f01ae2692112c143040a26c20a1d36f044a027c30686070bfe009c00a802304fa27044c289bb09ce2b8c0f489930d560b5434b82810b56169c48a80b703fa080c05188ed134a3e747bf838507de1f140a181b68503027c13e89c1130a26ec57186970c1a17fc35581e9132606fc30385c30842108c9ba859113861b649c8427d89ea17aa13cc4ab04cb133c2f540578002387c76b8ee31b5e015c7304225813e09e41128265134909e620f84f50901099604f8ae30406171c0ff891484971d143bd423b8476272c34e898a84771a5c34c8986844b17ac27a809f002a13e44e0823b099e12ac4e182410b8e179c2d585a9044a488c48a89bb0d2e1e940518fa68483027c571423b813e1aec57142338b821502117c3ef1fe908b61028912844b18342ff84b70d55088e1bf813e8427101c204906e8423171c0ffc5ab0bcd07ee2ba911a813f027c229801d002a021a0edc3c9109d05060138015083e108c0a08146830f23f43d588fa813f107c005809f030e)) (q (ReplayFast.packedGroup 6 0x1c8f14257800e095a095c00702550c860038fda8617001c59c42f7800e37aa15dc0071c690a2e003873a82e7001c0b94167800e059a141c0071cfd0a0600386a284bb001c92a4243800e090a124c0071ba109160038d568483001c25c423f800e478211ec0071d6108ee0038ee4846b001c70e4227800e396a066c007019908360038dc2833f001c762418d800e201a0c3c0070719055e003856e8287001c3604141800e4ee209bc0070d41046e003917a8223001c90e40ff800e185a014c007005103ce2e5858481ab0ddc8d040a7a28229a40fe8b08807f011c221403d9f7a0d6c122403b84062aea018c0f10115002632f9062800b017423292cc800700ec76f8ec10006160c2c480050eda002429f803108ca115c6c48e191d4d00c67058efb074a0eac0798030800b00ec76f8ec100060014004c76d0a6e3bea002c03b1dbe3b040018c09000a3bcc328800910c60dbc01e8e4900d208f47db8e73053216342c1877d05ee1c64269403d8b0616247fe85408013055c2278e4900ce3ff47054005800e302401d8edf1d82000c0008e250f021dfc2c185890cb625843b786171df218643198ea7001237ec002885b02ae39247fe803d01fe1522002c03f22e220140028737044d00ee76080011c4a1884231803b0d963bea01dc0a71de63b0400184630c96000471286210ed619bc77c8887110a20148f8803b107a46e46fd8e0b1bb206a4081835100e214c40c28e490a6611340c68d88814f3b04231864b00061dfc3be80a71c92198c06a834f089a1dac3b38d891df214cc0c6929110f1035676084630b06162477d853f248d029e23180011c4a188403480a7245e3bea053c06900023894231864b0c42445411f8885066a47c406a40319c920d841a08bf080073a240538d8900063b7c7608001026e3892001c0030eea001c0018efb014e362474481a50002389401887810efe18c408886170cbe3b044468e488223000c77d80a71b123a240d281110002389410b8e490676220c4d0830908de37ec9208ea68007001c74480011c4a1e043bf839d0756197401a87690006185c77c832b06162672088cec1000e044410b87810efe050476f865f0236185a0a0c0011c4a029c6c48e89026f067c15d4111866a3a240008e25014e36247248ec12366044440a411b9d12000471280a7073a0eac3188633235a3be419e830b17b904461af8d1a81e7001c10b87810efe118c22b8edf1d4e197c319861681ab19843bf877d0ece14cc227846300063b7a053c0d51c923a242c183a50756029c035806d1bb2382c1ab81eb2219029e74480011c4a0e742bd83ab2592029c04340d59d120004712839d0af60eac9e79289014f36f40218dfb0652075c18481c71569023e083914f072a446a031c65d01fe1a02029c06300a5015e537805680e7004493b40579a0a342c2a78a70800f050c4b9820f00e6001c02b841f0846050c4b9930506e226ac1a3854b135901ce0038913040a050202bc141000e237a00ac3c50391001e0a18973002a029c00a80d500ae050c4b9837904164474003841d030e23f40a189730b6e23bc06a88fb00ae0f2430685ff0d561a5c041807311c5020e16a83e7268d00560a189730516050c4b9800700ae4474041801501e6023c0a1897308aa035420e81f9086624ec49789490f560b541f386b92671023e0a1897310d61e74202407385ba08d48ac402787d6023a011c373234100762db8c92802b015c0418607002a0fb416e8253064e01ca00ac027003a0054011824881e70fb416e88c681bb0fbc10340d581aa4d3c02b40d580ae0b8c02b83c9028608344b9405780ae03740a18282813f1e9c8e5408f86e6056202bc05701e6023a02bc14312e6015c06e8015004602e405383cb004e005414281470441023e06a808f028625cc00389730222027c08d40d5828625cc06e80d505ce07a405340d58796090402b83cb01ba009c00e801500460a041108147070204fc20783ef01a90446003811080af16bc0de80dd028625cc05380570c2a009c00a83b281e713cc04740dd84ba023c06e93b5099a44e206ec25d10d610440a189730c1a181c2ff86110ece0e1420d8321013e4f4406e832308421ab42158599047604dc465820501e5037604f811101ba108633f87788837050c4b9825d10d610164b7854b12d90a2e102890484bb050c21789728483020c01191b71b7508b61f3828a826f448c116408f8482020c20f808f026e4f449614137826e101404785ff0c22107c21185b1260a450c12e4405811e050c4b9808324b2029a120c429011d08b63c588470786242209bc09f026e023a115c3cb24fd04de041925915c5023e0a18973011e08b4047801d002a107c12089bf21d64364043813708b63d5209bc9bb1306005401180b924a5023e115808f028618342ff86af026d0d4e34d8d4c826f25cc11d9107000e04da115c0830c1a17fc359871a811f050c4b9808f0839015e041822b0b06020c21084dd0efa050c1a98137013e25cc02b811b89be13bc4c189c3138216dc34c8d4d15c607a44c9405782860d4c30685ff0d5a046c04f80830c0e107c140823b00ae3acc74c8ed70a0623c48248c9900d238f21a9c4f709e6027c4c1811b0c1a17fc35989bb0d3a0d4a08dc11b028618342ff84050d5a106c277823a88371df409b8eee8237) (ReplayFast.packedGroup 6 0xfbc1e48025081e02242c185690416081446e89030352484a00dc01b162e3dda044c57b0afa454a009c013011224940fc81ef12e24cf4481408981120fbc2e8856902120814105890307de06fc1e58e5f22a615ec88d81a911b90426044802112e10226044897101cf083c4ae4089a6de004e00980891366083c101820913b2247c25c88f88113004c07389d90112008423540898026039c4ec84b90111039e102820b03f2247c47c894710d61e744ea854b13a1022622f8021850a006a009c02100260b2404480e7095e3ddc48883c508b207a410c86b70211086605f83a302134d044c289a681cf004c01080890c1e18040de83d1223a1aac0738095041e02544d386971dde0a748a940e780362c5c10888d881131ec422d809500360f340738089162e2362044c01b079a14d425b402185da004e307860102120f1c1e583c90d5a004c0108219229602fc267801b012a1ec42768089220d08661e483cb078e086400d80950c1e182436c86010d5a02248878205045900860f480138c02183c08483c90d5a004c01083cb016a0f1c10c849112fe3e9a10cc7b100360252084c40d05ce1524084821b22a6000c3078609081a086436c860112f2254c35c84851dc61aac14484ef1b6603c476444858b1a160c34b896709de134a10dc21b037e2492206c21b03d2249210dc109082607e42a3809482130fbc0848095042b07e449241098a92184c300860f07de18241f6810907e212142068979124a085406186b91fa9085610d821500360ca40f781f5121604bc47045498f4a1ec404a854708260fc44bc45478702006a2a0c5070b920aca0fdc1fb0ad114f617c8b1e8a13114c2f740658a120192298c03527c514be34e93c88a570044006818484870ddc1214285878e0a12293c1bf1aa106662328198803b1eac00e451d8b4e4e3202fc04300bd008e1f580228a2b169c996441b88362c12288c0011c2100e63d8803887830f7c774426184d60982136c3c104d914069008e1289b30b3c73844cd837e4e4a1a4c3df069113261dd92de898b3314853424387e6090a261d02f1acd0c8e1e7832284af091412b42c387f20b0a260c3c31ab1067e1bb819e897f0e0ca1c423b843608ea25dc50726350b161f882c4885b094c6c5439b9d7610b41cd44b9962e006a10cc21904361df41f883b0890b183c30483f12459116e22d84b8804b009402c429d853a26cc27683f907fa1212257c91b041e4eb2242c9b7131e26cc230c5b70105117e25d88f8874726cc4c786b9136d0d660b58544853b0a7449a820f12850a760fc81f7135d08b6485891f0d72248210bc0bf04ca452a100c5c5163505fe3a3927481cf06fc07341238b6e1e5a073c77d07fa454a02cd33b129e01641f8897900b20fb44a9812300b20fbc49280e712ad048e02c83eb12b1039e07381bb077e01641ea82f104a220fc4628123028f16643d3879081cf051c091859900b20fb41f583f107de0f5410b8215125224c44a58933125a0f0c39b85b70f4e0bc4128893d01ce05fc45c809f0f1624e434782010f2e232ca078e2304ce39ba100c6b7248905fe89086550f2e39bc14e8e4681cf24b44a589290c1e182430086ad0db2251c07386b90d323b820a3c1f90245039e17883c307aa0e941d18251281e08b432a88cb11721f5c1ac80e713a9048e00d8970811308142424059882a0f2c1e3934d003625c4481820111b9009610c821b079246fc02c83b08037118400d926111ba009425e896a804b156c4b0401b88c2237423084af0c0212f40098025028e09f496a827d0026006c044817f0246117a14dc1970342068c787417f831e006c012829b06f605fa14dc01b004a0a6c0bf818e897b170c98c44bb83ea251a0c7c1970342063c78644b78c1e180410c821527b61aac14a42739182231440e87cf04e60e3c20544af896e170c2d5931f037a118400980250c264c642f48147116a144488d839d07a212bc2c844b788c212ec25b88e8897708240fe89108247006c01285c7024512de10188d488b3116425b8934897326cc3d289b688c3255c9a28903040611844ae81ef124a4acc42b80bd079216a44b5894f263a259a25bc20311fd124624281ef0d3224a2242c699120d11ae4a381ef123d11861c2895c88bf25d44b089790f4a002a1acc9892396272214dc2170036009410d83eb06b2085c10d829a88b71ea43d989de88b307dc0f7891088ab14fc2a08747029a2842228c5cb27f90d66a0f8358889b02940518ada8867066479e40b7802e003405b409d8b920272218c39b1e3a3aea217c2f306ea0cb2215d3190e8910a61fc927c883f17143ad85f726e9106e20f8ce90836083c667442387f20de220fc41b199e08440fb8b8685970b2c8fc441b88362e1c0fc934519d1106e4d18411083633a2208c3cb0b564c24208911a883b17440c6d12b2402063220dc3cb041629940e9886b19c6152c673441182020d5c35d440584a602a406593968767452c1d5c4cf017d0e361c181b282bb17140ae43798b8e49f4003856886e316ac98f436f8da61b3c07f43618f4a1ecc601435d98021ea4616407f810201fc014435b8c96187c22c866880b7187c02d91db06b90d5e0488049000d0d3e895839503a90d1e3da87b118010d063ae87d2867b13c48da432ba4124c62003c00722590c9e00393a08647))) (q (q (ReplayFast.packedGroup 6 0x261467d4379849a0de430a87b30c551856277824d161e07bc2f583b3171d0de612684ef06f21854315c203166918561dc93750b52080c0fb8b231552361c9a0437989de34341268b0f078a4dd42d48cfb268207bc35b80bf171d0936316824d0c8234343d28d0e849b18b42778115162e16ac31a824d03ee261431f922909be18541bc8ca3186234ca1bcc4df0772187c1bc84f50cc10de631583b9192a34d435c83790e01198661880a50a5e360c2368c908c2b30cc6358c6d0c2a3172126c985049918d658b85ab0cee44741e880ff0746446c00b809b049a07dc29a8634849b321c6868cb51a1e33ec35c824c8c5b4e74277c4ef0cc21a0c316866a8d07083c330462d83d218b233ec5850afe048495f46618cc218b65fe867d0c5a19ae0fb8bac8c5b19f45fe8115012a18b41018b33194219ac8be8d3d00b24b6466185bf19c919ae6348c310cd519f61078bfc8c570f74315467987fa086433bc3d1152d19ce1c291588cc3342c0fc866089df13bc611466fa4ba21fa336d34f012919ae3088d3089df19ac1028ac08873086427784390102122a335c1f9169a0f2ca1081148cd31e9c272869708c1007600e915b12891996054857702ce090c086422385ba088a331cd330d3a31aa330c1e9171d18462e887870b62023c9578611069d09fe1c28c1284ef09dc13f83b08cbf15d46dc46578e6e4cda328c651014a028c56a465198ba0284591463f96de2e746188b5c853b0fbc14e82188c4b04bc0d9461f8d2e1a6462e429d825a02b411041158c3e18fc08a829d150a080c0fb89f7067a283a14ec29d03ee283a14ec29d0f521ecc54a86dd15250a761dc820313ee16ac3128a350fea0f4415d80a9015a446c524829d05a20ff454a85ab271a29ec270936b0ca1189661886248ca34cf4549464785b6309215dc5ab057519063d487b31a9118fe1048115944618fc08a86408c432ebc3d28bb08c1b0f2430643138d2e482a08ac1fd0c3e4dbc30f8b350c421e9459b8115164616a432384ab0d76133c9a541158b8a4f945808647050a4c645788b2b077e0d9c08a82f10e6e0c4c8ae88008c43187c31089850c3d188659a8b230c42191e0fa8aa88c431aec0608647166e1884327c6b90711191e35d80c109561adc1c486d715cd0e2634b84e705aa4724380838b071244ba260c2cd04a21302322c73d0e8208b2320c63f03fa2c3a31fd3450c3d18d65d88baf173a2dbc3d285a127d518be7d987bd24bd18b63d486dd1a8d10b616f842c8c570f646524493819a124a314c4972515189e3da8d0c8c4b07a4524462385a22f4a310c1e915cd187e611820b144508d69028234895f12bc3c4407587e24e22013c7371155008e0138075004505ce1fc84290ad2058406640498b564c2488d804907ea05cc048927c80b347fc8a19367025e15dc054824300b20e7c08681668c33173c3cf8753044d185e1c18e668c2b1ae4169461387f245da27fc5a909fe48a2308c0ab0485183e1f691728c1b0b8c9f742d387721ecc16991c88c1318f422042a18e860a82303c48f1b1911460b584508bdf123c277918888d70fbc2e685ef045d04ee0b685f4812704ec049832108d51806366809483d7173409b81ea8bff13bc6ce45fb87de0e1414482188beb02ac057802881c33cfc7e280e120f117ce04881b11d36010401444818f2a1e5c3a386b70be5025e2e685070276024c04b813708d5024e2e685070b5e06f40f2912b069e04dc1d28092886f50542408437045917c6128801a82ff05fc3ca408f8192023a2f7c3210ad117a68ff81868bcb025c2be45e385c63ea22efc16b025e0e32093c50f02ea049c96545b98d8603ca0f1c13103a61e1c0f1459d87de08620f1d37d072e02ac6fa824300520e5474d81e28b0b0fe406681e28afb04248ea456f87960fbc0c64561850a1e4a2a9c54d15c51526255826584ca1aea207c5c301a6103a2a3c3fd04310aee1e887f50152446c05682ba8a6b04840b344cd8b560f443fa8321223512e616891f8896f15dc98d44af8e6a1e2c3478de0892316a48bf44858d2e211a235c5cd26a5117e2569045233d116e2e4903c88b313c48aa4423970207e4666441d96261e9458a41738b8e05cc2b44411896640ba047c5d1091e16c40c3808f074a0e742b480072235023e0de808f0b21103e2789264881b14ec29b900487470f440ea4379913e2284890912310410dbe0f48ae286c3170c278924886bb401429b900686af1a1c344432786c20d72191c65d006a1f12009c01308390c86009835680ff004c03f430b80260dba15dc01308450a760098378831b004c0c6428b80261042003c013000d0a2600983268507004c19142578026095a140c01306410976009830a8493004c15d424580260a2a0b9c01302e5059e00981668487004c141424180260a0211fc01304b908f60098242846b004c124422d80260912113c0130481086e009823e8433004c11e4215802613320cfc0130469061e0098226819b004c06641578026067a0a1c013030d05060098142826f004c0a0411b802604da084c013023503fe009815681cf004c07f4029802600a2044c1cf03a20e5402cc5750ad1009629b908e80431d6c6ca401b87ce44ca009c01312ba0094104801b11b9004e0128021002624940fa934d11b900964b8821512e2039c4b8801300b2) (ReplayFast.packedGroup 6 0x3754059811c8d9308144f4453d82ca4c6a0bbc1770a791b0e2e4856902ea061a149d26705251b0695d909f17310ace2bb857505651ace3af86af806a1a02351c0472499031606286a31e751ab61df8af48c5317e47d6458b8b1618a2354c6050d010a4698982908d47066c7f546a18f4e2d4a125c72904951a7e3d38a4e8d2b1e9c5144693948e155c521463ba48601c42a2411d851a0474149863b051918a62c4873107610266014824d0131095612a86288d231e9c68046898f4e32ea343c47708da3cfa342c7b50f4e1ec468a46838aee35ea328c22d0ca10e363a0867b0ef50a060b593b305020e32261c4410c7a130a335c2db16a1198e16d82d117ad118627684608cc313b42728b268ca3123c27984d2886f13cc2e4867f086e17ba323c43b090d190602286428c7f07049dd4635894e073a316c3d1223518ae3de8fb3039d188616882db14990cc6198876b065118361ee83e725cd129e05484a68a87150c533836514b917a638b85028a870da41b58cac89df000414a44a7815a04da22ac57901310cce696931a82cb05bc0b2424d81520932027ccf9128a32c200ec04f003a457a10ec5070b5a1d6200ec04f003a451a0edc7a71729007600e8673009e366a0b2c16500510076027821d003a0ccc0ed84178baa1ec491d41db83b6082c0fc83d38f4e2852199c04f043a00749a781f9058a0c063d387b1176d0bd60b281210365007610e804f041607e400e8333140644740fc820b141617541628a150cd248ec171933a818f04441d8401d83f2082c10e804f003a280c502820b03f2447450582c5142a17241f385b70baa19a491d82e30c1a031c5038417141a0bc41b1850708a9007610e934f0f3a0b140fc911d009e0bd45b58ba117462de400e8b9a85eb08749a7879d058a07e402782f517562ea43348b6c85eb013c10e82c503f20c045b28b75128a16dc45c912102e22d9c1f187950f2e1d1c35b8e9724ea15dc17a8d2c862b00a403f8b46860308749a781f906020874162804f16a50c062e481f9009e16dc33483e716fe251445c91210f2a1e5c3a386b7259e14fc74b93950aee0bd692183a2843b087402781f9041e0bd43d88b9285eb1e9c99f8b94843b013c6a5867705ea07e4107804f16ee352c2778b950b9644745c5859709ca0f440e98b8d16d217541df89450e6e22fc460882910d24cfc5c9869705aa47249ab86b70cce0c0421182f10b960f443ad87a3074208742fb911a843b150c1df8677021e4cc418a8363043a1ddc1e9809b0152129c014848d21ee4e521e9c3d103a644741e9829489df07e488e820f17160f440e98b8d16d20ccc5bb81f9041e0f9c33480c717250cce33b82f5a2860bd49b38577015200a40b7931a818f16dc4a288b90aae44842408ae2809f06fc2e693b706660f4488e84ef07f2094c8958569018e04dc05691ff039e0e8c027857b051a0a541d882df26224ac2277c4ef07de21ac199820b0c42081c2f487930c471e9c3d88a9a8c43082c277862110d60b145144621841613bc31083328bd317a41174621845e178c2f4886b223a188452a8a5b0cd228f2310c5b70b9a0fbc2b48175045e15bc43593b70c4628fc52383e30c41188e2e6856f10d644743118a830cd22a3a311c3e70b6e17341f7856902ea08bc310c945117244843ca8747030e02b43ec916a81270f442d783a30126446a240c4f70901187e09391ff047e061c0bd8137022218a2277c4ef25b917a609385e889df0ccc33b8167a7620e7c9d9816b0192059c29a8b1e86674164435917884e3010c199424d815a00a210fc695043e09c208ac24d059204549a6852509de187c27c86cd13f249b2292c115049a314c611820f0a4a342c0fc8b8e8c3f09343238bfc8a4b07a427740cd87f2094c1e8867703f616140668243252a44aa0fdc161024207ea277c24d0c462ff21bcc3ef18b10d161a288cc844f1cfc113424d822a0934315837905c24d321bcc635049a18ac1bc84ef0c3e18842d483ed078a16940e281150bd60e149a685e709f64e6c2bf858106461cd4292809b10aa06dc08781c90fee23143c68bc50d323092292c735078a169408a863f0a4a14a4263810f0d1e1e3446187cd039207bc3164525887a1494729463fa74a131c89b9241008e06da191c7750ef60c8c0314621849a18ac1f693550229187e31a824d0c560de40e28115070a456405d86510d621b5c310861f0cc518867d381ef0c4118d60f4862b8c562614277462d81422d72315c4ef26de093427785eb09be0de4315862d0c8218d43d2863e8c8307bc5d7463f878a18d40f78b6f26d62e7231ac1ef176118b6315811507e217147b4935126320f240f78b9d174a2dec98e8b5c8c5709fc08a4379849a0de41f6811518b22b021bcc4ef130a0de230ac5a910ad0de62778115049a0de430a934515ce2cdc5918aa9018618b43d2862a8c5b193c315d36f166918562e3828b07de2b9c591935126324e6c1e48b2b15e2195c56a437989564e747b48ae715e20efc1328aa903760f94061939d1ed22bc425586b707e20d049a88b0107920bc45438ad4849b09345fe81f703d22d3207fc5ab0cee0f4407f911b002e14d2126c24d26de13ba126c4ef049a0de430a8203166a19041dc8b3715ce1ae49a08985164518561bc824d09de321c6868d0f161e1ae43d283c52682)) (q (ReplayFast.packedGroup 6 0x7bc1328a0a822f12f408a8341151e166c282815d153616ec1eb828b050a27ec52d817d0372028c39b8117077a1fb43f887f70ae621b4462851f09361e321ebd345238905761a08a8f07e217140ae939d27ca01d44fd91c514b6051405186bb02021cdc98e81170a5628e491183c91ede1dac2094341822a0f5c2dd848d05160fbc14285a10d2e1e940948343023a0f2499289e92666104c1a08a3d147e0d8c08b9372891b04541eb85bb268a1a5c3d28343264a139c383808308cf07bc4f443d787ae0a2c14285a10d2e152454889fd08ce29721ebc115268a0b4c2e293e500ea1a5c189859b0dae12344f189e913d60f5c2de83e501861cdc3fc940a891b166c0f78a0508cf028c1f4c737281622ec1de43d793c605544f643438d6202ec2688fa686831c845234313941a07bc4fa42d393fa07bc50a42bb945e27c453c931d14a5060e4fc927082af0f141e189e682530efc1e289ea815b3e7c7d990da809301249b78a24815347cc8e54049943e28940c180a90092085c53a8a7303d2290437c8720812716ec08e4049944a060c05480ad040627ec15d83d1149a188402483d907ae299454d86f902521f5c54980930c3e16fa094c3b911a61f3c1a1840a815b02a40f48217025202b41ee87ad09ce080c4f485ab0fea0f449c6809b0092290c1dc85a10b66138c18288b90ada109c8908795148e024c38d4129815207a437e821707b204a437c81570d72139c1694157842e0d0427385ab0fea0ee42d085b3271a026c46283050f9e1bc420588a50a8504a610b85c707ea4edc93e8569022a030426683410f5a1ae42dd801b07160472056c3410576293a054c6eb14d61c045048a75249e489c2d583d10fea02b404d85c3271a2b8c37c85a10d2e1c8452080a914da22940948a51033e0efc9fa846711821adc4348313091a1372054c7f5013616ac2738697015206f4213811f060a21941df912114a20fa49cc815705061d1c35b8a5f01a21d3408a92cf27291c069ce922689c70ee418993151aed060e51281830e022a24539820313f6138c37c83fd255a1d741eb44e389c607a452647018b8e1c0451687230df21bea391ca2d05b229ac27386970d62452c1fe872303d22902391c29905d2501484947018e4628c434c82db0f661c040f48a448e031ac414c87008e471ac40f487b30d2e0b6c380c2e9213914be27387008683080c4fe42cb85964de20c1ca25249e060c53581f71415060e91385ab0d621a5c3758a2d14120b6429786f9263e0d0408a8a5f0306055436b82e9200114be16c80a509ce0f0c91385ab1b0614bc9c68d628dd707dc4ff42cb8dd60b2a36fc5cd0dbd1c862d086970c9e0364962471f83d248c238dca3f0e9a2922387ca3b14ba27f498e8a908e17203450c4709a05e460c3914567814a1a6c2b3881a8e0f278c9748a028e03020c2b3c56725891bfe7af82948867072c21946fd85aa188452044d1814a028c4f343d7817e0f5c2d584d08df707a463746f98df229d43d98a9a8df31e943d48a728a0316842d944d18ba60ff43be914b09a2140236ccad10d322c9a307c3c72665054e0a9815117010cb61d383990659165e1e593328a8307a4570409f871e027c0f4817e87a7083c516438f813e07a46a581f904160e3c16283d2871f0b1404f81f90416285410289e30796150450981f904160074500869b05b213942db820513c6165c01c83c3113222e4893838f22421adc3ca874724ea34b42bb8db88a830b84102860f13c509162a082448d3f1ed453a46938f4e1ed462746238d3a2d82238c0a51595076e3da81da86a71e9c58a422f8d2e2ab204fc6d9058a027c1058a1e82ff07e41058a0a813f0d4c04f820b149d027e1a984710db216dc00e8559276e08bc1058a4d147e28ac3d583e3040a27a41e58db90aee027c45c912102fd15660fc820b14050d4e23886d904160d4c11786230182156400e86928ab3007432784e3986228e21a9c20b0d5a1e9c2db820b08e2007437c83530903175491d435389c60d4a238c4710db2007437d820b0d3e293c51591cb0b6e07e445c8a03224217349db856f0ab228fc1f184808df7082c36446f7840a27aa238c6d9003a1bec2e68285041611c437b8fa90ade0b243d38a3b14ba195c54846f78f4e1bda238c20b0db21bec9db85cd003a1bf42b78471186228bc2ab8a328dfb30c437a46fb803a082c35687a718621be60fc8a008def08144fe46f5840a279a356c1f914291a4e6188a3a88e33eac27b84711d691576052887a82fb0f14356417782fa05dc10d45598d2615742ac8c8e8de32a042138a90823b1e944ed411187a2047204cc11101311b960e094108c9f1e9432743138b420c4a29ac12d0a6916ce3d986e488ab16cc22a462586fe1892032c77f00c911863d584608ddf1b6c5f44075878e01d2376c06b10f90f061fe83c084e70edc139432b8b4e0caa029c18b00a50f6e1ec83dd07b62dd2374c7a71a111b9e3d38cd08dcb1a5ca0c46e18f4e323236cc20f0db116fe5478a5b0b7e106a36fc1370ad10b2e1db82ca8db3352c10583d714ea007451687a718dd1b4e34b8c7288ab115464582d9185d115616a82cd18990d3e89583a108aa0d3a367c7330e82039a2d9c2db05a20b5c61b4471906a16cc7d2405b88e2016a063c72f018d1b2e3c093c2851f3c74407828e823b) (ReplayFast.packedGroup 6 0x451a079c251059e19bc01c40ad822a08ec05680570036083c079828903f2076a144c29503f20a2214ac20f03f22e2a144c01d1abd08ae1bb93f281e71ccc3ad85b901e61af436780e70cf61dc2056c01b04561ec4313873323ce027c1c1868501e602b42c7422b8456045213dcc3116c108ae1078057003607e4115423b8036479a115c01d16b2352c9d793071b2107c635c85f080af006c02b81f916c9015e02b801b03f207c4041879d16da061400e854b16dd07c60fc820f16d106161e38383072104ae8a1857b025e06f41bf83c707d60bcc1158277227d020e0fc82051541015e00d855880971ed4370403d807a0a7a00dc20f0036012c02b8083040a2b72041c01b041e012c02b837918e9015e1428057079e074c2ef8c8500eb152c08a4057840a2b82025c01b00ea015c00d83810106027c1058205009627a2041c20b04921b2203ac20b1479015e00d820f0416290200dc18500ea015c00d82b70106083c095401b830a01d402b820f003619e413d80838792508200dc29d00ae006c1028af68037061400e8075041e015c15b81f1022a16d41c2829d07920fbc2e8859d240244ac00780c1047613b404186b905761a3c00d828904ba093c7fb804105290aee2a5820515dd0a7603a8185041e015c00e829d03e10ade0c2801d00ea015c107934f03e332d413d917d0a9632ca0c2c07500ae083c0c281f104fe04ae2ea812a83e31b740c282b700ae08140f842b780ea0de40c28057041e1b7434442ab8146028461d418580ea06141f78c5900ae081455a418580ae083c61c82cd04a2061444c8cb0830b015c10780750c2209ea095c6ef197101d60c28057041e01d4095427b840a2baa03ac56100e908ee1028af4830b015c1078075030a08ec09582498ba20f2c425808f260508ee1058a5514ba19a452d4185841e015c03a80dd041e015c03a823b06f604ac1f785d1225648042b483cb05f2466429581850442023c91e423b841e015c03a8e5f025507c63d38af68257082c37b40758416294202bc12b00ae0adc03a412b80ae01d40f8807500ae083c18b80e907360454102830281d30e0c097936701d2151a056c741061501d602b807500ae174c1fe877d037e48ac8a592a524020f3ca0380c9013e09240e780ad23fe08ec17b827b06621e6a056c5d3098a0ddc0564057841e015c102812b05030fbc9cd427586fe450c983812f26ce01642ba82ab260504ae095835307064c1c02c86910d2608d612882cd1156051e39a82ba825708d458a8383028e0074587854b0ba22c343a1812b060e44aa0a3c5990b6e0e0c5668ac904a20bfc1e18c3116262c2c279827515f20a0458787d71196448c0a3878b0e6a1a3c18382190266464c9e3832e860f0a04587839f072a12fc181c54b161909d61f382f3276a0ea439580c10e8e08e43ca9131054d08d61c1812f26ce08d4074823a846b0f3c1c180592795015e1078205046a082c4f78a7504ea015c53942758cd20bfc535911d1459015e2ea8275114a015a13ac09f024e09d41374235878e0e0410589e505f208d4025c3ef08320f1c2e893030ad2480406482490442012c89f8eea85ff1a64230423587de08d217cc09f03ab16c4909846b03a90b4e020925685970aac89542bb98fa4d9411d42b787fa186430b81330a8d0aae93d81b684df13cc13740ad8eba02b2137c5cd091e061c26a42379fc60c241869029046e4262131c2f107be503c458426185e20eec4228261104e0c42130c843108a1954891826282bb094434c826f05fe09840ae426fa7160c0c9df826e821b0e5c086400d802200340c4427984f21a1c9d4427988d211cc23a8f4084cb3d4c2318f48840f014422241eba05e1bfa092c2f9024a142a0becbe505e22fca0aec2cf271d056e24b81ea82b30edc1654157908212a2094c3750201047e1ee82aa82030bcc9e640e183d22ed2056c3f72342056471387a280932894024936f01c202b40808a890a922a2c14589f30d7617040f48a450d721e9498c82850bd62a0c52a8145099e056a080c0ad01c2055c08081750d7603049db83ef051606fc2e081e926fe4c7c14285eb0af6164c27a941505f604a408f89fb14ca2a3c52d81b901460f8c98e83bd05e228e43f686550792388208fc6970c9e1e943c589e9148e290c46080a310d2047a0abc6bb051609e44fe8a9b0b46028c34b937f15220a141f48a5c822f13d40c140e1a6de038408b8a0b03de27ca08bc0e1238a045c3d286970e420d0c99284670e0d045e07080ad058a0b4a00dc2d5003503862d5931f015b045c9c08117015a2a1454192610a9a29da056c117267a057407080dd02ae134405d85a109f207a40568a4713ea28cc1f381b90d3a130416682511156207c88587cd050a07241838a56815b0374080840124c20a1415d814509c2109c0568f6b1f1a3d7c81784430882460c0458f9d0a5618f47cd82b70f060dec85e40e1822e13e493680e10d9a27e2070c11724da13e499e831302fa0f2417182070742498499d8ae30e121b0404684e1084e03820bec4f9062602ec268926115c613842138f8d0886427c81a415da67a057406e932b050a1c3a0aed32b05a5045e25e811715120454541815d0b761e949a289f303de282c1428a55128a22e446191210f9a318c1de8a4501424c94518415d822e2a2c255939d13e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9a0f8c6910f5e1ed468041238246092c1a3412383e2158412591c303e2092c09141f1849607c406b841683e3092c2ea86ef03e101b6036818084974cac125424f85be231a125c6dd1b3508f63d38ac68477092c3548744844f2dcc2808b6a844b183464683df19a1087e287853c843b15442a58b090c0e2c3210ac74d061107ae7d981ea841b1e9439041f183e647ea0e5c8a5039507561e582f88003000413b417787ea05da0d7c3cb03a9015e02b8c7682e30bf411d41358962117a037c7a526d5003e037800f0f3a06ba007c1f9026a003c59e413583f204d40078b4a826b05c409a859500de003c1c2842127461d1c39a81f118b2035c1ea932907861e2445c91210f2a07e45a941f1826a05c403793a3013a0e1433f824b0c6e003c2a58115086e02ec10281f920324c3c552417183f2003c5a88135035e07c4007806f01ae0e140b8807505ea08342eb83bb167e2d4c08e8b4882e3003c03781f105b213b410e8699128a230440e8385079606f4229809d07da152c08a82f5041a1ac42e48171282a0bec5a480a51132087c127844b1d660ec2106c78722da02ac18a41f1801e02745a04135801e04d20d7c00f22bd06562388afc82830bec10641358aae2b8a092c385036904060fc8b8c80df003c6cd406582c6049201ccae30d1e08f2007c03903d2096c0074039801e1b74032800f07fa00e409a84df080e0404098914b26fa086493d804d00de0c7c0db41358baa00e403281e908aa0ba408081f12129040601c800f00ca07a41748451022a02ec1fe82190766154484b80811495019601c800f037e174c03283fd044e0ff409a8218801f00e400781150a0e0a92012c2f106ca2aaa007c101007205049be93d303a60e5c6fa839d072a04c42d7879d03d20854007804d00820974296876b1bfa0b9401241418c2204061028101028200e42fd81ae8283083c5664101840a00e42ea81010aa217ec8fe41018202083c5858c310a81040610281950202083c5668141035f15445674195832a04042ea855123fa05061f78140832b02740ca83bb040a00e4080820f25b2166415b85511196425c89184fd095d06561028258820300e42ea819502021e7435881f1035e08941078c4c844b1ac40d7827f09ca089213fc20f19fd06be2769107041e06bc0fdc697188d07c60e983950262140c10c843b010214b40db876f0c8d06be2768699220d06563088101840a04042da819507de17440f492d922562c1c565841b15be030416c81f0832b040418885d103d244e456f8acb05fe106a080c205020105a61738414820307a413f8101062104d609a843d0a59059e1da8194807300e40b4861102ce07a42b081af03f630c41078c4883f7083c67c416980720de401c8169011204520b4c167060e07a40b481af00364b640fd8c4918820ee4168819483f7083c6188cf8835f083c642416998ce34bc6188c9e82cf152c08a803901134ecc0b58167002204b42f9808882c344e40b4837d060615d409681af03a104363c3810d02c2124c121410d87f216142b4812103f615fc08643078c2200e2181d13902d219f215bcb150fae2be212dd32b04fd00e601c825b060e081459081e918622b9212dc2050072083c0f4825b10d601d212dcb0b159a30c4570419586ca047a01cc599040a00e20a0c67f087100e604e8039229638ec060814115de2b4c57f83bb065e0bc42ee934d017e0b243b286b715ca0c0412883df165e20e40ca8ece828300e418b8074824707a413f4039957e00e496c8ac703d2006c4358115128a22e489087d7156d00e60a081150072155c21b90968073050408a93b107aa0c4401c88b92242048c35b85ef0aae425a0a0c31125b2050212cc20f15d5050618987d71196448c0f48945003504063eb88cb224600e610780391599027617e8303013a08ec0f48d4a813b027417e82f6813b0cb498382fd028202749b393d3247a04bc1c181010a661f8a0a0c32d260e4d9c8a185750aee04bc1e7838302f206dc020927b017209640d9829d0e6605041968179070604bc0d9829d26ce4c1c91e81b724f6450c2bc83030d620e0c9ca825b0daa1b3c15b4141a7963cd41cf8140865f08141078b0c826704cc04081b6865b0c0c17e82f7275d0c4e1078fe4862308141078b1486130d143eb430385fa0c0c11d83ed078e4e22181c2fd05ee0c0a183c20515a50c0e0c2915e86030f0c92842f783d2006a163c53305ed00e601c8b1282830b1c1c6814082f304bc1e781bd05e60fcc0bc842e85ef0e0c0978221260e4f4c91e81010312189215dc6d318c10ade15b812f079e4ae49d3832d073e011497f819f0bf2426c83182ed0d9a0b1a15bc12f079e0bcc1ba92b8853f157480c8b5a853b4d9c983923d27a6062214acd010fae332a141c7b50dd108f624785fe839716c435a828283331e9c34f41138866072c0cc811282f305e411e428985ae2f22012c025214502b62fe85f90ecd027608a80ad013a07e424c838f1ed2015c00d801d052a0a743d3820505110a761028aae852b007424c8185071d0a266188a9e813b07e405680570036027411d421d8f9200e204ec01d013a08140c28aa4813b0b141bf9307043a0a24180809d15c6081414a409d803a02742f780c10d6e08145578a9f0b6e0b342f842958aae2a9a144c38d0e661724328423b8036) (ReplayFast.packedGroup 6 0x16c0258cb7013a331c3d48017012630f204ec00f06d9016e00780f30096027c1e7812f00b6025488d81d30aea15e4424800f08462e446898d0501861e6435b84d309ee154a02dc04b01e6027c1c1812f0a66066402580f3013e4d9c04d930700b607dc058405b801e062c2118b9119fa0f7c06181dd0ff61ffc43391230fba20943e5805b013a344202dc6ef05aa139c34b8d7701fa1294382838b00b60a9a079c59701e504a6095812881e74b64007837d0096027c1e7812f05e610bc04a936722864f5c2ba85790c8a134c0d981b709ee05b4043409f801e0cda049cc310c2232fa03ec00f1bcd012e0258211001e01f40498c8901e631fc09d8ca90f52059c3eb82d7119630d4891917d128a326a049c379009501f6007804b00fa0b4409d80f3013e056404981e31a8233843d4816681270b441ec8157001e0efc6758d391a8231c417881310125056604f80f3027601f402587370c220b440aa81578f52059c0804155801e34e499b8c708277006c36e804a8203003c66f8c31188501f600d804b06f21b74157807c81e74b64025407d801e005c6258c3100f9027e00b804a80fb184467e406588a601f2025c04b267a0192049c2510b421a7405288ab0982442c39a881f0ae2055c2964065813e02c2025c09f0096100417e8093026205549ce925f22fa0f6c079809b1a7e0ba40808b7516e62d540b3869916ce0df403281b7044e1ac4020823704e504069ce80f322fa04045db8b6102ce30c45c38065174104069ce80f322fa0efc08081671f62232c46987cf0972136409d806516ad04064c2810082ab003c0988401077e38c45b88bb305a21ecc8be937d16be0ba404d82510d324f040ac830d1bbe0572049c09f009602c49ce80f301262cfa079c7b30f522eda049c04b013e02c49ce83db077e03cc25c8093130a04ee080813b04f62e8209dcfb1041a232c26c8b5a82032d8c6188ba2812744745a98b4901262d42079c843108a4484891894517563ec45d440b1801e2d3a032c13124be0df4032409f83ee012a041c1bb077e0bc41c981dc80974d14007803907964d3406b93330592004c5a7801d001e030c0258bf280eb003c5f9406580ca04ec0d9404b87ca06ec1df815505e21d340ee87990ff61ffc3fe87bf104a20bc15183488073003c5ff40218d3207ea00ec00f17a9006e0078094802730ac007c20f040a003c8bc800f002607a48a34013803a003c105801304924512009c01b0796027c08a914707de152c04183ef013e04541e5804b0a96004c5418c310bc628ca00dc20b0072092401c8101022a006c1df83ef0796152c01080750107004c5234075820204542da83ef0796004c541811d151d00860108013152100e61058481246603cc88e817f041a0084356401da532003e0c68171007207a40c6804b001e05c49a780390096003c03a801d09d213b43308b1d165e16740588606803b2acc0418075157e2b14025800f0072166400e8115003616d40ea83bf05fa0fbc0df83c90baa083435c82d518c611842a888cb119e1a3c89187cb0f121c0c39a8667070a345c3bb8abd23fa123c2d684350eae1d4426388d117c507560108ac681074b6401cc04b001e19cc025800f269e07e403a8aa70096020c0ea8aa500422abc007801d022a07cc230855100710756025800f004207e45578669269e07ca0b8c1db031a05c40c681f90096003c88e917d003a04540ea854b173507560fc804b001e45f4010807517562db4334934f175101d6025800f003a01d20c6d05903b6012c007801d03e204520b8c04b0ce6003a080c86b03a9027672b839f23360e0c2ed87531d16095a010c021043a05c410785d50582027400e8115079a0634080421d843a008601082f6843b00840b8820f03f22dda010c02102e248ac11286dd041e08140b8802126c22b84025817100422c4c112800f062e04541fe8219047a2c2c058821c847b012c112914b0182361c1c44225804205c49d7418d83a6352a010c20f02e2012c0c685cb003a027c00785b11a960ff4952914b240200840ba85f5234a089428385e4844b012c00782fd233e133c8ef418d82e204542e7822507fa076c8a59201019208f40c6857d07a2092c057808e8497012c10586fb07a508f60b88115044a076c537422582e2012c6a5800f03e345f4080c54b0201076e0258017001d027e025809f003a003a0b8c6d7041605c42b081f122f105c60f8923303b608f40f881712656012c88e817f090207e416a8a05077e08949a0423da38207c69ac81db83b61584025800f0d9207c4025800f0b321bd416784ed0602089635b938683e3012c007932b040a27ea079c04b001e07e45008a1301e630c404d916d02fd076e99583f103b60f2c0b441db8096003c8e0404b84ee0d1c12581f904ee012c17b81da83330a740d94123a69e0612025c12304ee012c1058198809709dc09181f903b607a413b812303f2076c11e804b002f0894090853503e2005c12642258cee08641cf83d1039e199488d41f18ba204b40908535030e0d3a025c123047a09dc0258693059a09fc12c820f04a217642f081f903b60eec11282f1054a0a0c39b88ab0c2207c2152c1e326fa07c404d869d265d09fe091827703f24b640ed42778246082c34a823d06f207e409186a0847b048c102823c84b738b462342598f6a)) (q (ReplayFast.packedGroup 6 0x5ee0468226828f023c09385870a1e051c05781872729051e04480970092049c003801b1f56141c0e6811b8412051a057c3d127d1025e00d8127000e17340df848f0b6213cc6f880af0b22025c286817b1cc502be09385b1091e006c04785cd0b12461405580af026e1b94137409780361b1435f84f3024e16c424785cd037e18fc2c8850d0236039c151826e811f022403e8097054e072c1ca81270b9a0ab400381e50552212c04742ad872a5024003813710960aa60ed8048854f022415341cb8112072c153cfab0035072e0e58089024e001c0e6819e8397006c0e580510086049c00385cd282a044c33a867b01ce08b424a84dd2232034c38c822504c1089e1c382270579051e0a381f903c60a2c0bf41db839a08242ad81f8839b08240ee41cb811201f404b94090dbd04ee001877d0276077204bc097024d05ee3528650824f05ec044812682f702248dd413981460294558407d811201f4093c1d9012b09340fe817880fb02242e681bf23760a94093807d027208fc0c3817b026e44ac0e58497069e0e9402481cd0412164414192871a5a076c27b8095010a1c3408981dc80fb02248dd8d53003616c4024820900f90a9645291ba854710fc341416b99a2333c3278cca811305ac044829d896e4c7a044c08910d608d209dc7a9027501f67d581dd237607a430f83cf00fa049c0a3817f0516078c425826e8517029434e82a909810a0e36d801a84ff3dec0e38fde84cb099423a847308ba3d2a132c26508ee119487440e58aee039213dc40d216d09de1ca8ea884eb42ac85d849f1f0d09ce3ba80630ef50986823846f08ca41da12cd41308ca11dc843425784062ac2105c16103de082a12ac17903fa06660fa824c803b0074170801a82e306640f78170849b03a400380b083e707cc0f7816c8497449442342499eda06747c34247889a0284594424585761a6434e8d3a84831a64568423d8d2e1a645ad41af8c462e8208ccad90d3a2c9a013c0b103de03a2003c00705160f2c00d937b0039001e11e8007051605ca003c285059a094400381af0b9a15bc145815902ba009c0494007822a01642cb8119198a08f412083cb049217442628007039d08f6145823c8483165c08a805907de0f2c295884b1c2e197c2b4400787de4c0c0038568847b178c00d4237a23a46ea11ac039040603a2111c47d008e4b520bec19d0445003e007817c8093003c0244005801e0012113c00f1dd908960078da08447003c65e4221801e158a10fc00f0abd08760078564841f003c66c420b801e2e9a102c00f151907e60078d0483e7003c5cf41f1801e2df20f1c00f19f907760078cf283b7003c68841d5801e29620e9c00f1531067e0078a7c8333003c5af418d801e317a0bfc00f189505e60078a2482e7003c5e34171801e2b5a0b6c00f1649059e0078af282c3003c596415d801e30720acc00f1829055e0078c2882ab003c6054147801e322209dc00f1a5104c604c9128825f1ea4683412d955e080c5ca412b81224fb2094c0b72591048e2218fb3008e3c1208fc77f0f02039a086c10d1562029455e410d81421fa2080c3fb255903ce0078c8904062ba2076c00f285d03a60078ac281c31db481640d7917247bc56f40cd8f522cea063c059022a0dc402c81150112018204cc6cb0489025625a8fb280ef003c6e6401f9e4641cc0768f788003016408a8371001e19b40004017803e087a000c059022a0dc4007800100b2045400b809505be090433b840500ee1db438e4077801e016408a816505ea067c3008332802f016408a80010cee10140704001802e016408a837100b2045407487630eb60ffc07982410eaa1d7c33b911d07a2074c0de825700ee228c397809902de43dc06b84430001026645191d1018d01de02c811501d21d8c33b83d104aa0594066824700ee446c2bb853c80ef02640d68076819b003c33b8059022a09540b280e901e61d8c3ad82b9019a3684157907481e7016408a8371003503a602c811506b203a42e4863b0bee0e8a074c059022a19dc12a80e182ca1512063d24309de031a000c0350ed64fdc000864281af4c6c75a92070b15033619987111f4902661e881bd025a048404c858d018d02660968121013101660258059025e027c1f693072286088c1bf82210aea0b2c0258059013e088c163409f809607a404f80590706012c0bc812f0a66066204fc05900962c5c066806080b34d1402c405b8b8e05ca02cc00f17ca012c9cf800f009600e402c87a903ee1b5c0704059801e016401c83bf0096006c02d810d085a370404f8b8516be0d9416b82ad00ae047c5d38735176a04c426d857f1635027e0fb803880b7016c0fb86d703d2003c5c28b5f173e02a45da405b801e0efc066833903ee2ed45c28b9f0b4203f48be940c80b3003c02581611329015e1df840b056a15ac130404ba68a003c025805b00ae4c1c8a18c970aea164c04f8b71227209d402c80e918fe322461a8ca90e9a36d41dc869d0b761ea440c8794813f003c4528c9b2286164c9838c9726ce026c0fb8c8901ae048c6548ca70dde1a5c273812918fe1f5c46588672246129428b878480b7012c02d80930246006a049c00f17c9016e079805b01260e0c98380592286164c074809f028e0ee416881550f52040407ed1f30f11027e007930719fa08d46254093801e) (ReplayFast.packedGroup 6 0x5fe039926282eb00ec130918304b105c6234803a82d3107c04782c502d20b14063923082db46b43b941618ab600ea0aacb1303de2e4a09fcb8b03de2c2a099c20303ee08bc55240eb8a7214dc80140e79ffe14ec84640db8382036a057c48701e613ec11840a98b8202ba03dc07b0075027e11e81ae80fb027c0c2809f00c2016403e8114813f027c0ba809f058202a404f816d0d3a1b4407580e7059a09449af801b0e6a0e0c991409f81d60dfc09f813303e6027c166825111561cd4991801a82670dfc1f780eb0266086209fc3c7256605c2064c0c9048503ae218838301d600ec0aa813f058205b40b0828b015104fe96b81f3027e027a0aad1bd01d6039c05d8155007605b40b084e1084e1a747c685e91f210556075803b003a0a140f9813f8516082a075cab102e2080c140817e803f007c0758f00817302e4630410b85560742083c1070216044e0d881ca81fb09e4245803a81f3128474740b5998a14ac05a40eb81f203ac7c240f38912099401d40ed84ea3e0c24e8f8481bb044c01d40a983d203ca053c4270075027e00e813f01d9014e0fa81788077055401d81dd00a6076c67b4053807605540ee80530b4e215c571405382aa00ec0ee809f157633bc2cf81871712014c67883c5014e4cd406e80a903d603f2054c03b02aa07740c38b89014e027c55d83c519de014c67885bb0e6a1cdc657838301523114727805b1902067c676811d03c9067e0aa803b130a0772054c03b02aa07740cf803b02aa07740c38b89014e4cd406e805319e202a40f5c7a503cb17ac27c8cf4814f055404f80a680a7055401d81871712027c029419f930a33b20aac1e5013e2aec0aa81fd033d07960aa81df013e07f455d41d782be4fea0aac1550bd613e4571934d070a1fcc1e49424813f075c01d81dd013e0cf4571409f8076027c0f28ae3000e4cf467a41e58076079204fc03b013e07960eb81dc83c7141c45b409f80764e7404f83952612026c0eb8ced19ee1e9434b852f06de320204fc09f03af001c571409fa73a00ec6768cf715c649f406080d30c9e320201dcae30076022420080a70412075c04f8ae280772b8c0eb84010076029c104809f867a012201dc401022a027c01d41df930a01220edc21715c5075e200820303ae031c55d41d78412067a0e8c13915d9073609c8b210142316a0e5c18f009106362c085e681bb083c5718615031a3324571800715f607f453083ef26aa0634664820f15c6001c57d80dd19b6334c34b84e701461aec35880bb1f3a133c0f484ab1f4631ec35c8cdc81bb0634664820f15c6001c57d81fd14c20fbc06e84ff273602f461f8cd319564c7466a418d880208241018a61018e2bea0c3c1d915c5060e1f78026807b0bcc1f5803c82f7022408a417584ae05fa0b0c161040607e20b6c1e3040605b203bc0770071039e09c80e70319059e0f8800702cd05a68dd83170581049e093804882b7169c0a3c8f5263104de98c8144824f051414d40db8b52123c06d411b82361a6434b8bc08237305c34e8bc8822f031c11a40e7814a02840b640b984be091a005c08f001646dc98f400b811e002c0ef829c8017002c361800b0b9a056c26e40978272096c0508b0a8017023c0c181e9011e49f427c80bf0182045c1b0800b026d014e04480a68017046c04780970b9a13e408b8127073202241b080490016001c1e383c9028a1ac434680b92306011c02940b989f21ac40a280490172505407380af006a190408940b9a82a10ac05786310ed602e2005c00b0112023c08b808c8017023c27c80bf022e049c044836100920c9c005918300a2051c0b48f5082370acc08d4127812e0e7404781bf027649f42659272812f023c93e808f017e049c27c84f51f7205d404b83af074e0d8404485cd037e03240c384cb020a04ec057808d02f6072c02886b30225072e024829b0eda044c78e833100a701ec02981691e2105ee06980c1026d05de10481fd083905a60cb84631e25051e232847721e504ee2d38446824f060c0474097812e023c2bd931e812f023c1b085cd24fa15a408b80c9017e041404b8127011e07a408d80dd24fa03042e685690aee169c29f81eb0826412c3598113026f303c6068bcf0c9e3012093c08f06c249f42e685690192041404b81e9023627e427c81688237023c2e685e6820b16ac2668dba812f023c0c181bf011e13e404b8117276e0ec404483610092023414d810504e502e60cb81a31fce118c7f44097811e045c9db81e9037e0ec41b080890b9a029c046838706320c6c9de923909f20bac04b876d015d025e089809704b102be2fb85e6812f130c22a408f83d2006c0448fab024e001c04b8049015e16bc0e6811b024e0f442bb808f0c6a4c6a057c01b0172022404b80491f56023c093800700fa17340df8131039a046c1e880af03ae05dc22184a7026e04ec2c8850d045a19ec0bd413b8b0e4c6a09bc127011e0f440eb83a50b1a051a05cc089012e012400d8fab011e049c00385cd037e04dc05c8589074a163409d9185028e04c408d4147811e049c2e680af094e1b9410d41378112025c024801b1f56049c00385af03b502e60478127028e072c0e88097037e17342c8849701720134044801b1f56049c0478049000e14a40ed40b9811e049c05c813703ae0e5c1ca8b1f0435072e047862d024d))) (q (q (ReplayFast.packedGroup 6 0x407430d8e15205100de326864920364134816402d802e3c6c0168f75096a030a018c35f002e3c6c0e5802f00ca0174811402f802e068478d40298cce005c78d84870395009e81180171e3600140d08048802f00c47ba8041004e00bc0458faf00d61bb408a8091002e00a2018c02f006100ae8c3821e804f408c0138037203d009e81185391ff600bc299834b011600ac2888043138e016401380e500aa04ac04880db00fd009e29c8ffb0056020402c802f0a660d2c04580f11eea02441218026808714e47fd805f1fae06740178533069601ac0158043204e11f4810851900ce21f49f0806d009207848ba84910409019e01785330696022c015816300fe024402ac0f11ee9010e29c8ffb0a6e40b4017802b010644d444285eb016100be015847f08f6409c8119021005e407c0be8fd7008614e402f8ffa808700ac23f9027005e407c23d90212046192c02a9111203605f47eb8043251e017c0c58ffb043e019c0554055805600bc80f8889230e068c10f402f80aa3f5c811806900f200ac811811700aa00bc7eb40798a6614e403e40558056045c02a84fb032e0122034c02b022e015427d804900d2065c7eb40698056408c03c8117005f11fc813864b08f64084021928f203601a410c885f230e08742898517005d01f606f8ffa80ab00ac08b847b2042408c23f9027006e015400d86db06b50156015847f204e408c325847b2042221c442917123e2205c10c8fd700aa21da01bc1170a6614e401b80798a6e14e4049902c806f271c7fd402fa0560c94138402ba046077481381d1204222740ed808b09e6006c81181dd204e0744810889d035e076c04584ad0a22383c017802b022900be2e0868a805700ac81181dd204e074481081af0a6e40b43b4832a8057408c0ee902703a240840d78521006e08cc7fd8539022900160f28095204201740158ffb0a72001481580c308f2409c325887925220862002c02b000a01e43b581b480570254810805d00f2062c0618479204e02d4325802b015e3f5c017807d00c900ae0618095204211e405a84fb204e192c02e818b2056187443c8885111222f48f89187005600bc016821904363f5c7ba80590a26040c0d48da90176194c0a44083866a0d5404140c381ee022a05ac05d204e192c10b88611116409c058c2830a1102ae97a8218800b062c00240958316001403c8425090e062c3b4902b0a2e24fc8b2821a81270d447fd408f8cfe006a002c0052059020e8d9901a80fb1ee43e8407586ba14e413d404b893e128c7aa401d893a3c0a009c00f270601f2007c01304aa003c1f58c59004d003e00e82e30096004c05880c307ca06ec0b98251077e0bf403e82c900ea003c04188390a4a1adc9bb4013803a0b8c0b9825104aa012c1df82fd0592076443592d9049a045403a800f0372169405083df2642503c13687ed104620b40e4810f0782004c3a68263070a480a025c0930c1e025402582e305c202ac00383ef25f6079c04780b48157012c029c05301610256049804b00fa45b414285ec8127012c0ea81f502cd012e049801d0096045403e878722da02ac0b28859024200a427985c924ca01ac09240938126060c9cd407d85c601f405d815902724dbc00e8173012a082c34e84c1103e2104252815d1f3a1c541078f9a82bb1c5c38c820f1f410256171815902ba4dbc00e817303b20b2499b8735274602520b3c1fd02cd057603e936f004d01f603e933d003901f60ac82e305924cf40cc80490f3a01f40b9815d0cae024a0ccd33d038a06620d5c1fd03ea2a920acd36f02b1051e1e3837f2709045e1c2805780ae09f408b405780ae031c08b81ab028e05ac07f81eb053a045207fc1ef01fd04fe101813e835b04fc0fb8aa4832b2c340fb8aa682d72a740fb8ab8828f045c0d685a7028e045c2d3816b035a011c9ee80338b4e00ca0c6c579031905ae4c28116823707dc0f78ab882173dc429c8f7a81ff080c5c640c1a0f60744843406f83ba41da02bc1170356171c95b8569072a015c2d580ff130a36e202bc1ad0356045c95b805700de05aa05ccc0105aa2f32037c1ab022e171c2b483f907420e54022804101720a346fe806e81734dbc175406f870601140d581170b8e15a41ca804107420a344c2810b26de030202bc1ad0356045c99a85c70ad20fe41ea83a1072a4a941b1936f05d601bc111804500820a344c28bb90d6202e4060811b1fc640a40e3830f156206543d480568447045c0d592b7035a05ae1118e768237080c09c86d881831ac408d8f7e81731ac412280b91efd01be0bd81ab254a300c08b93350356171c2b483f907420e5495b80c1254a089c73b8ff7008226149b782eb051a37f41df82eb051a08b45e6816b045e311c626820b00dd08be0dc84c9180108b65858ae1162610742b38ab0844f045c0d581ad0102088e2e38569073e4e346a2823e8443415c0e89054822f0e1408b421f88a6088210ec453043d086e229821c8433114c227421788a6484201dc46f0075083e236803a8417138401d420789d600ea0f9c475007507c62aa803a83d7153401d41e588ca00ea0eec4630075076e22e803a83a3115c01d41cb88ee00ea0e0c473007502e622680b8807b0dcc01e408387c2020a0d8d32b0035012e14c804a835f18cc111419f86d60da45ec41878e16286a0c2c633040d) (ReplayFast.packedGroup 6 0x51e06a80f1070a0c8c32d85f90c0a0e140db8fb5036a058c07f815509ba04fc6e48321028d06860748440833f0304037419d9fee051e0a38277273506660f4813382d604cc0cac1ef1689064e07f811e81ab1c64078409d813a146c06a412d825a07dc0f78b14831b070c14b40a98ed202a20c4c33b156d061e359854482e305c40e0818682e306240ed8171219906260c490d683171ecc3d28d0083130744874418783ba083c86541798a32010a019c1030065041e2838178806703ec0f1402b80563002006c00d0312110c08380328307023c37986e321e207947ad4035806a076c0b89076806b42140e89078804718c401a8774800f008c00340018002001a019c033000d020e041800682f34a7c00341738c2a001a0b3c371000d059613e800682c7063400340a98152001a0afd239000d057691b8006826f04dc003413b8276001a0adc15b000d0406080800680b7016c00341598c5e001a0abc1ff000d05561b0800682a71474003414d90ae001a0a4c32b000d04fe2158006827b10a400340bd817a001a092d309000d048e98f800682434dfc003411fa632001a08ed25f000d0466818800682234774003410fa452001a082d261000d040e2e0800681ff170c00340fb8b4e001a07cc5c7000d03de27a800681eb13c400340f18bd6001a076c5e7000d03ae2d5800681d316a400340dd930a001a067c0070af6160c2f340a583fa01f2050c4f9000d01862a280c08037121c06e400fa68a001e030801b001e001c07481fd269a05e2003c01b00c2003c9a6800700c1014e0e59086800f001c029408581d6021467c87a501490216042845903f1021607580e714da01ec10382d90db6097c0fc840f067a13c406782e9161a3ca405080851ef90296052869b0a5e07a464240eb969607d453680c70085039e044811501ce34242dd81e9190a031c58680eb1a0e34240fc83c5023a261467c40eba6de07e204dc09b01d6341a04dca6d03f2026c19e80ec813729b467c81e9190a07e434b81fd161a16ac9ce83a31a12026c3d2852e81d729b407580ed83fa2c32075d33d03f1039e0fc85eb07fa07e42e3940524f903360668b1280ef04fc0d6402386f602f43a182a100ee008c3bd87610a62147434040e5899e002a070d0130a76440206fc065012b460c04a40db84d23bf206acfdf03a23f72000cb170001018611a803900c1030e07580e6818307c408a4039842200e41048007018e05e201cc007007102d605b815f030102ce0fe8209161502c67b981931f0d02be103820b182d00961cc8395057e133c01240aba1060744847409da116074483f4095812a079401d90d4812b3d440e88f46812741bc0e89070812309ac77f408f811e07740e58f4c811f3d640f290ee8117022c7a681d11e85022e01d81e5219d01fe13a80f901d901f608c8ab10d36090203cc76301a901de1bb87431c0d01be0ef817880d3077c0ab4031895a148a016c1df006200b40d89230806300b404e914b009216a41d5934a805b077c0e940278182083c0374025872a4a1200fc025003e4984016401f80fa01fc03b8031004e0e1c045807900fa01dc034801f009201ec16480ef01f6082452581fd02463cfc048808f0b560f3c9388105236a04540a98f16811f2c340538b0a8117009c38f822480f3009c03c808b054a0e1a045c07700fe01f401840798b4e01dc03c9271022901e6013801f03e2012203bc027003e0124164807700f1020e3bd9129030a145203bc4f9004e007c164822500ee140c36686132461007e013801f046e01da018c0f501f63cda00fc4f1270600c4020825300fe01f4164801f0586009c913401f822202cc00f407f804e100c03f8a1a80f300c40208253058607d403c407f8806020c201802700fe0d8c03e829b027a07f455c408382c22fea03fc187033e061c5f5836717b501f6013808c80f319ac5a2406981ea038c07d8f0a804f009462980c7006e4dbc013406780ce3f0c1078fca80cf07440ee8fc680cb3d740ee8f5080bf045c9b4405d80ba3e540e88f8e80bb07741078f8a804b314c012405580b20452014c15503ee00a2026c04d096a488a012c0250071010e07f8194806f010c9b780368087314c0f480418cc602e201bc2c9269a07a4112403180620b6416d8bbc80630a24600402f9e9e07447a24025805a0b5c16882030812100c06380e902d62ac455985c7266a0fe47498201156e15a408a8ac7029a0854555802504720bbc55a824f0a4e1a9c363811e805b00bc063802c805f031c05c81e9004d00b616d802b84062b12013c11b004e0b6c014c2031559009e08d8b44802f009c01481e503a23c9400b83ad00a21044389876f0656006a014c02703ca3cb43b78f310f063cba013c0171e4e00ec83b802709661c4c6e44027a112423c3b7833e802f005c79481e52109005e0ed81f31e4d001600b8f1b004e3fec0c880292046001429c8049144605e42e084908053005c0168f1a804f005c78d8027034a00ac80f4027802e3c6c81180050052408401d8483004e409c02484fb011d00ae00b8f1b2046017401490210076009c8138ffd20361964018821910be00bc0154031a046009c813853701c100a600b8f1b005200b60f290228053005c78d8027204e11e406140278052009c01b888b005a00c201bc037002e3c6c0e580270cce)) (q (ReplayFast.packedGroup 6 0xe0ca194009807e044436b82e908aa003c05d80091dfe03dc0f28f7a801b054402c400ba7c201b2002c001230618243bd4003a29a0074783804b1e85000600b800101e6022c0b84001812203d40018001002e0284020804903e204540b4805d00360014035805100dd001600d84412496002c0ac9226800702840008041009207c407f801700ba006c1c08157022a01ec00187bd032e027a001c06b112e12ea000c01700ba006c0508001007e000c02481f1000a10440198114800b0004050800301fe055c01f804903d2005c0344003800200fc0748123033d000607a8001002e03fc36b80050092058408f801b014200bc001813d0062489a002c0170036000404a808f027a01d2000c01701ea00340008053000a0df400f40058036024c024800504a60f44147400582c2028406580d101a6133c265801b1e3a0174a0b8011073a009409d86b102be058c047800518c900460e781090c550006000800f0125000605080f5002e0bb415880d3003601741be838300020044099808e801b028407a80d101a6132c07f801700363c7402e811503e201241be838300aa013405482b105da00446ad839d010e00340894011814218e494b86ab050e004430587810c060502054c01f00a5027620e87b30199025605080ff06ae4bca049c0d3244d010600b803f008101a60c1808e80830bac020805280770304024402f83161e940974017805e044406e8dc9007e00ec3b68383022e0c9c07f879f02020e541d082eb052637f400b406582220c9a014c03f022200a43d2812c807700bc08b876f00ca06a40a480dd012900be046876d01ba012403d802f03e2045422d80de805f1db4088802f01ba012407f80ed01d6489c07f80ed01d61e6c0bb402f822203746e4808d007601243b6802f01fe03c41bd814f02ae047c0b0809310de0394034409383060122032c065008a0232037c193088501960b5806f00ca072c0f290f280df01bc05080590a72061c08a406f8142061c08a806301c1019e01f806e80b3016480a80f500b2405407b8067202e0774809406780b24054033847f113a40340e8901280cf016480a80f71e320794809403182b206f425a8125023a0f3c0188134800300fc00082ec80bb019c0ee805c80cf35cc0f28eac80bb072c6b5402780360234013817100aa006c07180ef00ce017407a812a8123045c046402782e2024400d802701420234175805503d2051a048c01b00f300fc0464005800a099c048400581b60012035c0fb0261017e00c92e4808f03c4050800f008e06141d98076808f011c01f8049001e028460b81fd0f4a2ca202bc3c707020fac1798763045601e40b68670808f00fc024800f03564e1c267886e8013002426f8111008e043c02280e9015e02040648118808f002426f815d00ad0026056805f0012011c08b80f70171017e023847b01e1011e08b805f015a011a02fc027001302b401f81170012045406e8ebf113a041c02c805f08fe003c02180a90139017e01f815d20f205e47f0405989be03c2004c1750186016408b80ad007e07ac00490770a6e42043b480ab0292084c01ac0e70085002606181eb00b202b401f800925b2056c0214009818607440048221022e030c049803500b202b4088806b00be423413f8188818711fc07840b9a0f24244839817d1fc102b60d38044810f148c3de4075807e0444063813280af00fc0a3404580ae0c7407880f701fe00fc0228115001e047c0434057807e003c02b814680d711fc32e86ae80af0534957806b01f215a41ca92d9254a00fc08882eb00ae011408a800f01d204ac07881b325c211fc03a80ad0ef63ed4148810d021501d601f811105d601d406184030171021e0f58042808b12dc091403f81e203dc02280dd007d01169a68087022e008c09f87c4807f03fc022811500aa033c01f80d5023e07ac0e640d5a69a021c1e482dd2842458a01fc087008a015409480ff007e0172067c087008a015409480cf01fe021c01fc11f007d033e03380d900b9021e06e8087070a1dec0db82310035021e0888385269a008c0b280d50d01011602281230aee04440b286b324e901160b280cf024615dc98d81a702de048408b877b0e52021c964804502060f249a8839f04ee0ca44e24103819e037409081170ef61a8c0918577263605bc964805d02ce0432067c385036e037406781650f7a006a067c1b502de033c08180fb0a0e063412e40a58d620294124418b9a861ecc68441858316305a085c2e51bfa042a088c0a101e1011e0db80471ca50076250801c81170374088803e80d307f4045402d805a1eb4034418383ea07f48e286971549027e78981dd1e21022e04f8b308077023c045863301fe047c0d080ec805f07c4114803b03ca00bc8c1845b022900ee7a7819b00763fc40c290d282eb037444e416b82d63d440ed8f5682d707cc0f290ec82c7460c01f818302e9057e0d281e5033606440e590b11fde0d34807405382be0794029415f9e4e0774795409f96561d3457f407d813e07b403e415580e647a20a3c16b04060652088c0fb0221035609f80d505da17e432d815501fe03b407d844101aa18a409f816309ba003c0af8147011606648c54147822e04a47fb83231ab60f3411d413f81aa196c2fc860501e20e140b1800f0646051c07f815509ba04fc6e481290339) (q (ReplayFast.packedGroup 5 0x1e6c3a9830b004614c40028026801f05940038001001e1de401180030026176c032400f800203740078019003600e40b480270046050c018814a8037000400285312141006606e80190326001200cc0190035005e0038017001e059401c81930bb605a406e8001000a00f401340398052000c9134017800e005c00fc0030072080c01f401d803e1a7400e402185b60b5c010402f822200ba021c111015d00fe088809c806f0444358402b8222341a00ec1111899005608882e880231a6c0fd40078006001c025811101d600aa003c04b01f603ac0038011040600745634011800e012c07d859301d603a40088015003b005c0788169008603dc01f4015802a139c58a8d031a1204b434b83c5060a00dc1259127084a029c33386b701ee03f426b80810192011200ac049244e07f400b8b14802303ac07480b3003a0122003c04b01d600441018007009603a400882090092080c07581e901124b6408a8abd0406140410680d68023012c074801503d201340088048809b03ac07480b303fa013a008c01503d2012c074801101124b6408a804d009f03ac0274015809603ac07480fb002a2a8c075811a802b01dc273804301460f14242830511861f3428c8014809f0834570404d841a12148f98c78809703fc076404182c2012201fc1eb022900f60118012806703ec041403182223722016c0fb01310096088802c802b169400a402182222f2200cc11100c5004e0888680801b00fc00e400b807e031a003c1f71539000e00181650001000e07f811f02ca03fc033800302ae00fc00381110016017c0a28019050a460403180608017019c03c829a800f00fc06e808d000a006a001c0030ec61de401187750222059402b845b0475000e06e80030222002a001c0ff000e000c0338157007e02ec05b9159007a21f40eb818e8017437c07f80070006019c0ab86b1001601f4058400b853e04540068139008d001e07f806707d6055c01f886f02e602f4142841302220454093813707920b4c052854f0399000e01080dd020a03dc0a9800709ae002c00988750005002e01f800a800f037401f80710302228c8ac802101ee054c358800b000703fc0ab803f016a001c039806700260314224804700fe06940014021807e055403380070535004e011877b0c7a006a003c0ff007e01cc0ab817f239e447c0098006803f044460b401d802234040638077002f02fca0180f08023031c03b8047018e2c2c2d283c5002e232c89187890e6a044460b878b004200dc05e80f1009e137c1c180111c9e1ae402d8c82802f4b643c7829502f500460238111182e232c46791230f961e2402787030e6a) (ReplayFast.packedGroup 3 0x3260594000800701ba003400580050086003c09c8003003e002c014400381ba002c05d80030dae002401080151ef9003e06e8046801b00340028025000600bc0b28160801b0014012816502d20302002c1650006001408a800d001607ac01a400d81ba00ec002c165000605a400780dd0082000c0b4816501ba0014006400f98923424042802a801b002c04b80bb001a00dc01780a71f22004400e4001800e03740018017001e06fc0b2801301120004020809a8003000406e802d0065004e0c98003022a004c0f5802e8027000406e8169017e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30186 : (runProg 6 (evenMask 217) (s30186,get4 s30186 0) p30186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h99 h103 h108 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,Z7338,(R u1 Z3 1)⟩,⟨(R u16 Z790 16),Z4922,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1606,(R (R Z5369 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z6260 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z182,Z3765,Z7650,Z182⟩,⟨Z1133,Z5020,Z1133,Z1133⟩,⟨(R (R Z1865 u99 99) u108 108),Z5532,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2677 u84 84),Z6516,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u1 Z408 1),Z4124,(R (R Z7796 u99 99) u128 128),(R u1 Z408 1)⟩,⟨Z1310,Z5132,Z1310,Z1310⟩,⟨Z2073,Z5724,Z2073,Z2073⟩,⟨Z2864,Z6720,Z2864,Z2864⟩⟩,⟨⟨Z560,Z4328,Z560,Z560⟩,⟨(R u124 Z1452 124),Z5247,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2319 109),Z6020,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6981 u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,Z7502,(R u65 Z29 65)⟩,⟨(R Z904 u20 20),(R (R Z4945 u20 20) u84 84),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5402 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6386,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3827,(R Z7686 u128 128),(R u8 Z261 8)⟩,⟨Z1160,Z5059,Z1160,Z1160⟩,⟨Z1940,Z5572,Z1940,Z1940⟩,⟨Z2763,Z6560,Z2763,Z2763⟩⟩,⟨⟨Z486,Z4186,Z486,Z486⟩,⟨Z1347,Z5158,Z1347,Z1347⟩,⟨Z2171,Z5770,Z2171,Z2171⟩,⟨(R Z2890 u128 128),(R Z6805 u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4474,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u93 Z1490 93),Z5281,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6066 u99 99),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R Z3261 u128 128),Z7022,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R Z7536 u99 99),(R u65 Z62 65)⟩,⟨Z962,Z4968,Z962,Z962⟩,⟨Z1759,Z5447,Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z6436,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3877,Z7724,Z300⟩,⟨Z1197,(R (R Z5082 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1972,Z5633,Z1972,Z1972⟩,⟨Z2817,(R (R Z6600 u99 99) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z506,Z4232,Z506,Z506⟩,⟨Z1380,(R (R Z5195 u20 20) u84 84),Z1380,Z1380⟩,⟨(R (R Z2237 u99 99) u108 108),Z5846,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u124 Z2987 124),Z6842,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4576,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5318 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z6118,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3324,(R Z7127 u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R Z7596 u128 128),(R u1 Z100 1)⟩,⟨Z1101,Z4992,Z1101,Z1101⟩,⟨Z1825,Z5480,Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z6476,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4066,(R Z7762 u128 128),(R u8 Z359 8)⟩,⟨Z1236,Z5104,Z1236,Z1236⟩,⟨(R u8 Z2043 8),Z5688,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2843,Z6673,Z2843,Z2843⟩⟩,⟨⟨Z539,(R (R Z4274 u20 20) u84 84),Z539,Z539⟩,⟨Z1412,Z5218,Z1412,Z1412⟩,⟨(R (R u44 Z2266 44) u60 60),Z5984,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z3034 124),(R Z6877 u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z768,Z4720,Z768,Z768⟩,⟨(R u29 Z1565 29),(R (R Z5345 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u16 Z2455 16),Z6186,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3413,Z7230,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R Z7352 u128 128),(R u1 Z12 1)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4926,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u16 Z1626 16),(R (R Z5376 u20 20) u84 84),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2514 113),Z6284,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3797,(R Z7655 u99 99),(R Z191 u84 84)⟩,⟨Z1137,Z5025,Z1137,Z1137⟩,⟨(R (R Z1869 u99 99) u108 108),Z5537,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u113 Z2713 113),(R Z6532 u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4132,(R Z7816 u128 128),(R u65 Z446 65)⟩,⟨Z1321,Z5138,Z1321,Z1321⟩,⟨(R u109 Z2115 109),Z5737,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2869,(R Z6730 u128 128),Z2869,Z2869⟩⟩,⟨⟨Z564,Z4354,Z564,Z564⟩,⟨(R u29 Z1468 29),Z5258,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),(R Z6028 u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R Z6991 u128 128),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z7507,(R u65 Z34 65)⟩,⟨Z908,(R (R Z4951 u20 20) u84 84),Z908,Z908⟩,⟨Z1729,(R (R Z5408 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u49 Z2530 49),Z6404,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z281,Z3847,Z7691,Z281⟩,⟨Z1170,Z5067,Z1170,Z1170⟩,⟨Z1949,Z5580,Z1949,Z1949⟩,⟨Z2776,(R Z6570 u99 99),Z2776,Z2776⟩⟩,⟨⟨Z492,Z4194,Z492,Z492⟩,⟨Z1354,Z5164,Z1354,Z1354⟩,⟨(R Z2184 u108 108),Z5782,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2921 113),Z6821,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z594,Z4520,Z594,Z594⟩,⟨(R u93 Z1494 93),Z5294,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6078,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u62 Z3268 62),Z7039,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,Z7542,(R u65 Z66 65)⟩,⟨(R Z985 u84 84),Z4973,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1763,Z5457,Z1763,Z1763⟩,⟨(R u49 Z2577 49),(R Z6448 u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3881,(R Z7731 u128 128),(R u103 Z341 103)⟩,⟨Z1201,Z5088,Z1201,Z1201⟩,⟨Z1976,Z5653,Z1976,Z1976⟩,⟨(R u103 Z2821 103),Z6616,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z510,Z4240,Z510,Z510⟩,⟨Z1386,(R (R Z5199 u20 20) u84 84),Z1386,Z1386⟩,⟨(R Z2241 u99 99),Z5859,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3012,(R Z6848 u99 99),Z3012,Z3012⟩⟩,⟨⟨Z696,Z4606,Z696,Z696⟩,⟨(R u93 Z1528 93),(R (R Z5323 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6134 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3331,Z7134,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,(R (R Z7604 u99 99) u128 128),(R u1 Z104 1)⟩,⟨Z1111,Z5002,Z1111,Z1111⟩,⟨(R u44 Z1829 44),Z5494,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2649 u60 60),Z6484,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4078,(R Z7770 u99 99),(R u16 (R u8 Z364 8) 16)⟩,⟨(R Z1251 u72 72),Z5110,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u8 Z2048 8),Z5698,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2847,Z6681,Z2847,Z2847⟩⟩,⟨⟨Z544,(R (R Z4280 u20 20) u84 84),Z544,Z544⟩,⟨Z1419,Z5224,Z1419,Z1419⟩,⟨(R u45 Z2299 45),Z5992,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3080 124),Z6896,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4907,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5351 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6200 u99 99),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3427,Z7242,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7367 u99 99),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4932,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u128 128),(R (R Z5383 u20 20) u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2518 113),Z6356,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3814,Z7661,(R u65 Z221 65)⟩,⟨Z1144,Z5041,Z1144,Z1144⟩,⟨(R u109 Z1905 109),Z5545,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2736 62),Z6540,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z471,Z4146,Z7846,Z471⟩,⟨Z1329,Z5143,Z1329,Z1329⟩,⟨Z2133,Z5743,Z2133,Z2133⟩,⟨Z2876,(R Z6755 u99 99),Z2876,Z2876⟩⟩,⟨⟨(R u44 Z574 44),Z4380,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1477 29),Z5263,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),Z6038,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3216,Z6996,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3581,Z7514,(R u1 Z38 1)⟩,⟨(R Z931 u84 84),Z4957,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1736,Z5421,Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R Z6414 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3856,(R Z7699 u99 99),Z292⟩,⟨Z1182,(R (R Z5073 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1961,Z5599,Z1961,Z1961⟩,⟨(R Z2784 u126 126),(R Z6582 u99 99),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z498,Z4202,Z498,Z498⟩,⟨Z1358,Z5177,Z1358,Z1358⟩,⟨(R Z2188 u108 108),Z5802,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2939 113),(R Z6828 u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4536,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1499 93),Z5302,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6086,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u62 Z3278 62),Z7084,(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,Z7559,(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4980,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),Z5464,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2587 49),Z6456,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3885,(R Z7738 u99 99),(R u103 Z345 103)⟩,⟨(R u8 Z1209 8),Z5093,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 Z2019 103),Z5662,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),(R Z6626 u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z519,(R (R Z4256 u20 20) u84 84),Z519,Z519⟩,⟨Z1396,(R (R Z5204 u20 20) u84 84),Z1396,Z1396⟩,⟨(R u44 Z2247 44),Z5958,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3023 u60 60),(R (R Z6855 u99 99) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4658,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5331 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6150,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3351,(R Z7151 u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3726,(R Z7634 u99 99),(R u65 Z125 65)⟩,⟨Z1118,Z5007,Z1118,Z1118⟩,⟨Z1834,Z5502,Z1834,Z1834⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6490 u128 128),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4094,(R Z7783 u99 99),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u29 Z1255 29),Z5121,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2058 103),Z5711,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2852,Z6696,Z2852,Z2852⟩⟩,⟨⟨Z548,(R (R Z4294 u20 20) u84 84),Z548,Z548⟩,⟨(R (R Z1439 u20 20) u60 60),Z5230,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2310 45),Z6000,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6920,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 Z780 16),Z4911,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1583 93),(R (R Z5357 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2492 49),Z6214,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3454,(R Z7263 u99 99),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,Z7390,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4940 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5389 u20 20) u84 84),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2522,Z6370,Z2522,Z2522⟩⟩,⟨⟨Z244,Z3823,Z7679,Z244⟩,⟨Z1148,Z5050,Z1148,Z1148⟩,⟨Z1924,Z5566,Z1924,Z1924⟩,⟨(R u62 Z2749 62),Z6552,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z481,Z4168,Z481,Z481⟩,⟨Z1336,Z5150,Z1336,Z1336⟩,⟨(R u44 Z2151 44),Z5757,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2885,(R Z6778 u128 128),Z2885,Z2885⟩⟩,⟨⟨Z579,Z4420,Z579,Z579⟩,⟨(R u93 Z1486 93),Z5276,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6056,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R Z3237 u61 61),(R (R Z7008 u99 99) u128 128),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z7528,(R u1 Z42 1)⟩,⟨Z936,Z4962,Z936,Z936⟩,⟨Z1751,Z5432,Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z6428,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3873,(R (R Z7704 u99 99) u128 128),(R Z296 u72 72)⟩,⟨Z1190,(R (R Z5077 u20 20) u84 84),Z1190,Z1190⟩,⟨Z1966,Z5604,Z1966,Z1966⟩,⟨Z2796,(R Z6592 u99 99),Z2796,Z2796⟩⟩,⟨⟨Z502,Z4218,Z502,Z502⟩,⟨Z1368,Z5183,Z1368,Z1368⟩,⟨(R u44 Z2198 44),Z5810,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2970 u60 60),Z6833,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4552,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5313 u20 20) u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2386 45),Z6094,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,Z7089,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R Z7577 u128 128),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),Z4986,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z5472,Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6464,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4054,Z7743,(R u16 (R u8 Z355 8) 16)⟩,⟨(R u8 Z1217 8),Z5098,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u103 Z2027 103),Z5667,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2835,Z6660,Z2835,Z2835⟩⟩,⟨⟨Z534,(R (R Z4266 u20 20) u84 84),Z534,Z534⟩,⟨Z1408,Z5211,Z1408,Z1408⟩,⟨(R u44 Z2255 44),Z5974,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3030 124),Z6869,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z724,Z4694,Z724,Z724⟩,⟨(R u29 Z1555 29),(R (R Z5340 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2451 16),(R Z6168 u128 128),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3359,Z7207,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z7644,Z141⟩,⟨Z1124,Z5014,Z1124,Z1124⟩,⟨Z1856,Z5521,Z1856,Z1856⟩,⟨(R u124 Z2662 124),(R Z6500 u99 99),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z372 8),Z4106,(R (R Z7790 u99 99) u128 128),(R u8 Z372 8)⟩,⟨(R u93 Z1292 93),Z5127,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2064 103),Z5718,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2857,(R Z6708 u128 128),Z2857,Z2857⟩⟩,⟨⟨Z555,(R (R Z4310 u20 20) u84 84),Z555,Z555⟩,⟨Z1445,Z5238,Z1445,Z1445⟩,⟨(R u109 Z2315 109),Z6012,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6971,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4916,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1593 93),(R (R Z5364 u20 20) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6228,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,(R Z7291 u128 128),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,Z7341,(R u1 Z5 1)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4923,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u16 Z1623 16),(R (R Z5372 u20 20) u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2511 113),Z6264,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3767,(R Z7651 u128 128),(R (R Z188 u72 72) u84 84)⟩,⟨Z1134,Z5022,Z1134,Z1134⟩,⟨(R (R Z1866 u99 99) u108 108),Z5533,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2681,Z6520,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4126 u20 20) u84 84),(R Z7807 u128 128),(R u65 Z434 65)⟩,⟨Z1311,Z5133,Z1311,Z1311⟩,⟨(R Z2082 u72 72),Z5732,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2865,Z6721,Z2865,Z2865⟩⟩,⟨⟨Z561,Z4332,Z561,Z561⟩,⟨(R u124 Z1455 124),Z5252,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2320 109),Z6022,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 Z3169 62),Z6982,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R Z7503 u99 99),(R u65 Z30 65)⟩,⟨(R Z905 u20 20),(R (R Z4946 u20 20) u84 84),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5403 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6397 u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3829,(R Z7687 u128 128),(R u8 Z262 8)⟩,⟨Z1161,Z5062,Z1161,Z1161⟩,⟨Z1943,Z5573,Z1943,Z1943⟩,⟨Z2764,Z6564,Z2764,Z2764⟩⟩,⟨⟨Z488,Z4188,Z488,Z488⟩,⟨Z1348,Z5159,Z1348,Z1348⟩,⟨Z2180,Z5774,Z2180,Z2180⟩,⟨(R Z2892 u128 128),Z6818,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4498,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1491 93),Z5284,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),(R Z6068 u99 99),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3263,Z7027,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R (R Z7538 u99 99) u128 128),(R u65 Z63 65)⟩,⟨Z980,Z4969,Z980,Z980⟩,⟨Z1760,Z5449,Z1760,Z1760⟩,⟨Z2574,Z6440,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z308 8),Z3878,Z7725,(R u8 Z308 8)⟩,⟨Z1198,(R (R Z5083 u20 20) u84 84),Z1198,Z1198⟩,⟨Z1973,Z5638,Z1973,Z1973⟩,⟨Z2818,Z6608,Z2818,Z2818⟩⟩,⟨⟨Z507,Z4234,Z507,Z507⟩,⟨Z1383,(R (R Z5196 u20 20) u84 84),Z1383,Z1383⟩,⟨(R Z2238 u108 108),Z5849,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2988 124),Z6843,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4588,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5320 u20 20) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6122,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3326,(R Z7128 u99 99),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R Z7597 u99 99),(R u1 Z101 1)⟩,⟨Z1102,Z4996,Z1102,Z1102⟩,⟨(R u44 Z1826 44),Z5489,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2614 113),Z6478,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4068,Z7763,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1242,Z5105,Z1242,Z1242⟩,⟨Z2044,Z5689,Z2044,Z2044⟩,⟨Z2844,Z6676,Z2844,Z2844⟩⟩,⟨⟨Z541,(R (R Z4276 u20 20) u84 84),Z541,Z541⟩,⟨Z1413,Z5221,Z1413,Z1413⟩,⟨(R (R u44 Z2267 44) u60 60),Z5986,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z3035 124),(R Z6880 u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4904,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5346 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6188,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3417,Z7233,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z7359,(R u1 Z18 1)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4928,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1628,(R (R Z5377 u20 20) u84 84),Z1628,Z1628⟩,⟨(R u113 Z2515 113),(R Z6292 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3799,(R Z7657 u99 99),(R (R Z192 u72 72) u84 84)⟩,⟨Z1140,Z5028,Z1140,Z1140⟩,⟨(R Z1870 u108 108),Z5538,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2720 113),(R Z6534 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4134,Z7835,(R u65 Z447 65)⟩,⟨Z1322,Z5139,Z1322,Z1322⟩,⟨(R u109 Z2116 109),Z5738,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2870,Z6740,Z2870,Z2870⟩⟩,⟨⟨Z565,Z4356,Z565,Z565⟩,⟨(R u29 Z1470 29),Z5259,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6030,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R Z6992 u99 99),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z7509,Z35⟩,⟨Z926,Z4952,Z926,Z926⟩,⟨Z1733,(R (R Z5411 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u49 Z2531 49),Z6408,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z282,Z3852,Z7692,Z282⟩,⟨Z1172,Z5068,Z1172,Z1172⟩,⟨Z1950,Z5588,Z1950,Z1950⟩,⟨(R Z2781 u126 126),(R Z6572 u99 99),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z495,Z4196,Z495,Z495⟩,⟨Z1355,Z5172,Z1355,Z1355⟩,⟨(R Z2185 u108 108),Z5785,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2928 113),Z6823,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z599,Z4528,Z599,Z599⟩,⟨(R u93 Z1495 93),Z5297,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z6080,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3272,Z7054,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,Z7543,(R u65 Z67 65)⟩,⟨(R Z986 u84 84),Z4974,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1786 u39 39),Z5459,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2578 49),Z6450,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3882,(R Z7733 u99 99),(R u103 Z342 103)⟩,⟨Z1203,Z5090,Z1203,Z1203⟩,⟨(R u103 Z2007 103),Z5654,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2822,Z6620,Z2822,Z2822⟩⟩,⟨⟨Z511,Z4250,Z511,Z511⟩,⟨Z1392,(R (R Z5201 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u44 Z2243 44),Z5865,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3015,(R Z6850 u99 99),Z3015,Z3015⟩⟩,⟨⟨Z714,Z4608,Z714,Z714⟩,⟨(R u93 Z1529 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),(R Z6136 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3335,(R Z7139 u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R Z7611 u128 128),(R u65 Z115 65)⟩,⟨Z1114,Z5003,Z1114,Z1114⟩,⟨Z1830,Z5495,Z1830,Z1830⟩,⟨(R (R Z2650 u20 20) u60 60),Z6486,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z365 8),Z4080,(R Z7771 u99 99),(R u8 Z365 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5116,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u8 Z2049 8),Z5701,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2849,Z6682,Z2849,Z2849⟩⟩,⟨⟨Z545,(R (R Z4286 u20 20) u84 84),Z545,Z545⟩,⟨Z1425,Z5226,Z1425,Z1425⟩,⟨(R u45 Z2301 45),(R Z5994 u99 99),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3082 124),Z6909,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z776,Z4908,Z776,Z776⟩,⟨(R u93 Z1580 93),(R (R Z5352 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6202,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3430,(R Z7247 u128 128),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R (R Z7369 u99 99) u128 128),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4933,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5384 u20 20) u84 84),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2519 113),Z6362,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3816,Z7662,(R u65 Z227 65)⟩,⟨Z1145,Z5043,Z1145,Z1145⟩,⟨(R u109 Z1906 109),Z5546,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2742 62),Z6546,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z472,Z4148,(R Z7847 u128 128),Z472⟩,⟨Z1330,Z5144,Z1330,Z1330⟩,⟨Z2136,Z5746,Z2136,Z2136⟩,⟨Z2878,Z6758,Z2878,Z2878⟩⟩,⟨⟨(R u44 Z575 44),Z4384,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5264,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2329,Z6046,Z2329,Z2329⟩,⟨(R Z3233 u61 61),Z6998,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3582,(R Z7521 u128 128),(R u1 Z39 1)⟩,⟨(R Z932 u84 84),Z4959,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1737,Z5425,Z1737,Z1737⟩,⟨(R u113 Z2551 113),(R Z6416 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z293,Z3861,(R Z7700 u99 99),Z293⟩,⟨Z1183,(R (R Z5074 u20 20) u84 84),Z1183,Z1183⟩,⟨Z1962,Z5601,Z1962,Z1962⟩,⟨(R Z2785 u126 126),(R Z6584 u99 99),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z499,Z4206,Z499,Z499⟩,⟨Z1359,Z5178,Z1359,Z1359⟩,⟨Z2189,Z5803,Z2189,Z2189⟩,⟨Z2942,Z6829,Z2942,Z2942⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4538,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1500,Z5303,Z1500,Z1500⟩,⟨Z2382,Z6088,Z2382,Z2382⟩,⟨(R u62 Z3279 62),Z7085,(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R Z7560 u128 128),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4981,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,Z5467,Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R Z6458 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3886,(R Z7739 u99 99),(R u103 Z346 103)⟩,⟨Z1210,Z5095,Z1210,Z1210⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5663,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u103 Z2830 103),(R Z6628 u128 128),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z522,(R (R Z4258 u20 20) u84 84),Z522,Z522⟩,⟨Z1402,(R (R Z5207 u20 20) u84 84),Z1402,Z1402⟩,⟨(R u44 Z2249 44),Z5962,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3026 124),Z6857,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4672,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z5334 u20 20) u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2424 109),Z6152,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3352,Z7165,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3729,Z7635,(R u65 Z126 65)⟩,⟨Z1119,Z5008,Z1119,Z1119⟩,⟨(R u44 Z1835 44),Z5505,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6492 u128 128),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z369 8),Z4096,(R (R Z7786 u99 99) u128 128),(R u8 Z369 8)⟩,⟨(R u93 Z1281 93),Z5122,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2059 103),Z5712,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2853,(R Z6700 u128 128),Z2853,Z2853⟩⟩,⟨⟨Z550,(R (R Z4296 u20 20) u84 84),Z550,Z550⟩,⟨Z1440,Z5231,Z1440,Z1440⟩,⟨(R (R u45 Z2312 45) u61 61),Z6006,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6927,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u16 Z781 16),Z4912,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1590 93),(R (R Z5358 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6216,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3455,(R (R Z7264 u99 99) u128 128),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,Z7489,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4941 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5397 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z6372,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z247,Z3824,Z7680,Z247⟩,⟨Z1154,Z5053,Z1154,Z1154⟩,⟨Z1930,Z5567,Z1930,Z1930⟩,⟨Z2750,Z6554,Z2750,Z2750⟩⟩,⟨⟨Z482,Z4170,Z482,Z482⟩,⟨Z1337,Z5152,Z1337,Z1337⟩,⟨(R u44 Z2152 44),Z5760,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2887 u128 128),Z6794,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u44 Z580 44),Z4428,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1487 93),Z5278,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6058,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3258 u128 128),Z7010,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,(R Z7530 u128 128),(R u1 Z43 1)⟩,⟨(R Z957 u20 20),Z4965,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1753,Z5434,Z1753,Z1753⟩,⟨(R u113 Z2555 113),Z6430,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3874,Z7707,(R Z297 u72 72)⟩,⟨Z1193,(R (R Z5078 u20 20) u84 84),Z1193,Z1193⟩,⟨Z1967,Z5607,Z1967,Z1967⟩,⟨(R Z2810 u39 39),(R Z6594 u99 99),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z503,Z4220,Z503,Z503⟩,⟨Z1369,Z5189,Z1369,Z1369⟩,⟨(R u44 Z2199 44),Z5813,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z2975 124),(R Z6838 u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4556,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5314 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),(R Z6098 u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3319,Z7093,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R Z7587 u128 128),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z4987,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z5474,Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6470,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4056,(R Z7747 u128 128),(R u8 Z356 8)⟩,⟨(R u8 Z1221 8),Z5101,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5668,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2840,Z6664,Z2840,Z2840⟩⟩,⟨⟨Z535,(R (R Z4267 u20 20) u84 84),Z535,Z535⟩,⟨Z1409,Z5213,Z1409,Z1409⟩,⟨(R u44 Z2257 44),Z5978,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z3031 124),Z6870,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4696,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1556 29),(R (R Z5341 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u44 Z2452 44),Z6172,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3385,Z7227,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3739,Z7646,(R u8 Z159 8)⟩,⟨Z1127,Z5015,Z1127,Z1127⟩,⟨Z1857,Z5522,Z1857,Z1857⟩,⟨(R u124 Z2665 124),Z6504,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4108,(R Z7791 u99 99),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1304,Z5128,Z1304,Z1304⟩,⟨Z2067,Z5719,Z2067,Z2067⟩,⟨Z2858,(R Z6712 u128 128),Z2858,Z2858⟩⟩,⟨⟨Z556,(R (R Z4312 u20 20) u84 84),Z556,Z556⟩,⟨(R u124 Z1446 124),Z5241,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2316 109),Z6014,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z6973 u99 99),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 Z787 16),Z4917,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1594 93),(R (R Z5366 u20 20) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),(R Z6232 u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,Z7308,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R Z7344 u99 99),(R u1 Z9 1)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4924,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1624,(R (R Z5373 u20 20) u84 84),Z1624,Z1624⟩,⟨(R u113 Z2512 113),Z6272,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3793,(R Z7652 u99 99),(R Z189 u72 72)⟩,⟨Z1135,Z5023,Z1135,Z1135⟩,⟨(R Z1867 u99 99),Z5535,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u49 Z2682 49),Z6524,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4128 u20 20) u84 84),Z7810,(R u65 Z440 65)⟩,⟨Z1315,Z5134,Z1315,Z1315⟩,⟨(R u45 Z2084 45),Z5733,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2866,Z6723,Z2866,Z2866⟩⟩,⟨⟨Z562,Z4334,Z562,Z562⟩,⟨(R u124 Z1458 124),Z5253,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2321 109),Z6024,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6984,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,Z7504,(R u65 Z31 65)⟩,⟨(R Z906 u20 20),(R (R Z4947 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1712,(R (R Z5404 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2528 49),(R Z6400 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3830,(R Z7688 u99 99),(R u8 Z263 8)⟩,⟨Z1167,Z5064,Z1167,Z1167⟩,⟨Z1947,Z5576,Z1947,Z1947⟩,⟨Z2772,(R Z6566 u128 128),Z2772,Z2772⟩⟩,⟨⟨Z489,(R (R Z4190 u20 20) u84 84),Z489,Z489⟩,⟨Z1349,Z5160,Z1349,Z1349⟩,⟨Z2182,Z5775,Z2182,Z2182⟩,⟨Z2893,Z6819,Z2893,Z2893⟩⟩,⟨⟨(R u44 Z585 44),Z4516,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1492 93),Z5292,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6070,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u62 Z3266 62),Z7029,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z7540,(R u65 Z64 65)⟩,⟨(R Z983 u84 84),Z4970,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1761,Z5454,Z1761,Z1761⟩,⟨Z2575,Z6444,Z2575,Z2575⟩⟩,⟨⟨(R Z326 u39 39),Z3879,(R Z7726 u128 128),(R Z326 u39 39)⟩,⟨Z1199,(R (R Z5084 u20 20) u84 84),Z1199,Z1199⟩,⟨Z1974,Z5643,Z1974,Z1974⟩,⟨(R u103 Z2819 103),Z6610,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z508,Z4236,Z508,Z508⟩,⟨Z1384,(R (R Z5197 u20 20) u84 84),Z1384,Z1384⟩,⟨(R (R Z2239 u99 99) u108 108),Z5853,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R Z2997 u126 126),Z6846,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z671,Z4602,Z671,Z671⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5321 u20 20) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2411 109),Z6130,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3327,Z7129,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3671,(R Z7600 u99 99),(R u1 Z102 1)⟩,⟨Z1107,Z4998,Z1107,Z1107⟩,⟨(R u44 Z1827 44),Z5490,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2616 113),Z6480,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4072,(R Z7765 u128 128),(R u16 (R u8 Z362 8) 16)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5108,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u8 Z2045 8),Z5693,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2845,Z6678,Z2845,Z2845⟩⟩,⟨⟨Z542,(R (R Z4277 u20 20) u84 84),Z542,Z542⟩,⟨Z1414,Z5222,Z1414,Z1414⟩,⟨(R (R u44 Z2268 44) u60 60),Z5988,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3044,(R Z6882 u128 128),Z3044,Z3044⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4905 u20 20) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5347 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6196,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3418,(R Z7237 u128 128),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R Z7361 u128 128),(R u65 Z19 65)⟩,⟨(R u16 Z796 16),Z4930,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1637,(R (R Z5378 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u113 Z2516 113),Z6350,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3810,(R Z7658 u99 99),(R (R Z193 u72 72) u84 84)⟩,⟨Z1142,Z5037,Z1142,Z1142⟩,⟨Z1871,Z5541,Z1871,Z1871⟩,⟨Z2731,(R Z6536 u99 99),Z2731,Z2731⟩⟩,⟨⟨Z455,Z4136,Z7844,Z455⟩,⟨Z1323,Z5141,Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z5739,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2872,Z6748,Z2872,Z2872⟩⟩,⟨⟨(R u44 Z569 44),Z4368,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1473 29),Z5261,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z6034,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6993,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,Z7510,(R u1 Z36 1)⟩,⟨Z927,Z4955,Z927,Z927⟩,⟨Z1734,(R (R Z5414 u20 20) u84 84),Z1734,Z1734⟩,⟨(R u49 Z2532 49),Z6410,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,Z3854,Z7694,Z290⟩,⟨Z1180,Z5069,Z1180,Z1180⟩,⟨Z1951,Z5597,Z1951,Z1951⟩,⟨(R Z2782 u126 126),(R Z6578 u99 99),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z496,Z4198,Z496,Z496⟩,⟨Z1356,Z5173,Z1356,Z1356⟩,⟨(R Z2186 u108 108),Z5797,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2933 113),Z6824,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z605,Z4532,Z605,Z605⟩,⟨(R u93 Z1496 93),Z5298,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z6082,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3273,Z7082,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,Z7544,(R u65 Z68 65)⟩,⟨Z988,Z4975,Z988,Z988⟩,⟨(R Z1788 u39 39),Z5460,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2579 49),Z6452,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z343,Z3883,(R Z7735 u99 99),Z343⟩,⟨(R u8 Z1204 8),Z5091,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2012 103),Z5658,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2823 103),Z6624,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z512,Z4252,Z512,Z512⟩,⟨Z1394,(R (R Z5202 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u44 Z2244 44),Z5954,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3018,(R Z6851 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z715,Z4620,Z715,Z715⟩,⟨(R u93 Z1531 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),Z6138,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3337,(R Z7142 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,Z7625,(R u65 Z116 65)⟩,⟨Z1116,Z5005,Z1116,Z1116⟩,⟨(R u44 Z1832 44),Z5498,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2651 u20 20),Z6488,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z366 8),Z4084,(R (R Z7775 u99 99) u128 128),(R u8 Z366 8)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5118,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2050 8),Z5708,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2850,Z6684,Z2850,Z2850⟩⟩,⟨⟨Z546,(R (R Z4288 u20 20) u84 84),Z546,Z546⟩,⟨(R (R Z1437 u20 20) u60 60),Z5228,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2303 45),(R Z5996 u99 99),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3087 124),Z6912,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z778 16),Z4909,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1581 93),(R (R Z5353 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6204,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3451,Z7254,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z7376 u128 128),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4936,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5385 u20 20) u84 84),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2520 113),(R Z6366 u99 99),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R Z7666 u128 128),(R u65 Z232 65)⟩,⟨Z1146,Z5046,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5553,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2747,Z6548,Z2747,Z2747⟩⟩,⟨⟨Z475,Z4152,(R Z7848 u128 128),Z475⟩,⟨Z1332,Z5147,Z1332,Z1332⟩,⟨(R u44 Z2138 44),Z5749,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2879,(R Z6763 u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u16 Z576 16),Z4402,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1484 93),Z5267,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6050,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3234 u61 61),(R Z7003 u99 99),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,Z7523,(R u1 Z40 1)⟩,⟨(R Z933 u84 84),Z4960,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1749,Z5426,Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z6418,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3866,(R Z7702 u99 99),(R Z294 u72 72)⟩,⟨Z1184,(R (R Z5075 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1963,Z5602,Z1963,Z1963⟩,⟨(R Z2786 u126 126),(R Z6586 u99 99),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z500,Z4210,Z500,Z500⟩,⟨Z1360,Z5179,Z1360,Z1360⟩,⟨(R u44 Z2196 44),Z5806,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2946,(R Z6830 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4540,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z5306,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6090,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u62 Z3280 62),(R Z7086 u99 99),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z7568,Z88⟩,⟨(R u93 Z1076 93),Z4982,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,Z5468,Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R Z6460 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4050,(R (R Z7740 u99 99) u128 128),(R Z347 u72 72)⟩,⟨(R u8 Z1211 8),Z5096,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5665,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u103 Z2832 103),Z6654,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z531,(R (R Z4260 u20 20) u84 84),Z531,Z531⟩,⟨Z1406,Z5208,Z1406,Z1406⟩,⟨(R u44 Z2251 44),Z5964,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3028 124),Z6858,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4678,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,(R (R Z5335 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2435,Z6154,Z2435,Z2435⟩,⟨Z3355,(R Z7169 u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3730,(R Z7642 u128 128),(R u65 Z128 65)⟩,⟨Z1121,Z5011,Z1121,Z1121⟩,⟨(R u44 Z1836 44),Z5510,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u124 Z2659 124),Z6496,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4102,(R Z7788 u99 99),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u93 Z1286 93),Z5123,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2061 103),Z5713,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2855,Z6704,Z2855,Z2855⟩⟩,⟨⟨Z551,(R (R Z4298 u20 20) u84 84),Z551,Z551⟩,⟨Z1442,Z5234,Z1442,Z1442⟩,⟨(R u109 Z2313 109),Z6008,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6947,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4914,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1591 93),(R (R Z5359 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2499 49),Z6218,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3456,Z7285,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,Z7493,(R u65 Z27 65)⟩,⟨Z883,(R (R Z4942 u20 20) u84 84),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5398 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6382,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3825,(R Z7681 u128 128),(R u8 Z250 8)⟩,⟨Z1155,(R (R Z5057 u20 20) u84 84),Z1155,Z1155⟩,⟨Z1936,Z5568,Z1936,Z1936⟩,⟨(R u62 Z2754 62),Z6556,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z483,Z4172,Z483,Z483⟩,⟨Z1343,Z5153,Z1343,Z1343⟩,⟨Z2156,Z5768,Z2156,Z2156⟩,⟨(R Z2888 u128 128),Z6798,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u44 Z581 44),Z4430,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1488 93),Z5279,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6062,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R Z3259 u128 128),Z7011,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R Z7531 u99 99),(R u1 Z44 1)⟩,⟨(R Z959 u20 20),Z4966,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1756,Z5438,Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6432,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,Z3875,Z7709,Z298⟩,⟨Z1195,(R (R Z5079 u20 20) u84 84),Z1195,Z1195⟩,⟨Z1969,Z5612,Z1969,Z1969⟩,⟨Z2815,(R Z6596 u99 99),Z2815,Z2815⟩⟩,⟨⟨Z504,Z4226,Z504,Z504⟩,⟨Z1370,(R (R Z5193 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2209,Z5838,Z2209,Z2209⟩,⟨(R u124 Z2976 124),(R Z6839 u99 99),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4564,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5316 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),(R Z6100 u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3320,(R Z7094 u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,Z7592,(R u1 Z92 1)⟩,⟨Z1091,Z4990,Z1091,Z1091⟩,⟨(R u44 Z1823 44),Z5475,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2603 113),Z6472,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4058 u20 20) u84 84),Z7760,(R u8 Z357 8)⟩,⟨Z1229,Z5102,Z1229,Z1229⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5671,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2841,Z6668,Z2841,Z2841⟩⟩,⟨⟨Z536,(R (R Z4270 u20 20) u84 84),Z536,Z536⟩,⟨Z1410,Z5216,Z1410,Z1410⟩,⟨(R u44 Z2260 44),Z5980,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3032 124),(R Z6873 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z750,Z4708,Z750,Z750⟩,⟨(R u29 Z1557 29),(R (R Z5342 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6184,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3395,Z7228,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3756,Z7647,(R Z165 u20 20)⟩,⟨Z1128,Z5016,Z1128,Z1128⟩,⟨Z1860,Z5526,Z1860,Z1860⟩,⟨(R u124 Z2668 124),Z6512,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z376 8),Z4120,(R (R Z7793 u99 99) u128 128),(R u8 Z376 8)⟩,⟨Z1307,Z5129,Z1307,Z1307⟩,⟨Z2068,Z5720,Z2068,Z2068⟩,⟨Z2859,Z6717,Z2859,Z2859⟩⟩,⟨⟨Z557,Z4314,Z557,Z557⟩,⟨(R u124 Z1449 124),Z5242,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2317 109),Z6016,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6974,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4920,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1595 93),(R (R Z5367 u20 20) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z6246,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3463,Z7312,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,Z7351,(R u1 Z11 1)⟩,⟨(R u16 Z793 16),Z4925,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1625 16),(R (R Z5375 u20 20) u84 84),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2513 113),Z6274,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3794,(R Z7654 u99 99),(R (R Z190 u72 72) u84 84)⟩,⟨Z1136,Z5024,Z1136,Z1136⟩,⟨(R (R Z1868 u99 99) u108 108),Z5536,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u113 Z2708 113),Z6528,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4130,(R Z7811 u128 128),(R u65 Z441 65)⟩,⟨Z1317,Z5137,Z1317,Z1317⟩,⟨(R u109 Z2110 109),Z5734,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2867,Z6726,Z2867,Z2867⟩⟩,⟨⟨Z563,Z4336,Z563,Z563⟩,⟨(R Z1460 u84 84),Z5254,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2322 109),(R Z6026 u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6987,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,Z7506,(R u65 Z32 65)⟩,⟨(R Z907 u20 20),(R (R Z4948 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1723,(R (R Z5407 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u49 Z2529 49),Z6402,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z267,Z3843,Z7689,Z267⟩,⟨Z1169,Z5066,Z1169,Z1169⟩,⟨Z1948,Z5577,Z1948,Z1948⟩,⟨Z2773,(R Z6568 u128 128),Z2773,Z2773⟩⟩,⟨⟨Z491,(R (R Z4192 u20 20) u84 84),Z491,Z491⟩,⟨Z1353,Z5161,Z1353,Z1353⟩,⟨(R Z2183 u108 108),Z5779,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2895 49),(R Z6820 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z593,Z4518,Z593,Z593⟩,⟨(R u93 Z1493 93),Z5293,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6072,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u62 Z3267 62),(R Z7030 u128 128),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,Z7541,(R u65 Z65 65)⟩,⟨(R Z984 u84 84),Z4972,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1762,Z5455,Z1762,Z1762⟩,⟨(R u49 Z2576 49),(R Z6445 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z340,Z3880,(R Z7729 u128 128),Z340⟩,⟨Z1200,(R (R Z5087 u20 20) u84 84),Z1200,Z1200⟩,⟨Z1975,Z5646,Z1975,Z1975⟩,⟨Z2820,Z6612,Z2820,Z2820⟩⟩,⟨⟨Z509,Z4238,Z509,Z509⟩,⟨Z1385,(R (R Z5198 u20 20) u84 84),Z1385,Z1385⟩,⟨(R (R Z2240 u99 99) u108 108),Z5856,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z2999,(R Z6847 u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z682 16),Z4604,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1527 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),Z6132,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3328,Z7131,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3672,(R Z7602 u99 99),(R u1 Z103 1)⟩,⟨Z1108,Z5001,Z1108,Z1108⟩,⟨Z1828,Z5493,Z1828,Z1828⟩,⟨Z2628,Z6482,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z363 8),Z4076,(R Z7767 u128 128),(R u8 Z363 8)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5109,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u8 Z2046 8),Z5694,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2846,Z6680,Z2846,Z2846⟩⟩,⟨⟨Z543,(R (R Z4278 u20 20) u84 84),Z543,Z543⟩,⟨Z1416,Z5223,Z1416,Z1416⟩,⟨(R u45 Z2297 45),Z5990,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,Z6887,Z3051,Z3051⟩⟩,⟨⟨(R Z773 u80 80),Z4906,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5348 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z6198 u99 99),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3422,(R Z7239 u99 99),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z7364 u99 99),(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4931,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1653 u80 80),(R (R Z5381 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2517 113),Z6354,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R (R Z7659 u99 99) u128 128),(R u1 Z195 1)⟩,⟨Z1143,Z5038,Z1143,Z1143⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5544,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,Z6538,Z2734,Z2734⟩⟩,⟨⟨Z459,Z4144,(R Z7845 u128 128),Z459⟩,⟨Z1327,Z5142,Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z5742,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2873,Z6753,Z2873,Z2873⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4378,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u29 Z1474 29),Z5262,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6036,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,Z6995,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R Z7511 u128 128),(R u1 Z37 1)⟩,⟨(R Z930 u84 84),Z4956,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1735,Z5420,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z6412,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,Z3855,(R Z7696 u128 128),Z291⟩,⟨Z1181,Z5072,Z1181,Z1181⟩,⟨Z1954,Z5598,Z1954,Z1954⟩,⟨Z2783,(R Z6580 u99 99),Z2783,Z2783⟩⟩,⟨⟨Z497,Z4200,Z497,Z497⟩,⟨Z1357,Z5174,Z1357,Z1357⟩,⟨Z2187,Z5801,Z2187,Z2187⟩,⟨(R u113 Z2934 113),Z6826,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4534,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1497 93),Z5299,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z6084,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3274,Z7083,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R Z7545 u128 128),(R u65 Z69 65)⟩,⟨Z1042,Z4978,Z1042,Z1042⟩,⟨Z1789,Z5463,Z1789,Z1789⟩,⟨(R u49 Z2586 49),Z6454,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3884,(R Z7736 u99 99),(R u103 Z344 103)⟩,⟨Z1205,Z5092,Z1205,Z1205⟩,⟨(R u103 Z2013 103),Z5659,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2827 103),(R Z6625 u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z516,(R (R Z4254 u20 20) u84 84),Z516,Z516⟩,⟨Z1395,(R (R Z5203 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u44 Z2246 44),Z5956,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3020 u60 60),(R Z6854 u99 99),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4652,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5330 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6148,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3339,(R (R Z7144 u99 99) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3725,Z7633,(R u65 Z117 65)⟩,⟨Z1117,Z5006,Z1117,Z1117⟩,⟨(R u44 Z1833 44),Z5499,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6489 u128 128),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4088,(R Z7782 u99 99),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1254,Z5120,Z1254,Z1254⟩,⟨(R u103 Z2057 103),Z5710,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2851,(R Z6688 u128 128),Z2851,Z2851⟩⟩,⟨⟨Z547,(R (R Z4292 u20 20) u84 84),Z547,Z547⟩,⟨(R (R Z1438 u20 20) u60 60),Z5229,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2305 45),Z5998,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3093 124),Z6914,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4910,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1582 93),(R (R Z5354 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z6212,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3452,(R Z7259 u99 99),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R Z7387 u128 128),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4939 u20 20) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5386 u20 20) u84 84),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2521 113),(R Z6368 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3818,(R Z7677 u128 128),(R u65 Z233 65)⟩,⟨Z1147,Z5047,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5554,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2748 62),Z6550,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z478,Z4156,(R Z7850 u128 128),Z478⟩,⟨Z1335,Z5148,Z1335,Z1335⟩,⟨(R u44 Z2150 44),Z5756,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2882,Z6771,Z2882,Z2882⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4404,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1485 93),Z5271,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6054,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3235 u61 61),(R Z7006 u99 99),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z7526,(R u1 Z41 1)⟩,⟨Z934,Z4961,Z934,Z934⟩,⟨Z1750,Z5427,Z1750,Z1750⟩,⟨(R u113 Z2553 113),Z6420,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3868,(R Z7703 u99 99),(R Z295 u72 72)⟩,⟨Z1186,(R (R Z5076 u20 20) u84 84),Z1186,Z1186⟩,⟨Z1964,Z5603,Z1964,Z1964⟩,⟨Z2787,(R Z6588 u99 99),Z2787,Z2787⟩⟩,⟨⟨Z501,Z4212,Z501,Z501⟩,⟨Z1362,Z5182,Z1362,Z1362⟩,⟨(R u44 Z2197 44),Z5807,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u62 Z2965 62),Z6831,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4550,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z5309,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z6092,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3317,Z7087,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R Z7569 u99 99),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z4984,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1820 44),Z5469,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2590 49),Z6462,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4052,Z7742,(R u8 Z354 8)⟩,⟨(R u8 Z1215 8),Z5097,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5666,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u103 Z2833 103),Z6656,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z533,(R (R Z4262 u20 20) u84 84),Z533,Z533⟩,⟨Z1407,Z5210,Z1407,Z1407⟩,⟨(R u44 Z2253 44),Z5966,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3029 124),(R Z6862 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z722,Z4692,Z722,Z722⟩,⟨(R u29 Z1554 29),(R (R Z5336 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6156,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3357,Z7203,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3732,(R Z7643 u99 99),(R Z139 u99 99)⟩,⟨Z1122,Z5012,Z1122,Z1122⟩,⟨(R u44 Z1838 44),Z5516,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2660,(R Z6498 u99 99),Z2660,Z2660⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4104,(R Z7789 u99 99),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u93 Z1287 93),Z5126,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2062 103),Z5716,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2856,(R Z6705 u128 128),Z2856,Z2856⟩⟩,⟨⟨Z554,(R (R Z4300 u20 20) u84 84),Z554,Z554⟩,⟨(R u124 Z1443 124),Z5236,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2314 109),Z6010,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6951,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4915,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1592 93),(R (R Z5363 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),Z6224,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3458,(R Z7289 u128 128),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3533,Z7501,(R u65 Z28 65)⟩,⟨Z901,(R (R Z4943 u20 20) u84 84),Z901,Z901⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5399 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z6384,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z257,Z3826,(R Z7684 u128 128),Z257⟩,⟨Z1158,Z5058,Z1158,Z1158⟩,⟨Z1937,Z5571,Z1937,Z1937⟩,⟨Z2757,Z6558,Z2757,Z2757⟩⟩,⟨⟨Z485,Z4174,Z485,Z485⟩,⟨Z1345,Z5156,Z1345,Z1345⟩,⟨Z2161,Z5769,Z2161,Z2161⟩,⟨Z2889,Z6803,Z2889,Z2889⟩⟩,⟨⟨(R u16 Z582 16),Z4472,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1489 93),Z5280,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z6064,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3260 u128 128),(R Z7015 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R Z7534 u99 99),(R u1 Z45 1)⟩,⟨(R Z960 u20 20),Z4967,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1757,Z5444,Z1757,Z1757⟩,⟨(R u113 Z2557 113),Z6434,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3876,(R Z7711 u128 128),(R Z299 u72 72)⟩,⟨Z1196,(R (R Z5081 u20 20) u84 84),Z1196,Z1196⟩,⟨Z1971,Z5620,Z1971,Z1971⟩,⟨(R u103 Z2816 103),(R (R Z6598 u99 99) u128 128),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z505,Z4230,Z505,Z505⟩,⟨Z1375,(R (R Z5194 u20 20) u84 84),Z1375,Z1375⟩,⟨(R (R Z2236 u99 99) u108 108),Z5843,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u124 Z2986 124),Z6840,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4568,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5317 u20 20) u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2398 45),Z6114,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3323,(R Z7117 u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3647,Z7594,(R u1 Z99 1)⟩,⟨Z1095,Z4991,Z1095,Z1095⟩,⟨Z1824,Z5476,Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z6474,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z4060 u20 20) u84 84),Z7761,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1231,Z5103,Z1231,Z1231⟩,⟨Z2030,Z5675,Z2030,Z2030⟩,⟨Z2842,(R Z6672 u128 128),Z2842,Z2842⟩⟩,⟨⟨Z537,(R (R Z4272 u20 20) u84 84),Z537,Z537⟩,⟨Z1411,Z5217,Z1411,Z1411⟩,⟨(R (R u44 Z2263 44) u60 60),Z5982,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3033 124),Z6876,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z767,Z4718,Z767,Z767⟩,⟨(R u29 Z1564 29),(R (R Z5343 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6185,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3412,(R Z7229 u99 99),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z176,Z3763,Z7649,Z176⟩,⟨Z1132,Z5017,Z1132,Z1132⟩,⟨Z1863,Z5527,Z1863,Z1863⟩,⟨(R u124 Z2671 124),Z6514,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z406,Z4122,(R (R Z7795 u99 99) u128 128),Z406⟩,⟨Z1309,Z5131,Z1309,Z1309⟩,⟨Z2070,Z5721,Z2070,Z2070⟩,⟨Z2863,Z6719,Z2863,Z2863⟩⟩,⟨⟨Z559,Z4316,Z559,Z559⟩,⟨Z1451,Z5243,Z1451,Z1451⟩,⟨(R u109 Z2318 109),Z6018,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6977,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4921 u20 20) u84 84),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1604,(R (R Z5368 u20 20) u84 84),Z1604,Z1604⟩,⟨(R u113 Z2509 113),Z6256,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3464,(R Z7334 u99 99),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30186 ok30186)
