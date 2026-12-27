import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s30081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 7305739406784581795878) (lf 57349)) (node (lf 8486322021408760414342) (lf 136352864206864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 8265042165009354391606) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960491) (lf 6789149491433807593480) (lf 7449960491) (lf 7449960491))) (node (node (lf 22541129293831) (lf 138546787147792) (lf 1098986069003436100) (lf 22541129293831)) (node (lf 855780147877691534) (lf 1135043456143425566) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449698375) (lf 9298113888429124780108) (lf 7449698375) (lf 7449698375)) (node (lf 13798700558169410289718) (lf 76972793921548) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1225023080250834952) (lf 123156241842240) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135802102669479) (lf 783720897457799212) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 1130511268139532302) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3285391) (lf 675621315213967380) (lf 3285391) (lf 3285391))) (node (node (lf 1269899) (lf 774711497837576208) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 7527172397661583638574) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348696) (lf 1107986671658254392) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359031) (lf 9076626829067826954262) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3195253) (lf 91266713518118) (lf 1597575)) (node (lf 92919941079177) (lf 1135024762163740688) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 9371954895824997842998) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927727) (lf 891787498379329544) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885787659) (lf 783720904101576748) (lf 6980042832) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 1116988376374165544) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396644407632368042000) (lf 9298167937122211463254) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9372063017957968363702) (lf 6124994650483552600078) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10182981059645083369476) (lf 1135017070347386952) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953542185) (lf 1116992774689177644) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 137998642249748) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 7231952420594004721684) (lf 3408145) (lf 3408145))) (node (node (lf 1843359) (lf 918828887084204048) (lf 1843359) (lf 1843359)) (node (lf 8523341855) (lf 9371909855430677545006) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 1130537660177088582) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 82470352125974) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 891813886658396216) (lf 9463472261)) (node (lf 15772016811) (lf 7822194193255813709854) (lf 15772016811) (lf 15772016811)) (node (lf 13490503876) (lf 1144030862041055296) (lf 13490503876) (lf 13490503876)) (node (lf 68727329415221) (lf 639588118806249484) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5167751181) (lf 1008913530592428078) (lf 135247849947224) (lf 5167751181)) (node (lf 134702322573461) (lf 9371765736944066543656) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 1130511267736879112) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056435) (lf 7231952417295469838350) (lf 2056435) (lf 2056435))) (node (node (lf 10256777044238822162438) (lf 136353803845699) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499755) (lf 9371864818334892130348) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 1130494776941264932) (lf 8389402717) (lf 8389402717)) (node (lf 3490077) (lf 81369766690836) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414894044026257412) (lf 1135002771930857488) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 954862082686713908) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 16845209704) (lf 7852564517) (lf 7852564517)) (node (lf 3408207) (lf 747687705345048612) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617368583) (lf 4295254032) (lf 891820483728162884) (lf 2617368583)) (node (lf 846771849111306380) (lf 136350045569054) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 8265096218100487585864) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104664461493) (lf 7231871351402665394188) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96217938911371) (lf 1144013272338382900) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772796967) (lf 1117004869048827944) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 1130504670935449612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114833145) (lf 1098956382189256718) (lf 17114833145) (lf 17114833145))) (node (node (lf 118208171532423) (lf 139654621061246) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466539) (lf 1116991675311751214) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 91269867634726) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 738672808166719510) (lf 3309863) (lf 3309863))) (node (node (lf 30239724199943) (lf 1008906378532012048) (lf 30239724199943) (lf 30239724199943)) (node (lf 125908377215173) (lf 9371900851529957670964) (lf 125908377215173) (lf 125908377215173)) (node (lf 6912794663) (lf 630578722004631560) (lf 6912794663) (lf 6912794663)) (node (lf 3440987) (lf 9002902910864219226148) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286727) (lf 3309929) (lf 9002839861568947552294) (lf 286727)) (node (lf 22542605918217) (lf 963882476215304208) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 7822338321638029361206) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792478765) (lf 747672311913824264) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79791760605864921497911300) (lf 819744752982736926) (lf 108858899562566) (lf 79791760605864921497911300)) (node (lf 1417385) (lf 7379472340983537303592) (lf 1417385) (lf 1417385)) (node (lf 12322848423588385046542) (lf 9371954907919625748556) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 140204444672183) (lf 1098955282677694476) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3422740499) (lf 138549404860480) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322663) (lf 9297942734051098345516) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553853078) (lf 137998239629326) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3416479) (lf 7305649324896429572116) (lf 3416479) (lf 3416479))) (node (node (lf 156136825651220) (lf 92363272028176) (lf 156136825651220) (lf 156136825651220)) (node (lf 16980091053) (lf 9298059828740921819182) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 107762542116932) (lf 1843423) (lf 1843423)) (node (lf 3277113) (lf 882787997585014806) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 91266713583654) (lf 7158066364012550996100)) (node (lf 11342749833) (lf 1144037459110920208) (lf 11342749833) (lf 11342749833)) (node (lf 48933703852101) (lf 954873077803057216) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986913395) (lf 74773770665992) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476770955) (lf 954857689941966892) (lf 135247849783376) (lf 11476770955)) (node (lf 64324987412501) (lf 810740296198815784) (lf 64324987412501) (lf 64324987412501)) (node (lf 102158438002440724053245970) (lf 9372081014206750490710) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9372058511608756486326) (lf 9076473702282449567758) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12147925125) (lf 1144026468625399884) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 963864884029161516) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 1130538756333289492) (lf 1827027) (lf 1827027)) (node (lf 3522835) (lf 828743702276407316) (lf 3522835) (lf 3522835))) (node (node (lf 319523) (lf 136350984929296) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 1135043457217167406) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 10402725968) (lf 1990851) (lf 1990851)) (node (lf 3260741) (lf 1107967979624792086) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 9002902921859335503928) (lf 11074117765)) (node (lf 59926403964965) (lf 8264925058224903012382) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 1144031961552699456) (lf 1663051) (lf 1663051)) (node (lf 136905641320661) (lf 7231790286609372577804) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 94567463469188) (lf 819754099167117364) (lf 134148204118124) (lf 94567463469188)) (node (lf 134702591025317) (lf 1008898681950699560) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 85221278679048) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14020088513050138345532) (lf 9076626824669780443150) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12282159251) (lf 136354475016259) (lf 12282159251) (lf 12282159251)) (node (lf 1007679) (lf 8265105209906579554348) (lf 1007679) (lf 1007679)) (node (lf 761941) (lf 1130512369127571492) (lf 761941) (lf 761941)) (node (lf 3473695) (lf 81370840498196) (lf 3473695) (lf 3473695))) (node (node (lf 125906229469349) (lf 900818886352863248) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 1144013269854847028) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 16845226092) (lf 15369543845) (lf 15369543845)) (node (lf 3293523) (lf 828752496758816804) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9597689991) (lf 109962102112272) (lf 107758045757508) (lf 9597689991)) (node (lf 61026049777679) (lf 8265060166213724373022) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 8265105225299742343240) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298276040563618513076) (lf 828739302619283468) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 95667109314694) (lf 1008906383028650038) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424767508503) (lf 1117009267095404584) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106587159) (lf 85221547114508) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089185) (lf 78072708268046) (lf 2089185) (lf 2089185))) (node (node (lf 1237141) (lf 1144052852273938499) (lf 1237141) (lf 1237141)) (node (lf 2056363) (lf 7379517380278345973806) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 137999850242086) (lf 8523604055) (lf 8523604055)) (node (lf 3244331) (lf 6789149499130388987926) (lf 3244331) (lf 3244331))) (node (node (lf 88859811120682653817520134) (lf 109955995140112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 9371954894725486215220) (lf 117111747289221) (lf 117111747289221)) (node (lf 135255433986214) (lf 639585920856735752) (lf 135255433986214) (lf 135255433986214)) (node (lf 3375457) (lf 90167201890340) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 882796793678037030) (lf 1106053)) (node (lf 57727112241161) (lf 1144026463994478608) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 9371864823832450269238) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429720636300764741676) (lf 828737104132898824) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11342520455) (lf 136350045331486) (lf 108858631192646) (lf 11342520455)) (node (lf 3691405331) (lf 1116987276862521384) (lf 3691405331) (lf 3691405331)) (node (lf 5436448785) (lf 9298122900026426048596) (lf 5436448785) (lf 5436448785)) (node (lf 140204310421719) (lf 1107962482066817036) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12013723795) (lf 139646432993344) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 7527082324569524437036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438565960) (lf 1130485979774369812) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3383707) (lf 738671709997269012) (lf 3383707) (lf 3383707))) (node (node (lf 1288081174635470870) (lf 1008898681950502928) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592303) (lf 9298077843139431333934) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 138001863524420) (lf 942181) (lf 942181)) (node (lf 3506491) (lf 891795196571336726) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 1098969576328986662) (lf 2483101701)) (node (lf 3154485291) (lf 6420223629252828135454) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 1144024264971190336) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577896691) (lf 74773770731528) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 1135001675037114412) (lf 135247849914448) (lf 13624500363)) (node (lf 64324987297813) (lf 1116991674909098024) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1144052860461236348) (lf 16309215443) (lf 16309215443)) (node (lf 16712114361) (lf 738668409583337486) (lf 16712114361) (lf 16712114361))) (node (node (lf 954862087049461892) (lf 1008922875703066708) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711622839) (lf 1144008871808335916) (lf 16711622839) (lf 16711622839)) (node (lf 2056403) (lf 1130511268676403222) (lf 2056403) (lf 2056403)) (node (lf 3211543) (lf 882786896194338836) (lf 3211543) (lf 3211543))) (node (node (lf 1368227) (lf 819750793317302288) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 7379517383576880857140) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 138005084799056) (lf 7315726437) (lf 7315726437)) (node (lf 3211591) (lf 1098960780235997206) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 98966985793588) (lf 101162318168120) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 8264952079822667284510) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980235) (lf 138555109113920) (lf 13758980235) (lf 13758980235)) (node (lf 134706483601589) (lf 666609718046916620) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 112161729912964) (lf 900827139937992756) (lf 112161729912964) (lf 112161729912964)) (node (lf 134702322458773) (lf 7527172394363048755240) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 137997836943368) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 882783599672721422) (lf 2089087) (lf 2089087))) (node (node (lf 14429708439) (lf 1135030264486920288) (lf 14429708439) (lf 14429708439)) (node (lf 1548467) (lf 9298167914032467279916) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 137999715991588) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 81371109064724) (lf 3195173) (lf 3195173))) (node (node (lf 6641602578041397330052) (lf 1008905279020367888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904130) (lf 9298059832039456702516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986815079) (lf 138005084799086) (lf 7986815079) (lf 7986815079)) (node (lf 3178841) (lf 9002839860469435924516) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10134610055) (lf 112155286855696) (lf 1098986069003206724) (lf 10134610055)) (node (lf 11142328850567594852366) (lf 9298113863140357341214) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 112713499443340) (lf 1117015866312753224) (lf 112713499443340) (lf 112713499443340)) (node (lf 9298276040562678857908) (lf 7305793435686459179020) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9346855575561) (lf 109955995164736) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 1117010366607048744) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 137998105427980) (lf 65426781003799) (lf 65426781003799)) (node (lf 2040033) (lf 6051207677487115059220) (lf 2040033) (lf 2040033))) (node (node (lf 1515671) (lf 810734797835190288) (lf 1515671) (lf 1515671)) (node (lf 4362575925) (lf 900815587818078254) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 1130511270958104632) (lf 8523603999) (lf 8523603999)) (node (lf 3457325) (lf 747680007421476886) (lf 3457325) (lf 3457325))) (node (node (lf 100616656707719) (lf 123151745286160) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412634141899923931268) (lf 900819985864589366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 6125057697579801018376) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3514795) (lf 90166933520420) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 891803992664358950) (lf 1597573)) (node (lf 57728185999369) (lf 1135023662652096528) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 9371900852629469298742) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324271) (lf 7305793433487435923464) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13490266249) (lf 92369916002344) (lf 108859033976902) (lf 13490266249)) (node (lf 12148170899) (lf 783718698434543656) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1135043459767304276) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204310323383) (lf 666610816082149390) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3556941843) (lf 963880284506996808) (lf 3556941843) (lf 3556941843)) (node (lf 1515577) (lf 9371756731943835041836) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 1130511268542185492) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 747678907372978196) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 783720896249823248) (lf 14966579351) (lf 14966579351)) (node (lf 4228309023) (lf 9298113871936450363438) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 138001997561926) (lf 1925349) (lf 1925349)) (node (lf 3440961) (lf 82470352060438) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 882806689014251576) (lf 4630618117)) (node (lf 11745468587) (lf 1116985077168144414) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 1144026463994478656) (lf 57729796874249) (lf 57729796874249)) (node (lf 16309182643) (lf 1107960283043528712) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957189) (lf 900827139535339566) (lf 7382827096) (lf 1140957189)) (node (lf 101716973740197) (lf 7822239234749645635624) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369429) (lf 1130485978969063432) (lf 48933972369429) (lf 48933972369429)) (node (lf 1040507) (lf 747675608838094862) (lf 1040507) (lf 1040507))) (node (node (lf 47830836371463) (lf 1144030862041055299) (lf 47830836371463) (lf 47830836371463)) (node (lf 16711622825) (lf 1117002670293975084) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956932425629850) (lf 137998776467478) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375389) (lf 882786898207604756) (lf 3375389) (lf 3375389))) (node (node (lf 29140078370853) (lf 954858784151683088) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028280) (lf 9297978767246163886132) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852630117) (lf 16845209688) (lf 7852630117) (lf 7852630117)) (node (lf 3457353) (lf 7305658340891777351716) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1543577607) (lf 94568939094032) (lf 1107986671322464312) (lf 1543577607)) (node (lf 11611234445) (lf 9371765731446508404766) (lf 11611234445) (lf 11611234445)) (node (lf 59928820162635) (lf 8265060189303468556360) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905641205973) (lf 7231862344203410636812) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 25840603766799) (lf 1008905279020367907) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002839869819446395028) (lf 9298059825442386935848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364932) (lf 1130538755527983112) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14093884496544902398014) (lf 891790798524825614) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100615985488019) (lf 1144037463741677664) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564851) (lf 9372080991117006307372) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1130538757407031332) (lf 16980353229) (lf 16980353229)) (node (lf 3326245) (lf 6789140491931134230550) (lf 3326245) (lf 3326245))) (node (node (lf 8412526040113556504708) (lf 100059853537296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 1117004869854134324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 6789032397843495747592) (lf 7449927751) (lf 7449927751)) (node (lf 3293529) (lf 882795694300626980) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13355901063) (lf 16643285008) (lf 1098986069003272260) (lf 13355901063)) (node (lf 12819226791) (lf 9371909846634584522782) (lf 12819226791) (lf 12819226791)) (node (lf 7449747531) (lf 1144050658216755272) (lf 7449747531) (lf 7449747531)) (node (lf 69826975162455) (lf 891789697402585100) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1224988445433233416) (lf 116559171977280) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730988573316399126) (lf 1135043456814514216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 1130485979371716622) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 7305586274501646270484) (lf 3195139) (lf 3195139))) (node (node (lf 1515657) (lf 954849988058529808) (lf 1515657) (lf 1515657)) (node (lf 4094074925) (lf 1008901980485582894) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 138001058168888) (lf 17114587295) (lf 17114587295)) (node (lf 3457327) (lf 7305739397988488773654) (lf 3457327) (lf 3457327))) (node (node (lf 127005338427527) (lf 918844280247222288) (lf 127005338427527) (lf 127005338427527)) (node (lf 5839069255) (lf 136351656181814) (lf 5839069255) (lf 5839069255)) (node (lf 1925227) (lf 738665111585325064) (lf 1925227) (lf 1925227)) (node (lf 3228003) (lf 90167202086948) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 828753596270444582) (lf 155653)) (node (lf 8486322024707295297670) (lf 1135017065582231568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 1117002670965063734) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 7305658325498614562824) (lf 15772246187) (lf 15772246187))) (node (node (lf 40133315338247) (lf 139648916504592) (lf 1107993268392394820) (lf 40133315338247)) (node (lf 11745468585) (lf 1144050655398182942) (lf 11745468585) (lf 11745468585)) (node (lf 7449698319) (lf 9371900864724097204300) (lf 7449698319) (lf 7449698319)) (node (lf 136905775538391) (lf 1107962482066587660) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1204243) (lf 123151745310784) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 7822203208151649861676) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 1130512367651176462) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293443) (lf 9002686729286012026900) (lf 3293443) (lf 3293443))) (node (node (lf 6241296397) (lf 783718697226534928) (lf 6241296397) (lf 6241296397)) (node (lf 1024061) (lf 7896107279136445759534) (lf 1024061) (lf 1024061)) (node (lf 1585320401457348688) (lf 1130538758749208632) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424567) (lf 882787995705966614) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3228021) (lf 91266847735846) (lf 1204363)) (node (lf 12416524455) (lf 1144031961552699408) (lf 12416524455) (lf 12416524455)) (node (lf 57730333745223) (lf 1135043457754038326) (lf 57730333745223) (lf 57730333745223)) (node (lf 8523735087) (lf 891787498916200456) (lf 8523735087) (lf 8523735087))) (node (node (lf 5033271307) (lf 819749701120606252) (lf 7248478288) (lf 5033271307)) (node (lf 1482805) (lf 9297942731852075089960) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 9371954913417183887446) (lf 1728595) (lf 1728595)) (node (lf 9372063017957968232630) (lf 6789077437138304417806) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12147925139) (lf 1144024264971190339) (lf 12147925139) (lf 12147925139)) (node (lf 1405154423445291048) (lf 900814488306450476) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1810643) (lf 137998642282516) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 7305739396888977145876) (lf 3457297) (lf 3457297))) (node (node (lf 1835166) (lf 954857684640038928) (lf 1835166) (lf 1835166)) (node (lf 12819292335) (lf 1117015864567922734) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 1130538759688732742) (lf 1892547) (lf 1892547)) (node (lf 3178821) (lf 82470620561430) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 891813887195267128) (lf 11074084997)) (node (lf 15771984011) (lf 8264916051025648255006) (lf 15771984011) (lf 15771984011)) (node (lf 110514207752328) (lf 1008923970718318656) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727329300533) (lf 639588119879991308) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 81000834017446539126980612) (lf 136351120121902) (lf 134148204101736) (lf 81000834017446539126980612)) (node (lf 103916265447589) (lf 900812289283194920) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 1130512367248523272) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056427) (lf 828740402130911246) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044239291965446) (lf 1135024764781297750) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1007677) (lf 8265096202707324796972) (lf 1007677) (lf 1007677)) (node (lf 794717) (lf 1130504672546062372) (lf 794717) (lf 794717)) (node (lf 3522845) (lf 81370840432660) (lf 3522845) (lf 3522845))) (node (node (lf 99517413531813) (lf 1144009971319816208) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 1008905279020466228) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 16845226088) (lf 6778560549) (lf 6778560549)) (node (lf 3457359) (lf 9002758795676143108132) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617434119) (lf 10939269136) (lf 891820484265033796) (lf 2617434119)) (node (lf 1433647) (lf 1144001175226941470) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 1117009269242888264) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664330421) (lf 747674509326467084) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96217938911367) (lf 900827140072210486) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508531) (lf 9298077839840896450600) (lf 65424767508531) (lf 65424767508531)) (node (lf 1098999269653250196) (lf 1130511268005314572) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089213) (lf 1107963581578215438) (lf 2089213) (lf 2089213))) (node (node (lf 118209782210711) (lf 139654620758083) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466523) (lf 9297969756748374245422) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 137999850012710) (lf 8523620447) (lf 8523620447)) (node (lf 3326247) (lf 738672809240461334) (lf 3326247) (lf 3326247))) (node (node (lf 56628540203047) (lf 136351656099856) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111478853765) (lf 8265105214304626065460) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781959) (lf 6051171642093026263048) (lf 16577781959) (lf 16577781959)) (node (lf 3490139) (lf 9076689887159191650340) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548871) (lf 3342697) (lf 882796791798988838) (lf 548871)) (node (lf 57727112241189) (lf 1008918473160097808) (lf 57727112241189) (lf 57727112241189)) (node (lf 963880284776317062) (lf 8265060179407863906358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792429613) (lf 747672312182259720) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9740205152082650513412) (lf 89620801388574) (lf 108859033780294) (lf 9740205152082650513412)) (node (lf 11678351528) (lf 7527046293573482151976) (lf 11678351528) (lf 11678351528)) (node (lf 12322920488879407054862) (lf 1135043459230433356) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 136905775440087) (lf 76973196771340) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10109185075051545919507) (lf 138546787147840) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 135801968320663) (lf 9371729710346070769708) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 85221681512462) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 738671708118220820) (lf 3482023) (lf 3482023))) (node (node (lf 156136825651212) (lf 900812289282998288) (lf 156136825651212) (lf 156136825651212)) (node (lf 138551150149804) (lf 9371846805035894243374) (lf 138551150149804) (lf 138551150149804)) (node (lf 1843421) (lf 138001863344196) (lf 1843421) (lf 1843421)) (node (lf 3309881) (lf 882787997719232534) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1089541) (lf 3277175) (lf 91266847801382) (lf 1089541)) (node (lf 12416524425) (lf 138555109113872) (lf 12416524425) (lf 12416524425)) (node (lf 57729796874309) (lf 1008916274136809536) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852679219) (lf 74774039101448) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 1008900885470511148) (lf 7248609360) (lf 13624254603)) (node (lf 31339638464533) (lf 7379508369780556333096) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 1135043460572610656) (lf 14430150867) (lf 14430150867)) (node (lf 16712130805) (lf 6125057700878335901710) (lf 16712130805) (lf 16712130805))) (node (node (lf 14295408773) (lf 963886879429279828) (lf 14295408773) (lf 14295408773)) (node (lf 136901614297269) (lf 1008900880973955116) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827019) (lf 1130493676490096662) (lf 1827019) (lf 1827019)) (node (lf 3195157) (lf 828743702544842772) (lf 3195157) (lf 3195157))) (node (node (lf 352291) (lf 1135001672419213328) (lf 352291) (lf 352291)) (node (lf 17114325167) (lf 1144050656471924782) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 16845176912) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 82470620692502) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 9076689898154307928120) (lf 13221601413)) (node (lf 59926403964941) (lf 1116988375703076894) (lf 59926403964941) (lf 59926403964941)) (node (lf 630859) (lf 136354475016256) (lf 630859) (lf 630859)) (node (lf 136905641320629) (lf 666609716570521612) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112159649513604) (lf 98966985769012) (lf 135247849963628) (lf 112159649513604)) (node (lf 103915996881045) (lf 136350716657704) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762089264516544363790356) (lf 74775045799944) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 114852565098911132447113276) (lf 882783597659455502) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429642899) (lf 136354475827296) (lf 14429642899) (lf 14429642899)) (node (lf 417835) (lf 1117010366875484204) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 90170356006948) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 81371108933652) (lf 3490079) (lf 3490079))) (node (node (lf 99517413499013) (lf 918833285130780688) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 7896107282434980642868) (lf 1728707) (lf 1728707)) (node (lf 134155788124324) (lf 138005084799084) (lf 134155788124324) (lf 134155788124324)) (node (lf 3391829) (lf 828752497295687716) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10134560903) (lf 109964249595920) (lf 107759119499332) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 1117004868377739294) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121509793800333) (lf 1117010368754532424) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298276040563618382004) (lf 828739303156154380) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 95668115988618) (lf 136351656992822) (lf 95668115988618) (lf 95668115988618)) (node (lf 65424633258023) (lf 9298113868637915480104) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254343) (lf 137998105247756) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072825) (lf 1098956382189322254) (lf 2072825) (lf 2072825))) (node (node (lf 10134659209) (lf 1144052856904466556) (lf 10134659209) (lf 10134659209)) (node (lf 2056347) (lf 8264961095818015064110) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 137999850258470) (lf 6376054815) (lf 6376054815)) (node (lf 3326251) (lf 7231871356900223533078) (lf 3326251) (lf 3326251))) (node (node (lf 88859811120685952352403462) (lf 112155286831120) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 1135043457619820596) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139051561) (lf 9076437670186895654920) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408225) (lf 90167336108068) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3260781) (lf 882796793812254758) (lf 1138821)) (node (lf 31338833158153) (lf 963886874261880848) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 8265096208204882935862) (lf 1646665) (lf 1646665)) (node (lf 13429788191944845393964) (lf 828737105206640648) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 13490004103) (lf 136350381883422) (lf 108858899628102) (lf 13490004103)) (node (lf 7717969971) (lf 9297933724652820332584) (lf 7717969971) (lf 7717969971)) (node (lf 6510223433) (lf 1117015867118059604) (lf 6510223433) (lf 6510223433)) (node (lf 140204310421687) (lf 6789068429939049660430) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14161207443) (lf 918844288233209928) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 8264952087519248678956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549287205854937160) (lf 1130493676355878932) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3178761) (lf 6789149498030877360148) (lf 3178761) (lf 3178761))) (node (node (lf 1288081174635470862) (lf 136350716461072) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362592287) (lf 9371864819434403758126) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 1130537660042870852) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 891795196839772182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 1107976775717978150) (lf 4630585349)) (node (lf 7181017131) (lf 6641584558137745408030) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 954875276826345536) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662547) (lf 74774039166984) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 1144008871808172067) (lf 134148204101712) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 9297969753449839362088) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 1130480481410842632) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437688) (lf 738668410120208398) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 136353670258772) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 7527172396562072010796) (lf 12416622761) (lf 12416622761)) (node (lf 1728667) (lf 1130512368188047382) (lf 1728667) (lf 1728667)) (node (lf 3277079) (lf 882786896731209748) (lf 3277079) (lf 3277079))) (node (node (lf 1400995) (lf 95661806960656) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 7822239241346715402292) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 138005219033168) (lf 7852597349) (lf 7852597349)) (node (lf 3260743) (lf 1107967979624955926) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7231862348606289805445) (lf 116559171977283) (lf 1098979471933440056) (lf 7231862348606289805445)) (node (lf 11068532865973856059404) (lf 1116991674238009374) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772246155) (lf 139654620758080) (lf 15772246155) (lf 15772246155)) (node (lf 139104933028069) (lf 7231799293808627335180) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 918833290969448500) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 7896107275837910876200) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 137997836976136) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975227967) (lf 9002893891570336563214) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12282159239) (lf 1144037459110920227) (lf 12282159239) (lf 12282159239)) (node (lf 1548459) (lf 9371954890327439704108) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 137999716024356) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 1098959680724336660) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113757855906) (lf 136351521865744) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926090784102505085681668) (lf 9371846808334429126708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 138005219033198) (lf 7047274567) (lf 7047274567)) (node (lf 3211609) (lf 9076626836764408348708) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11208351879) (lf 116559171977232) (lf 107759119564868) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 9371900839435329765406) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120960038027404) (lf 9298167929425630068808) (lf 120960038027404) (lf 120960038027404)) (node (lf 2023543) (lf 882782498147827724) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 109964249595968) (lf 44531361898509) (lf 44531361898509)) (node (lf 93694038668630720082395158) (lf 1117015864165269544) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 1130537656284774412) (lf 65426780905495) (lf 65426780905495)) (node (lf 139654890193120) (lf 6124994653782087483412) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 1220745) (lf 86865713807376) (lf 1220745) (lf 1220745)) (node (lf 4362575917) (lf 918829986595995694) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1130512370469748792) (lf 15101321431) (lf 15101321431)) (node (lf 3506477) (lf 747680008495218710) (lf 3506477) (lf 3506477))) (node (node (lf 127005875314855) (lf 16643522576) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 918834384642506806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282128667113555558440) (lf 6789140484234552836104) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539297) (lf 90167201955876) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 9002902911963730853926) (lf 1138823)) (node (lf 10920724715757726105608) (lf 1144030862041055248) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 40136939708425) (lf 9298122883533751631926) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 882780299124572168) (lf 7449960495) (lf 7449960495))) (node (node (lf 900812293645844612) (lf 900827139132686376) (lf 1098987168515031110) (lf 900812293645844612)) (node (lf 16308936883) (lf 7379481348182792060968) (lf 16308936883) (lf 16308936883)) (node (lf 44535388905489) (lf 1144050659022061652) (lf 44535388905489) (lf 44535388905489)) (node (lf 140204310192311) (lf 666610817155891214) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5704425491) (lf 1008916280780783688) (lf 5704425491) (lf 5704425491)) (node (lf 35737953558581) (lf 819749694476828716) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007709) (lf 1130512368053829652) (lf 1007709) (lf 1007709)) (node (lf 3358987) (lf 747678907909849108) (lf 3358987) (lf 3358987))) (node (node (lf 12819095695) (lf 810742494416699408) (lf 12819095695) (lf 12819095695)) (node (lf 8523341879) (lf 9371900848231422787630) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 138001997692998) (lf 1990885) (lf 1990885)) (node (lf 3473729) (lf 82470620495894) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 882806689282687032) (lf 2483200005)) (node (lf 11611234443) (lf 9297915704756752678942) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 1008922871206674496) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224480056519836713138) (lf 1098953083654602760) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020038157) (lf 954858789453594670) (lf 134148204068952) (lf 3020038157)) (node (lf 134702591025331) (lf 8264961092519480180776) (lf 134702591025331) (lf 134702591025331)) (node (lf 46734814781461) (lf 1130493675550572552) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007731) (lf 747675609374965774) (lf 1007731) (lf 1007731))) (node (node (lf 47832447049751) (lf 1144030866671910996) (lf 47832447049751) (lf 47832447049751)) (node (lf 1116994424628740264) (lf 9371846803936382615596) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1810525) (lf 137998776516630) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 891794095985967124) (lf 3391773) (lf 3391773))) (node (node (lf 88253503491431971867082756) (lf 963865983540641808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223011896) (lf 9371765743541136310324) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693637) (lf 16845226072) (lf 7315693637) (lf 7315693637)) (node (lf 3391821) (lf 747687703466000420) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 95668450738192) (lf 101162318364728) (lf 2617319431)) (node (lf 12684992677) (lf 918821190502973470) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710733) (lf 1117004871196311624) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905641205941) (lf 738667310071709708) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2080514063) (lf 1008905283517022260) (lf 2080514063) (lf 2080514063)) (node (lf 9002857884217955877012) (lf 9371846801737359360040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990909030104334484) (lf 1130484879725854732) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14093884496544365527102) (lf 78071231807502) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118208171532435) (lf 138555109433468) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 810743594733699118) (lf 1564843) (lf 1564843)) (node (lf 1135030266232471756) (lf 1130504672680280102) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3162407) (lf 7231862349700968775702) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 900819985864507408) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 9371864822732938641460) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 630578719991365640) (lf 7449927719) (lf 7449927719)) (node (lf 3342681) (lf 891802891542118436) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13356032135) (lf 16644333584) (lf 1107993268392230980) (lf 13356032135)) (node (lf 11745419407) (lf 1117015863494180894) (lf 11745419407) (lf 11745419407)) (node (lf 7449747527) (lf 9372081006510169096264) (lf 7449747527) (lf 7449747527)) (node (lf 69826975162423) (lf 891789697939456012) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10035389073414974177288) (lf 117658683621440) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107957927) (lf 1144050656069271592) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 1130493675953225742) (lf 135804653068487) (lf 135804653068487)) (node (lf 3219847) (lf 675621313334919188) (lf 3219847) (lf 3219847))) (node (node (lf 101165137297544) (lf 963857187447488528) (lf 101165137297544) (lf 101165137297544)) (node (lf 499765) (lf 136351119310894) (lf 499765) (lf 499765)) (node (lf 1843297) (lf 138001058201656) (lf 1843297) (lf 1843297)) (node (lf 3326259) (lf 828744800714293270) (lf 3326259) (lf 3326259))) (node (node (lf 6715398561535624495238) (lf 954873077803057168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6912925767) (lf 1144014369366474806) (lf 6912925767) (lf 6912925767)) (node (lf 7449976939) (lf 738665112659066888) (lf 7449976939) (lf 7449976939)) (node (lf 3260771) (lf 1098968476817358884) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 286725) (lf 3228009) (lf 828753596807315494) (lf 286725)) (node (lf 1384489) (lf 1144024264971190288) (lf 1384489) (lf 1384489)) (node (lf 127007083520135) (lf 9298059833138968330294) (lf 127007083520135) (lf 127007083520135)) (node (lf 137454725709994) (lf 747672310303211528) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 40134926016521) (lf 139651063988240) (lf 108857557385286) (lf 40134926016521)) (node (lf 1433773) (lf 6715389554328785485864) (lf 1433773) (lf 1433773)) (node (lf 7449665551) (lf 1117015866581188684) (lf 7449665551) (lf 7449665551)) (node (lf 136905775538359) (lf 76972793987084) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1543675923) (lf 16644333632) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 8264925065921484406828) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 137998239399950) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326211) (lf 6789140490831622602772) (lf 3326211) (lf 3326211))) (node (node (lf 156134677839884) (lf 810740295393411088) (lf 156134677839884) (lf 156134677839884)) (node (lf 12685058221) (lf 8265042160611307880494) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 1130512371275055172) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178809) (lf 882787996242837526) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335435) (lf 3277173) (lf 1098969576328790054) (lf 1335435)) (node (lf 11342766217) (lf 136354475016208) (lf 11342766217) (lf 11342766217)) (node (lf 48933166964745) (lf 1144050657008795702) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538450182190) (lf 891787499989942280) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9814001136676590682123) (lf 94568939257900) (lf 7382696016) (lf 9814001136676590682123)) (node (lf 31339638579237) (lf 9371729708147047514152) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 1135043459901522006) (lf 5839167571) (lf 5839167571)) (node (lf 9150697582724241866934) (lf 675618014800035854) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295408787) (lf 136353132675139) (lf 14295408787) (lf 14295408787)) (node (lf 1405158271937314856) (lf 918828887084367916) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1810635) (lf 137998642298900) (lf 1810635) (lf 1810635)) (node (lf 3490065) (lf 828743700665794580) (lf 3490065) (lf 3490065))) (node (node (lf 1335331) (lf 963864884028997648) (lf 1335331) (lf 1335331)) (node (lf 12819292319) (lf 9298167915131978907694) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 10402594896) (lf 1892515) (lf 1892515)) (node (lf 3195205) (lf 82470754779158) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 891813888269008952) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 1116987276191432734) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490503816) (lf 136353803845696) (lf 13490503816) (lf 13490503816)) (node (lf 68727329169461) (lf 639588120282644492) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552835723) (lf 1135002774548742190) (lf 135247849947240) (lf 112711552835723)) (node (lf 134702859493557) (lf 918826688061112360) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610133) (lf 85221278613512) (lf 64327403610133) (lf 64327403610133)) (node (lf 2072701) (lf 828740402667782158) (lf 2072701) (lf 2072701))) (node (node (lf 84023517546408279781031942) (lf 1144031966183538774) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 516147) (lf 1117009267363840044) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 1130511269615927332) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 81371108868116) (lf 3359007) (lf 3359007))) (node (node (lf 125905692598437) (lf 819754091852234768) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 136351521964084) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 138005084799080) (lf 16443547845) (lf 16443547845)) (node (lf 3539279) (lf 7231952429390097743908) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764917767) (lf 4496818192) (lf 891820485338775620) (lf 4764917767)) (node (lf 25841409253391) (lf 8265042151815214858270) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 9298113886230101524552) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 134705544077493) (lf 747674509863337996) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 783713206178758790) (lf 954863187500105782) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 9371864816135868874792) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1130512367516958732) (lf 1761367) (lf 1761367)) (node (lf 17114833121) (lf 78072305614862) (lf 17114833121) (lf 17114833121))) (node (node (lf 118209782145159) (lf 139654621323390) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056371) (lf 9371756733043346669614) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 137999850078246) (lf 6510338079) (lf 6510338079)) (node (lf 3457321) (lf 9002749780780306956310) (lf 3457321) (lf 3457321))) (node (node (lf 88859811120685952419553314) (lf 1135007169977434128) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125907571875973) (lf 1117015864970575924) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 6124958618387998687240) (lf 16577781927) (lf 16577781927)) (node (lf 3539291) (lf 90165859713060) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3178861) (lf 882796792335859750) (lf 548875)) (node (lf 31338833174537) (lf 136353132675088) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035937878814244998) (lf 1117004869988352054) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792233005) (lf 9002758780282980319240) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9740205152083120300038) (lf 900827138461597726) (lf 1098987168514834502) (lf 9740205152083120300038)) (node (lf 1466419) (lf 7822194198753371848744) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407022094) (lf 1144050658485190732) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 136905775440055) (lf 1098955282677825548) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10134659219) (lf 139646432968739) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 810742495222071340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 137998239645710) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 738671708655091732) (lf 3514795) (lf 3514795))) (node (node (lf 1279072875734794252) (lf 918826688060915728) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1564735) (lf 8265060175009817395246) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 138001863475268) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 891795194960723990) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3342711) (lf 91266713714726) (lf 872488965)) (node (lf 828755251310133384) (lf 139654620758032) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120437257) (lf 136352864206912) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986896947) (lf 74774173319176) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476787339) (lf 1008913530458210348) (lf 7382827088) (lf 11476787339)) (node (lf 64325255864357) (lf 7822230227550390878248) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 1144050659827368032) (lf 16309199059) (lf 16309199059)) (node (lf 136905775554745) (lf 6789140487533087719438) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14295670933) (lf 963886881576763476) (lf 14295670933) (lf 14295670933)) (node (lf 12416639145) (lf 136350985093164) (lf 12416639145) (lf 12416639145)) (node (lf 2056415) (lf 1130494776001740822) (lf 2056415) (lf 2056415)) (node (lf 3277077) (lf 828743702679060500) (lf 3277077) (lf 3277077))) (node (node (lf 417827) (lf 1144008871808172048) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 9372080992216517935150) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 16845209680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342661) (lf 1098960780235964438) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 101160975990840) (lf 11074183301)) (node (lf 59926403915789) (lf 9371729702649489375262) (lf 59926403915789) (lf 59926403915789)) (node (lf 876619) (lf 1135030259721961536) (lf 876619) (lf 876619)) (node (lf 139104664576213) (lf 666609717644263436) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 918828891447050372) (lf 900818886352863267) (lf 1108019656671527020) (lf 918828891447050372)) (node (lf 134702859460773) (lf 1134999473396121640) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 137997836812296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549821) (lf 882783598196326414) (lf 16980549821) (lf 16980549821))) (node (node (lf 10671546503) (lf 1135030262339436640) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751533025017898) (lf 9371909854331165917228) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 761933) (lf 137999715794980) (lf 761933) (lf 761933)) (node (lf 3522847) (lf 81371243151380) (lf 3522847) (lf 3522847))) (node (node (lf 125906229502117) (lf 954862082686615568) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 8265042163909842763828) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 135250333057132) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 828752498369429540) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208302727) (lf 112155286593552) (lf 107759387934788) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 8265096195010743402526) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120960038027460) (lf 9298122893429356281928) (lf 120960038027460) (lf 120960038027460)) (node (lf 9150688575524852891828) (lf 828739304498331660) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 95668115988614) (lf 1135007172595253302) (lf 95668115988614) (lf 95668115988614)) (node (lf 65424633258007) (lf 9371900844932887904296) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106488855) (lf 137998105378828) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980582625) (lf 1098956382189453326) (lf 16980582625) (lf 16980582625))) (node (node (lf 12416376981) (lf 756691601501437968) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150015983770) (lf 1116992774823395374) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1040479) (lf 1130537658029604902) (lf 1040479) (lf 1040479)) (node (lf 3375405) (lf 7305658333195195957270) (lf 3375405) (lf 3375405))) (node (node (lf 100617059377319) (lf 116553870213136) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172896167502018) (lf 1144050656874577972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621353597059760200) (lf 6124994647185017716744) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3473761) (lf 1098968476817162276) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 891803991053746214) (lf 1204357)) (node (lf 57728185999397) (lf 1008922871206674448) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453701) (lf 1117009268034928694) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429788191944442740780) (lf 828737105475076104) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 11342520453) (lf 136350045593630) (lf 108859033845830) (lf 11342520453)) (node (lf 92487031301390908245950482) (lf 9371720700947792756776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436416017) (lf 9298167936022699835476) (lf 5436416017) (lf 5436416017)) (node (lf 135805995245751) (lf 7305577264003856629774) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7748434236364146507923) (lf 954873083104755784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 1116991675177533484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054346977352) (lf 1130494775867523092) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3211529) (lf 7231871355800711905300) (lf 3211529) (lf 3211529))) (node (node (lf 10671546511) (lf 1134999473395925008) (lf 10671546511) (lf 10671546511)) (node (lf 8523358271) (lf 8265096203806836424750) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 1130538759554515012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375425) (lf 9002902903167637831702) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 882806687403638840) (lf 1409392645)) (node (lf 7181033515) (lf 6715371534432717832222) (lf 7181033515) (lf 7181033515)) (node (lf 57730333810761) (lf 1008918473160097856) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577880275) (lf 74774039298056) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 1144008874291871788) (lf 135247849947216) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 819747495453573160) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929188018558074372242) (lf 1130481580922486792) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 738668411193950222) (lf 2056315) (lf 2056315))) (node (node (lf 47830836371475) (lf 136353669611587) (lf 47830836371475) (lf 47830836371475)) (node (lf 136901614280873) (lf 7822320301741961707564) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056395) (lf 137998776270870) (lf 2056395) (lf 2056395)) (node (lf 3293463) (lf 882786897804951572) (lf 3293463) (lf 3293463))) (node (node (lf 1466531) (lf 900815587817930768) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 8264961099116549947444) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 10402725976) (lf 7047258181) (lf 7047258181)) (node (lf 3293511) (lf 6789149506826970382372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 16644333635) (lf 101162049798200) (lf 1105927)) (node (lf 11068532865973856010252) (lf 7379517371482252951582) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1053954476615417994) (lf 1144052852273938496) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104933028053) (lf 675616915288408076) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 17043571204107) (lf 954862087988478004) (lf 17043571204107) (lf 17043571204107)) (node (lf 9002857885867424759972) (lf 8265042157312772997160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 137997836992520) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544902529118) (lf 891790796914212878) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14429642887) (lf 1144037461594194016) (lf 14429642887) (lf 14429642887)) (node (lf 1548443) (lf 1135043457082949676) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 137999716040740) (lf 14832804045) (lf 14832804045)) (node (lf 3260709) (lf 1098959680724369428) (lf 3260709) (lf 3260709))) (node (node (lf 8412490009117514285188) (lf 1135006070465789968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 7822338320538517733428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 1130538762775740532) (lf 7047274535) (lf 7047274535)) (node (lf 3227993) (lf 882795692287361060) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13355835527) (lf 117653515821072) (lf 107759388000324) (lf 13355835527)) (node (lf 11745452199) (lf 1117010365935960094) (lf 11745452199) (lf 11745452199)) (node (lf 990904631520952460) (lf 9371954905720602493000) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826975260759) (lf 882782498684698636) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 44531361898505) (lf 112161125400640) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855654) (lf 9298167911833444024360) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 1130538755796418572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 6789077440436839301140) (lf 3162371) (lf 3162371))) (node (node (lf 1515669) (lf 900806791724777488) (lf 1515669) (lf 1515669)) (node (lf 532541) (lf 954858784151830574) (lf 532541) (lf 532541)) (node (lf 17114587351) (lf 138001057972280) (lf 17114587351) (lf 17114587351)) (node (lf 3359023) (lf 747680008763654166) (lf 3359023) (lf 3359023))) (node (node (lf 100617059360903) (lf 138546787123216) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 954863182198341686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621353597059530792) (lf 7305649318299359805448) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3162467) (lf 90167336173604) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 91265371340838) (lf 1204359)) (node (lf 11342766245) (lf 1008923970718318608) (lf 11342766245) (lf 11342766245)) (node (lf 48933703852103) (lf 1117015865104793654) (lf 48933703852103) (lf 48933703852103)) (node (lf 8523735143) (lf 882780299661443080) (lf 8523735143) (lf 8523735143))) (node (node (lf 1138699) (lf 954855490918711336) (lf 1107994367903989830) (lf 1138699)) (node (lf 12282388627) (lf 7822203205952626606120) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 9372081013107238862932) (lf 53331750395921) (lf 53331750395921)) (node (lf 135805189939383) (lf 666610817424326670) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3556941829) (lf 136352865214536) (lf 3556941829) (lf 3556941829)) (node (lf 31339772813353) (lf 7379517379178834346028) (lf 31339772813353) (lf 31339772813353)) (node (lf 680011) (lf 137998642053140) (lf 680011) (lf 680011)) (node (lf 3178765) (lf 747678908983590932) (lf 3178765) (lf 3178765))) (node (node (lf 14966579343) (lf 94562295316496) (lf 14966579343) (lf 14966579343)) (node (lf 4228243487) (lf 8265105211006091182126) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 138001997725766) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 82470754713622) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 882806689416904760) (lf 4630683653)) (node (lf 15772000427) (lf 9371702681051725103134) (lf 15772000427) (lf 15772000427)) (node (lf 99135164195684672269221896) (lf 136353669611584) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2007157) (lf 1107960283043561480) (lf 2007157) (lf 2007157))) (node (node (lf 5167521805) (lf 1008901980485435427) (lf 135247849914456) (lf 5167521805)) (node (lf 99517816152213) (lf 1116992774420742184) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158293) (lf 1130494775062216712) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072827) (lf 747675610448707598) (lf 2072827) (lf 2072827))) (node (node (lf 10256777031044682629126) (lf 1008923970718318627) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516157) (lf 8265060173910305767468) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 1130537656955863062) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 891794097059708948) (lf 3440925) (lf 3440925))) (node (node (lf 88255274378863047984037892) (lf 1008901980485435408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 900818886352961588) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 138005084799064) (lf 7315693605) (lf 7315693605)) (node (lf 3457357) (lf 747687704002871332) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764803079) (lf 98959536447504) (lf 1098979471933636664) (lf 4764803079)) (node (lf 11611185293) (lf 954849988058808350) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162629) (lf 9298077857433082495048) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905641074869) (lf 738667312084975628) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3154255887) (lf 136351522775092) (lf 3154255887) (lf 3154255887)) (node (lf 9002857885867424645268) (lf 7822338313941447966760) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364884) (lf 1130493675819008012) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 115457101795695841518534718) (lf 78072305549326) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 118209782145171) (lf 138555109113923) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564827) (lf 7527082325669036064814) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 1130511269750145062) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 7305649325995941199894) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 918834384642424848) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840344261) (lf 8265096207105371308084) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798663) (lf 630578720528236552) (lf 7986798663) (lf 7986798663)) (node (lf 3359067) (lf 891802892078989348) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7305658333200028598407) (lf 16643547152) (lf 107759388131396) (lf 7305658333200028598407)) (node (lf 12819226767) (lf 9298167906335885885470) (lf 12819226767) (lf 12819226767)) (node (lf 5436399631) (lf 8265096220299510841420) (lf 5436399631) (lf 5436399631)) (node (lf 69826975031351) (lf 891789699013197836) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1225023080250851340) (lf 117653516083264) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135802102669491) (lf 9372080988917983051816) (lf 135802102669491) (lf 135802102669491)) (node (lf 122609976533143) (lf 1130494775464869902) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227907) (lf 675621313871790100) (lf 3227907) (lf 3227907))) (node (node (lf 1302683) (lf 136350045290512) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 1135002771931004974) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 138001058218040) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391797) (lf 828744801788035094) (lf 3391797) (lf 3391797))) (node (node (lf 8486322024707362447522) (lf 963880277192015888) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5839052807) (lf 7527172402059630149686) (lf 5839052807) (lf 5839052807)) (node (lf 7315742795) (lf 738665112927502344) (lf 7315742795) (lf 7315742795)) (node (lf 3309923) (lf 1107975676206350372) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155655) (lf 3260777) (lf 828753597881057318) (lf 155655)) (node (lf 31338833174565) (lf 954875276826345488) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023044231) (lf 9371846809433940754486) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792478797) (lf 747672310840082440) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9740205138888510980100) (lf 810737553727979550) (lf 108858631127110) (lf 9740205138888510980100)) (node (lf 1433769) (lf 774711499179786280) (lf 1433769) (lf 1433769)) (node (lf 12322920488879407054918) (lf 9298167931624653324364) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 140204444672215) (lf 76973062422540) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 5570207763) (lf 16643547200) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418967) (lf 1116988376642601004) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 137998239596558) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3350935) (lf 7231862348601457147924) (lf 3350935) (lf 3350935))) (node (node (lf 156136825323532) (lf 819747494782369808) (lf 156136825323532) (lf 156136825323532)) (node (lf 16980091061) (lf 1117002670428192814) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401323098192) (lf 138001863278660) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211577) (lf 882787997316579350) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335443) (lf 3162487) (lf 91266445148198) (lf 1335443)) (node (lf 12416524453) (lf 1135030259721961488) (lf 12416524453) (lf 12416524453)) (node (lf 57729259986953) (lf 918844280247222336) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990771) (lf 74772696924168) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 900827139401121836) (lf 134148203937872) (lf 9597722763)) (node (lf 29140480991253) (lf 6715425583125804515368) (lf 29140480991253) (lf 29140480991253)) (node (lf 7718232147) (lf 1144050659156279382) (lf 7718232147) (lf 7718232147)) (node (lf 9372063017957162926262) (lf 675618015336906766) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 117110136283283) (lf 1144026463994478659) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107974313) (lf 954857684640202796) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056413) (lf 1130537656821645332) (lf 2056413) (lf 2056413)) (node (lf 3522833) (lf 828743701202665492) (lf 3522833) (lf 3522833))) (node (node (lf 303139) (lf 1008900880973791248) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 9371954891426951331886) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 16845045840) (lf 1990891) (lf 1990891)) (node (lf 3227973) (lf 1098960780235833366) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 891813888537444408) (lf 10000375941)) (node (lf 1417261) (lf 7822203200455068467230) (lf 1417261) (lf 1417261)) (node (lf 13490487432) (lf 1135024762163740736) (lf 13490487432) (lf 13490487432)) (node (lf 13724904574675183108148) (lf 6789068428839538032652) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 112711552835717) (lf 1144009973803499566) (lf 134148204118120) (lf 112711552835717)) (node (lf 101716973625493) (lf 954855485616947240) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 137997836746760) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020088513050675216444) (lf 828740403741523982) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10671546515) (lf 136354475565152) (lf 10671546515) (lf 10671546515)) (node (lf 516139) (lf 9371900847131911159852) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 891802896575283236) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 1098959680724140052) (lf 3408159) (lf 3408159))) (node (node (lf 99517145063557) (lf 98960341893136) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 1135006070465888308) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 138005219033192) (lf 16443547813) (lf 16443547813)) (node (lf 3244369) (lf 7305739405685070168100) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4765048839) (lf 109955994902544) (lf 891820485607211076) (lf 4765048839)) (node (lf 61026049810471) (lf 1117002669354450974) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 9371900862525073948744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298276040563618513108) (lf 7231952416195958210572) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 86871016292486) (lf 1008906378532012067) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424767508519) (lf 8265096200508301541416) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254355) (lf 137998105182220) (lf 65426915254355) (lf 65426915254355)) (node (lf 2089209) (lf 78072574050318) (lf 2089209) (lf 2089209))) (node (node (lf 7896026205551422750854) (lf 1144052854756982908) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1400987) (lf 819750793988456494) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 137999850209318) (lf 778327) (lf 778327)) (node (lf 3162411) (lf 9076536757075279380502) (lf 3162411) (lf 3162411))) (node (node (lf 88859811084653856798556166) (lf 1144014369366392848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 9298167918430513791028) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 6789041405042750504968) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 90166933454884) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 882796793409601574) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 1135019264605519888) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 9298077847537477845046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845590604) (lf 828737103596027912) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9740205152083120300036) (lf 954852741804097566) (lf 1107994367903793222) (lf 9740205152083120300036)) (node (lf 3691421747) (lf 8264916056523206393896) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 9372081008709192351820) (lf 6510223437) (lf 6510223437)) (node (lf 136905775308983) (lf 1098955282677858316) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14161191059) (lf 139648916504640) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 7379508371979579588652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 1130538755930636302) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 738671709728833556) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 954855485616750608) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 1117004869451481134) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 138001863508036) (lf 876645) (lf 876645)) (node (lf 3391803) (lf 891795195497594902) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 91266847932454) (lf 1409359877)) (node (lf 1400875) (lf 1144052852273938448) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 1135017065582231616) (lf 57730333745221) (lf 57730333745221)) (node (lf 111830139851395719213236274) (lf 1107960283043332104) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13624270987) (lf 136350985904172) (lf 134148204068944) (lf 13624270987)) (node (lf 64325255864341) (lf 8264952085320225423400) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 9372081019704308629600) (lf 14295916691) (lf 14295916691)) (node (lf 16712130745) (lf 7231862345302922264590) (lf 16712130745) (lf 16712130745))) (node (node (lf 117110136283269) (lf 1008922871206674467) (lf 117110136283269) (lf 117110136283269)) (node (lf 136901614297257) (lf 1135001672419377196) (lf 136901614297257) (lf 136901614297257)) (node (lf 1728715) (lf 1130504671606538262) (lf 1728715) (lf 1728715)) (node (lf 3162391) (lf 9002839851673342902292) (lf 3162391) (lf 3162391))) (node (node (lf 1351843) (lf 810743593928343568) (lf 1351843) (lf 1351843)) (node (lf 1144019320927797406) (lf 819754092523339828) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1876069) (lf 16845226064) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 1107967979624923158) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 101162049732664) (lf 13221666949)) (node (lf 11068316684945203691532) (lf 810734798640676894) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772262603) (lf 1144037459110920256) (lf 15772262603) (lf 15772262603)) (node (lf 139104664576181) (lf 666609717912698892) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112161729912970) (lf 900818892459933748) (lf 112161729912970) (lf 112161729912970)) (node (lf 134702859460757) (lf 1144006672785080360) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470319301) (lf 85221278810120) (lf 134704470319301) (lf 134704470319301)) (node (lf 1139548161054572732) (lf 882783599270068238) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12282224791) (lf 1135030259721961539) (lf 12282224791) (lf 12282224791)) (node (lf 1564861) (lf 1117015864433705004) (lf 1564861) (lf 1564861)) (node (lf 1024093) (lf 137999715860516) (lf 1024093) (lf 1024093)) (node (lf 3178789) (lf 1098959680724205588) (lf 3178789) (lf 3178789))) (node (node (lf 125906229436549) (lf 963869282075574288) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 1117002670830846004) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 138005219033196) (lf 7449944167) (lf 7449944167)) (node (lf 3359063) (lf 828752498637864996) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355786375) (lf 112161125400592) (lf 107759522152516) (lf 13355786375)) (node (lf 11142328842320922066958) (lf 1117009266424315934) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 990904631520952460) (lf 9371909869724328706120) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298262528114529304756) (lf 9076626823570268815372) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 783713206178758790) (lf 109962102112320) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65425170161703) (lf 8265105207707556298792) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426915254295) (lf 137998105411596) (lf 65426915254295) (lf 65426915254295)) (node (lf 2072801) (lf 1107963581578444814) (lf 2072801) (lf 2072801))) (node (node (lf 1237129) (lf 774706000279355408) (lf 1237129) (lf 1237129)) (node (lf 1548349) (lf 9371765740242601426990) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 1130538757541249062) (lf 778271) (lf 778271)) (node (lf 3391789) (lf 747680006884605974) (lf 3391789) (lf 3391789))) (node (node (lf 127005338443943) (lf 117653516058640) (lf 127005338443943) (lf 127005338443943)) (node (lf 7822338331541218279556) (lf 9372080995515052818484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621353597059760168) (lf 7305586267904576503816) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3490145) (lf 1107975676206120996) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 891803991590617126) (lf 1335429)) (node (lf 57727112224777) (lf 136353669611536) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964805) (lf 9298113876334496874550) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523735147) (lf 9076626821371245559816) (lf 8523735147) (lf 8523735147))) (node (node (lf 13490004101) (lf 1134996726899245086) (lf 1098987168514900038) (lf 13490004101)) (node (lf 12282405043) (lf 6641611585233067819048) (lf 12282405043) (lf 12282405043)) (node (lf 6510223377) (lf 9371954912317672259668) (lf 6510223377) (lf 6510223377)) (node (lf 140204310323415) (lf 666610815545278478) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1220629) (lf 954873085252239432) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 9297969755648862617644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 1130504671472320532) (lf 778333) (lf 778333)) (node (lf 3293449) (lf 7305658332095684329492) (lf 3293449) (lf 3293449))) (node (node (lf 12819095703) (lf 1144006672784883728) (lf 12819095703) (lf 12819095703)) (node (lf 4228309039) (lf 1117009267498057774) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 138001997496390) (lf 1892581) (lf 1892581)) (node (lf 3408193) (lf 82469278318614) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 882806687940509752) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 756691603112132638) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852041) (lf 136353132675136) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577880243) (lf 1098953083654569992) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957195) (lf 95668450885678) (lf 7248609368) (lf 1140957195)) (node (lf 93091568025198314593337364) (lf 7379517376979811090472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 1130484879457419272) (lf 1744981) (lf 1744981)) (node (lf 1024123) (lf 6789149494732342476814) (lf 1024123) (lf 1024123))) (node (node (lf 30238650327047) (lf 1135023665269669972) (lf 30238650327047) (lf 30238650327047)) (node (lf 16711622837) (lf 8265042159511796252716) (lf 16711622837) (lf 16711622837)) (node (lf 1663131) (lf 137998776336406) (lf 1663131) (lf 1663131)) (node (lf 3326231) (lf 882786898073387028) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 918829986595848208) (lf 1351717) (lf 1351717)) (node (lf 175926223028284) (lf 1116992775226048564) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 16845176920) (lf 7047258149) (lf 7047258149)) (node (lf 3342663) (lf 7231871364596804927524) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006706695) (lf 94560953065488) (lf 101162452451384) (lf 1006706695)) (node (lf 11611234469) (lf 1116992773749653534) (lf 11611234469) (lf 11611234469)) (node (lf 1679437) (lf 7822338331533634011208) (lf 1679437) (lf 1679437)) (node (lf 139104933028021) (lf 6789140486433576091660) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 17043571204103) (lf 963869287243235380) (lf 17043571204103) (lf 17043571204103)) (node (lf 9002857885867424759956) (lf 1117002670025539624) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 1130537656016338952) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884496544902529086) (lf 891790797451083790) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14429905047) (lf 1144037459110920259) (lf 14429905047) (lf 14429905047)) (node (lf 2056381) (lf 1144050656337707052) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 1130537657895387172) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 1107966880113328148) (lf 3309861) (lf 3309861))) (node (node (lf 8412526037914533249156) (lf 1144013269854748688) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 8265060178308352278580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 5460866824533992112136) (lf 7986864231) (lf 7986864231)) (node (lf 3277145) (lf 882795694166409252) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208417415) (lf 123156241842192) (lf 107759522218052) (lf 11208417415)) (node (lf 11745452175) (lf 9298122870339612098590) (lf 11745452175) (lf 11745452175)) (node (lf 120960037978252) (lf 1135043458961997896) (lf 120960037978252) (lf 120960037978252)) (node (lf 69826975260727) (lf 882782499758440460) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 44531361882121) (lf 116553870213155) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 9371954888128416448552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 1130484879860072462) (lf 135804116164807) (lf 135804116164807)) (node (lf 3187075) (lf 7231799298206673846292) (lf 3187075) (lf 3187075))) (node (node (lf 12416360585) (lf 918821190502694928) (lf 12416360585) (lf 12416360585)) (node (lf 8389140541) (lf 963865983540789294) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 138001058037816) (lf 14967038111) (lf 14967038111)) (node (lf 3408175) (lf 7231952421693516349462) (lf 3408175) (lf 3408175))) (node (node (lf 127005875364007) (lf 139646432968720) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 1008906378532094006) (lf 1630279) (lf 1630279)) (node (lf 1621353596925313064) (lf 738665111048454152) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3195235) (lf 1107975676206186532) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 91266445082662) (lf 1335431)) (node (lf 101716168335525) (lf 136353803845648) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 9298167919530025418806) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438291503) (lf 882780300735184904) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1006739467) (lf 963862685005709347) (lf 1107994367904022598) (lf 1006739467)) (node (lf 16308953267) (lf 8264925063722461151272) (lf 16308953267) (lf 16308953267)) (node (lf 53331750363153) (lf 1117015867252277334) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372063017957968363734) (lf 9002677718788222386190) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5704687637) (lf 1135017065582231619) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558569) (lf 8264961094718503436332) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765696389844770111562) (lf 137998642118676) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3244301) (lf 747678909252026388) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140077751713934) (lf 900814488306286608) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 1117010367009701934) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 138001997742150) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 1107967979624726550) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 9076680890955053170744) (lf 4630814725)) (node (lf 11745452171) (lf 7527046288075924013086) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 1135023662652096576) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727329415253) (lf 6789041407241773760524) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 42334217707533) (lf 1008901984982138926) (lf 7382859864) (lf 42334217707533)) (node (lf 134702322573477) (lf 9297978760649094119464) (lf 134702322573477) (lf 134702322573477)) (node (lf 51133264076821) (lf 1130504670667014152) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089211) (lf 9076545759876487626766) (lf 2089211) (lf 2089211))) (node (node (lf 10256777044239291965458) (lf 136353804476502) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 499763) (lf 1117004869317263404) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 1130538756467507222) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 9002902902068126203924) (lf 3473693) (lf 3473693))) (node (node (lf 88255274414891845003001860) (lf 136351119163408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 918833285130879028) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 138005219033176) (lf 7852564549) (lf 7852564549)) (node (lf 3359055) (lf 747687705076613156) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1543626759) (lf 98966985670672) (lf 1107986671322628152) (lf 1543626759)) (node (lf 12684992653) (lf 1008893184392560670) (lf 12684992653) (lf 12684992653)) (node (lf 44535388872717) (lf 9371864833728054919240) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664461525) (lf 9002749775282748817420) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3154370575) (lf 1135006073083625524) (lf 3154370575) (lf 3154370575)) (node (lf 1499191) (lf 8265060171711282511912) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 1130494775330652172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1148555360443547838) (lf 78072708202510) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 100615985488007) (lf 138555109695612) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056383) (lf 8264952088618760306734) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1130512369261789222) (lf 6510338135) (lf 6510338135)) (node (lf 3260711) (lf 738672807629848598) (lf 3260711) (lf 3260711))) (node (node (lf 30239321546759) (lf 954863182198259728) (lf 30239321546759) (lf 30239321546759)) (node (lf 112713432342661) (lf 1117009267900710964) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798631) (lf 630578721601978376) (lf 7986798631) (lf 7986798631)) (node (lf 3391835) (lf 891802893152731172) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 138549404860432) (lf 1098986069003403332) (lf 1122313)) (node (lf 96218744414351) (lf 9371954882630858309662) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747471) (lf 1117009269511323724) (lf 7449747471) (lf 7449747471)) (node (lf 65427854778423) (lf 76971720179724) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1225023080250851336) (lf 123151745286179) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101717107859607) (lf 6641611587432091074604) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1130504671069667342) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260675) (lf 675621314945531924) (lf 3260675) (lf 3260675))) (node (node (lf 1269907) (lf 1134993975837704208) (lf 1269907) (lf 1269907)) (node (lf 499757) (lf 1144009971319963694) (lf 499757) (lf 499757)) (node (lf 12986944728738600517712) (lf 1130537659237564472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424565) (lf 9002839852772854530070) (lf 3424565) (lf 3424565))) (node (node (lf 8486285992611741450374) (lf 1008916274136809488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 7822320307239519846454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 9002749773083725561864) (lf 7315742763) (lf 7315742763)) (node (lf 3342691) (lf 7231952430489609371686) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p30081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a48e7d1890be947360d4820d03ce472e8c5808aa393175403181e8a38f18c435686a488130f1c20451c58352041417281e90282470e3af91c190321cca16ec07508190b6616e835105b146fe3a58190a26f01ec89b51bd82a215dc28251bba3762f1c1c08b0ca3770ddc1b88373162d28c60d7804903a119c606d80dd146119ae338859b0cd546e635b854b017e408c3068253107a1dc640d8770a36f174c2f951b581ba079a8d9c5c903b146c62688538a35f029c06451ad8c6219a28d5c6310b8a19a28d4c3a30619469e2d58028a1eb09c435c90f4a02b174c2ea9014837b069c01b824d0379469605380e4a347029c06646a78d7e1af437946a38d46168435351a18362467e2f28202a33b03a411d80a704c1466e1e285510aa60fd2424c8490f0720bc3c151998d421a7c1858502a32f029c0654821906620828cac0a701cd464e0d9823b0051464617381e8a31f007c2d6518d877e019c1ff4825903220928c5d0f90e25462687c8800a30f1ebc418871287a700741e951858872107c6614d279afe0aac6935183808a0fca8c0c5ad0d8218d429c517f869a1e54422878ca2fb069c3d581c0a2f70e441d943d5877a0f52724c037007e39228bcc8310f5d45de1738ab6a2eb069c0de46338d8218ca8b9c3bd0b6a10ac1ea46338c6614e28b8c2ab0b6e00ec0df516f8b6a10bc2f9478586461d6c4188784a2db112c29f846481a305442bb819e819f033c00980d0a2d33e642c051618aaa0f6c237514f873a037c0c95025872245a232fc65f0c9a16b2811c3810c1a1b227cec3770a82157c7cdc5831f330edc7b7c7ef0fe21e7276fc6bd0aae19543674eb98b0213140c446fb809e0fba37cc00f0df61be2208c07908211d462c186db09a7210c3f44411878e13fc2f1841081db0eac36f40838b6e06f2040c1b104460bfc100400981da0164004805d01ee3e32004c0ed01ee0204041805900b6015c02a8f6f229e06c42f381ff043a3d7c7ce8f990b9e16dc00480010be6200c37d8751037a09347cd427d8622141414b84ab026103b607b805b00ba015c02a827d1daa03b480a44cf899e134c29c4e978af6068a076c19504f603b26b0c2bf0d651c1e34085910be50f4e01180e684fb3a5c07b80810106016c02b8eb902e205a478c83d304f913f62aa847284fb065480183c700aa1c1c20880e704fa165c2d285e30026008c811901f02ce45841878fbb052e075c14181d887a740740b8900302d23c6427283d3201613e427e84e5032a358c6b080550e0e039c8aa82770026009429c9023204a4084302901f078e458476f8fbb0c4e17242d6840107e545ae32e86b2a2d30ddc1db4e979d2e179c8b450e18eb21e1a76fc5cf001600242fd85b10b2a43842fa4e978bce06c407b80810106015c02a913f040209ec10e82231d863b7c76e8eb102d2458474b47018e021f5c2895169878e01540ab84108dbf1afc36f478990321e228b3c3c5035e01440145165895614e28b0c2ab001200042e785b722c1409625b84d30e760abc8125163a2be17ca39dc00700021cea395c8330e55205e41888169a1734346858538a2c317cc0df915f8eb2200a8aec5c900a20fc239dc1210e76144a8adc7d30eb320cc3a84707832a03aa13cc7070eb102ce0c080b284eb09e413a836c87a7130c05e83d2a2b3201c8abc8190fad455605780e6a2a70abc5ef440b878e102a8a7cea504f63dba8a5c3c7081943ce1e3914e8e8b452c3a247118e221d123e1d0f30f85454635f82030bca1b7a8a7c5e7081945362f282008f7f1efc8a5c8450fd14526092812b0051451e2aa84daa28b15842a184890e221efa8a1c3c7082145061e385e7082144fe0d885e704051c7e414871ea27b21143df472d90321cb2408c829102144ee31886668e771cec395513990661e9289bc5e7040144d640888290f4d1f3e42287cea267443c3f5470b8e161f0a3b7c8390edd1c4638887e90b0544c641b87ea8f571eac3f38756a25f156423a43d3801600041e9912d8a2644ae3d2873b90661f4a384c7090e760622894c5f3224f1e94419880290771dfc417883aa24b165c3505123a1ae20fa890c12f07d2138a88fc361050144760d981b506d9446e3ad88310f4544662288538a22f1af41c486cea1ff1adc87f511580d2026c00980e685ef0e3c17b51138e161c8c07e51118f2e443e41c873a8ecf44041d947258f3a03f4386c70d0e491bde37b8767046d1df641c877ca21b0f241e58538a217031c0e58260a213045c31e84dca20f0a5c11c510581b615bc875423984720e141b651038a9e0622880c8370f2d2da61c8838f16d10bde14782f6a1ff153c36350fd8b8a0fca87dc74f21f320c43ad40eb81d6006c07650f7909e1e7e1d9870f8e1e1e7a3fac6f70fea165287ad0f10db543ce40d884aa1e3212c3bcc81b0ef11dd64228774a1df12ac26e4837907220da876c06901cd43ae1c983b721d3064c873c79521cb21143a250e383261d2e42687f10e95210e4228842a1c3200441887f4a1bf0edc86ec843108a1e5286dc39121b30dd41db80bb0f3a062c86bc70d0e81435605d818b21a703f4390c73b10721c821ddc3bb167e02f44d443bb8176030450643b98ac2160a19ec3bb067a0ee2868c54306ea06222c3c565072606422c2c44f08d9145e2c385170b09433e30283670a71) (ReplayFast.packedGroup 6 0x48ec92887371faa1e4c3ed882d24b2144c3408fed096e189c2e282c50d9a19ba38bcfe71bee020410c8fc902e23d7c38b82fb9e163f9c6fb80810432482213ac1b1040207fc17d82748e2f3f9c6fb8fdb010208447dd871700e6485238bcdf7020a3f9c7ed8427077e02041088fbb036208647e482050e0e3fbc8ef84f30f662064399814105be485c0fd470783624892040cdf71fce483c040420389921fac0b6c8390f9502066fb816d1f76016c10187071e1648840b68fbb1fce17542fa8fe71bee02040b68fbb0baa06a42728801101220c43f3872f0eb61c5c0f3808b011a098c00191e5202a04f2383cdf702da3eec7f385d5239d05b60b68203010213947f28df7044649ba25ac3bd0b6a47ba180c0330115080e04084e51bee3f9c0b6830100aa016c02c80571f763d7c75881b10bce13fc13d8fef04060b7c0b187070f261c640468009234a396a180c30102d23f9c25a91f70b1a17da25acdf71fca3d7c04084e51002201c404883110321f9c39787d70e2e1454045857b000604f4181c18f03450c060b68df71fce0204785926d0e321e4c405817b09fe3fbc2e885f482db37dc7f3808109ca3f6c1df85d300ba0ffc3da87e710123fa2040c4b5060205b40408fef060212d47f28df71e160c0c7ed91c71f76016c6fb80811fde3c2c7f385d1239f492493651c784460bfa181c05d2402461c9364081860212d491784b506020c0c6fb8fe7239e3f6c2f18079238e02047f68fbb0b66175402d920ca39f017493a926c86033d7c25a91cf1f7637dc7f28059060248ca8e9d11107610c067f385d50e321c5c3c987e710161d842f991e90b663fbc1808feca39f3f9425a822324223f6c22284ed15a50c067f383011f76175438c87170f261f9c3db876123a60b7c8e385e31fb646c61df926a8603179418091c6896b473c0b48df723c63eec02d8fe70baa3c2c8d8926c822718cc29c81130969473e6fb8fc91fce3d7c02c91e31f7617548e7923ea3c7499c8f1410f821e14e28d8c7190f26202c8fb44d589aa46c28fbcfe71fd347ec7f451e39bee3f247ed805d23c63d7c8fb92759fce174c924c7190f26202c2fa51e39bee3f6c02e84451fca49242768fbb23c6485c5c147078ba21c1a939c1a904d2079a938c4c707af0ef41eb5247835207a291fc1a90baa48fa8f1c2631fce174c1df8df700ba0ffc3d788310e260234045800323ca478c80ad015031e036492351fd870e0db28cfc07703620c2c8cf50159fce47f480a4707901620b4383526f9fce10ec0d8913705fe0b7c9378f5f0f261c6439b91eaa4df20b44058fe705be0c047f785d10e0d0bfe0d882fea42306c489b83011fde13bc908526d805e022a8fbd1f7011549ae27683fea4d3016c93481b11f7549a602d80591f763d7c17fc2ff226d48962f29224a4cf01ec8a0523589f648d2206c3c7081949961e3807909fe103a931c063238949862aa84dc881b104c20647518ac61d4292fc2af0f09203e419880e8f0b08341738785011d03be01180eea4bb47148f8478d908a1e341a6525b820a130c01e8120a4b313142895257870a0b6a924c4ed077e49228f6c4f305d247b2924c20d0bc2492492ac2e52425494e0d8913689c71a3c18944df89be148c2715251820a130c0a08513249f1cdc3c987daa49b1a3c283524b878a0fca924d1ff07fd491e8d28eb0a48b166c34f524382821e8c920c8310e5d48fe17281e8811f06a4047523d8bf6184291dc105028147fe8ff87b4a47306548ca52378f4a20cc38a808a88d711ac2348538a46b13dc29c523382ea022c0178f0aa463098c074522f82da3c2a916c30506120db23fbc8330fee1652915c1b10401209e4188826a453029c0745227800605028c8c1a900b6023e2ef9190811b0234000808ea44b0c041005223877a00cc1eb522182da3d7a90fd10f0e8d4876120836ca43700cc8c152198352177c17881e8a42f09ec90acfeb090a3ac2909c1a90bc207a2908c33115e148061df85dd09d60ffa8dac04f02f5405602a91b51bee01bc035806d1fb63d7c7dd90152402108c7f25201a4023f941df84ed07fe1ed43f388090be146d68da8211010a3eec03d8fdb0ba60efc03b8f5f00aa3f9427683ff0f6a1f9c40485eca36b46d4907c43b1fc9479e8f38762a4170b94157878523a546d67f48055236a01ec03c8fbb1ebe17549058f0b241b00bc902520ba40e48260ba8fc8a40f175417291d3231247ea8dad2071fb6174c1df80551fca022c38c87170f261f9c3db876107fe46d42768f5ea36b015403b80711f763ac40d491b4a40f3f6c0178f0b1fca174c1df8055236e200441887af07fe13b40b48f5ea40b022c901c7190f26202c2f8425984be09641b65201841e05e47e451ff8fce1d828fec5b11fd147ee2d885f2a3f345e440051f7805e05a47855183877a16fc26083d68a130f1c21f91828a0f141c2948508a1e701ec87951f5895614128f9c6310b8a16b28f8c1731e1547be26183d6a3db477c8f0d1e1028143f61e290fca3d701640a08003011547a617891d2a3cf1e4c40585eea3cb00c40168e5aa3c70efc1ff813d23c347043d951df8bba13cc1ff51dda36e01748edc809011647663f38716862b178c037840e86270c4c1ac8314a3af01048d15171834e45c28eac667053619aa8e9c1a9239147460d482e7041e)) (q (ReplayFast.packedGroup 6 0x42d48f180cd044a08ac11490331ffa17540bb90830856475a0bbc177086a43020bbc5b70baa417c03485f110062004403875923921e247af909f1eae10fc80a90cd02d60ab419182e51f6503368f180a7008201a404d8413019a3ff42db817721060f1421f90c1213e174c2f8880122f247248d890331f6606c413d91c703f505de0668ffd00d2010404d841323c605dc8eb90330b9a0fca066c0690082026c20991e3014e097406681d50b2e0f741f9908302ee40ca8f1c0a70082478c7fe825d0191478e10a91d0a3bf10bc86051d7807e16dc2f8880322721d641ea917508ae091c8eb51dd8b6e17ca0bbc5d51d72200c400913921f2430425a8f5702ee05ac82f915d1f653f6e7ed8e90a3a305e482f51cf8baa08440f351cd80b60844936447788e2149423b51c98bc2019c87c923103cd3fde50f8a250a16285a7b3cf6709da3fda8e3c02902b203920a2c1fb01ca0b7c0c781449fb73f6c41c51b180ca46c28e2c4ed1eb146e62c087290fd546ce14b82d2a33317940ff4241848216b2054c0a904893f8e7f18f5ca24f449c2f6517388ba45ca8c4c3a706d945c68ab87b2a2db16c42f6515d80c61f2a8a8c76b0e71453e2a884daa29b44ac1e8513f8aa611b289bc5b503d1049e0938114a24316cc2f94839807220e288bc5bf07ad3fde2798ff69ecf3d842758f66a20f13b493150ff8f66470491d50d58aaa433e26d90238a5e11ba7f1c4ed09de3f8a3a6c74d0a3d17de1f883ef0b8a13722c6c5f70b1a17d280ac4d721f93fbe037840a9fdb124c4c84feb892621da7f4c6a50d3e0e947f3c579033d3f9622880b29a8f351c6a485389fb7449c75cc5b50be121168ff8fd49073117c8b948318e5a003a417c5e7081d20ae2a18eb88227443408948298bca466213ac22304e920762ea91d09037016c8e64819884e47723ffc37f21a91cbe2ea872e8f0b016c3c247fd841e481a3fdc38123711fe60d891508fe31b0c86747ef80e61d8a3f3c05b24bd1f961e291f28fc7019c92a4083834e020a3f0c6b720451f7e247916c8f43155489046cb8d6e1b2a0e0c1a7038106ee0d381ba837f069c0df43d1877a0f421ecc3bd07b10bde18d82f683d706a40f543ff877e0ffa0f3c1a903cd07960d481e48daf1ae436b46dd8d721b7236cc6b90db11b5635c86d48d8f1adc36346c98d6e1b2236dc6b90db512d621784b482171e84085474d8f421d323a1c7a10e851c9e3d087268ed31fc43b447938fe21fba14ac79305291bfe3c986fe8e0b1e4c38247198f261c62254c7e709511c0e3f387028fb31f9c3ec47b58fce1ed239ac7e70e691ef640d87bc8f73206c3dc476590361d92391c81b0e4518be417862e8eff20bc3bf472990721ca238dc8390e351eee41c87ba8ed721143b540a5908a02923c0c8450f011f7640c882a846f20a411b47c790521f1a37ac8310de918be40e862e8b2b1ffc2ca47c98ffa16523c8c7fb0b291e3e3fc85948a3f1f9428f477b8fc2147a3b5c7dd0a3d1da63f1851e8e531f7c28f44a98f9212a21a6c79106991c6e3c7834c852b1dec14a42378ed208da37fc76b046d042e394810a814b1c6c052400f8dfe003a37ec6fd001d1bd637a800e8e071c0c00747058e0a003a7eac06724250b761e382dc9f9306bc8d941bd8b7a06f2724c03b1c9103460be80d09f7715bc8a74f5f842a45c237dc3c50df504560bf81148c771b0431d4245836609120ffc1b103fd07f60d881fc88ab0f2422a41d9835e07620ebc1af03ad074e0d781d283ab06bc0ea41fb836207ea1f7c3c507dd0fd61e283f48c0b1b0c302440f878e103a150c1b5054107460d781d0833f05f40cf46cf8d7a1b3a785c38321fd0fc61e283f087db0f141f646cd80ee1b32758c5e324c9396e03d913e9bef0f148ae42018ab2445a040c08102de08026a6c14700511d8e112809a8eb710bc3ad41e98baa06a438b81e8862b0b041b642019ebe08040328fdb01020c5402f8eb1081b179c1f9c06d0362089413d81fe84030fcc040831500da08043b185e7081920ce21f914a862b0fcc18a480b80c606a491d91c323911e962f1914a862b02047af8fbb00c608047f385d51f921d8c10784131fca49741e3831501011d8e7f28f5f04020f1c0408fe71f921e947dd81a90baa083c17291c90ec61e4c3ed880b22de17cc7ea85af087e142425b8513062b139427783151fdd1e96040820100de179c8a58201010210fc7ea8fe70b6a02047f585cf1fca17b440188330f4a12d48f84d4b80de452a25ac03d096920b61d191068e831d041a687f10f211f5e3c987628f97083c91f4201810205cc10047af88a211ca399c01301d1080610083f382f20202162c57501d908067858fe71fb6174c7e48fe504023eec10787d70f9508067ed8fe71f923f942118f0b0ba60efc04081b100da1f5c7af810509da0b141ff8fef0f5e1ecc2f2883110321f443998513247612dc26284c305be3fb47ea82010b8a0f14022809907e51f5e0b780808f973d7c27691c48eb700f48b7912709691cde107920a8e5f083c0478717a31217ca366c1b106164532162c3bf23d902067f38df70102081410c8fc9058a01749348fda8c4f111c8a542fba49e0502162c2fb010208146fb8fe704323f241088fbb0e2e01ec3838fef1fca0bfc7af84ef087606c42f385d1226e0b7c6a58d4d04ea) (ReplayFast.packedGroup 6 0x3a420e9c2c903a54b06060818aa57f04b4199817aa57b143c50052b387960f1c2815211891e14fc060818b24224aca95dc5770d1e058c2824799871e0bcc1da87838f061e621efc3df088d05860ad8161005116162ac84ab07b64a7426c85850cbd4ae62b186b90a861ca295bc4ab09b54ad61689294a56714fc23352b18c9e19842d650f58462037487a52af8abe158c624466d8b42165c33650f5873e188c87a52ad8a864a62955c54325324aa68998580a54f125c2b092a58a864a64951d1330b054a8628b80fd253f1c9c3f9529d8802110294dc52f0a56141212ac1930e8a1602128c2550682094294cc37f0176062a94bc06d05013f066fe8ff904223f0294ac5c703b14a4e0f68312a50f1a6c9435291979e0c6c601528f8c4609c2946c3b32517437436c52898eea09aa0fec5e503f904562598114a50f055c1885285874215c436d523f822e48fa909c37f242619143a188410d95212642486dca5070774135528187361b62365c60d0a961b2a3f0c54b0fc10ade32282b688cf112c23341f583ea46a293fc7030f9149f631e8f0aa4f70e5436c5279864245ea93bc37d0c8a1b1a93ac321076549c62958472a4df1d9c363526b87664404364526989ba49962978472a4bf212436c525d825a137215bc37d056e1b1a92cc5c507e1495642186daa4a312bc08a47cd8e861f32927c1c305a949262558502a47f18f416b523383ba0bd2918c83f0f2615f2136c77904d948be2f18408a44b15b422587c29077188c36d42b790760ada3e1c6db0f86122a910c4ab09b1485e33e86d8a42b4844232521386f21514060811f031948463de873ea41f178c6a5520d8ce61b62905c5c703a5482622a8538a40b01340e84e03826619cc1884def80f2102a6f6d2051bde019c0328dec9bdf481470180631bdd481602c805b00ba3db28c3c05b084a1784045918707fd480e02181d4a307462c156905e8f5700fc8c587ab230547f63368667052e47f28ffc26305be13940b3c19501df01c40778166a16b42d404551f78baa016c8e79247051e0e5c38d877704e145060ca8166a22f131c88b51378baa45ba865c78d0eda094a862c02f086244da860c04903a9427e3ca83b683770aac0dd4ffd8b923ff2777c78906453a462e480511fb538f60ff882d24551cb602685c705a2075a2fac5c900a20fd217fc5d3084e00c42db8eee84eb00c4045421f8b4e16643364037806e4764404872d0be9015610f82fe806f1cb402a8e9104ea00dc71e909f216b0024046509f8e5a00dc71e80551d2200b413a808aa067089c16481d69ffb01449254fb3805a173c07b8eefa4060222396d0c5006e1cb471e4dcd8026115202ad0c5006e38f402a872d88764302081c72d037d015601b8e3d0206015c777805b2066015409ec27b2451040e86281031ffa16dc85a90cb0b9e09d401b92051c79040e85a8275006e38f40818eef00ae022c08191f71ddd040e02481af216a373484f83c7218a09d401b8e3d014e01d40148103232a063c8a0808b0e2643e492091ff09ca056c09e8fb2a28300dc71e805900b63ecc819815b228147fe03a80371c7a03a48a182630bce47fa8fbc0371c7a015c02490c521961c4c8ec90f9101247dc819920784d2473a85acdcd213e00dc71e90b500024314865847f1dde029c03a80e904c617d440090f9239e09ec81945f5a19643142e782750be947fe8e79032a3ef432c86285cf04ea097410e81d50b5e17ca8f9c25d235d37366e690b4a02b013c80a518b855a462a8f7c5c307a9462e2e081bea1c304b416b50cd889e1812841c2970621417e87083228e5b1cb40904f5785ca2ada6e7c5db00b603d413480892316079a6e6c47b219509d686591ef218a00ac0088013006e38f4108821720663ff4028804d0092420c7ab8e9104ea427c2428eef04f603a213ac5b5006e38f421982171ffa086482f8211206608146e78dcd23e6179c777827500ae03c412d82c3010e074c38a85c7227249c486651efa19600dc71e82051b9e37348f7909f218a084410c82172066417c7fe807b0bce09d412d82c303a147ce03a8205006e38f4108903304f647c62f381fea3df11ec85a425784ae0db2894d12907a947b62e381d6a2bf00fc20c81bf22be46da8f2c29707460c428f1c5210a09477e2cb914aa3af04b487751d18296045213cc03f0b8644dc15587ad04f206fa89bc4c307ad441e276841d07fd3f6e91581ff03ae20b40ea489f8b92075a3e5c5c903a900de86580371dde11fc85a47b184ba07523aad1b109da1c0638087b2828b200c2f840cd8086074201bd1d1006e08140348dcf1b9a03347fe8043218a083c81983f304f6165c0fd81d503ae0a5c12d825706da0e9407540cd842a431201bd0c5006e420c8ef80371fb6420a01bc145013201140a282291ffa43140668e91006e16dc115905f044a40cc3aa8f57202a05ac8668fb3055a018c0df90fb0f951d560a2822b20be43141148ffd0b6e44dc7af8759100617ba396c72d0ea90516862816f226e43040b98f570eb6420c0348045013610fc84f83bf0826033474880351f66141c08291b100ca13b488387b10f66227c81986f9238209ec04e81449fb73f6c86251078bc205e40b7817320be3ecc8838f569fb73f6c89bc5cd0baa0fcc8194fdb819a3f6c85a417785ca44da066c041014e))) (q (q (ReplayFast.packedGroup 6 0xa4c07c8253049e176c0f0861b08f2182c01880a524fd4ece06c839d26ad4ebe982814f275e07fa9cac257270e25629aed1231e15095e12b935d12b24ecc99ad335272a068a9e0c7710e7d4e5637393c1270a0ddc9ca83b6a7831b9c14493c127872bcc18f8c1ca7834c34339938506ee0edc3cb87950f020e145d1923f051a2bcc9198c1c918300448ce48ad915a16b411888c0a77f0e140e68260a66b4cd40d152898722409411892890f294cd614b9305074e053c18886991fce01cc0ff82890dce2e8c99a8b4ea76f199c16b5135a26a18429d9d3b727660a149a0cb4f06ee4d0460e53b792b2095c9db935ca77b44441db536b8aaa4daa9dbd3b70345427e872909ea7771e5c19e53b987b611da9dbc297260a053c13d8fe6a76b1f2c26f53b38dce25629d8c099026605ea3fcd19f0ff24ebe0398fe6a75b0d841a9836704814eae1b0835305a94ea60708028a74f05a416b53a5853618ea9d1c38f076d22b645588ad0b594e86364939fa69a2102162c68705894e7614c802884af256412b9386a73715541ed934509b1119e2a5860d017e1f8441e87bd08cd4b061c0854b0c1a1b2441f90d7258111be05780a708dd4e6631e82daa6cb1a649b2470d8e1a1e7212bc95926ba095c9cc4245889e1144122539986321b9c9cbd3950679090688e824106d94e563cb910f27274cf45a7539181ba2daa9c2c39127094e3e03a84428e0f01cc383538d80e648aa9c5d35b151d4e26888833ca70f1b9c6255385871e2daa9c1c1711fcd4e0614d836ca6ff0f141e38440a6fb03640c94c7da60231f29bdc59b0b2e1a929bcd33105b51d4e408875284af068c14283850d7e05f42bc83ad04ae05c49bbd2e7033d4dd61b6911d047a16b2941cba315e630741c89282a6e71e5c8879302a5cf467497380692339095e1c282b904ad18d631a85aca6e301a47f3536f888e11040379142a6db01b40fd536b87b611b29b4c0ad04894d9e06d856f03254cd699a9024a6cb1a4c2d653638ad64d3a233c49108cd4d8631e86b2a6bf08f4866535d92b21b9c5f24767871e1d9a9add33506794d6605a9302a6af15ac0c95355876a4d4e3cb9351a21e4c029a7c0db21d525664ac8be88ff70ddc3f087fb10820d1c9a6c70f076d4d2e1d2836c92b32564656534986320cf23d8c0490f614d1e09d856b03214d16297846ca6870f6c994c12d09bd25666578337189e0ddc994828916a625646109341871e0edc99ac797221e4cf2994cc4f066e2bdc99486b30ce62564610838f261e0c7c3ca87970f02443c99a933f96a64cf62a79298a66b0e1491f828d05ea07741428ba692b34ca4359837712b2255414b854f266a2d4c05d92990e7e443c3a187710f2e21041db87e1068e322412781b705aa4ce41a990cd0d194cd614b8377070a48fc16a8797039a0edc99a839302fa29fa994c3772652210438783b7071a0e4c1c78a7f18421aac99dc297029e0c4299cc3dd0b954cde1ed84dea66b0e144ac8955052e1a3491f86c30f2e20b48128ba6a66716b434681f7061d4cc61b08260a65f0af4130532d8c7e1fda995c11722054ca631e865d26521b1a346c6850d1a16b2994c547192d3ece21c8fb2a64f014406447518d721d4297fc43b25fd3a461108e908be317542f8521186fe4842964c05b25914b3621292cca2bf170c8af53258b9e45b2943c5b3234d493e1d39286a1eb15b487a5137841e44da903c385249d473621d91cc837700ec0dd510780ca441a17fc21705fd1aee02d920689530f0c254462f8d7618ba14ac1ad05291bfe0d586fe8def06ac37b4237835608da991c37f25814c7e2b8931ea42f0e6c90b530387064c0a09ec0730279074e2e381d2a3df00fc8f752778a8e49da90dc4312435445e01e91168d970e0436552eb878e4baa3e5c0510f9520be03d882e9f9301447e452c18a9a4b02990c54d076a4444960531f87421b6291fc3830a9e443c41b8189247e3c2a98ec387025a198c16b531b83da46a290bc569242d4c661b983b0a62f152494c53158ae24394421819105d21b62980c54d26014c4e2b18580a623197426e4ceb8abe150c2c04ce999d633a429c530f863e0cf2986c579075a1b7a418c09f006a20c2985c58109a7134c36c53098896151428f53078a4214a492ec65d24b94c160a783a506194c0e2a7818aa60302f40c54fe7875a3f9a1a6c38f04620ec41a682e104d51d8e0368762903300cc2da8818a39f016c8e752ff8b6a449c90d4e9180da179474852fda3b220242c652fb8022452a0e9c22703a51c5e38b81e6a5f30b940f452f782de14128bac03f0b8645d28c7c021231d4bd62428d46a5e71a6c18b52f180be48ea977c441013540ce1fb84428b83171c81941038b820ac408152ed8082026a975c17f030206c403d8028a5d3012c23652e780ea1112163d03303ae0b1c26e52e58ae2064a2f8c5b1042217c2971c54f07061b228f8c07b23e149ae2a7926aa5c31c1c28252df82fa068a418c83102414b762f09262a5b70cc496cc1570d1e0c4296bc9f90182267a96ac98d01822602969c15702f54ad602692b4a5a303044cc42ff80ba0bfa85ac02d21694b3e02e83fea34f17442f945a982fe06042d491a6a59b0174965c21301154b26106808aa58f118c21983d484ab159412a52c587260ed2380c4eb0e024802961c5e700f6) (ReplayFast.packedGroup 6 0xe5457981dd0c4609ca0e4c1c906ea0d041ca9331274607243a4865706ea0d041ca93bd16a20cdc9809317190e325432e84df05b21e841f3828703a94e8e1a081c90cae0e543a493f317494d4632e932b825a0b623a4c285070a195c19b81c912a225343a4829726554cc69de93f08e9307243a48c1e96870e1499882d28e9307245d28657066e0dd41a08395076e1e543cb879b21ca210c887876526fa485c9f8930114fa32849ed8c8702a205ec03f87490cba1aac64a91bd0a0e4a6c2a485230a124f8c23a474985b20a240db8af5267e0c7c10d4657839232aa1a0d35127ea0d043708b5306e60e1c32b833701761d243cb93a318420a5c16b82d5168606dc39f8771049e0d1c1db53a38cae1b845a987490f2e4c761b993a28e930e1c88793d50d9d0d061429351066e07249fb82970682195c1c3931d05ae045c3708ba7192e0dd41c88549277a06221a0ccaf174a0e9c927868907223284188830f029e076c53e80d927661d2487287790f2a09ac1a083b6a7ef4e149a893f50cae0e1c9fb8ba727f22d4c9fdd0db0a761b3a9fcc3750cae08049f58c88a7ef4fd43709350a7eb4d440e486e7195d4fce5a8823101760dd419b83b721b61e5c2a4910f0ede32545a1824f0cba2cda9f8c117025a06242a48c94a7df4ef498b427f874605f40a7930506da09fc7f353ed86ea0e449f5d3bd2601487e90f9300a1d715ac87553e9a43e4d9a9f2c5e5261931f688793d5070e31f433186ce9687045c0968189030a152405d8b42a7c702d40c553d58ab2155c63e47f98ff24c329a9d35306794f361ad8260a72f193c330918ea72707b4982518f834605f40a79305074a0db418885e5047a463c0ff532186ea4c829acc12905a531f61ba8c7d26024c5c59e5351839232b43718caaa6830dd4980533f95ea07745d2528396d620ee2b6883aa41b4c0464241c983920cdc9068319272d483614286c503920cdc37981a3075a05f41948333066e05c47f380d30d7e0e141bb8319270a0ec43cb910f241a0db411787950eea4a0a906c38506c20ae49ac82609c0743945a4c39326cd2c7e1bb9104907b055420185068d9720f43654a438f2a43949b3425782660c320e4cb4903920ddc12b8395163e0a5c1db83a30f2a1e5c8728843221e48345218571263e380c0c8520d8f2a210c1d1814f2419408e2919022963f095c1ca8b4906ee0edc3cb883724fa0e541bb83b70f2a210c2b686d90ce61acc9a042578392095c58f829703da4c140d14b1f96920ddc9a88c21163e4cfa9c5c12d05324f4a9a8cb490dce4d0259bc1b705b12c7e1c793bc84af1b14151825716922c7c59b8c7515ee4cfc5a980850e7e02ec391849502012cde1bb86e7166e4e4c8878797076e0e4c53d4b37829e3f9c0698b3718e202149c9873f0e46125407f4b37951e4d4456a4b1f963e2bdc610933f22224c3a58fc3770dce4f0c19e938b0f2e443c59b8b1f092a02141c7831f279a383c06993cb82de3f9c0d15335836a4e72995d3df27c6068a577c39515dd4836188856d24194a262319034a4e314849384b49850a07224acd2df1059072699a895926560ddc9e58395076e1e5c88793d5072a0ddc1db879521ca4df43cb910f14860ddc1ca83b70f2a210c14b83a5260a053c0ed81b1062219cc2f286d90aba15a40cf80d300e64a240ff8b490d2a07229e5cba7204a1e5c887933ea6574cd41bb932b174e0e549e5532ba65625629f1c17d074a053c188868d27c31b0c11e836ca7bf0e140e6865b05a94cae1c88385052e4f7a4acc959270a0ddc1db8797221e4f549c2895906ee0edc3cb910f0f2a439499a933f2656290c9bec57126f94cae9f08959270a0ddc1db8797221e2c7c99a933f26560ddc1db8797106e49f43ca8843242e443c16c933d16920544114817aa7c3256414553cd863e02141d893918e1a03fa577c83510824c543cf4959834625645774d4d829a3532577d38506ee4f2a4acd0250f2e443c1bb932b204a1e5c41b93cd01a60e1499a828912b249f416b82d906b206dc0689391204a1e6c3b28797221e1e54421921715de4c0c18f81dd01e2086a4acd0250f361d943cb88370d8a0a8c4ac93e51e1606dc31e82d8a79b4e141bb93cd27970edc2a78385048e1e5c9e5910f106e4c0c9808f0b0d9202842dc8814a79b0ddc8128797221e4cac812879b0eca1c8c3cb88370f2a210c1c2933527c20a2493e829105ae0b641ac81b727ca4fa49e6921715de07749f153e981a205440bd93e780d2026a9f1cc6915de0c7c9f153e5984231d457b831f03ba4f8e042821aa7c340943cb88370f2a210c9c293350d8a0a8c12b93e124fa1acc33986230dad4f8636286f2a7bf0ddc9ecd3d9076d4f769de9102a7b7073432d82d8a6a3153c456c4950ffd07261bb8391251240943ca87970a9e1dd48878837247e4d4413581890d8e0d4c59e81170c7a433416c81c911594f6691f8796a7af444c3a44a43a67a290a9ead33d16092c7e99e8b1ea7a7051c92853d1892a0fe42444b37a67a2cda9e7c3b121cf439c0c848158bfe1bfc40a8610a79b300424a80ff010a0a2455d53cb8f2e1e5435b923f27930a343c653c7873a064a9e2c54f07064d740c453a981c64ea2148c1cb02520b62052c0dd072e08c41c086b70a9e02ec3ff933d0e721cfc3ba878d0e461dc413582710522)) (q (ReplayFast.packedGroup 6 0xac4789489f80a2227aa0ad10f106e440c1578f0aa8270ddc9cad39507614e4e9c98bb506422fda9c9c31d063e2f0a32cc6590b594da660e8cad0cfa327a761d3690f29383e7348e0f01e23b0a0e4c333272502960e480a50dd6312aa08c2d7009a0b529acc1c726b14c561cd93150e714fee2b883a103214c6e1c386630aae1b3a3b1c0410ec54b961d092e4a4fb0fa40979146a41b155423a852f09c13ade0228476832f500c02182d282bf104c8f740a5a41a3adc0d186b7014a49f41d18297032e0cac14a815f0392053c9828b2b18864c6c18881f704f6159c99e854f159219cc3449143033e1ce43a18c4f27f64c1c4218c3b0daa1294241851ea81f1004222540d871e0ec293ec1c918960724626819716564cf439c87431086210419b8bf70dce313c1cd856d0db249f4a05c6730d651a962d3859f0d49502625581f587b6451a0afc15f03e9501e0e782d888cf119c61a54058bca1a9287bd0f70db5438e94283a10ae2438aa01c2d304d60752a00c06923294fee05d91bf00fe02142228c2aa43b1b0c90e53f3895615541ed84d882b3057c0ac8028a7270a5c9c9538787324d9a176c39b0ae24c7c1768190a7031b049c0534b808e012416c51658aaa4592052c0a503924e1a860c4b30a711db686e854b86e60eda14ac3a50a9509c613590c105a509ae16985c705ad094e14a859484a30a5c9a54245817e183412841b7848a0db2052c0a504a609ac1c386e304e20dfc05d82310eda06dc146829727e64fec3c686b9189d4fbe2ac86cea6d3210c98f4b3782c64e8a052c1c9014922b61ca83b683c7078c0f0927e8edb0dfc39c876d030a22b412741b786fe0b5416b81b7022e2cda41dc39f10752cde9b48184915b045c59b434d8aee067a052c253032e31345bc8b2b0d6e0e0499e80bb04621ce439f8771049e06dc16c834d05aa0d3c625933d0e721dd4118890311fe05a4052928f17ee313c3448310869b0a3414b878d072e2fda129c8ad0dc6094a135c1c916f1094e4568663032e09ac13880bb06fe198c15181c9189e30ec98b80dd04a509c60cb81c9165509ae5bc8b05174e2e541ba839527dd094e1cf86b904621ce439f910f21ae1dd43c687230ee21e5c138826b035a03e4129824f0c3e186402d82090b7a00c40df874f21f2491c149834d12061fd29cad1011e1522b60cb82a3039231345bc8b2b0a9e4cf439c877528024e5461580dd115950065958b7927ff08c4947c39f01ba4a3a9fec45d23dd4fe62aa846ca7ef15dc0b1819ea7eb178c35053f3872e0e7c61053c1a1ae21329aed35d26794da69e0824e9c1302ec8df4e01a6d20db26f8ce011be2085470453f187324fa29f1c52109b54f56298852709b5379e07b8de6a78712449d9c0dd01f9481e39081008f8715b43e150f18ea60702402c8111009054e0a981f4832f065c3758eb78392312a3bcc0bd030d065e3bc81970752068a53dc3832601065e3bc8197075a068a0cbc1c9270e1de41ac920d070a065c0e1920705a61b5e36b8743108249f20cbc1c916f2065c0ed8c4f0ef248340d183a517ee4db453d46d7822e0ebe1c19102832f065c19981c90ef2065c1d783a517ee2de41c68ac903ba43c462743af86520eba0cbc2890392313c5bc8779071a2b240d183a50336065c5fb81dd01ba1b5c750ceb705d23a829d2c4b10d06192c9d253af846e1bf23bcc2850ef14e8e14b830ca6e301ac9b8495987062562941c0b525054e6641a8843242d4e5e33382d48ef307243bc9387866e312a9bbcde31bce08546f440738bca01cc0ff40e580d2026c00980e4a37f4c0c39080f8827715ac1d09217027646fa15ec2bd06d94cfe3c08738a66305bc1884779834607245bc82890ef20a5c0a793050622076c33985e5275e313c1cf86d694f70e0c1cb8a7b0dae1ddc33e910f1886440c0a8811702f51de60e4828916f21de499846d78c461b5a998c1c9189e2fdc1cb8ac903ba43c653d90f110754a0e86b93028ef307249c346d78dae212c3bc8a7aa4d31c8c07f520d839231328d0c06d2331463e036922aa2f7104c2f94e3d80da468263ec4c50d8d08e61d4823894f7188c53d454b8d1e058c18841fd876e1e54421883a83f7152c23086c880ef07f472d81fb00ee141a53dc0dd04e525668818f0b022e4e62460c55524d11fe62bc83ad0ff11b7e99f8c1e8c270ddc36343418d361b7a0e4c613068207244608375072a0edc63e879691830dd41c383950ab21b3c3758663076e1e5c88788c125322d3a32bc22102f5184e0e486eb0c26195c18c833d0f2e443c1ba920c8caf072430983870ab2080416486630cc20a1418c833d0f2e443c1ba8657016a23040c546578cae068a460c5491925195e239852b08ee09841ad81710cae492c460819e8caf0984239835b0a564dda30ac7090f2d184e14282890682072430a8657052e0e1c35e89590c2605f40a79305074a0c440d8836d0bca08f471e802100e64ac40cf85210d9d25660e486150cae0a5c1c386bd272e080232bc289278604b408b833d0f2e443c1ba8c930a92062230ac1c90d7a195c4ac81c9070e195c14b82d303860b5c330864f0d7a463a309c3951746321453d8375243e4df22c7c6150b1e184a32bc2850512195a3d0d11122f51d261ba93548caf0d049e1833d0f2a210c1ca928317460cf406e87950eea) (ReplayFast.packedGroup 6 0x16b2a94c5b9098211741e855278ba617546af55259b36363420d8cd0aa4743ec8ba552180da010c110809aaa3f1714a7d551d8b6a10648db551b8baa17caa8cc5fb049a184238bc5d50e2d545e5e781b9167154561c985651f35544e3cb879d2a23443c41b879310563c2a1ecc5c307b1543e1b1835d061903bea4b80eeaa1b0ab4a85c4c51559542612e87caa31b17848c6511ba23607aa9eec117072a0ddc9ee5507a77a4342a82c50b19d54a2e1ca8569251652e2a81d10f075d521e2b1948724f554060408e2704264132a7fc57324914bb6a7492eca29b453428954d78ac6535a8bec55509b10f668be83d8a9fb20bc3479252a9f715448775379870a070c9bc54f98ac60ddc1ca85830fd21fac3f98843106e1c3c93d86c7076a19cc31e83190d65438614b832921c14a361ca928c9d8f0dec0c44ead9d8e3ab2a7bc70f06791de62a68778a59b00c49664c9186ea32429e9c12527a547de10891f6a38f01c48e3412787c6049c01454f587362d9aa76c37529d949562b192550b0104ee5678ab5027628da5b7c39507220e3c5b74e1d9c3a10ac71854f385aa53c680a82d287030e0436354ef86fe062aa64c15724994ed6096865d276a4d42648c37f299131966488c6d0a163192648c50d0a1e3242496c92d1232142c48b5351866e4d42496c50d0a1e24b2a76d1d30315474609191d084ab17141fa40d981b20952a75c7e113394f1e06c93c684d70a5c13554e98036004406454e78bce16b2a72c6cd0a01538e10b8209203d090e1218604a9c32b6c2878aeca91f523c1f754dfa97652f2a6ec3751f3552f670e94bd1c61536e297852509b953661c386cea90f521c42654d789a6160a92ad2550fd153562b1927aa9a730c42878c40a9a30d641a782d4a99f016c40e54cd8ac60e547cd54cb872a1d42a64c383165d049e2578126a98f10cc83454c5a7021a82128c17d04a1530e2a187fea9833ff412e8476a97f0dd40c554bba97641cc20d9090a97b106471154bb884e10cc83154b986ee22b2a5bcffd08ed474625991d0a96b435c99154b382ae4e8aa58c49f093a316aa4ac219214151eea4a947b131552be6fb83ed0df6171416c42998532280292fc04f05b10be692f82f8a95b30e405e89f6a9570e549cf54a99ef641641789004a91f0144a474ca7994e142c64d530b8ac64c2aa53c55908d9529635882da8533126450641278532049a8e8c29923a1528e1c983b6a94301141f8549f8a8214fc507549d893a309a9bac38526e94a269449050a93730dc9918b2ca933421485084271c4d295e5308a57147146260378043013537ee1c990e89be71afc14b91889be337ec7098df30416085c6f84e139bf608641078df09be737cc1088fb49bf737ec7098207042637c2709d0070412384a6fdcfcd1f7e08346fd5497832a05eaa4ac49f09322632a49d493292a082c10b8e06a92b37e41088fbca9273fc47188209204d52462e28666a91f0e14025804f26f13ece02c8fb2a8ef51dc622548d82a2140aa45c37306ee22c2a44c49f18b94e7688e939d06d9521e3c98582a203440419e52bda57a285aa42c5650b05520e2d085970ccd4e5e0d781b5272d5206038806902f551fe31e939f86ee4e7c30953978b5616749cb547d987a143c6164a57863e295a17ac38f05e909561ce82549703127c24e8b80a8f712745685233872e48caa3cc5410a7e14f464054778a1630f29dbc2d70c6209ae13593b6a8eb0dcc1bb89aaa7234e4419e46598abe13d2324c6490cb151ce1ca839314fd4e4e0be9393033d50c62e38668a72704441b64307a7262aec557831b159104461838110a847004ca184635a21a18d429c53778642312a763d3770432508a756cead1d8e085c9bb4111822251c631b82a0891715b406e848aa8df06e4564546d8aae1362a35c65d21c151a60b891f4a8cf0e549f551c3a38607aaa32c20b1c514df61cf937c9463482c5188fc9240a4832a31c37106e62c4aa30c3770d9146062f19180a8bf08c41bc871a8917188c245545d86ea4412a2dc28f071e50343c182f4a43f487c9b341ed83da0cb4982541da82a1d1a881d41d220547f62e291fc803b008c00e80e8a8b31a1c8fa53f1a7e24c02a2bd1ab09b9515634d91f48c7318e425982a0856b0a3c15a50f7872a43da424c39b10920be23ccc28f06361e62a29d4470db5514601180150195513e1ba83b682872034920813f8286001c09f53eb86ea4faaa26c65504014a3e8818f0b022e4a3aa25c37503f95126887941aa247506c8919276a88f0e0c423884f0f3f50543cf448b8896124424554458082032aa21c8350e720dec88182a91e15510633e82f6a87f15dc8fa543d871e0e54610543b813205ea392c725067950e6125878c903710942f0881aa86f053c7f354358c621a821a0c3a7068150ce020817aa863004407453f7874a4fdaa17c6310cda1a82153c2a7049d4a3e31e90ee8eef1ddc947542d86363082a0ac38328294c661c89318a85712bc25682a0854b0d2c152824ea853046408e87048d131a24986542787424d9a139c173088d09be139834704dd5096347815709c647c4283542384263ad28b0c1f50a5e4582a10c04302f5507e2ff93aea83b0ac4785541b86f6152408f8188856f153c08f82b6a83315dc0a884ab0ce614129a3c399268d505e2cb86689e27)))) (q (q (q (ReplayFast.packedGroup 6 0x200487c808f248e336416f952c83cf08a40f3410b8452081408581e7a26e3332085c5b50832019c39783bd0baa06a409986b510062004404913921f245e40f3924707fe098c170856719aa1214240861b196a1fdc03892292392129c659809d00721c0c1eb83d50a8a4c243bd810b222e18ba0e3c08d02ee08140e38819084e35742c6842700ba174c40090f922f2079c92383ff04c60b7c2728d91090a059c68041c7811a1f740bb8205035e071c6ae805b03d2207421d8d8a83d3361436086bf1b2a349427f85e31d6216bc354841305be07a20e3c7dd02ee08142da8433038e33f41809139100617cca8d9527082235ba180c2050fba071c21985b506024764404951b0ebd0c0610287dd038e0c043af4cfd886616d42e885f31006200489c90f923221d7e6b6921b1ac9071e21985b50066081436086bd0b8e34fc2e885f310062004404913921f2476491183d5232212dc22b866f038e070c6b4875f0116337c02b91a319f934fe2e384330b6a1b0c29a86c106d614b429381af1a7e0f1c2d691810b9a17cc40491d91afd375625b82d10cdd34fe21985b50066357ca8d880923b234fc6cc4d7f9ade0c0602d83009a4b1b0c29a836b0a5a149c6ca8d85078e4602687c5b10b66372a046c08d1a1e34941448fc907ee08a42228d75825a3ff2692c42700ba08146ba802f1a3a11ec6924d75a5fa022a687c08d045205dc65e8067045254ac2e68205199a108c66a84850b1a32d440090f922f23f540f391ff07fd02362e483c504521f74361853506d614b429381af011a32f4661918119b20b9ca9585cd045208141448fc919a60a8caa08eef100d02360468d9d011a1f742e483c50d8614d41b5852d0a4e06bc8c08ce59ad200dc6dc805b08762072046c2050fba05dc672952b0a5a17240d783c50a4e1b0c29a836b230201e42d885cd1a1e35d42f78d65101210ec8ec90b5011a337c6b180f5247233f2687c5b12a5617346b78dd31b7e016c21d91fb0e2e202413491d91a1e42d46ea8cf499cb08146af8d9f1afe200440490f923b21aec6818d99087642d46728dd584ba029c9934d7faa7a17c26bad1e7232134fe21d92c88fbb05dc1148205197e356c69f8d711aea35cc6be8d7900f201441e281af0fba200440490f923b21aec67f8d770876473468b810d0052029c6bf47dd9af21f746ea4d759af234fc6b8952b0b9a08a465f8d5b00b605dc10284271aea3754400880921f247640f3847d04c633fc038922919c200b407b80889bab17c46bd4d7fa16a338269fcd3f1ae635e41148cbf040a206269fcd791ab606bc0bb8229197e016c69f8d830bbe081421991211d7134fe1e382050d8614d4360836b0a5a149c35f8eb109fe178c8c084130d5216bc16f81e91af105de114820502ee32fc6ad8d791a5e016c2ea8d3f1b0635fc6ea8d711bda3ae2890c05b1bdb20248ec83009bab08a465f8d791afe1754361853506d614b429381af078a17248c08d731baa20048bc91b11aed37561148cbf1af235fc2ea820523f635ea6bfc433084e35c46b985e32a5534fe1148177197e356c02d8d2f1af208148f4876121f2476440082890fba4a1c6bf92b524da345a3eec43b1aed1d7e01685b1258d164623183d482ef08140bb85910fba359c02d91910ec247643af8d8d00661f8e699808a8ebf359c144875e8fbb05dc2c8820505121f742c684390866358c6c3875f8ebe3f223eec801100e202487c878923b24644696805905d20c8c18082a31f9235723afc2a30f0916461148cd1197a32e410291e921f220043af87dd05ce175411485ef0b221a042778ccc82ef08a410281770fc6334465e8cb919b217548ae85e321f254ac4008cc122de33323f1c3c70d8614d41b5852d0a4e06bc3f18d671a5a35bc02c85e3230254ac2e38d5d1ada0c046b28ded0e291f8e02d87e30b9a178c6e38d3f22ba1d8487c91d91002375421d8dbe860310cc18047e380b60f1c36186c1035e54ac2d685af0b8e1f8c89085d500b64be42f98d311a7a34dc6f68802a2431f8c6c68dc50066022c38a8db71bdb44e490d47e38fc63634699c4311b6d1f8e21d84331b1505de1b2835f061a08a410291212a5654cc6f68d330fc6334465e817719811f8e69987e32a7534ce36086bf1a7234fc6998d312a4e1aa427283ff23f254723f1c2e523d61f8c8ae8d9aa3d71b0435f875f0ec247048ec91eb0116139401986a91b2954ee6b38d5f10323572890c2291bda08142e6953b1ace32f46968d5f084e4484a9f8712a243109c85a808b19be00bc12e8d15256a35b489088012a7f45e48d88d649bab42d4045912119ea00bc6ea825d256a34a2a9dc2291bda0d941af830d0bd254ec1728d331a7611ec69a553b8a5a14c428182050b9a491c87c88010d7e1a8ca9d953eaa8316c42f7553f8b9a08a41028d9b2a7e44843558da0aa7f330ca9ec43b1b3154ee10285cd248e43e4400876123b21d7c3c4859704520a24a9d953d19a2108ca9c553d8452081421383232a4a0a8c7e4553b845208142c68cd10646022c151802b03b154e66db8427199954de17382f11a5d54d633e8d831ade0b9469f5533aa6633346cc841b1b1554cea998cc1084a3612a99c4170862330aa97d52f1b1610ac6d355319aee108c6b9552f885e10d46c3552d8bc613fc354552b8d861b040d783c50b92) (ReplayFast.packedGroup 6 0x35aa2efcdc91b1e0f446e08005035e173c2ef8d6902b2171c6e592ff1b71177e2f785df1b1e117c6778dc1000a00cc21981c50422373c0f38d088bbf001403f844707a2001421981c5005a2b446e0821121e635a21e8c5eb1b3a17ac6c28d9b0bde00140e281772272200c9928d9e800b17ac01680051986010c97785eb00d2340c2f785eb08fe367a02ac47f1a050016002805519a637246c785cf038a00b42da85ed100644e46dc84b507a2372c3968d2287a307142e785ef0b6a17b44019139222e13041e881730bbd01566e08005800a186c6e18d910bde01bc219802d06be149c1b28531035e117434085e724a605642e384d91ba236ec260914318fe4b64016852d0a62015497047018e5e54a2340c1c51ad605bc0bc8d3b0ffa35f230dc00519a904362238ad0800b17bc0e2800519a233042e7810d19661cbc41c410d8bde33040e2802d0f62171c66b86811999001630d85cf0b6201bc2f785fb0866071438f85970b8e00146c58d93264a200c403915708fe34041f981e71aba338c0d48461228613942898515021a125c4384005838a1c7c2e3861b0b9e1c040e285ef000a1a0422e85b10866203c89c923d1072091c0678cf28d031a04a9440058bde11742e785b1038a36f400283d10e5f44e4380400588ba0ef42e785b10bf6071499288032272043400291728e3f186c021802d03aa0974021802d03aa091c2d885ef038a1c7c6718461264a201491e471f808600b40ea82470b9e16c42f781c508ba48f44078701900645b230dc0430bde17ec0e2802d1b1a16ec22e870103aa1ec4123861b19d91c062e38dc50bde363422e85bb008610cc0e2802d0a4e14c46db84d9098254a43d387a91022209491e824703a20a8c32386bf0982320c35e8c810c5230cc945914c8b7f00b436086bd0b7d1a0689c8803264918be0b98d1a8bdf36b42f78d871b5616d40e28daf264a200c89c85910c5d17be6d581c50bde339c6d68d870b6a164489c8803264a36ba2f7c433019d17ae21985ef0bd6339c0f38d05090a36ba2f5c5eb0bde36ac6d685d3038a16d489385908c5f0974673461ba26a16422f7c47b1b9211ec2f581c50b7611742f78cd500660f5489c88031b86174c8b645ef88f614d429685270a6217bc23e8d0a8bdf0fdc016804300d24bba2f5cd8708f636422c8c0390b21177e22e8d228b7f171c39682c927aa19ba2d1c6cd0d651386275873b0e01129e33b87f6886714d4293846c884f33446cd84252a7107a68c28cc7084e365a0e2c1c508260c2c0f443d3930e036c51a4227886a10746cd41e983d2089c6cc84151b4d089e21484171b2d07a66c28d87083a362a0e2c413005a07148c481e8838b071420982271b1a0c2e6fb8301805a14d4293950908e5003640f88230fea1c7c00680c2844f071420984390876089c1808211061643cc6ae430b835e17240ac8d628603362c6dd952b0b9a17bc6fb8457005a1f2c1238803101e48f46d64227838a0f1c20986c30a6a0dac2968527035e16bc2f581592302358c6c5802d06be0d9444f8ffd1a1e0b2432e830f1aee36fc1738abc83d301c466841c5838a10cc209842f199a00b48c441c7a85216520e2c02d1a663344209918882ef00cc8b941598d861b041e394e6821b203c996860e82171504a7c402d843a00b2077c6c10d7e179418586a8811f1b0435f85e50d3d00b6113802c811b1b0435f93f480e3331c21a8ccc805f01d4074402d82ee1f74046808f1ace00b40178dc70216014414480ef00e23482085c02f1b1a00cc1028dc723221d848ec805b0fc503be95a86b280e31f9c3c28dc505464a52017c1591b1a54ac6e1852d021606bc29386c30a6a0dac1e291811b361a2c3468229005e12146838071021a4502017cdb7090a341c690802f1036098c077415984520f3401981c7038a36dc9648715227237042dd8159218a4ad469041c584520f340e381c51b81071e2098eb12a4907166e285bf02160d5c1b28159274e37141e685350a4e14c40ec804d009234842708ced08ea0abc263846317a90566019805b040a09746768463246e0f52085c05b0452081436086bf0b2e17246c6803302b2366ca9285e10216491c16f86a909ca461c6db41599b1a016c10286c10d7e3ac427f84130d520b7c08592470bb6370a085c033239500b6047808d0fba05dc10286c30d821afc0d7802d2a5636341de810b078e16b42d785c7038a37046e2815909fe1a7a0accd6703520d7c35e8365061e371c2ef82e7232218a43eb8c23164218242ca410b811a00b4a958d67045208146cd9525038e1b0435f869f0d42139416f810a805b023c0468d6700b605dc10286bf0b9a168c0e385e31b36370c01686a305be491c3b091d902b233b485a84251b6d05666e18d9b02b212146834159809206bc03880a7005205641e9402d89ca36dc8c38485005600b468391f319d9071e0468d670fba0d7c35f8365061e371c17382871b8630943118b6c82cf4a44616410b908a4632047c08d04523342046c7dd02ee08a4102835f06ca02340e38cbd198217542da810b1986023c0008061196a10441878cd905ce17bc1148cd90b6a175410286c10d7a200c400913921f2209c0f2826302ce13943408ccd0c5210bc3ad8cd707ae32dc2e38dd483cf012412e91a2811f08a40858cc30baa081436086bf03ce)) (q (ReplayFast.packedGroup 6 0xb4a396c72d0e9639fc22e8e748e97118423190688e5b428c743845f20e91c7e2a1837522d117ae41d874b1f75106e19491e4803317ac00c81a286170dc493a430189061daa00cc8d100320c2c180937f12410c0639683010e3e0c2c20d839506ea1f9c3bdc1172a0d106e4b5841b12c90f1e1ba8543078b125c7cd43018e5a068418085430e3e0f1c48983c5072a1dec3f9870f289d21c61ca944e878b0c042a189451276142c18083c5226633aa1e2c72d06ea0f140c54845874a053c194908287930e542b1854110890f1605a83c9078a1c7c438912f1109246e2a193131ede245a48cc62324a90cbe347832e922f0dd42ef475f8ac61d7a489c5630abe25123e1c39f0c4603743e148f3890a3412471ce6304163a02442c929017a2212468c5eb060122e6827903508324102453c39b0ea1226e2b0857e911b4a8c9914871861625aa435c393289d21161bb9168865f0cbc94948278a86209a416c2972805209e1ba95148e3f1b9c38f48219ede0ed240fc391076d207624785828e3f1b8c38f481b81ba530a402c20901011f360028fda87970e9499d43c7878e0f2c26343018602252a266d41b0f9a1332180c6eb06011ff61bb926e8fcf0f141e5855709b51f8e1ca930a8fbb183490847b18fd620dc93b47ad86420cf23bdc77b0b011ea618f940c8f0b0e3c8b4477ba6fe24b23afc49d0b051d5609985868e771974994472f8ce65352396c01926fe23ca38fc30b12bd17ae9bf80190bd500862b98502803300640108019085210bc20b83c7210d0c06185895080430f1c1e2802120ca10d48304021884610748354019878a1c7c1e3830100320084112901680430f1c180802102f2410a010c3c700423f74180909102de05cc7c78f3b22ba43ec7af4021803208a4180401980320084209809b06011c7e396871f20d11cb620f841520e51c66a5d8425087610c483246bb8aea14e2340c4170d75106e32a868086030c0420d43d9807e0f62340c3c5079651b2313c42f1c49106e1e383c5297a0f1c1e28627078e0f14834841b21090c2e1e283c70e321a04185872d085210d4832472d878e0f14830842f210d1a0618583c5083a105c211906a86030c041e383c50d011c6638c830b0e5a10ac20a83c721211cb638c830b078e421438fc41921411c661e29069078e0f14831830b083e0f1483946818d021c0670c86bb883a386a340c429082e3882313c42d0842418a180c4310601186e19494b28bdf06ac0d6871a897712ec3b545e9817a4852185d37f0615177e1ca83b48abb0e0c887883703f64c0a263c57729190c2e2f5891b10d6125c2f5891b0a9e0f1c18585170b06177c2ae85650abe245c446891902a24922185c5eb078a1fa43f587f3221e20dc185870f075e4c0c78592e3022e18f426f8917098e12f46c585e91239131e8878837075e131c78545eb8de224722f4d12311a20cdc48d854f0d6e0f146c490370bd214840d185eb0abe24640a892b28bd723cc4359025255622e44538283105a226c18f88e28bd302d41e483c508ea4434489855d08b61daa2efc4b70a820c2c49687eb0b0615742b292b302a22232185c837221e0f1478583af0c7a045c26284df122d0c061e383c5086e109483041c58a5e4fe2044c8390856449a02bc05701ea10e4044410d80b200c4965408789564f8c924403389b6496426e402d807e0f5a003c5e30fc900160028007096e0c02003c10d1b5604346d7810d005a00cc3968d1d000a227c15187cb048e0714a848ce71b5a00d42d8932510062024407872b23b248f409080bd000e04140438d3502de331a019c10d038a36bc01993251b5900ce08681c5000a54ac016889f0546369c6d885b306ae00cc1b282d70b9a200c41086470c5236cc2f18d970eaa34d40b5844506150f46052899086d746c4697410d800a0dac086830b087e0f446ce45bf870649aa219c43f1fdd0c0618085f486d70dac019c03300090dae219810d000a17241e286c30a6a0dac2968527035e36746698d7b02b246046728dc0886704341e8c47b1b9100ce18080330be9079e23e847b1a19043601680050f960a1408683010bea0c2ca95835f06ca00cc22281e70bca4cc49b641e7800a0c2c0868445060217d4019802d113e0d5c1b281e728d614b41af86bf06ca14c40b7830d058f140c35141e7800a04342f4952a82ef125c506410d800a0c042fa802d2a120c2c086889f0b920f14361853506d614b429381af02b2460421f8cbd006632cc6688cbf22d611841078ae0821b0014016889f0b920f140e286c30a6a0dac2968527035e01fc1859509060217d4222803302b246048b5810d08c203dc506410d99da337c67a94cf19c100ce00285c900a200b42938531058d00161e88033000a01fc22390f28067177c1e8800500fe17bc0e2810d1b1a359c01985bb08ba06a402d83d50f461eb438c8177011208346bc85bf1b8a370c21985db03cd10ce683847f1b85079e6c685bb077a01d46e185fb0fea18a46e385e30c4d05de00285ef086603d407b8d0703ce33b2086c5df000a17bc21981c502ee357410885f1100243e4086846119c6079c68086bb1b210436002807f08660714016810c82ef17bc2ef8005038a05dc89c88030be2186c10c8d5b0b7e35b42f587011ac9186e0e280050bbe17bc0bb9139100617c475c85eb8b9e) (ReplayFast.packedGroup 6 0xd7c35e85f702de136c724830d00ba06fca9b810d03ce016c6c14267808246ba0f0c00503c1089e005805504460234002822703c3356c6a08d691ad64c9440187591ebe0782113c183000a089c6aa8d5319f616c421342278baa060c8ee880310021d6487c822719fe3d7c8ae8cf702d633e2113c5d523ba200487c85b700c2109c9238d7d1b5e0b9c172847d1ba634ec7588d9e811b54bc02282890a6a149c04681730bee46bc239408d86be14b40b78287033e023437881a2811b24a4296835f06ca14c4186808d0a0a089c7f79537125a278c06e8b6c8447002c02a8183000a0d5c296835f06ca088ca97804527ce05bc0b9819f05a6068c37881e9021a2ac2111c00b00aa060c11186f115ad088e0c1800506ae0d940b781730d4e088c16986ab021a2aaa0c1c00504ce060c6a14267800a08541078d408467175493142279b7e10d46d9408d8a5a1afc298808d058d088e35f8adb06be0d941868ab70a5a14c4282953515a507a636085270d7a14c4334866b0b8a136a0f3c6ab0cd646ac26d41e182e634520c1c2150416356a0a2cd77055a36f209ecda1055a35ca086c005021a350c6ab82af1a25043669382ad0562345a045cc7b17a6448c633405b80b60b941748d6e80bb2ec458e8bfd17fe484c602405b9a6e344413c8d3080af00146ac82ab1a51015602a8cd100b6002c02a80571ace00141168d791aa23344109835f06ca244c6e381e71d6234e41868f5680af00146a88cd1006235e410981b100ae34e402e810d0e2a44e43ac918b1b56371404581590279022e0028d510b8a36349fe8dc080bb334402dcdab086e36da02bc1b119a2015c75881591b6e016c21b8daa80b735e46db80051aa20d5c1b2805b1b1a171416a8dc50d660ab45e7405b800a3544109827902d2348202bc0051aa233440188d7904261af46cd805d03d2022c38a871322721d648bc918b1b8a015c6c685c3244606fc25b82a30cd636dc35592011b8d015e00c81b1000a35446bc86c30d820d5c35e8365202a17141698d210b5a19bc15585e5096e371c2708db680ab00146a8800b1af20d5c1b28dab02e605bc1698d2100760aac02a8ced00b643cc0c1805680b736dc69c852d0a62089c6cd850309da2f2a02bcd39000a35446bc835f0d7a1afc1b2830d1ace081c1728bbb17722ebc1ca9183273d01566bc80051aa20aac69c835f0d7a1afc1b280b50ec60c346b382e517762ee45d79303222252e2005c00505fe002c2db85b11aa5002e0f0805504460bfc253840f0016016c16f800500ae546c400880922f247640a282751ab1051602d80050d7e1abc47986a309ca463413a8d4880af0bfc02a822303c2129c207800b0baa0514133823305fe015411181e1094e103c00585d503521d6402b87f684cf015411182ff03c2129c207800b05de175418c86bd0d7e248c48f85f311e220041bb83b321f21e548e78235908620ea119c05504460bfc0f084a7081e002c17582ef0baa0c6435a86bd0d7e18a433b85f318f231ec40086b121f2374461891cf04ce0ddc8bf83b280af015411182ff03c2129c207800b05d60bbc18c86b50d7a1afc02b8c7b15b630c41bb83b30f2a08cc59d8283171608d43c6423384661e3202bc5d5000a1ad42f98801101243e48ec91cf0c3208d46d78d55006206fc041805706f247da005c2df094e00146a08d6b034e16dc2f885cf23ba002c02e88031abe23cc6b7862d0fee17ec6b4462d8d7e18a433b8d6d0d6231e2253c0050422085c6a0440f83c20bfc1118055000a129c6aa8d6b0baa016c20744a783c20bfc11180050b9e129c17f81e1044601542f8805902e234b22f8c0051a8200c42e791db23b9129e02d924721f2200425385f11aa5129e2e7840fa48e43e440091dc83c300640bc82ff0446015418c80050d6a331c65e8cd5197606a42ea85b70416477423d88031002330c89c875921f2205c2138cb500ea1fbc05a80a70e2e002c0008063037e020c65c83791d6233640f081e504ce129c13191a502c6103c66985a527fa471c0258cc0894f1ad435f8c0717e21b4c30c83b30fee1e54316878c83c30de400581a903c20bbc147894b094e18924a5c6010bf6432a38bc0051976082c2ea91dd10061d643f78075100243e42db8717248e098c16f88f3234a33648f48195197123ce357808c8fdf001465d8cb3037a334a213c26900c21c5a17fc2ff1b5601546e180051aa2359c10482230062373c68385350a4e370421382890fde33b423980f708c209344d047ef8a6a149c8d792e9019d109e35e86bf15862b6456d898b297203dc9b94223844636ac6db843705ff05e4668422382f201c603884390876369a02ad0f300aa079e6d5813d9b8611ec6cd4055a1e6088c213800500aa02046cb8daf027a085c663873311e504f635f8adb0c46121454d827b1a0901568798223084e01543f782ff027a079a4a2c0051aaa085c66a42ff800a11ec6aa8cd519e203dc17f47ef800a14d429685270d7e14c46618d471b3e085c56d862308fe2a6c13d8d0280ab1ccc0f380551b3d1cce03687ef04f61cca213d0f302f207a60f484269277153ca76492d9a0e341420f8d028bef149c29885f69253358c21a8d6492430a1c72d491d8b2e1a7a489c35f06ca19cc187917691a3125c1dc488587260dd42a187e7a77a062a3a5c36106a6))) (q (q (ReplayFast.packedGroup 6 0x23e2271c15709c5095e2b581b1036a4d1c0c8825711911ad632a90ee8d1b15d4a2c465f8556417c7af46499bf60cf2317c34f061918b605d88ae8c2b198c8eb45f781fe4a7c2c145f3814a27fa2f8c0a5144916de00d8011019516b609694fa8b3f0a5c19482d68997119428e84ca8b230e4c84f93c6891b159c24a83f909191616286849f0a2d03ee22584910e461ef438580fb08ca122403f83cd2065149ea13874511a1138694f80fe82b712cc0ad8504899b1a5c3488070894f437448b44858a864c4a23ec565278d11ee1bb93a0884f0dd430a8916881f443c41b928e8703045ca81436b8e1a040217fd10f106e0ebc88486c685f3152408f84cc85df025c049802885d7167c19582970b42165c0b042c7a7124a62149c075081509e631984cf0cdd09d61bb94a284cf20d441f90e521ae064c120c3af10624c0a093c3650d7a0d5c00282d30cdd006600c8126844f00649ba422380324cd210ec019273907ce00c864883df00646a641e180324ea20dfc0190481060e00c93ac82d700649b2416180324cca0a2c0190d1904f600c8160821b00648a440ef80321612046c0192561022600c91928107006432f4071803216b2014c019005101768a5859f08a9016e02d8ee908fa425202dc47b08fe3b5a006c00d0c8d015e037883280ab16dc8b18f5e808f0874961403f808e46ba016c04507dd002e02b8205007e00b402e805b00aa002c03880890d661b34a7e808d0ba6020c6978d7d1af646c48fc9324811306c42e28159011202360028d73042a3522044c0050106350c6be8217197e1ccc2428cfe8107001410a82191aaa32ec399848519f501c6016800b000a1b041ab86bd06ca01c42e2901505a619a2038c05d0d7e31e402b805b00aa002c00286c106ae14b41af83650a620b545e7810d21e620a42808c6b01060c4403840838d7e31e400285350a5a149c298816b128a188c5c3828504f6545c97a8eac80e3300c33e831d1b05015e02d90f3003200fc016805d00b606c402a800b000a1b0c29a86c10a5a149c29880571a8e174c0388083011217942d687e50b5e04348db880122f246c49678d2b02d632ea044c0190a6214d4002852d0a4e351c03881b10d861b0435f850118d62b4c63786b30b8a16b46aa81ef0c462e0a041c05b007e015c2988535000a14b42938d4700e2002c016805d06ae0d9404186730a0231ac5e594f10d65020e00c805b007e015c2988535000a14b42938d4700e201542e983bf001600b402e81b103b61b0c36083570d7a1afc1b28d590bca20a42d687e50b5e0b548db8d53119a2aac5e88bd3179620042b685030d1e04cc8cf8bb105060e6c58782f90c120a4c3fa4071800a139427584ed1ab203bc69540578032002c02a805b005a01740d880050d861b041ab852d0d7e0d9429885b700e2171480a85ad05a617342f285f30a02200c3ac805715562f4c5e581bf03e600ec5d8867d1a51015e00c80550b6e002c02d805d0d821b0c0d8802d00e217142d685cd0be6201c8ab880122f2200c3ac86bd000a0d941ab901505a619bc25b85310a5a1794280863d007e1afc02b8089240213ac0008ad318de31b4288808303de15041c08b83046a20d2044cd730556346a02bc0571b0501c600580550b6e00fc02e8071027a04342e991b7100220248bc91d9236202240b48d2e81130ab49668d3d02d6335a038c00506ca0d5c00582d500ba2aac5e786b30ce601c41448b0e80e31afc02e8bd30de22f345de8563072a1db493d403f805a017402d8055001600141ab83651a9e35dc2db821500e236648db88030eb23d7c68f901505aa36f40a2918b155600c41128ccc805b017402d8055001600b46c590f3000a353c01f8d77042a16dc6cc91b7100644e46dc91731b4d00b602e805b00aa002c03880890b6e00b46b88d85042a174c8db8803100220243ac917923b23d7c8d892cd1a3234c40b58cc0805b16dc0168d730ba6023410b8cbf0bda174c4018801227245e425a91b11a2e05ac697408d8ba616dc40c91b70eb632fc4008d1702d645e41b5402d8b6e1b0429686bf0a6208543d5808d005a20646d081e1007e44e46ce91731b2d00b62db852d0d7a14c46618cd722be46dc151880322721d6401691ef22ea12dc33586ab19a6140466c860d09d631b2046c215011a060a0f0c803234e368c3558828830709e4317408d842a09e42db91b7100644e40b9876319b616446914089800a14d429685270a62350c6a28d470ba6020404680891975023610c8818811316d4002876301123372038d0f300b50176005805500b6017400280711a9e08548798d990ba636e4046875910065502046cd992a7200146a785350a5a149c29881bd0ec633a2038c423086a43cc6cb405da1e654c202dc05500b601c402a800b000a016c116818315ae017408b80550016001402d822d0d7e060c56d86bd15b21bc456a8ac306ee0e54a83405d801601540c1800500b608b435e8ad906ca0d5c1698aab021a18f40f4835f0a62149c0f3830f156e1afc56d839b0de22b54561854106361ff202dc0550016001429a85270d7a01fc1118289011a089c069826708e6016c66e80811aa6118496b8c5d1c122cca02dc2230512089c0058055011a05cc13381e10baa060c2db91dd10061d64293853508e60a2404a85270a6200141b2835705a6) (ReplayFast.packedGroup 6 0x173caa0488f800a3a4235ac5570d69056e2bb815a91131544910418386b6060a0acc1b102b105861d18160910f0c6ca2d433f86f6440a13fc6bf04fd0a9619f82a490a7159c9e848518632384a419c33728d520c6199935883070da40c14829853e18ea410c8210b011e6614e814923511d962a694ec8eab0dd41c98565104e0edc07990e88e67150c384c375299916561ba811f2a0d116637786bd0b2a0e2422c92df223911661c6845907520e94384471586ea541a384c7150e6616541c481b3035e098437580b512c2230c41d884b0e461c2238ac6ef11d21ccc4aa80a511b624041b8831b07621e5442187148e6716541c487fd08b11c5641d88be8e13125c9d9466f82ea136a2cac6ef0dd6251c371859509c617462b18395078d16563778594878b0dd41e24595920213a695388a489c74a9c45a44598dde068a18bc37b26010a0e378890484cf0e541c888c684af1e54a2742418a8211ea10dc3312849078e09c894c83bf190c3208594834b0e0c09ac31f0769016619884e2804f009c25b813911b6237c46e821b00b21fa43f590e5221e20dc868889b022e18f414188d70abe21440d281df110e0e4c0c9858700be04d41204059843612dc0f180590c7a099c44d41e38362045c868833103be1ce4271888721ca210c46b83930b0e095c67584ef074e1c5202cc21b0d6e150c1ba805903161ce43a190e510820a0c97188d70abe33ac2c1850d119e077c99b888711a6161c22c84e90ed5016610d837500b21ce43a190e51082078c141c317095643bc34788870a421d542824059843612dc1ba826700b24b8a133c8510362069441a90e50662077c271888711ae0e4c2b281930b0e017c09a826680b30cc402c421b8a860dd4464838f04360c649cf83b708f6541c31e87970f3a045c88788370f264c0c02cc05903c7078c46b421b871e150c1ba9395281a53b431e87970f3a02d4887879321a2045c10d88d30aaa48341ed840f119e235c132c50d19d5086e1c7874910bd078e2a1855f19d614342c188cf03f64cdc46940598a864a3c290855500b2234c4438461290901662d2815102f6137c02b9248804f1ccc2ce85ab0cde0dd40d88829004e24dc46f941b221e1e5c3f5950512861c241da83190636138c4764027804e23541ba8059110e077c464838f2a0e016444381df11920e3c1ba81e3076a1584a8941e380b2221c0ef88c9071e150c1ba8319076e1e743c9939f2a0a13141e488d711c21a1c359405986ea0e4c2b29513076d009e0138017026201620efc1b1036a0cc49824059a24606c40da805903be22740f1941506361d1c3f588e509c64c14495888f19d614342c393b11229078e89181df113a0dd40d881b50436078c962940d111e4c1447241e3a246214c35b8375036206940da87950f2e443c41b90d12606226c971811d0232190c32082a904ca4c1443988e5255a02dc1c788a90f1a17fc14181e31175077e190821b03be4e2486841df8642448c42986b706ea06c40d281b5035e047408c85d11fa20aa419e87950f2e443c41b930325c60994982887311ca4ab405b838f0f1a17fc0ef4265a1ca214c0d2888f0726159447981930f1a018c132809f0496507a2e8c3210562440444d421b836206bc7da8f132011016689188530d6e150c1ba81b1034a06bc18c833906622274472838f281a0a3c2df939529da1e543cb879b0f1a16e4320910f106e1d9412580a10bfe434488180350232077ca2d879904363efc02c85d124fd077e0ee81df275d20a609c894d11b6448c498438186ea0e3ca06838127291d6e1d28b368e130e4c1ca838f112e259c44488ec8c5b18f44144139827216942d586f10e121d6c194862d10621ba435048318ae651a2316c1390e121bc43ad832910620c641ba859d0b56199c31689370a9e0ed43cb910f0312045c34f88a921b221ea316c59d0de216ac33381390e121d6c1ba854906320ca441883b50f2e443c0c481170d3e53b4316887a90630684419475b8b3a16ac33488f10e67256c46e912312651c2637881390eb6256c384854f0b3a16ac3348375076e4e7c3cb8733221e20c23adc6f112b606c409c86f10eb60d3ca5981a1106621560d7854f06ea0edc1c0939e82731ba409c470987260684449469f836a06bc92b42f9894a0be21c0c63d0f2e0e0416c430f861e18f49ee82d8861f153ca5541398de204e20e3c1170e1104e62d285ab0d3e23ac4b08395127e15a4187856912b6153c42a839506ea06940d08893258a4f3c2df9395084e53b43ca8133027216e48728843119a064c98f928511ba027c33c86750bf6071a187c95b036206d418c8313061e04cc1a783a50eb6224c46e941d03211d6e0da81af0eb523ae4b0895b127e23ac33e928a91f30c6c3b3c3770ece1b1a479c565279d23c60ba94fa919b06c40da81af06524e8c1a7875a915f142c8b4489b8a82184a3fec17d0ff922261d281b1036a058c979483387260e3c4444831875e20a608b94fa9033158c36d48038a824e7a3fec6bf075a44723fbc79d0f2623423f7c49711351eae3ca854a8ec73b0c48b475b85a604b49cb473392b61ccc46e4745885644a2399c64512651ab62b98551095643bc35685048e2f0c6c19e4715a63e2382389c28f056d0c5e0d881b5074a058c34783168e1b0e4c521470b9ece3f8c7ee46d3a836)) (q (ReplayFast.packedGroup 6 0x23ac1e1c8e904ae150c1e183c10dce158441a86eb12d21adc3b587e9103a2304493483584ae1b9c4748561127220d43758968906b095c2a183c307821adc458876b237220d42628f0a86930dd412b854307860f041a491b891df125c8a248ed8ac2095a460c6b704ae150c1e183c10ed622c439c8835022e4c0c78580b50c7a23021a4c34922d123ae47489628a3f147c0d148e984ae150c1e183c125721fac47488d110c923a612b83c307824ae43cb887091b7450c20880751fcd1a0e345868300e1095e28f894904ae153c375894e84af147c48188e911b6255c1e083c30d721dac1ca825691630f0c1e088b091d3147c46d856d12ad23962b383c3077e1f3c27ac4f50ce64c32470c39329d9237e25585790a09237634d80ec91b7147c37389488d1b054434648d78ad243da09ec577027a067a46ac23d04764822466c3db088d232e7f3887b00ea02bc0f080e8918f25042858934918b0eb406848c386621aca45fc63d040122de227807091630ebc2a791508c5b20dc88783af0c5a3c2a455d4e9081522962b991f49147043401483e909b5228602590fc91334d343e248958bc60b72445c3e3256d220e0b1869b287d147e378851e907f0a5c14a474d852e0ca4927451f8a3e068444a45e987b620fc2b7c63d27350ef61de83c1268215342f4451f8dde15bc28f874c90ff13bc945474d8e9a1ba4488474d874215c435b83c3078221942a7874d26cd15be2b7887e8a3f153c1e183c10d6e15bc28f870f04e92206228810c90ff22044858375269d21ee2bb924880af178c02b4877a7ee3fa2439c65100e10f461e889890a862a643698ace90df07840cf4869891e283a431c0a5144d1f0ea448c868a331b4c28c87c290b716ac42cd133062d20fe2aa93c51e16045c41f9283219d1f96a6893a28def2f94649864519550d1e1a3824b0fcd1b4e1cf84970c6b188c3a845f387223e6a2d5c53f0ebd16961b994cc8b3b13bc2758f7889d317cc5e644e3847e02ca106c20d1c2208247e5420d840e08346fc44cd9f7a084c802445986b2447a177cf791f0213ac7bd4017802e0bba1d5c01709990bae00b82ea800f005c0034019802e00621c0c0170c6907ce00b81f283df005c0f741e1802e07820b5c01702d5058600b8160828b005c0a2413d802e04f2086c017021903be00b80ee811b005c04641e3802e1f92041c017010501c600b80708053005c01441b580c648620d9c31f070106c609681afa6d614bc0fa4103898a00ec081413986e25332083cfc1020e40b41048e34820f085c1058e0a804b041c254401f86424c8200bc01f03c6005c1428459004a06bc4418859297215b43cb879d221e20dc3c987e110de0ddc09c88770a9e0ebc785882b0b06045c31e88731fd64cdc43441af804a007c0f18017050a116409c854f035e52e41ca879d21b21e4c46988aa835f138c4aa4025802e0094480801f121e0a14452886303c64cf439c90e5284e06844454025802e0a14274401f802e0a14374801f09d2240200fc0170dd206cc0d883ab0502009400f80e7032a1164373828525be06d42d286bf0b3a16ac0df838b119a0dbc0f186d30a821bdc4518859071e06ba37bc459002e0a1437492df036a169435f859d0b560eac0df86e70da64a9c43d46d390ee02941c541e388b2078c373895a83c711644b384591212078c00b845912120e5414288b10a961e5c88792ad10fd1a7e3fb833c804f036c2b78648802f005c01386e712090cd637481a2804f005c22c8375004e21fc46281e305070e44133c543035f1fdc1db4027804e1b9c43d40278272009c3738946804f0dd437388c2802f116400b890f118e220c4b390250f3a1e4c09c88d312a9005e19a8027116e116448480170706153c43188f52602443c3f5875f0506240200bc45912120e0c144889910c6169400b801f035e20ec423910f106e4c0c1d78f0b016a045c31e869f11961b4c19f85552772103c04d88ef229623ec04283f91be9009e22c826710b6009c09c894d0ac60f1a013d4b90f2e20dc887879510860ddc22c833504ce216c35c824727d64c0c1d78f0b25c602dc08b863d0b721a7c01382a90f1a17fc308880d10761bda42dc45910fe216c3fed025046b08d43ca4335866a11640d181391116218c48488a5116e4cf439c86e921ca4df44874335866a1ff443188a5116e240487a86e9121d1ff619a84e989d2218a19ac459002e0094a45828b0ffa22fc064854311aa0cd422c88bf0ffa150c45088d590fe436c45848bf8ffa116442d88a111891ff622c8139117e22ac43b80a521ea25541c587fc919f093404048a18a821164a458561092e3e6c1c892a711410cd62a0857b10b2216c1c8856108f60cd47cd860d10e63fac467886e918715042b084971f360e4446148d38a82234242fc541246249da42ac28f0e350cd61bb83b70f2e20dc93b885f10f60cd442a44598dd6116443d48cfa77221a2026c7cb009a137a464d25329c9088e0e58222904701b402185c70f991d4e14e811480ab085402a46859022208a081c105020516f6342829f06210ba608282e9028106f623085bd037a1d4ca8c48bb872a158ca2948978aea225a45acaef0c2522a67b7854a910f0dc4443481b892e206a093c6c1024d011e0028046847305f411c4681884a1a0244ec4292a51225e0ab94549127) (ReplayFast.packedGroup 6 0x286a3e1c57b093a1f0c8128b808ebf158c2a1857b0f3a1e4c2c1875f0f86127c1c1951318ad25761f18442925324a450b492ba21e20dc4958a19283627524add1231455255e4fd941b13912556a0d89c692a3275c8918a2e929f27ec4e4912314052536a3e850f17be04e464d494b82fe4302329c3890ca61b3a389c31b0e2525266188b8b27da317a4a3c7372039251648586d89287320c62093ed17351a1e343930c9207240c06280288be70dc42f9494180e207345a1493fa03a0b94826493d9f2e141c85482f121e640723f3c93d0fce261249ec321063e2712078ce831c5e03c477148ed91da29ba0b2c16502ba00a249ccbc518a2191461e4937a99224d68798058926728645078a03079e143c24c9068907f0cac41f4931887e05ea176d49f13ea271c4f5837d05da1b1a31ac9eb121626cc2478634925b148c8f1492b93a649dc50b4929945619144e9492786c24cba492c1cd27564efa481c9030051248e4cb89831312262c2a186230926532a48fc2970d3a089a48ac0dd16fd13862708516922717d497349118d561abc16b42bd800a0af2487c39512170e7ca7a490984c20d84a52874a90df0ea44374907913e47b426c464d88061102017c6bd0aee12aca1f887b0c9a14e42f186a101064fdc229802e80bb017429c4905895607cc34183e722f9240e0448fe49203127ca4e48f18a3e23c247ec29d061918ee258863a8837055c20d439d82aa0e7247dc51f173123c6a3c8b7d16b62dd44788b7291eb1b4c5ba48f38a3e2d82478d27722621d7a477c4ab0aaa4972476c64514a50e760a58028866b26cc1ce80df06691f9e18d8986866b26cc4fb833513d51dbe03a80288e670dec90f426783be1bbc13381df0dd6327a133c2670ede042439987e691834ee49b581af29d22202399c543092e1cca3f3c26703be2304084426783be1dbc084828504cd17761ba87e684cf1b8c2ee837504cd1cce36885a50e65230637188ec8edf077c08488c10dc6312428f828516ed0a9e3b78371072208c4153945e91d70dcc882400fa382003a474c3950a864362399c733169923961bb9415258918de9168637280922162dc8256906b505448b41df83be311c0ef8109106a517453b4835834220d243ac37b031520d60ef8ca10212311c41a834914ed20d624b854306ea533465485611f360e3c60d868919491bfe88787eb11a1077e0ef81090dd21bfc4428377034220d41db879521ca21d2458c3e909bd221662286ff8de2077e458888511ca04244748ca3072a24f41bb82630d6e0294a5c8be30f2a1e5c2b68843221e20dc36d861d0c2e153c86c9303075e3c2c05b82a903be1bfc3c648b1910a239408488eb050a22c41ca88eda54e2d32475c8e502121b9c14292a7169523964728109014a2f8c4428b9d072223a46519447107523a63738c9e8bbb0e542ee48e5910a0424458839507222e843738b9e84af095c91e48b186ee0edc458879c918f1c0c3e448c1a54e2ca2442c88518891c462a087108acb159440e48b18f26234a442c8850212310c37392af092e0a149528b288b5715942d54885821231146218b770a821b4c3738c4890fb160c80f90030fda0864934478f846e1e3a388c8d10acb1fac8878a7a88fb1594388847c8dab124406d86d490eb29d41c9936714e921962b690f68f23191c4128790906b0e541c98a78904f184412bc8110f1d077e12b81de8dfb095c37e400f84ae003a382c2570e091bd612b86f48f1f095c3c747c984ae1f223c8c2570f211fd612b87f48e07095c38146f984ae1be23b2c52924c11b569eb92e48bbb0e445d044878c3a1b542ee84868eab1fac3f9941529ed1a1614792328adf4cfc919451f892e14621e0d23d0d0a191a1dfc56f0d8d0d263aa8884815302a41b643358c46123c9124109821225ec0d08334868f0cdc9ed4335866a158450e4335866a2874084834883fb0e541b981fc866b147c19a8a23078226942a183bf141220743f4884310760d1a1dfca23078226941df8a2087830cd45118a21258228243b2849313fa0f044f747658a8616944f7462ba8921faa305c48f0c46532a1e1c38329990efe1c183bf068d0f061ca854329561c541e484c5022e06bc50943bf8a860e7c41d8623108e21343a8910f106e1e4c2498f0b13fa20ac1e04347850a26ea13ac79704e90cd63738a1e85db44c440e41098212063c19a42538c7a4982084ca23021217ac4dd41d183a2482c02641098212273c5118571074221d41bd82ed143a27bc1db879521ca210c9fd92e50db21b6c02f85d704a6095c1bd83b70f2e443c2a7939f08f64c0c1d785fb013e50a40ef42ed8212273c1bd8a230ae20e844f783b70f2a439442192e5077e1b6a084ca230786287408482538dde2882084c285134a0a8c43a89ef04ae153c1bf857107421ae42a5847b273e1e543058609068e4394421878d27f61b6436d810905da18ac2eb82528a3f1bac50f43c38af60c0a1e0c5e914250efe23f8826877b15341d08765262a52fa1a4c1a112f5095e1a4851f106a0eb41e18257077e0f0406888b110f90d261a483c304ae231c4a0855f077a2494460886512b9236e2f188da90cb1b8c41a43bd8786095c483848f077a21f21a4c51f106a0eb412b8543077e0f0447685810fd20d2447288fd01a22194458c0d311dd0d264768348906b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194e2a188d10fe61c3c38b87eb221e506c2bb83411829184e05186130ca5087e2ac82010cda087c239847703c64a6a329cbed050a23ca309c0a301161b8c462854311a21fac88790d1022e1fcc38788370aee2f7c5f589830c2623745db461386ea0e3ca0681a506322ac404c94968b0f1a6c18940a3892e028a284c72f237907ce9cd83db26be4a740f940a38af6028c0d14193a7e61b5ca0440a38146022c2a18509071223443f587f3221e1c3c0c99341297e4344a0d8717181202d408b80c28a13150c46887eb0fe6443c387934121a21c5c08b85090956502495d8c0f282a1a1c48b8c108a13150c46887eb221e1fcc3878717283620dc34381391832059c347833126c2184a0c9c68f074a058c95d924d253624b4258840125b6194c03883610c09028e2bd81a30a8623443f5910f268252fc86880b5022e028c37080c317b6146414289ee8187054435a85590402194c35586b1237a141c0bd85092045028e2a188d10fd6443c868811726821fa442185770116054434380a3095647d40fa867329aa2f6a051c54311a21fac88787f30e1e0dd405194cd02cd028e81294b9050a2d92045c08b0a86028c4f489c7092615842c187eb13e6443ca0d89ed1d8e045c41b837b071227d419f86c7081e18f42aa84df1bee0202051c0c30116028c2498a008187022c051844d0a861e142b0885d01861c5c249893713b5030e1c982470f2a1e5c872910f0b0e064ca5f90d100be027c08e8119091e124c06188670dea1c7242ec49312e91e1604580a3089a1e143cb87170dd6124c4a789db0f8712ac95d4785a21e1e141c4849312ad1e162478493129e27e40a8935f0719113624989c8814715ec181808b014625f4226808b01461e1401792bd0a2e1fac88789ce8f0b150c2b085830fd61fcc495870f09561c5c384875fa7ee278a226c08b13a6028e045854301461d7c1c485610b061fac3f9910f0e1e506c38b844d12f11d7e2a1857b0ac2160c3f587f30e1e068c38b910f2836113425592bb0d1b27943469415122e279a226c9df02a224d492640a386ea150c4b885610b061fa43f58843221e52fc86880a30dc2275c41d8285135d028e2a185610b061fac41b89c913aa184ca3085b90ebe028c25592bb0f0a2712051c9d50d6e00d42b0885d1392150c12389cd097a18fc8dc86870896113405189d701861f0c38e861d0fe91d7e28789cd0d1a1abe08589d68c732974a0d8a4e8b1f23b4540438987123b7a045c57b0116068a2b7c52714b90e361c6943e8117022c255857b005e15bc38488c50de515be045802f09561b9c95d8709237a034433983a90b1e0a242b7402f82fa155c1c486eb0d9e1b8c0a88285005d163e9af838d8d162412045c4970115050e620941b179104fe28c8b7a811718e4045947d027e05440c786e31202115c362824709ca3e5c851838d0b1e0b7c0a14639850a022c09f86e302a20e2435793f70e12508c291852f0d9e43f4a5386388d5f0e3431cc543129a25ea1c6c2010ab250bc94d94a7114211ca0b3cbef2836327209fc08b0cd604fca3e8939214d04fe1428167011605f4005815b118a0eb409f87090c72148c297838d04b211ca1c6c96b0a1e32643888c7e82cf0a141ba808b02b6231409f80d30e12059c4858b690a4614bc1da84730f3602d4889415b8af61bca09fc69b2619022e24b86eb0116054409f808b0dce034438485230a5e0a14069854312be158c2c187eb106e443c4b288f108e6258405a850f254104fe2a186e712be158c2c187eb106e443c3f4884312ca063c1c683a90db223c4339850712c25304879850f010240740da820b2141022e04583a527ee4b6c0ad94c8811704fc14287090966034c373808b02a2508c098875f0a1e145c3f9870f269205ec03f84e0827f1b9c0458151031e03441d4813f0a0e1abc355875f0a1e3e5c8509499209a429c0b98e3d128e3d023afc8fb0ebd04fe27290f3112a04fc47dc963021623ea44ad0f309ca1d7c09fc50f0a2e3e5c80e87f30e1e4d24826893f027e1cd43b0915d21411d7e4a1875f297223ea384c1510aee46f444a85028117150c384808a8543252428c8b70836b3e5c27290a90a0e24f4879813f203a1cd43b081b482b743cc02c82dd0b421a2c0ad82a093fb02f461b49efa6822d724e7d41b142d2406a3e89010a2e1fac887854313762f124bdc70912f6145c24e8c8c93770c5c763811f1865269661c8317179125ee3f5910f1286506c4bd494d8a8652c44a687091291253624f894c92d7242c24f85170fd61fcc88788370e1e25ac4c1941b17d5260e812927716c125ae64c9025172d242e0b3837516d20ed43cb910f106e242c6319277179d1f0e2b18543072a1b6c92a850f139a511c50c447d94c630e45bf849d08f915be2a187c3120215bc269c56309a515be61c8bc917f62dfc5678317051e0c742b747c38a8625ac2b1927b109a213c3c9870f0f86160a4b5cb6f12f625ac3a493ed06422a924b5cb93182225ac572497b97b64fb45b2496b83ba221a4b4c9c713da448c4fa48e58e8e43943ca88e492cf30cc2d58c3e9217317418b8bd089a7160c48584d292c32f0461f9303067e25824b2cc29177a448c617495f9882257c5e449638116127c2a18be1173632741c88715273e0abc15894ed12c3020405a94b692bf448c62a495192a2) (ReplayFast.packedGroup 6 0x1bca0a1c151125a4a6c41e847302860d6a16dc2010cc20b6c203835b284603a492580c5225d0d6e8e8838501a2240c1ad910a85db0544283929b125a46f48e881cb05da20f4239814312050bb625891d105da165c203924b120603a4062902285db0cdc16e82db01a20d649ef41cb870a072c063812912110b6e9af8070847b19cc350823d13c60c7c4c9809904e5063e2bd802f0032001c0d180a3118a1d343fc935f261a063c1d58239870a07341ee919d26e2111a0c7d30d0d2e0b7437392bd070a15ec04581cd233a4dc4144949313163fb4a4c4143818a03a200cc57b0346054401791d10aee063c255812d23ea140c2f18143075221bc068801300220b7400b801902f6137c9ea82bb0471050e2bd81a3031e00bc0a182db26361bca16dc57b034607cc017418f850a063a11eca2d094e535211bc7e31459089e4ed849913b9063e11b857b034605442bb92df014600bc353818f0512088c3798227047a0bb416d4389891e2842176c28902a2193c33082ed012e024c1fa9199253a1d6c35042ed8c9e0e140bd827305821a8404683a527c10b6e339815123a215dc2a183850522536429185250a06100c8f88401011200a43ad86a12702066c05980b5145a52fc9e094d4847b05d40bc832904e650d411e42738bc6111211ec38529b2148c28184010d420a6c16d85f5088d089e496929b0a0e536420082ed0119088e0d192df070a23141d69423232e244c94e930d0d220e24111859904e62502111c691070a0eac113823d124e09843029481015e088a1c4c179088d063e11b857b0346028c2a1802f257a0e24379818f0ce61f8c5028a1b142212641e79069036b0fb42e2948e831f028c2bd81a3046e0e2495e8151031e00bc496850729b243cc0da831316de121c0bd806f0512026c8c480411685121e1ba877a836b05e416482990a0e43cc80e81b5100a389a1c4d2bd118a508c1f791970e5a283211bc285005e15ec0d186eb0ab64b7c11b8389066e47442bb83850d560a4424380d1232e244c492864d08821a0c01484f70d8602bc29c44878d560cdc1ac94d1122217d413943898af600bc19b81a3274a054428386b32536100432d807105db08f43024237805e15ec0d18151066e20fc3738b6f0dd64e9496f80a3070a002ca57893305da0344a119197046e1a2c3558289124a4f9c113892702f50bb61bb8337070a0d649ec4237866e47441c2850700ea02241b68d6104c101e6255850100f247d2003c007034507ce25591bd02a221ec2f191d1070a2314348942300ea467404488cb039a18140384007a6be12ac0968151237a451c930800710f5064e95f8099241d050e255812d0e760cdc0a891bd10f603be02b817a814715ec05181a281870e541c78a5881470a141ba854311a21fcc387802f0146030c1ba854311a21fcc387881f092e53345d540c38e9a207c1db838f16d9028e2a188d10fe61c3c1ba802f107e1a1c5b783b681174d7c1d5402f8116028c2a1802f138e030c4f680ef0fd21fac88788371d8e045ca0489f313d6123c22589c70232045c89e884313da158443084e50d6a27d417686b725c61904321876b0c0e12a43e484870dce27da077c561103a27ac0c980ef13e9030e89180a193ea1bac4f9402f8af6068c061802f0286030c25580a30a86022c05082370fd21fac3f9913d221e1c3c86887170ebe045c0699409098e0fdc1a181f3141d0d0e2b0844b091e122211bc561095620740f98a0f0aaa50249dc8125018a131c20188a283e7064c50640a18286022c06184ab0146150c95d80a10fd61fcc38787170d1902862b0881d014207cc50740a18ac2160440e84ab25760dc425b8413048e139435b819313ba0e3c147831b0e2e1b9ca2394ed0f2a2844289878d117620ec3ea80a10c0208da0a1c0a313a6028c04580c3071227540c989cb091e1b9c35740c38146030c0a18343142e506c39c8843050a1b8c4df883b14590d0e4ad8a1682871bac05180c30dce25441ca8595143222ec31182851371030e05189d30146030c37589d48187028c4e6856106ea544c37394b913ad028e04580a30686030c0a1854311a21fa43f590e5221e0c5c76381172812296c29393871872225c5f941438116030c2558343014615842a1837b11a21fa43f58843221e0c5c763818b022e50244fe91bd0ce64aec3438bf325022692061c3430146030c2a188d10fd21fac872910f283618e42b7938718820d045fa40c38686028c061854311a21fac887941b1879030e0518343092e091c2a1837b11a21fa43f5910f106e3b1ca0d89bb0316045c47b80b5016e1a1c0618143187e1464363863d0c82190c15484bb17ea1a3c46144bb8d720e6c453878d0c2e18743c7434381462f1405184970a8615842c187eb221e022c1a184bb0dd62f1a25dc19314f62efa1a1c0a3092e150c2b085830fd6443c3f490e50686293c9c39427175e050c1a0c57506810d0e05184970d0e2f2428c828516b5087e2a18561260202f42258779068612ec3ef40a38af6068c051808b0a8623443f487eb1086443c9a090d1022e087c25594090c26142464646138a8623443f9870f01461fac8879341043e022c868811728122f6438b88831819087e2a188d10fd6443ca5f80b526821fcc38780a30c26506c0a886530cda087c63f466da21e506c64c88351935)) (q (ReplayFast.packedGroup 6 0x18f4a3a83b70f3a1e4c3cb910f046a1c542b081171f3620ac2498a1b266e28123adc61f0c5220ac3c84753872251d41db8795108620ec5174283a3760a0a3a6c7ef0f7e12323a2c37505051d0628f8bee84af17ec12b473b91a2279a397c6990d2613f238ec54f0d6e1eac2df943929d91c0e2aa88a2842308447554701866205ea27ec47709fa0f9c45b46d78dae37fc7fd82111f851b2e3b886ca8d6b01dc35a46e187160db236bc6d70416085c70646d7a062082471b46d38da61b5c10982151c691b5e70a821720b51b4e7e78ff9043237f203bc6d300ee10c2369c429086a10dc70f46bb9c5252642118e208d6b3874713466f82ea515c33746b18d4650d42f1887a8c5f0d44317429d853a049492846af955e0a3c55d426d84da212a28dc47708e60fa42288028854f443ca7781850a360a9a353c6a717c9184e014810d0c2517762a685dc8d070dd434146a7a6ee2bca350c123025200a2346d42d17d106b63d0941a835706ac0d6878c8d17154426e4135872204d217fc38305fd1a1e2a790d88d07506c19091d2886341ac85084311c5119b6a6f87190e0119960408e2d042e42b21fec37d10a90fee09988a4877b02f41de43a787f60ff446341cd852e07341c283a68cc34c8c5914327864e4e8a32fd32313450e9e41b910f12b107361c283a7052e05f49f081cd02d64c321a5c36106a60b5a159c34b0565194e991899c865f2dec41d8c5282c7058c197464fa9d627d2326c0c112dd18e63a092988c07188c2498750868744f41a145018c061152097c665025e501a11bc2370a0118d605e92d08c2b02f406089ac8c07180c1b646138aae222a165c5610595121e24b84868c1714fc30542cb8a7e207215ec2cb0579181e09588b08c0310fc84842218442208a061c393018515d6003826685d70e8c17542798b8a09e2207c383081d15be2da87448a970e0ca8941a5871e0692293c2150cbd149610a91828a33150c2bf451387220e541c98a4c8a130e441ca89c28713125c1c444d38a860dd441044cd891e124c61344c7a6462cc2254c391095112ee5c987fb161512a63068240894f0e442a5449990362cb2244c3e300a50f0e2a083c2890f123c4f5424388a6090a23ec37b237511c6648818a81bf037c4df4407808a0fd21eccf49041e3c6a1e8c50f15d10d6e15784c5176508ce1078232822b05bc0b9811512050b6e16d8506868f037406d8a4a81af118c1ec40d581ae035438143358d7e1aea176c59b22490b6e25886a0847708ec05942a180d601bc92442398d2a01c209ec4b1027908de8cf85028447100c03e421fa1e6483c189415d82ba1d4a09ec6951051008e0f384dc802b008c00a801d0279083622081cb088903be077820d099907ce0f984c1098605cc7a341f3a0e205cc2628f308397011412a41b5810206d410a8207203d06d6827820b2005050e8268207203904fe1ee844081f72a745519277152d03be1068e0680ef10ec2178e1a80630e0c19a4007850a001a017c57702a221ba003c02f000e04b498d83850af600c4379865d10660cdc1a386b329b60d843028682806300bc003857b03e6068a003c00700ee27cc003849700ee00c409f8c528117147c629403180ee001c4f9802f0af603bc01881a3118a050c11c808a8063001c24b807728fa03bc01783850af6068c462930d011616bc0e6919d26e2115c1518247214602048528e270bf6184401890f081df03bc2bd80770d4e088c01740ef80ee00bc3a68007092e51f428b87e90fd6443c3dd821f0af600bc0da800720d2068c11b88c50ff2508c8cb901d05121cb40ee8ac480ef001c01786e701f601dc4d989f70bd625cc07782ec80ef15ec01786e701f6072c2a18337000e0a8414483d1043601dc1ad867305b50d6e8e882ed107a03ac48142db892e0b6a19ac8472a22213216dc4d316fe24545fd856103ba21f2150c0fb005e150c37380070af60b6c49b82a1066a0bb40d14335893e145c3f488430dce15ec339828907a2021419a856312890cd648a84e085430b6c28788f529a503ee01785430dce001c19a85430dce001c1ad847d01f60a821adc4970a86158c2c187e90fd6443c3dd86d3043d0a860a8802f107e001c24b83370dd61b9c0da82a106b641a47cb8237127e0a2403b435b8a1e259ca69433593ee0cd431a883f12e503ee61c94ad122a158446880fb0fd9087e5ba821f16e50b6e5b886d3186108f62ab8614846f2fd45f983cf17e1066e22080450889063e1c2910a8147123c4fc40898a464d1200cc38f072226c2003c2850032063c2bd802f000e068c0a8857725be028c16d8407046e0a2404485030a4614bc29884b108da08f41ee8470811347441c285e323e2100c1ad819b2846186c04494c4846f19cc2a192bd046d11c61d2891e880f0b6c00c818f0af600bc00381a3014603be0a891d10aee03bc28185230a5e101c2228473018a005a203c1510aee03bc281852f0a4620fc14480770af6072c19b92df070a248c203847127ce37c47fe846c88e30544068807d06b205cc488440782a247441c2835b0112026c0cd919d057a05ea077c83f051201dc2bd81cb23a2054419b92df070a101c201835b011200a40cd919d018a114415e80ef08e1101e9078923298237c216dc019031e15ec0178007034605448de929b0a0e12c4176814305b6) (ReplayFast.packedGroup 6 0x150c954818680fb07e403e4681a4a6463c336c5e50a0d189ea6f866d0e321a0431346618bea497a210c4212121196629192648c9f3e5c2799084825f5044097887285af261c90b8996811b0ea40be921d011a0b5a30fc57b092e3fb44c54619a7ca4e322d0cccb23710b6e16d850287930f24516457f895649f22bec59b0b2e1aa22aed2c11455152e10792628a7f396c11b450f98fe143c62d4535800e27d4960899c8a3b326c2878c788a3317ac62944f58cc2309a24fc5e91369126624b8582877f04a40bd42758eda485a0e1d10f04e901ce0068e968063125c4d9400d80e600345ad803113662dcc29f849d09322dfc5bd83bf000e05141338b67121e070a1dfc49916fe158c4d9803116e612749528b00806326cc2a18b7b09322dfc2b186eb16fa0e0c9538b01028a15d45b3890f0cfa485ca6b88470062127c41b8b75077e2dc224cc6e716f509be2d0941680e701cc00689c700e600345e286e700e6003413740558102429482690a11e82173c02a448187f24212226c497089909be28f8bc88363236c986408b8fd65412039c00d0116126413385350dc61b9c039826f04e627cc6288711036230da137c6e30abe27cc628849701ba1c4428c8c370fd244f43e781b1185a07761fc88530a3a13d2039c38500e61b9c24c826728ee150c371855f13e62fe461e8c51092e037425286b70afe1fa43ba87cf0ed60a2456581dd04de120427a407382fa0a5c194814f108a37cc9828fe7015a01cc0f880e88a6b003404586e70795132624989e889331b9c00383cb893227ca14dd303016a408a139cc450a1a30b2045c00d04e6022c4f9429187f2214c28e865884e7003414883cb028a1bac62a8385000e27dc19b8543122a125c46887eb0fda20dc91f87231e160a6c14480ff0c7a2b3c03f808518621acc13986a8879727dc40d8b30852300341484359927e3e5a148c563066e0f2c13384c9070a0514375851f13b227d4311883b0cfa211c42688370f263c2c31e8289052254144c489ed03ba04b49838833051a0d64424813302f6067c9f382cb0bd227aa264c5630a86147c41d8847109a20dc3c986eb0c9e27aca8289ed036227a4249850d0af90f2e2b180070dd6147c4fa899d1076211c41b87e113d623bc01889ec878719f44f141b78a6a06da141c5b9104d08061c38200846b11e440c41cd866e48fa006c283001a2d84141800d039a26fa100c66327dd0736141800d039a08d42ba854311a21fac887816d268252fc5c780b50ab2080431e8663172e142c25284c9079a11d422492b90dc62eaa11ac6e3092e08d20e6c283001a2ea424b88d30fd61fcc887870f07960f0c5d58837113618f48878541039a4344a5f8b6d022e02d40d2937915410f2e9568b0685070a0c1e5800d13a6147c3718bec85070f2c141800d13a50a0e00683cb0a9615d4141454b8abe0e445f5902510063e742a593ed0e2a18f424f8bdf17b2045ca6d936b179d0f2e3a283cb001a1574003854307221b8c98d857b145a3fdc48c455d8dc61572304c9a303fa286a2aec9a903fa28b225dc3bb0bba2832254ca2b135212a450643cb801a1d145158391097615d400383ca897728ac1c88377076e1e743c98797221e200c2a18715297e158408b83bb1f3620ac2498a17035e28021e5c55f06ee150c2bd83b7100645a47cd87970c7a14347fb8a010aba4d0c50643c999364c5c5ab43c7a55a2d52120c55f254908d62a18375299a4a9c58541c38cfa535a006c6eb001900663fb881e801b003400c8b63038608d457f8575135e0e542a083c90786142c24e82408387003400c8b630a8226bc0e182358dce2d920e1c39521b100660e18145046a27042a180190dce18644e14235838605142ba86e716de0f1c11a83770a82157c9f59169273e2e4c286850b0c7a2e2c9cd8b9a828b0e1419b817d074a0a5c1e593df27c205121e3cbad072a0dd42a1855f27d653348b487151722127c2858117171206bc5cc41c383861b9c4cc89c1066e270c1e381df0976535490b8673079626c225dc5090ed90f1e4e1856313324b044db88ef1372152ca5c41c38dce070c1e381df0abe08d425d8b0b255614342858b8b03622e6a1e3c541107e2dbc11a90d9161508d624b83c283872c2447486e717590036006857503860f1c4ea82350aea0e442a0939f251618f4339867d118627121e3c6e70abe091c1c887410a820ddc7ce939f22d2127c24e863d0a1609045f08bdb27362f4a0e1c3c7001a0cdc2a185750abe0e44373860906ee187c0e188af1435070e1bb83850aea157c1c893510cba43840e189e7132e06943cb91691f3615742868a110ea717a4502461f8a860e4430cc3370aea4e7c94583c18c7a502a120c3770abe0edc9cf824107821e52304c575072228bc1ba860921be5352304c6730cfa0f2c4f243c7801a15d41c8855f078d0f0642183c0890b0e4424b8f9c878316e494586db0cea0f0211ac6e713ad00363a2800c83f7157c1db91690f2a142c4218a1b242e277a006c6e70a8651d41c883b70f2a1e5c3ce8843221e20dc3c982351356215c4d6939f04821c54a5f84850ac61b6ca6a83c30b7200d4262861f0c3218a40fd800c846b0e44a3a83b70f3a1e4c3cb910f0f2a210c2a18753273e090425485b90c1208d4508886d0ac61b6c3ad94d4846b1d4c1c88543273e))) (q (q (ReplayFast.packedGroup 6 0xca40a98fe7292e038435040a389ea280c9a08c5c811b26042ae8a0c80b715e4076404980920a5c194814f235207dc0f6805b02e6023414a80a305b21f2c9b795208147012402d808d0d562112046c29703da0ca40b9814f235207dc422808d05b2010c901802f2489023614b8329029e46a40fb88450c620fcc43b405b80920a5c194814f03da054c04683a902fa056c14a85bd276a05ec08b812302521a8443781e1047e14ac29682bd0166028c06780b50ac2099c0b09339030e143402d40a3859e0c5203ec49705310126143804880ab05441df802e8093056c19b8049044e01540d280550092056c11393b5066e044c094823d275608f42b082670d6615f41fa844700fa189c05185430402160c2859501032d044e19b83a9292e05ec1a585a3050101f61d4840b24a6038c140405582b60cdc03e81730cb6480c3a593b5024e01240e5816f011a089c1338543075205f435581130826025c049819901c208741b780550712121c1ca849703f5066614092530419044e2b082671fde1c2c0d985430402160c02a850b032e22e410a90a080fb056c325865b0092089c2b08267066e150c1d4817d0226048c0948169059e0b0416881e110de4874296807106da08fc350807d03f210146f8819728f6160a089c15b0cb615ec0468049276a089c133863d0ab60cdc2a183a902fa525c0bd81270332044c0ea874b0502494c10683ed0c4e0d0c02ac2010a1601520eac3a902fa0b3415f81d5243a3732113d3b5066e02342a180cf075205440688277005e034c094949702860114021830e8367121ca3d8497044e06cc434430f80fe18f4355850707ee494c18783438712121c24b94ab10d10c3e0da82eb29c2158c2c185f70fd20d0c4c642eb89c21cb44c640a3892e028a15dc497141a15744d44049850e0122085c22905b1016e2858c6513f630a46338497021501260ad804904ee0cdc02d81a582e60b64021823c80b702340ad93b50a86012413b8267066e069415d850d0a1608f402d82eb18ca30a41878c6685d708f46f882d7a4a6111215dc1a5011a056c2a1804904ee158419b85810fd6443c11e82d9022e32440c4423d83aa15f435941a582b6012419b812926960b643e58476833f27a44ed81a51405065e3f5910f0fd2210c16b92ad152a485c5424049850e0122077c33704790126046815b0cba150c31e83c904ce012428580ef11a21fa43f58843106e3c2c60b9217193903be50c8a1b295627b202dc98f08922342024c08d02b60cdc2a183c904ce1584024865b03aa18f41d48581032e03bc0b9874b00b6026c9f3929680b7023419b865b0cba18f413385610a8616040cb80ef0126104c0ea874b024e1fac41b87e910860ea40be805500b6038410e836f0d8e125c517921713c9016e1d4828124a6016a077c1d501de494ca80827b00b5065e3f58837221e1fa442182d7255a2a1c44d8a928093056c1e482670cba18f404680490a1a142c0cb809707bd065e63289fb26ba2cd2024c12902b60cdc0248719292d01261d4804902de0114020819f0a4214ac23a404982b60f2419b812902f6158432e85430b020f7c6f787eb221e099c31e8197016a012c024862705d60aec24b9500832f11dc1e687cb032e112402d950088931fac88787e910860b5c9568a8c87930cdc1d4815101a200bc094814302f61c249768045204500be8e8802e870f4e2c0f7802901224afa0adc08d02b509461ed81f50a52111c0b7809710dd080e9c5857f005d050e04b817a811b1af41c38143052e053c194815304a246a411f81f70d420232100c55f0a86160c3f5910f0402197c50342018abe150c2c187e90fd61fcc421910f0e1e080490b8aed261e080a0a1c6eb02850aee9568a8884ef0cdc2bb815123a221bc094942105b1050e1438142847b0ea42bb815101a247444378129012a525a0a1c143099a050c11e82670abe09dc2878543025a198c2c184df0fd61fcc3e5910f0e1e4cac9a4949a84ef08f4133851726361fac88787e91086150c1e4921717f216945904203898e30e2100cc0926822fd20a1c23d04ce0e1c9f78559040218f42878143040614f4a8284a5032e1fac1e6910f08ee11b405a844908a2032402083cd04ce157c2d08447085a125c1754203892e285a0cbc53d2a0a12941014143847a0804287838727de1a8c1338277028605e41648e270102085c8504143857605bc0b98197057e42a47cb808109e6050c93390848a1f099c2bd8ca728ee142c1ca85431fee43645a242bba09a525471342778e22329ca3b85430b4a2a4211ec2bb047a09dc266c389090e0e5424b84ba84ef0c642a183a901a209dc2668561145a160c3f587f3221e1c3c48b949a899b034c1c386150d9d08f615d83a901a2038c07086a123a200bc11e815102f6005c021851d071213342478563072a143c38f451d81021d1439292bd0a1e1474a33947c8e4b09ec0a146538ca627aa30ac54302a224b43398741290e1c9430a8c8c8e83150c46887eb221e526a13bc3870d7a0ea40be827685770ea406883870d7a05f49f7874104ef0aec13b836c8e8b1c4495e851d28fa23a454847118e22145a3a0c3a901a2038c07086a123a200bc0a8817b0e33010475b47118fd60cae8878a91255a264a175d4bf13d101f60b9807d0d41058614b832b05d605840c190cc830f) (ReplayFast.packedGroup 6 0x61c2c141a59622266c2d586eb162d067e2a1802f135a2d0458c88590b0504e62af813882ef4a942a1888d142104e695285430012160c3f5910f0ca64c8c2d28a10801305dc24b8543033e00bc0048b1506f62d5ca668b2c8013150c2af81770b061fcc38787ed0f721fac41b910f0fd2210c0cf808d0aaa115c25b802f0dd611f42388189016a02dc05c81390d6e4b8c36382ff0b7218f42518529095e408c46086070ed60f342fe8611101a204c41281a5023250543208009242e147c48b8b1b1602053c437400991662cec37a83a70a1a002421e41a596322c343238629290d04e60178b59162e04e4597419f82ee125c12081778a8605dc4d6819f011a26a437589ab0bd2124c4cf419f933a00bc4cd837b0abe160c4d481878fd61fcc375870f135650542ef4177811a06940d981b702ee061c0468493118228020c3c08d029e0a741d281b70a861554198819f030e17a40e084c906f21ae41ca944729aa1eac3398311051a1c743c6941504621fac13289b483830a1c437861f0a520bfc3cb87eb0f5a073a0cfc12b07d250cc86a4187811a1bac4fa849303fa280c0e089c082ef05dc0c389e282ef1bac0e485e9033e04a40bb81cf84ca27a20e4c9f5025227920e0c8cd02e609420dbc08d005e230422641b3834a150c2af808d0b061fa43f58843242e16944ec814f053a27cc88785550dd627d417f852905360fa441d886f136506962a1808d005e275c0d28493118228120d2c9f70abe160c3f9870f094e1eb44e18287132d067e24989da833309943a94197805e2c9442d8b0c825f150c0974187945a04a44f941778fd21fcc421870f242e1c5c4fb41638a1a28020b0c10d03e9056e7cf90a909da423a0a1cc0d16421f7461140a186361c72046c0a1011a285c9538b44811b1b9c04640a1811a02840a1815b0dce0f2c5bd415b858a27cc9538b2c8287023429e8143001a1b9ca0d910f0f2e1fac46889bf02a7129c4d441438142023429e82c50286054c37f941a82a700bc9538b148287050ca0d910f0f2e1c5c1a089e2828700bc4e940a18142023401782670abe142ca8287eb221e506c95586e71629028601781092a0a1fac8878955021254143f9870f0fd6443c046802f2836266c98e89c50d12274a046c08d0a8602840a1815302c2058a0a9c15b1881050e050808d137218244f640a1811a02840a185d102c50286050808d005e268c50d89cd13da054c4ef8a170752034413d805882a70e541bf828f0636285c38e86eb14310286050808d02a6058e9538b2682a7028404689ec8143150c04682670142054c0ad816191d2147c581415b968e436c5cd41538142023430489b88143157c2a1808d0142050c1ca83c482874a9c5a340a18abe0dd42a1808d005e286c4e686b9072a0a1c4c787ad06421e543ce84d321ee5374421847929aa139c3b4408d8a7a02340a1941b2246443c3f588d10141050e01789c7254e2c32046c08d001a506c88787eb023e14f446885090e2902360ad808d0a7a00bc0a18153221e1e5c3f588d12a0a099c3d68a2d02c6265a0adc15b011b0e542ca83950ac614f41e285630a7a00bc4cd808d02c2160c1ca85630d720dd429e8715076e12e43ca876b108608d20b0c3951151056e29e802f0286443c3cb87eb02a61c5c39d4153805e275c9538b188287506c4eb9317163104be24b81388253485c86e8716824f142c42f412383061812017c2a3005e01ca089c537036d041e597899d14f62c92059c383221e20dc63e8188811b158c1ca871e810f030c1db404d8d1e106a024c0bd017628fa021d2530cda48aa017c57b034601243738049009a15ec9e586e30092016c026937102f201fc06980e10d4202cc0a88341005e050c34b809500820114021920f0e12463c0439023011a187c56b83d105d502ce024804d26e20384350805b02f202cc0e4809526f60e1c89d810a8167099c024804d26e2038435080d300b605e403f80b326f6186490182d922764e2c0f080170082011486a8107011b02340da410795ae187c28682ea816701340bc8297029e09ec8d4408d891e05da02ac7eb221e20dc36383c71455013602486e3009201549c180550666012402d80e101c61c1c350808d2716078402680b3040612ac06784890e1102ce18c88db04ce257405994930a1a150c1398a01058e2ce2059c95d0a86187c059850d29310136164804c811b012435f80550546044c017805b0d221a5c091854301c6038435083330e0e034c18c808d2296041ca4992bd0d3e51f2083c61f01660f44a4c408d8056016c18c86d104c60f7c067805307ca0eac89d85f9011a041c36b85b90576020433288e3049a07043a788170c4a173c2ed901e811b150c0938487067a1e743c988d10119049e4c985430ffe2a42091c3a902fa0b0c15c81cf037d044e024805b00aa236c133854306661c1c18c8113088a048c28694992926187a091c0b32926142c63141138092016c133855f00aa236c19983190f96189c2218113092e2802089c5430b061fcc387833d185902ce4c58ac3058e2a2202ac2870092044c7f3816900aa099c2af805b01661a941d486cd05020d841a9874b0696500c9db82710f9618f409785e30c4e110c2a190d515ae048c88787970fd612640cf412389ea028c401838f1805044e07080e30d42525a059c297029e)) (q (ReplayFast.packedGroup 6 0x1ca0e2c05b001215d42af8e97001a03a64fb805b295a30e42a180e910e9070631188ba80e728b402dc1b100e61b9c02d41b38292234a02dc6e300b5022e50b89cf221e022a076cb710a8603b206cc0070011016e0d880d900b6002400382670abe15040d981c1090a15945c741c180b628344df8391037f052416541b381b2016c004800704ce06cc0dbc75511a506ce050855f0a8226fc50b8391029216042f4816281b32dec02d8009000e099c0508c3d13e6157c2a08565186e036453088d30fd21fac89e87cf221e03b46168273036503662a080d90bd209ca02dc009000e099c62881b7145606fc5d4805b0a8619cc46887e90fd61fcc89e87cf221e1c3ca0d83170e2e32646458c2301da50dc63b80d30a1a0a420dfc371103e1e743c995050b0a326463b8371103e1e5c887854327da03b464541b798a228ac1a48a80836703740ee41b1850a0022047c08f08b1069605e8b24833f4e1c5a48bfa829b05346204197919a4dac0d780931101065603f88cc8327434c43a417d846218e20bbc50d0e9905b624b886882a70dc4a0641518d721adc658414d8a160be20a4c37b0fd61e7c3f9414787320e4c5fc414386e249e201fc03f0e0502ce2a780b2821f155428d408f811e043a095c07316bd049e1238008822310440c9410f86c218da076c3db1d8e21d408b80b521a903a624e92a281c7158409340e18c565412068d00d20e645747c240ad9002224a046c37903720232054c2b3049d028e3dd816d099502863d89504811b0c7415a407da15641ac2318e8080ab052414e400980123a5a017c38f005d014e1cf8602807f060401f402f86ea0a3c050401d9866047c5df4015826205fc087400980a600241d685790d7e02340be802f003a23140a888970956140c00a942311be01d4465947101d20cd405685570dc10076029801d001204ac02a84870dce125c25489be80ab007400482670256150c2af8053001a1b9c2c180550fd6443c18b9299167d01562af85430b061fcc38787eb221e283432981530c6a11c2029c01d001215e4046802f025611f42a180a301c2038c08686e700a6121c02a8151112e12ac281870901a2525c04c843f09be18f424b88690fce44043634055803a014c24380090dce028c04680e1025601f40888097002e07bc14e849702860e3c25d4053801215e437380a301c60234070810d0256014c0a884ab0a061c24054843f09be18f402a40a980a6028c0468009112e1b9c07180e1021a00bc054949680ab150c1dc8543005e11f402a405380121b9c2bc80ed01460234070812b0a8600bc1c586bf02fa099c2af8053022205e404c8017019a4f4c1b086370b061fac0da832a822306c422240538012099c2af86e70af203b405180e3011a038408680d3003a04ac2a1802f0716014c03f817902224dec143827f019a0c140da85f7132504468d694a109bd014e00e80090dce15e407680a301c60234070810d025600bc1c580cf075a1afc0be9497032a034414e86990d260bf40f081bf07d6137ca18805281a300bc054c2870675028e00e812b005e0e2c00483ad0af21afc04688c51fce099c0a78169036203b4373939326f646b411f84df03de3f241f1807d0abe150c017858301021fac887883701a2028c19f80a881a3143424040a993924ab4587401d811a002400e80d11189007600483ad0d7e02340be802f02560e2c0bb8111003a00bc0468009075a15e435f814f0dce1a940544111805e0234004812b02ee0e2c2aa83ad0af21afc37381111fce0384071810d030e46ac0e281e6815315540be814f029a051c01f851b285602a200ecfe7003a508c8d786e70e5e1a94a388e00830f155426e84df095e0fa4437411182fa053c0a6811126f60db48d6823f021a22c40f74177a61a0022095c6e30011041e0b4812b024a21ba01fc5550a7211443814009811a0024133857702a247d401f8177030e065c24b85430ce6158c2c194870fd6443c9528106832f00fc046800904ce061c017847d0aee05448fa867302ee065c4348487072a53544238843091e26844e5941528861c720cbc03f011a002413381870aee05448fa867302ee150ca43853513d5061e046800904ce00bc375819682c3071c42340d181a212ac2bb81510a061554384807501d20f6c23740d1895615dc0a8850307520344384807501c20582041c4ab0aee054428191f50bc605f435e9165089e020c9f98709069a0d3c9f74177807e0e240bb92a7030d065e2bb815123ea12ac281817d0d7a155c91a819727ee0a743848075015e184a0cbc57702a247d425585030aae1ac426e84d9025604947e4805710de14fc0ba822d0515061e2b0819e807f0234004855504ce15dc0a884ab0a06061c9fb829d0e1201d41ed81f50e0600fc2288474830f023400482670aee05448fa84ab030e15ec35893f30e120d341a793ef0de5061e13381398aaa15dc0a884ab027105de4d68187071215840bb4187811a00240848151145a1554255857702730e3422787f08013002409c8187092e123c4d04187a54e061c09c8009091e00bc4e589eb06fe157c0fe89b7050e263419087ad123643dc3ca879708f2210c95c84e729a9061e09c8009071104e609c80090abe00bc0cf8187162a26a442d8b3e830f150c2af802f034a0dec0c394cd032d061e1bd8543133a) (ReplayFast.packedGroup 6 0xcbc89182c4893301148da44978df60fbc022817a846b093c1288273046a506c0a9d11102a5124e9a0836e826b0dc409a87830d09123e05e82268423298428c8b7a841308446f48ebd04123ad2108c2111bca082c6f14211842e0842244d4832295121e240841f1c61121604094e328ca3812240c425084210d420e8e24884310e421b8420884b1aeca4c843b084a421a10cca37153217ac5674213842637d410c8fde842708541098e2488fb1674825447989d613b47d74471a012082c0d9446f869e4f3222fd03b20a2117c736446d9be22b2a233c32925a50d9e1b388d488b7511c36c85d70a9e0e0c35b94ab076e11ec32187970bf61fd488782ff101a4c0c251861108b61ca2132c26515261bb454844439c9a391c10c8dd681531cfc39e87710efe02a21b2cacd1552448c563421b86ca0014169405380a6086c0508443050e07e41ba881f0f2e1b8c09394150789118e887837501764cf4153829c8437028402981dd08860a1c0fc83912895070e0e183ae809b0cdc0ab8059009a195c10d40d7849a035a226c42f225a12d2224c5fb1109001e003868c8887001c353443d800e1aba218c0070ded10b600384e8860f001c183441b800e51ca208c0072879101600386de87f7001c9c243f3800e239a1f5c00713c10f9600389bc87b7001c58243d1800e29221e5c00717490f2600388bc878f001c4a943c5800e32aa1e1c007190d0efe00389f08773001c64243ad800e282a1d5c0070a290e9e00384a08733001c497438d800e14421c4c00716d50e1e0038bb486df001c6054353800e30021a6c00717ed0d2e0038c1c8693001c60f4343800e30821a0c00718c10cfe0038a14866b001c5364333800e304a197c00718750cae0038b94862b001c649430f800e3252180c007192d0bf60038c6885f3001c53242eb800e29a2168c00714a10b2e0038a5e8593001c47f42c5800e3132161c00718690b060038c2a857f001c46c42bd800e2c4a15dc00717ad0ae600389d0856b001c5ee42b3800e2f0a14ec00717cd0a6e0038be88533001c4d34295800e2d42148c007167909fe0038b2a84ef001c5a74273800e2aba138c007153d09960038a8e84a3001c55d424f800e2b22120c00715e908f60038af6846b001c5734227800e2b7a10ec007132108360038af28407001c5134201800e2e320fdc00716f107e60038ba283ef001c53e41f5800e31ca0f7c007189d07b60038a7e83cf001c64441e1800e32ba0eec007195907560038a28839f001c5d341c9800e2d4a0e3c00718e907160038c588383001c4ff41bf800e2e120c8c3a10ae218b44238747263e064433983fa836f08541078fc2836740c47fd820720b906c67e591c51f8d01a6034938e833319ac31d40a7814e51120cbc395127505de28187a50a0905b636086c300e1059e05d80bd1515058e9de930282c3001c4f889e1063627420a6c007195e30845f48713192d052641d90dd028504be2b483950d72153c3d590e510864fec972931f250a13c41804127800e2f92076c0071656119c62640778d6a01dc0768431085a41ca076c439298d03a60038b2b28de2f0a071c00728c503860038a2481b3001c63840a5800e2f9c60f870d02a502860038c4a81174e643634073800e218a02dc0070149014e00385f080630f0c5164019800e4da2006c56b0b21002631e8186800f06c400385750011001e018801900a60e5402d80071d2e04bc0064007800e3a5c00689bf0dd627040a48265093d016e74b800d072a001c02d80730dd6216c0d98b9080e7001c74b800d10b62e3a02dc0071d2e00344df89b70dd60b2c0a489c080a700c400c8e97000e00344d980730a8623443f487eb1086443c90b8ec701da2d9c08b84130a1a0fe40a7805b16fa50540298b7a80b7016c375832e80633a5c003800d00b62dfc4e18031036e2eb2029c3310e02087c8214031800e016c3758baa80333a5c003800d0a860064029808b006203841ca8b9902922342045c0071d2e003437580e1172d01ce42d8b72806300c45be80e316e9014e0038e97001a016c0708b9a8033001c74b800d01c226e2003c0190a3e001a00cc0071d2e003400c8e97001a001c0e08e97001a001c02980090aea150c1b8807301420994989808b0dd6065c501408b82c620ec0b081ae80e715d404586eb00e5014e2a185630142160c02986eb038205b2029c60b141900661cf80190a86188c029875113d2121c2f4800913ea27cca26801881430dc41cf8f9880e7038450c4019801215d407089ec800f00242ba80191d2e003400380730722121400485750d8a0a8c02d895102920662039ce97001a001c00485750142157c093801908ae0df42a086b700b627dc4868c410aaa245446887eb106e0bfc36386c9094614bc32086430e524dac2fe8c310c2205dc40686210fe9006674b800d000e0df42a086c501b2077c2af807300323a5c006805b000e1b1406c81df0abe01cc1c881bf142101ce02d80e8800f071474b800d0012053400380731d2e00342a18371003101ce02d8a2f289a01ca003c371072215d42af80070546016c2a1881f0f2e45a48878ca70dd6059a0a6c14d0012016c62a944d18a5053674b800d001215d402d8c55117e05320e2ce97001a016c2a180090aea157c0e281c70be6127464786eb1919071e02d8a2f0dd6)))) (q (q (q (ReplayFast.packedGroup 6 0x1e67508ebe807f12ac03c91f5029600fa0eac4791f4213cc85e41cd9f224244277909c838f140429c40a38a8a028a0e2c48d01b1011e02892eb008d05968cd914302ca01c4227894b048600a20b2c13d0d2a18cc94d845102c9070632c927108e61414227823882c3383c0b08de71c7d037e1a380df12f9047e563811f155101de03b844701b106fe2309288837314bc259823b005106761fc80d8833320ec14d416181ea03cc6ec4153888a0dcc06c414988be399c22e8e68828b189c06c40ef879e0362057c0af0edd03660a280d90de20b0206cc1450de203bc0fa86eb01b103be3628149071e0e541c8839301de071c0df849d05f105260a2814901de054c49b82fc82a705142a786e7038e15a4a3f842d288e1b6433981450292230c0774149828a052413386e7085a04a40e34149885a1c4c1a0831b028a153c0e086e70956071c213874911f2045c12981c4828b28046168375029231e40a28a670ae216445c38153050a2ce20a9c8eb185905260a280d902921b9463b41499402299c58f8c2c828b068406c4049809219344bb4135869e0d44112816f061904267fe94f281df2fc44ed80ef28ba2952077c1a106a5038e1f8951f07dd038687e85c503c6133c22783f0819b016c00fc01f01c100be371849c803f007c06683bf07d600bc18f8289043900be00f80cd0dce07541f583bf071e0dd41da8795050a210c01740cd877e007c0d1814505721b9c0ea828505120f940a4821c805f20ec1f2401f8dce068c0ea80cd077e0e540178287043a038c084814f0662007c42286eb0ce64a2c101401f853208741ca82b906421a0c0dc801f067e0eb43758a3104063f2c43f8f5881c720fc3e182b90d060cfa017c1d5034603341df83eb072a0a640178161063e08740778275021100be0ea83bf06da0fac1ca86b905320dfc07181970f5616fc017824b279100be1bf802f281a0ae40e6879681c707541df836d0d8a0e542b6829906fe0e2c19b928d0782504a066c29906fe068c0ea83e5073e0a64118856d0d720efc07183eb1076211c427871b0e1e0ecc17182e10199038e0ea839f04621ae4071828d0f1a1bac3ca94b90405038e198814f074a08c40ea856d260a0c440ed8673019b188c1cf826d0db902360418939072602349f4941a811b10c404689391932020c4728b48810710c4041808d8342163a041cbeb12720ddc88289d2806f055c34a829f23ea0662004c36d00b6002400cc37b06ea0aca004c36d0012006401b82c30dd6023201bc36d033a006402d8083006e0e1c159934122221ea201bc36d0012067400c803700b6020c14280cd069a124c1c4910f0f2e050a066c0bd26021cfc88787230f2e1ea49e181fa81070c1c1398251044e093c0a99300806f1b8c02d80e3060e00dc05f86eb077100de13f829108224d5200cc36d001206740d186eb0dc6016c00c80cd060e104411a83150d06049a00cc0cd00b60c1c37586e301060cec208826700321a8c01b8d81026a038c4608a3107623f4c3ca827701b209341248e6f0f1a4bb421e80851c2d04d61838285067a1e5442181f7242e0a6c0e7813504790676004836d050e0672071c0e306f60aca0cec6eb051206720fbc3790685067637180530842016c19e80e30f2e067414d81cf054e07220cec33d0f2a210c1bc413381b603741e8410785e23a8a052c3cd088d023602986e3082201ce3a483b880130db40048073053a0d24162828707961c5c3cb846305120a52004c36d04820f141798349001207dc039829d063a0294162400980e60a7418e828f0dce0ea40f084a307360b141b887a90f2a1e5c34187810f1a443c3be830f045e4d041e1813903be19f4a2082f50266076c1428281052a0674046810700110bce1b683c504820f2c2028349072e01cc14e831d051e0b141b886830f5204d418787950f020bcc09984bb014a07da25dc673287e077c33e86e703c10db610186eb01c102c6058836c897303740fd44b5817a12d414844b786e20a9e05d82a6893b1a240508689093a0634029828526b609da24ec68901c1121e02d831705651206225849108c9110e16283830a7614841df81a3084a155416180bd2602028439c873f0e86210c3de88410d8e18f4225849108ca0f3426f81070dce07ec41d81ee884b016c24e442184fe07ec87a81ee86f320ec0fc4373884a120421084871c4506c60d88af88617047c51942458b3624720d8cae90c8a2ac20c6c1a300b60a74162814f078a1b9c143833103c209041ca832106161a0c3cb830f221e1f0c9a0826707860a1414a8a31017606e472b81b129d2230420540bf817e06342a682c6831b0634a5a8772831b091c0748245058a033637580a081530de4054818c817f02fc22b82470632014c02d80cf06e60de425b80e90a9a0334221818d0e7e1dc412286eb0589110e02980bf055e047c72f832f0caa0b143658244819b093c3e592052416033426f8443023e0cba25bc3730642014c373946704790dce02d82b306e64c8c887879705660c1c02981a30d1222b414d427184e204ac19081fa896b02ec06083ac895f0a247e444a98bb649ca0d2c0bb0349129e444804f29f5129625281fb073e07ba252c3950722073a251c6b90d6e0782250c12b28360caa24fcbd906363032226c4c3089906b61ba81cf053606b4180449d8566) (ReplayFast.packedGroup 6 0x12e431193c301f207140ca82c2817f12940a680cd0032007c0a786eb053a0b141e580bf07860edc3cb879b221e1c8c0c281170e0206bc03f828d020102fe37581e1062e1ce489e848a815302a40668019003e1bac25180e9017e02ec13f83db0ffa0722074c0a9003e033437581e1052a0b141e5823108c61dda05fd3030e72443c3ba8797017e52e40fd93ff04fd02fe981910f0f2e1cfc3b8854f094a0a6c0f781cf03920ec4152817c815305343e1801f019a053c3758287031a153c054829b03de072411e8321058d02a62a7801f019a099c054863d2956093c13f80bf267a02ec39f872311820a3404281008153153c0e882b5221e1e5ca5c82b3049e09fc05f80e90176061c08b817301522334428882f033a084a15ad303075e12d408b81878eca061a0c9c11700fe1c020a6c01f03260024362842505fe007c0668193035a10440a641ad80120a6c15f82b3070e0e540d694b8829b064c00486c5019a007c17f814d224652e41cc8333035b4fac0cb4193856a028417f80cd0032064c15a8053094a0ec40d687950f2e210c887883b09410ad60c980cd05fe1bac15b82b5053a0a6c15987fd02550ade180830f065e1ff419542b585fe064c25280cd0032506c8878797076e0dfc00f4193819a0bfc143834903260a6c180823d0d060c841a282b703ba1bac0f041938692033400f8019072a064c375805307621e5c8878285062a0ad498b82bc862b506c18a4193872a1ae40c6854f295652e49f587950f2e15b442181ab221e20dc93d86db0c52064a1a4c01f06fe028217fc0cd005e0024373854f0d8a014c21880a10ece0dca17ac4711fa108de8f88236838f02c40e34291a2b20bca141c5530f5d09c6138834903c609448334271a14641d41209092849b093459f425fa01641bc0308eca847346548aa8474844f36941158db4810f439c04340b1816214e20dfc37b15e1052622f81bf029105ae2cc83e708a904fe38493f68267055c06685530652154424b8077019a055c17f402f803e00bc3738053044e03f41468133077100be3738053044e4eec113801f019a1b9c029802f027e05ac13b910f003e089c25b933d0dc60bd20b5c2bd02564c643cb86e308c504fe01781a3286e508c09f8289261a4f9c34d88db02a504fe9af930d0d3605ac46d813e805f00bc0d142278dce02820cbc56d072a1e543cb8843221e20dc93d86db0cee064e2eb861702873c2c971933d050503f607e80a50132007c11c873f0f7a153405e8481079a01da07ec0a505860a1c100814300a61bac07e83c282870b0c00f80a5019a0a1c100839105760dd41d88797096e0a2414840fd8ffa1b9c0f340a581fa007c37380a5044e093c24783ac814b007c07e80cd0dce1bac05281930922007c0a182c2814b007c07e80cd0dce006437580a505860aec0a1c3c303ce0c843fe819702860802052c01f0896153405e93010e7e1c8c3de810108ca01fc05240fd803e033413883b904be03f4127425f84e20ee40298133819a006400f8133260202f473481a3221e033c2db825f04ba1e5c142919d077e0ec2138c01f09220ee20c9c4910575050e14284b48267033400f831900324d4a07ec0bf017a03f205fc27f017e0b0a07ec285019a007c07e82c3056612e42a6819281fb033400c801f07661c8c07e80d302660efc0a18797221e08e406e82008287050c1d893c304e10efe1fd943709490ece39f879b0472050e15d814304010eb611e83950bb90eae267949087530ea476d415b82b6193c27784eb1f19045604b809302290ea676a84ed1d490e9e6ee81d51bbd0e9673f8ddb04763a021cfce7904da3a021cbca37159a2ad4562838327e10e4e51e819714750e3e06d8a60871b0e341c78edd04a23b621c7c1d504da3b521c6cedb1dae094c7724389871239d41258e7a871309b406c8e70870339cc74080d91cfd02be2a884ab249202bc29c437f8dd610921bdcabd0cfa2bea1a5c6c500a60334050834b03ba049c1ca9413025215b4a2386d90862506413340078822079c003874886e70e1c891833286e31f5c3ed42fb85f60b8a1b6d1070f66455c171436b8ba60da61719171053d0d9e008924a85df0bbc1b3904309e641621b3c4ed08f90d8e50689a90c1a28aa1a9c97d051e29aa1a8cc8d196218345ab4335866a0d4c52e83510dd229ca1a9c6eb14dd0d46538854f06ee0e544bc90d9076e29043ca884310760a145234349a11209248364341871220ec1a1433f93e60cde378801e863b0dac19e4311830205fc00b42ff8a4624b4907802085fb26243b189968067154401942f9a0fe078c85d41f58ae607d492442f5831a0f2a179c4130bd90b8e20983aa85c3104c1d342c188260f5a15cc41307a90a9e209838c853f104c1ff42998826163206cc42f01b1021604280d8851f126c06c428d892a036213ac42b01b109ce21b80d884db108c06c4253883e0362128c41d01b1092e20c80d88493105c06c4241882a036211dc43b01b108ae21c80d883ab10d406c408f86c6023a0cfd427033d07360ea81cc826b08ac09a4239a682121a11ac36906cd018603084a884370d5c10d422f8dda033210ec54f05fd080e0b6838083ef3fbc03b41f58aa215cc45284ab29f6178c26d914b002203820f1c42901b1041e2a7939e80f301e40838ea905ca3b22083c2e7020d)) (q (ReplayFast.packedGroup 6 0x6b415488150e35022e02d81a30dd605340458139051203b2045c6eb0dce07bc162854f06720534017834d07360acc1be82c90886128c0ef92170116211c31e8641221e20dc1fe86b325c617fc10e9301095a050c2e686a881ff481c98140cb89660082058c44109ee162c37885730a72001407f407382ae013405886ef0dd2011c2b9883d0a0e4a6c189850523e212cc1d1802904fa05ec21f828504f6022406784e2808f0a1c023405995622be48918ae8802b055c02686ef0162161c02381a101d60a2c00a8059019605ec111811100e604c423788fc8223474430d89030bea11ba065c093087e06e40104059802a1bbc0ab8587009a011c145858b06261a5431780590ae61104223847709ee05cc11a826104d601ca00ac6ef02ae161c02680470516068407583130d3a1a5402c825d002a4d7c03883dd2672111c33582970229005637781570b0e0134023828b04ba02c4189869d0d2a543c02c80cb28a2090c055807101fe09543f28015026224c207fc58b0dde110422385cb246a05cc10d866a8163025c24c8076802b1ba4026819b009a04fc379857302ae011c05880210a4614bca7f8531002a05ec049807f00e6068409e813301d60a2c0dc80b501be2be48df8992816315cc8f8823729fe141c291852f0a62468400a817a80e704fc3798573006e011ca18889f0342013422380eb111204fc2728173027a037c7768ed31dd6113474f4047827e1bcc02681570132503c03b8499008e03fc039404782ae013409f86f3013201dc24c858b02a650ec02392eb02c604448d582cf016104460ab804d027e1bcca1d809900ee162c24c8153008e4bac0b1830506120a2410285730342139416f811106ae056405885af07ba0f84067808d02c9044604c815309ee0a2491a81110716044c0e341118132054c1448499080650ec10284e505460444350845101560fd42d7816b02fa173c8bd88070f12455c07580df06460b8c762417d81d60eec06f8e4482d70eec07580df1c8505960b2816b218e42bc7fd81bd1d1905ae14c880722ae0eec1718e8882cb42cc8648fb1218638ec7d98e8e82c715cc94d88a50a0a14c425884b3002a0eaca68827c827f1bc40a2413385ea06dc0d9412ba15e41c406c90a681c32224a7d84a70ae6002c095404d81c2054c0ab80e1009a24dc0bc8145034253fc0998173027d053e2629152827f1bbc09f808d211a429c13690ae827f04fc0a7825321760a34494414fa0863cec84b82af010504fe0ea8251011a426a09ec6ef011b24a4046858e821353a407dc28501bd03860ab80e102f2087a070c14502ae43cc084831306520cb403b8175009a24dc0d085730a0a229437486ef01c2165c92583ed00961962070c8a5113e43cc189831905ba452c00880e30cb202d4a74828501c21b5c10c833d07261e543cb90e5106e3eec07d4109a1e61a7427d84f705ba04248a5412b8df60fc40b584d4821304d403b800b021211ac2db4109826a002c34d813f0346162c29c807700361a7433981570dde0424095832d045a05ec6ba8fc8825701dc09f804d027a24dc0ab828b0f960e8c14084590c36060c186816b063205d409589391252009c2c7412b8dae0d940a7828d004e3d1c1858334821301dc09f869d0d3619cc026893702ae0a241428109070a096c31783190cde058a084c04d027a24dc0ab8165052e0ca4095810882cb227c237826106c208d418684fd0632058e07086d7029e19c41468ee0829f0bf44b640e1925206c41a38208809b055c00581450ae6013445292490d3a483c8a5801100ee038409ac135029e36a411d8cc4829f09cc0ea8cce826b089c664404d828a1bbc0a285730342002c49b81570cd6520c0a781731a9601340108355070a0b3429784b1075609c404480cf026a44541c6836302c61cb40b280f3049a02020b2c3891d09058e06783bb07120e041288e7c829f24dc335832902ae05ec80a8076828b00bc0d14133865205cc2cf82d9069e548430d404d86520a5c095815708ce46cc026952106261bbc9db412b8ae60ca40ab812d2492087c23340b18d3a1a3c194829702ae20c4058832706ba0d7c07f812b025a07d2095c6ef276e0424093c17300ed03fe0ab832706be0d742b98329287602640968447045a054c2fa85c908060592058c6950dde1a3c194829702ae02c4a1d8099025a111c0a9804729220b52058d1d1052e20c40f8802903020c2437785730d1e0ca40058133016212ac27b93b7021205cc0a240f9866e2832074c98d01de263a06eca0f018226aa066c2eb005e0dba054c199025501ce257822c805f00bc05481dd00e602a40504073819a02a4029801f072a01ca066c01f0152014c48b879510861e5c066814d024e037413b88c1017612dc0fc8287041a0a34042831c81bb0a141bc40bf8c52050a054c0a9050a02a40a680cd0f86006400f8267029e1bac25280bf016a02f407481e1058a0f2c1e193b90c46037444c81c481d30334133801f01d203e40f387fd040103e62a784a5048e00642aa93b90ace03e409581cf079252aca2386db0c82116a07cc0dd0ffa0a3407c80ff0e461e6c1db40f9810a0a2411e40e9803e07bc0fd82c30972188c9dc828d038a1f043e2910f0e4e0ebc0c980fe817f12940a680cd0f86006400f8267017e4c0c39c873f227a1c8c0b181ef03f6) (ReplayFast.packedGroup 6 0x3d0c7a8845d00c23c3c00f815e80c305cc272816f003a025c02b8f431ea201f47a9845d1dfe0c4403785c700c101f600f889c80c33d442dd840109ca1f3478e82e500c60b8c3e987d12272490491382b880af130c226803d054e1f4c89c872b058216bc2e185bb1f56015c7fc405d888200ca02bd25b0546075a019c05703aa00ca02bc05704a2078c832405780ae41aa00ec099009a024404a816f019a02bc05280a900ba0074925859722960b6a00ec01d013205bc066808902d6140a01fc33501b6273201bcc0d015a30da00ec173013202540718129009a05e4052803f006e018400e8c3700fe31fc2a4822900fa040439094be80fb02d45a183ba803b04a403e904d1e82127c00e407d825230dc24f90351e4a130c63f406182e6026404a80e3014a01840f181d500f902b663f8c8b0e262f6203ec289019e0eec73b4061813202bc0b9809501c604a4052809102f2028403080cb0912042a030c66b011a04aa01fc0a502e6026404a80e301f200fc030872d0512033a030c0f90512033c030403f82e604a404c804d02de05e401f90351f06278c1728225201501860f181d520fa118473b405d819a02e4255817325ee006c9888022807f00dc04c8457005a03bc1448457019e268c0608380806f02641478457005a00dc05380bd070100de04c828f08ae00b41028229010200dc01f90f3019600cc02bc249210d00fe22b805701b201f4856901f007e3b7202bc457214a1cb480e8edb007f033c03082472a4500de837906d20d600cc879825f21f202b2019c0cb04da0364830401fa2560b8a00dc01b024e04a200dc01b0956059405480af0066007c0b78056806703340b891f50bc650d419491aa803f006c2e284d70956059405c80cd02f605540a5815709fe007c002916700a200fc0c080330a72100422980710ca206140eb401f8956059400d84d702f613fc0aa85c5019a007c10d8651007e00dc1f18401073a090c0384037817200cc09a801300b9007e255801b09ae05ec066815702ca05644648df109fe0554057826f03d200fc00f83e32295007e26b817b02ae033405c80a1015202bc4c985c50cd207a40aa863d073a16a413c839722aa02ac06181611562041c0b1401b8956059405480af0142033407680d301fa045408b817502e605a48fa85e300364e6c1f3804d001604d487982dd030a11ac0298df11326058452b8ab102c6070c0898ace8037034c0b984ab02ca006c0868403026a038200dc0d302d212ac0b280cd23ea178c092817302ea045c08a80fd01da02bc05c80a1003606048a583e102da007c91a8453015601c401b8183030a014c021814c830b06140ac4183815e12ac0b0818300a6061614481d88307056452b80431be20e5c55881c302c505f602d8181223105ae066920f25ed0596010816f02a5058e611831b18a104a62558128825704ac17c81d504ea41e2088c2d900b1015e09c805702210566490822c829b37c44c941459d16378410b8e5c827f04fc0a290a504da422a0a2c1d504a6425209fd0b92132094485640cb819641a4831825320e5032e065908504964282065c24104ea4242003c0cb000d02c6058800680e701cc0034015802a001a070c0e1000d04f61418006827353fc00340218042001a019c033000d04a68a78006823b44fc00341198d16001a08ac4a7000d038e0718006822706440034111914a001a07fc6ad000d03f62d6800681db222400340d3a9f6001a066c573000d02e62a88006815f1bbc00340a98dd2001a052c6f1000d02860d0800681171bb400340858b16001a034c589000d016e2a9800680a7001c2a88906805f45648bd402580d2465200fc0070ae602ba00cc56d06ee0ed494690f7282616fc21387950cf619dc33e86170b721dac3e484bd0049002644f8076800f007c02d808b034600bc0048085000e014c19e8797221e0a2400c4085800e08340458007034600bc004833b0142014c0a6833d0f2e443c41b934126060ebc78583b9016a045c31e9337010a0a349c880d327960582050c02f0695022e00380a080334cf413b40078dd60064003814d058a022c2f480a48117022c0bc80a9029a001c18182cb005e006402d83070dd60b1414680ff209a413c05e80d904da0b0c81a9041027210ca045c08b00b6001c00c824f02a601dc879889f051a1212045c08b029902a60038019049e053403f80850117233407e4007860602a400c814500120ddc045805b060e0ec43cb8837221e1e543c086eb0dce128c0a680b9078e07b41a1800726820ebc981933d25c63c2c09c83fd023a02dc2dc864103be17fc088867f028502e60548019028a00241bb808b00b60c1c1d88797106e443c37580b903be04a494588d70cf219d41f99341267a4b8c2248f0a817300640a2800906ee022c02d830707621bac37384a3029a1e5c887879506ee022c9a0840f035615540cb80cc815300640a2800906ee022c02d830707621e5c887879510861b9c375814d05360e1c90b81df1c060b4409c93410575022e373841b005e104200cc08b0dce068c01784110012153c86c805b00321bac2518339076e4fac23d939f0f2a1e5c2dc863d10861e040d5910f0d664c0c33980b9016e03b41a080a90223443c1d7811907fa221c17b85ff00c6184440886fc81db00bc004910f260602dc1d785b904c6))) (q (q (ReplayFast.packedGroup 6 0x16ec22e8086807302840b9816f0006007c002807d012e01fc02481790bb600e477e8f7b1f4600f42dd845d08fe0ae475387a301d643e47d08263041e079201cc0a102e6000c00f800500fa025c03f80490072018c2ed81a908ae1cb422e80a7288a3d2c773809d007a041413486f90eba07aa01cc4e5014205cc001801f000a01f404b807f0092176c049801d02f211fc01c805b0472015a01cc0630072029c74c8ee70b76021a01cc0390b5e170c2dd8ee71fe603ac14292028073018c0438e4b1d3200e407582b904c6446a043c03d020a490c15c40499e3640a4815803d0b76117415c87a710221f1c91e82e1048e022423b80491cc901fe03e8005003e000c0b9807f010e3c6c814902b007a16ec22e85fb05721e9c40887c7247a183c170847f1c11021e001816f02f2021c82b82e51f49021e0bc816f00060014043807d0622024c00f81730252028423f805722aa039c121929d019a02140588202810f52a417282e71f5101f6002801f000605cc00e816f02f20284272911500be09d4772847f2171017e80e90a51e823e5c1ac8edb00c6176c08282692386050202bcebb1d8a3a6476d8ee71dca00f422e85d5041e15ba002c17302de0074340804d05be007c00180051e9a3e9401e810509ca429485f85bb08ba0ae43d192410282017c0328ee9081a4252002c0a502de0074340817900e605cc0b7801d0d020574026801700fa090c2f3812902f21a5403880570d7a001410d866b0b95015e0b7801d0d020c1403e84f7009a05cc0ae801723e20e8c1888003014203340be840d00ae02ac39680f9050a2cfc0248e7f08fe3902024c04911d6069203ec16f003a1a040b9815d009a005c18885070042468418483050a5e14c413d805680c3041402ed1e1053d015e2718259023a033a00fc003003a05bc0bc817309ca40dc7c28f33020a015c02e8681009a007c831806520ee05042ec91c10f660a7a00fc05d081a007a02ec16f003a000c0bc903700ae05cc7998f85020a1394806806302821cd43b080d080af3e1416f82e50d02403200fc16f00063e14766805f02f240dc00e817320d2015c00f8e7480af41dc83a806f1b163ccc7c28d8909ca0104044809b20e616c42e7805720f601742a5900c80bb494c184830504b1015e174873500872024179402b841e4b7200fc0f308ee1cb407c4003803a05bc0bc81730142139402e8003009a494c00f80431e423ddc7ff802b05e2483c81f402b80c646247e281a7020a01bc04d80411cce00ac91d87310e6a1be43b0809f1d82039413180612079010e00f805d00de0074001809b008200ac0269253231205cc094816f0142139402b80431f6e3d6c72c81a900c6041417281410e621cd437c8761013e3abc07282631fb201862ed81ea808702840b9816f003a04a4001804d00ba4624929806f0136010400f8057005605e4155806114ae010c03e8ab113262af408d874b010e0b9472980bb017a2a440c78ae0810f069c7b58e61026e02dc05d86f50e9e06ea030c1292312494c02b86e700c201f610a8207201d0186155806f01360104015918900c2021c556898f158e0b64117863d15d6153c03e408780de026c01580610556069c03f84c5097e021c4c4811f146e0c94117811b0f0e1e2c566875901aa38240dd408780de026c8c4808b010e26544b68997070622d2043c08b008201f6061808729562acc3a5807c810f4e7c57e407da4a652ac51d857100fa0b9473080bd01762b8c0c7826480fb0dd451d80c3010d01861558ab9154e2ad48c18ac1097e08bca558abe80af3bdc7838f15040e0b9455a8a35130e2ae41ba854903122af439c86e7004b43940cf401f80ba01bc00e8003013601040269253231205bc0b98025003d010e61e8ae9063e3052012c0d903c60134094847701023d0c0f184c30556009473180d72041009610380e915ba2ae405e82e51ca9007e00180d903c605e48274003803a05bc0bc81730142139404b8003003e015c7928f2b08ba009474980430112091c79485b508ba0974782815f0f4e204491e8f2c808711dc72380f301f1009601280eb08ee010c723401f800605e4050801f1d82009407584770292399c021c0f9050a06940138048803f000c0bc805d207240ec2d881731e4205bc7bb8105003a139402f82e305f61f6416f880924a60bcc2ea8ffe80070174188801d02de05cc2728003003e01847c381050086403c172806305f5010e272817302de0174001801f003a0c440308f87020a01bc02182df081a3b3c02f82fa80c3100403784e505c61f4c3e8872b0eb243e49208f5f00c23f5c7c4810522ba4044021822105be420491d82af098a000409040618b62139417187d910121f44920829905e6083c2e7901300de139402182df00c24bc47c54061881a3b4200fcf351e6e16c417187d910120bcc2e78f38800701741888097080201bc0b9801d02de02842728057003e16d417187d30fb244e4404913700c201f400182c122e607cc04082211e31000e27282e30fb2202489b87d3101e00040018039012a3bec78c82fb05be010a04ac5b508ba0bcc2c985cf0c22091c72880898192033c055811c80fb139417187d3227216d47a28f1f1e223c0441c80430442393c16f8f55004a130474e82c100be000c17d4061842a0a6200fc4e502de007404b805702e6) (ReplayFast.packedGroup 6 0x264c01a8ae0806f054c27c8077015e03342e285c907c2029416c8159011a00dc46486d71472264c01acab1028e1cca00fc3f50013029400d40058002054c27c940f00ee03341ef83dd073a05b40be40038002054c201940f00ee02840b4804f014a006c002852f096612c427b80a900e600a400483dd0cb2031400191951cb6084406f8079003d002603b81530bea056416b8df108da2b8457d8a39157a0ef44c94005800201dc027816902a6100ca0780af019a006c002805b07ba05b40be80290d4205fc23581c1030a002416b80159be20162002c169019a141400080770036013c08b83f5006a0014054800100ee006c2fa83cd02a6100ca0780a1015e011c0ff828504f600543698ead019e0d441dd8363071e21c40a280db0f2e11fc19a8a8114d602cc05140158142005457d8a3915c21b544c9401582ce4b52002c005002900d605482ec806703c407980f71bd500be0178033216e09cc85540339c6a00be0178e3303aa38aa017c22b0476428a016c40b0812165c1b34021804242c411d8e2e804307541398e38802f005c73f401f96da2c840fe8c24803b0204759847f1fe9005e73d82531d09003e1f6802d07de165c97d8152800f00cc065400587461e6430d81308007048c038400182e605bc00e8003005604e42838021000e14c429984b1000a007c000800f002e00bc01a8fdd202e180479d868123420c2401d82df299208fc29291fd212d00d600e800302de00ac09c800f000e005c0178001003e001401084b10a6614c4283817902e6139401a868123420c2416f94c9047e47f416c80391e12053c7f0403980723cf484d82ab009100e6293821500723cfa01ad0191e2e3ee47af915b05c500be3e585f5018a04f2007c001003e0014001816f003a00ac09c804502e601347fe90fd0d023ee480d8f6d202e406478b82150205000600f8005000605bc00e802b027201140bc817301421394000800f005e4f9c7fe90fd05b200d41368ebd1f7e40c415584c5007d00d67b890271d763ef408281a700760aac7af82150eae261406a8a32805f13940b78005000200bc8148f71204e16c403285d3053e1ed4021402f805e407c7b9836d0bb240ba017c5d305c61f443ec917910120a7c0328f750b620bca007cf1b1de63c74032836b04d9000600f816f003a000c0158021096214cc29885070272001c022817902e61394447806d0d024684184809b00520b7ca64823f013a47f416c802f001e174c17187d122f20a7c0008065007a149c7b285b3006900f677885251e05003e272800f1ea63c3c15680af0105003e0078f6300ca00f2007c2ab001e3eb4024c4c517bd00be0178fa11e923fc4007c065020a003a017c02f1e1a3d3c10a8039855a2ac2017c5d3005e3d847d3803b0a4900be0328060803f0014001816f003a00ac0bc817309ca007c01790051e4e3dec82190550d02041403285d305be0172017c16f003a000c0158007003e005c04e8005004214cc283817902e613940179045200e3ca47be888f0d0204140328fcd05be003e91d81a70076003a017c16f003a000c0158007003e005c0028021096214cc2988507027205e40b9802f20023c8c447868123420c247e394c9047e47f416c9049098a0ac45ef402f82de0074001802b003e001c00b8005004214cc29785230a0e04e40bc817309ca174c017868105be00e40e584070b5e01248298f7f1e5e441c03290fe8093174c1b58065006a3bd201cc5e5019a0f741218202805f13947b4806506d5007e002800302de00740158179009a1a04802900104da401a002c179000a007c017803904a209b48274039803e001427285e100ce0da2017c01f0bc2019c00284e506d2007c002800302de00740158139008a05e40b980a109ca013413693e71ffa43f416c802f1dfe3d8c7d682ab040e542a017c2d903b60b94017820702660d6c787402f85ca4b744c38a3501b63a6a00fc005000605bc00e802b027201140bc81730142139400f802f009a4f9c7fe90fd05b200e40248f3d1fbe426c103810280930b94107880b130e28d406d8e9480733be47c88f5d1f2a083ca86402f803e0014001816f003a00ac0b984e500723e447c985d5041e16c401782e28073139403182e500723cf401ec10505f500e68ae837105c5007e002816f003a000c0158507027201140bc817309ca3c8c7bc90450baa007c82385b1006a41242e286ab015e44ea01ac4c505220a9a00fcffd21fa3f1c824820b0205001600e8003005605bc0bc8173000a007c821402b808a01bc21f809a803f011406684e5003e026c150806f21fa3e3c79d90910e6e425a00fc43f0c023e3c1198f3a800b05bc0bc84e500ce17840028f7b1f42083c00f829f0f6a3e8c40485b122f5007e7d082531f2d0016001816f07ee04e42f0806703b6011400e81730142139400282e5003e0a7c02693e71ffa00d496e802b040e3fc201ac3d907a63a6200fc2e503b61ecc3db91c10fae0504923810507b10016001816f07ee001c2f08067035200740bc817309ca3c9c0828005053e005c3db809d0e0a00d401d8e6b2a123f2a002d05504a64132001c005003e000c0b7817902e60284272807d0072428c80e8f411f2e0d6402f85bb00c650043968086807301f404b8005003e000c0b781730142139403f804900723d347d290bf00c6)) (q (ReplayFast.packedGroup 5 0x492c0968fc88017001c0058153002e00640b7813f0002099c00180a102a608140e6815b04a6075409e909321da08a40de801c803300540a9804501520004122924b002e001c0a98091000602a400086a300aa043a00bc00b000e0a241dd400b8006005c1cf825103aa39f2003c001001607dc003800b8032002c00080a1003e006c02293e7071a02a404d806d00d6099c01186a30c5e037c04791a880470bbc0e6825303aa083c80b401f82a600660058001105e00ac00d8df11ffa227c096801880370a344c940199bde05ea005c00104ce005400c8001245e02a4001802b000220bc20584091bde0a4c008859702f6492c09684d100a606d400580f113250066001800104ce005400c80a90142054c022816f02e64f9c04d815b075201b435182450c5e492c057805b0cb2008c07d882c803300040a9804502de0fc40ad80a90489005600081f7000d002e1168df106260dea001c00300160284a00838d00820294084809b01420e3414380de8017054c001c0011156029400080030b6e102a001c0c70152028400080af105e02d420481f71fde37bc1498597026a11a4925806905120a1412e800b09aa05ec18c800900060862004c0df041100160ef813b0007264c013839280030334001804d014a0064004805b01520284000800b00363ff400f8015009611a4062894b02a600a403a807b0512001407d8208802b007c00c80030012029400d8ffd000202bc054805b009a1ebc32c803505120044027815324a600dc0b88b430029007e00c80030012029400d8ffd0002016c05780a9009a007c3d78659006a0044027803702e200e48a590f302b2520c6f881108073000c00480a50032000400d801f0cb2059201bc0cd02ed00d602680cd24960e741768504803f012ca74924b23be054a007c28f017a0e92004c003003200240074019800201da009c0f301ea0e9a001c00302e205d400c80a1002602bc05280a9003e298461e8c5118a600961c180db0a8e1adc1d0942721c6487c3a3861d0c2e443c41b85ef0d8e18fc0a1401f815e028400180130152007c18c8a8115060ddc1ca88650ada185c1da861d251a22443cb94130e92443c41b80be803f0c6401340138152000c0b8817500320c6405080af00260cc4194895112d225f41d08929282628aa00cc0ff0035004e0528003015e0c64050897d13e6030c4f18879142e28ac51681510a8e0ddc2b888650032120c324400593262b2c51c886b004a1e52001c001014202bc066815300ee000c0bd815709f2001401b801f07c601440ac88c91be202940288013006a19ac8ea866705a6169c1aa8455010a18ca01ac6611472) (q (ReplayFast.packedGroup 4 0x260508a610002001439c90e5071e4d5a003c0af06ea001c00093630009001e0508001000a2a0c2b4839511222a04003854f29724a2c123847b273e1e549f586790cea16e442182570db5001e5408687148900060008266800b0cfc0548005014a28b2002c0a1000a02944be4005800a02942f589bf025e0a144d44005815e02945154003814a00040018007014205e40ba800b01520c640068005001202bc03b882f02e2099c32c802d245e102408c81d304de4afc194899300620084a49400980ee20bc32c802d052604641f482850b820a240048992800b00040018007063202840bc81750016003405480af00ee20bc0078659005a48bc204829302320fa414482850b8209bc0048329037e00cc002400f851a00040018007063202840bc81750016003405480af00ee20bc0b882670cb200b4917840905260464078826f03a64afc194848506f5003603b882f04ce37dc0178011001a003c59f8013119e0e92009c013186e0dd48758352801b099c1428015074a0a3c0068c36802b099c05e89fd001b0dd4535800d171d004601780771bee02a405780f900220a2414289f30a26177423084851325004607c89a90c1a03744bf89f50a9a2382005c00702f2054a003c007002a002c000882f081610247f78def0022165c144822d02f6) (ReplayFast.packedGroup 1 0x29405480070142000c000800514c2314c1d080af18a20e0c2a78009031229ec0c58117186e02d48b080251879)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30081 : (runProg 6 (evenMask 217) (s30081,get4 s30081 0) p30081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h64 h72 h76 h80 h88 h103 h108 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,Z7579,(R u1 Z3 1)⟩,⟨Z986,(R (R Z4865 u60 60) u72 72),Z986,Z986⟩,⟨Z1799,Z5667,Z1799,Z1799⟩,⟨(R u49 Z2694 49),Z6807,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z147,(R Z4043 u72 72),(R Z7760 u118 118),Z147⟩,⟨(R Z1200 u119 119),(R Z5310 u60 60),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u39 Z1989 39),Z5800,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z3023 u60 60),(R (R Z7010 u104 104) u116 116),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4534 u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1395,(R Z5420 u96 96),Z1395,Z1395⟩,⟨(R Z2236 u108 108),Z6132,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3324,(R Z7183 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4784 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z5542,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6527,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3572,Z7351,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3843,(R (R Z7607 u104 104) u118 118),(R u65 Z27 65)⟩,⟨Z1018,(R Z4892 u72 72),Z1018,Z1018⟩,⟨Z1825,Z5701,Z1825,Z1825⟩,⟨(R u39 Z2806 39),(R Z6848 u104 104),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u1 Z200 1),Z4314,(R (R (R Z7797 u104 104) u108 108) u116 116),(R u1 Z200 1)⟩,⟨Z1304,(R Z5337 u60 60),Z1304,Z1304⟩,⟨(R Z2056 u56 56),Z5855,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3047,Z7055,Z3047,Z3047⟩⟩,⟨⟨(R Z483 u12 12),Z4584,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1424,(R Z5451 u60 60),Z1424,Z1424⟩,⟨(R u109 Z2313 109),(R Z6212 u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,Z7238,Z3393,Z3393⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4804 u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1569 29),Z5576,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2512 113),Z6592,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3620,(R (R Z7377 u108 108) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R Z7697 u104 104),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),Z5215,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5737 u96 96),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2953,(R Z6894 u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u14 Z267 14),Z4404,(R (R Z7825 u108 108) u118 118),(R u14 Z267 14)⟩,⟨Z1343,Z5362,Z1343,Z1343⟩,⟨Z2150,Z5992,Z2150,Z2150⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7118,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4683 u60 60),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1470 29),Z5480,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),Z6352,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3456,(R (R Z7265 u104 104) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z908,(R Z4824 u72 72),Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5601 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z6656 u116 116) u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3682,(R Z7496 u118 118),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4005 u72 72) u96 96),(R Z7733 u104 104),(R u1 Z100 1)⟩,⟨(R Z1146 u118 118),(R (R Z5265 u60 60) u96 96),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1940,Z5769,Z1940,Z1940⟩,⟨Z2990,Z6961,Z2990,Z2990⟩⟩,⟨⟨Z340,Z4466,Z340,Z340⟩,⟨Z1362,(R Z5387 u60 60),Z1362,Z1362⟩,⟨Z2187,Z6060,Z2187,Z2187⟩,⟨(R u128 Z3291 128),(R Z7149 u104 104),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z556,(R Z4726 u60 60),Z556,Z556⟩,⟨(R u93 Z1493 93),(R Z5518 u60 60),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6418 u104 104),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3505,(R Z7313 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z953,(R Z4844 u72 72),Z953,Z953⟩,⟨Z1752,Z5637,Z1752,Z1752⟩,⟨(R u49 Z2591 49),(R Z6727 u119 119),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3737,Z7536,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3799,Z7585,(R u1 Z10 1)⟩,⟨Z992,(R Z4870 u72 72),Z992,Z992⟩,⟨(R Z1812 u103 103),Z5673,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2743,(R Z6812 u116 116),Z2743,Z2743⟩⟩,⟨⟨Z164,Z4206,(R (R Z7771 u104 104) u118 118),Z164⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5317,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u39 Z1999 39),Z5810,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z3032,(R Z7019 u108 108),Z3032,Z3032⟩⟩,⟨⟨(R u1 Z420 1),(R Z4546 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1404,Z5429,Z1404,Z1404⟩,⟨(R Z2240 u108 108),(R Z6152 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3331,Z7206,Z3331,Z3331⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4788 u72 72) u96 96),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1535 93),Z5549,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6542 u108 108),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3585,(R Z7357 u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R (R Z7613 u108 108) u118 118),(R u65 Z34 65)⟩,⟨(R u88 Z1027 88),(R Z4897 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1829,(R Z5710 u96 96),Z1829,Z1829⟩,⟨(R u49 Z2895 49),(R (R Z6857 u104 104) u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4342,(R (R Z7801 u104 104) u108 108),(R u65 Z226 65)⟩,⟨Z1317,(R Z5341 u96 96),Z1317,Z1317⟩,⟨Z2107,Z5862,Z2107,Z2107⟩,⟨Z3051,Z7066,Z3051,Z3051⟩⟩,⟨⟨(R u76 Z499 76),Z4620,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1442 76),(R Z5458 u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2318 109),Z6228,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3410,(R Z7242 u116 116),Z3410,Z3410⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4810 u60 60) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5584 u60 60),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),(R (R Z6606 u104 104) u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3637,(R Z7381 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,Z7702,(R u65 Z67 65)⟩,⟨Z1102,Z5230,Z1102,Z1102⟩,⟨Z1871,(R Z5742 u96 96),Z1871,Z1871⟩,⟨Z2975,Z6907,Z2975,Z2975⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4422,(R (R Z7843 u118 118) u119 119),(R (R Z294 u72 72) u78 78)⟩,⟨Z1348,(R Z5368 u96 96),Z1348,Z1348⟩,⟨Z2157,(R Z6002 u108 108),Z2157,Z2157⟩,⟨(R Z3182 u64 64),Z7126,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4699 u60 60),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1476 29),Z5494,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6368,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3464,(R (R Z7272 u108 108) u116 116),Z3464,Z3464⟩⟩,⟨⟨Z924,(R Z4828 u72 72),Z924,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5607 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z6676 u118 118) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3704,(R Z7514 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4010 u72 72),(R (R Z7741 u104 104) u108 108),(R u65 Z115 65)⟩,⟨Z1167,Z5280,Z1167,Z1167⟩,⟨Z1957,Z5774,Z1957,Z1957⟩,⟨Z2994,(R Z6984 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4494,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1370,(R Z5400 u60 60),Z1370,Z1370⟩,⟨Z2193,(R Z6074 u108 108),Z2193,Z2193⟩,⟨(R u128 (R u120 Z3298 120) 128),(R (R Z7154 u108 108) u119 119),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4731,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1497 93),Z5522,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),(R Z6432 u118 118),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3521,Z7321,Z3521,Z3521⟩⟩,⟨⟨Z960,(R (R Z4849 u72 72) u96 96),Z960,Z960⟩,⟨Z1756,Z5646,Z1756,Z1756⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z6742 u116 116),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,⟨Z3758,(R (R Z7541 u104 104) u118 118),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R Z7592 u118 118),(R u65 Z19 65)⟩,⟨Z999,(R Z4875 u72 72),Z999,Z999⟩,⟨(R Z1817 u103 103),Z5679,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2757 u56 56),(R Z6832 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z175 76),(R Z4241 u60 60),(R (R Z7776 u108 108) u116 116),(R u76 Z175 76)⟩,⟨(R u29 Z1266 29),(R Z5324 u60 60),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2034 39),Z5841,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3037,(R Z7029 u118 118),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z446 65),(R Z4551 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,Z5434,Z1409,Z1409⟩,⟨(R Z2263 u60 60),Z6172,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3341,(R Z7210 u118 118),Z3341,Z3341⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4794 u72 72),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),Z5557,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),(R Z6556 u119 119),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3595,(R Z7364 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R Z7620 u116 116),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),Z5194,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,(R Z5716 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2921 113),(R (R Z6863 u108 108) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4362,(R (R Z7806 u104 104) u116 116),(R u65 Z239 65)⟩,⟨Z1327,(R Z5349 u60 60),Z1327,Z1327⟩,⟨(R u109 Z2121 109),(R Z5872 u60 60),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 Z3091 128),(R Z7087 u104 104),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4654,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u76 Z1449 76),(R Z5463 u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2323 109),Z6256,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3424,(R Z7249 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4814 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5588,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2523 49),(R Z6620 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3644,(R Z7389 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R (R Z7707 u104 104) u118 118),(R u65 Z71 65)⟩,⟨(R Z1118 u24 24),Z5242,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1906 109),(R (R Z5750 u60 60) u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2982,(R Z6913 u119 119),Z2982,Z2982⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4432,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1353,Z5373,Z1353,Z1353⟩,⟨Z2171,(R Z6008 u116 116),Z2171,Z2171⟩,⟨Z3211,(R Z7133 u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z545 76),Z4704,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1485 93),Z5501,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R Z6380 u116 116),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3489,(R (R Z7278 u116 116) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z930,(R Z4833 u72 72),Z930,Z930⟩,⟨Z1733,Z5615,Z1733,Z1733⟩,⟨(R u49 Z2577 49),(R Z6692 u119 119),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3725,Z7519,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4015 u72 72),(R Z7745 u104 104),(R u65 Z125 65)⟩,⟨(R Z1172 u24 24),Z5296,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5780 u60 60),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2998,Z6992,Z2998,Z2998⟩⟩,⟨⟨Z354,(R Z4515 u96 96),Z354,Z354⟩,⟨Z1380,(R Z5405 u60 60),Z1380,Z1380⟩,⟨Z2205,(R Z6088 u119 119),Z2205,Z2205⟩,⟨(R u128 (R u120 Z3307 120) 128),Z7174,(R u128 (R u120 Z3307 120) 128),(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4771 u72 72),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1501 29),(R Z5532 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),Z6496,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3531,(R Z7325 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z970,(R (R Z4854 u72 72) u96 96),Z970,Z970⟩,⟨Z1761,(R Z5653 u96 96),Z1761,Z1761⟩,⟨(R Z2651 u56 56),Z6793,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3763,(R (R Z7546 u108 108) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7599 u116 116),(R u65 Z23 65)⟩,⟨Z1009,(R Z4887 u72 72),Z1009,Z1009⟩,⟨Z1821,Z5692,Z1821,Z1821⟩,⟨Z2802,Z6839,Z2802,Z2802⟩⟩,⟨⟨(R u76 Z187 76),(R Z4270 u96 96),(R (R Z7783 u116 116) u119 119),(R u76 Z187 76)⟩,⟨(R u93 Z1286 93),(R Z5329 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R Z5850 u60 60),Z2041,Z2041⟩,⟨Z3043,(R Z7046 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u14 Z465 14),Z4568,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1413,Z5442,Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z6196,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,(R Z7219 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z757 80),(R Z4799 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1565 29),Z5570,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),(R Z6576 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3616,(R (R Z7371 u104 104) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R Z7691 u116 116),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R Z5205 u60 60),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,(R Z5724 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2939 113),(R Z6872 u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 Z258 14),Z4384,(R (R (R Z7819 u108 108) u116 116) u119 119),(R u14 Z258 14)⟩,⟨Z1335,Z5356,Z1335,Z1335⟩,⟨Z2140,Z5968,Z2140,Z2140⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7099 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z530,Z4671,Z530,Z530⟩,⟨(R u76 Z1459 76),(R Z5470 u60 60),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2328 109),(R Z6272 u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3451,(R Z7253 u119 119),Z3451,Z3451⟩⟩,⟨⟨Z894,(R Z4819 u72 72),Z894,Z894⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5596,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z6636 u108 108) u118 118),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3656,Z7492,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3990 u72 72),(R Z7716 u108 108),(R u1 Z90 1)⟩,⟨(R u88 Z1124 88),Z5257,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1927,Z5756,Z1927,Z1927⟩,⟨Z2986,Z6949,Z2986,Z2986⟩⟩,⟨⟨Z308,Z4449,Z308,Z308⟩,⟨Z1357,Z5380,Z1357,Z1357⟩,⟨(R Z2183 u108 108),Z6024,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3234 u64 64),(R Z7139 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z550,Z4708,Z550,Z550⟩,⟨(R u93 Z1489 93),Z5508,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z6396,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3496,Z7309,Z3496,Z3496⟩⟩,⟨⟨Z934,(R (R Z4838 u72 72) u96 96),Z934,Z934⟩,⟨Z1737,(R Z5622 u60 60),Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z6720,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3730,(R Z7527 u119 119),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4037 u60 60) u72 72),(R Z7751 u108 108),(R u65 Z129 65)⟩,⟨(R u88 Z1179 88),Z5302,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u39 Z1980 39),(R Z5787 u60 60),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z3016,(R Z7001 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4526 u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1386,(R Z5415 u60 60),Z1386,Z1386⟩,⟨Z2230,Z6108,Z2230,Z2230⟩,⟨Z3319,Z7179,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4777 u72 72),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1505 29),(R Z5537 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),(R Z6512 u116 116),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3540,Z7344,Z3540,Z3540⟩⟩,⟨⟨Z981,(R Z4859 u72 72),Z981,Z981⟩,⟨(R u39 Z1770 39),(R (R Z5660 u60 60) u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2681,(R Z6799 u108 108),Z2681,Z2681⟩,⟨Z3769,(R (R Z7552 u116 116) u118 118),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R Z7580 u104 104),(R u1 Z5 1)⟩,⟨Z988,(R Z4866 u72 72),Z988,Z988⟩,⟨Z1800,(R Z5669 u60 60),Z1800,Z1800⟩,⟨(R u113 Z2726 113),Z6809,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z148,(R Z4046 u72 72),(R Z7761 u118 118),Z148⟩,⟨(R u88 Z1228 88),(R Z5311 u60 60),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u39 Z1993 39),Z5801,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z3028,(R Z7014 u104 104),Z3028,Z3028⟩⟩,⟨⟨Z406,(R Z4535 u96 96),Z406,Z406⟩,⟨Z1396,Z5424,Z1396,Z1396⟩,⟨(R Z2237 u108 108),Z6136,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3325,Z7185,Z3325,Z3325⟩⟩,⟨⟨(R u14 Z689 14),(R Z4785 u72 72),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5545,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6528,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3575,(R Z7354 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3845,(R (R Z7608 u104 104) u119 119),(R u65 Z28 65)⟩,⟨(R u88 Z1020 88),(R Z4893 u72 72),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1826,(R Z5705 u60 60),Z1826,Z1826⟩,⟨(R u39 Z2807 39),(R Z6849 u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u1 Z201 1),Z4322,(R (R (R Z7798 u104 104) u108 108) u118 118),(R u1 Z201 1)⟩,⟨Z1307,Z5338,Z1307,Z1307⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨Z3048,Z7057,Z3048,Z3048⟩⟩,⟨⟨(R u76 Z488 76),Z4587,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5454 u96 96),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2314 109),(R Z6216 u118 118),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,Z7239,Z3395,Z3395⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R Z4806 u72 72),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R u93 Z1590 93),(R Z5578 u60 60),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z6596,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3632,(R (R Z7378 u108 108) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R Z7698 u108 108),(R u65 Z64 65)⟩,⟨(R u93 Z1088 93),Z5217,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5738 u96 96),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2964,(R Z6895 u116 116),Z2964,Z2964⟩⟩,⟨⟨Z270,(R Z4410 u60 60),(R (R Z7834 u116 116) u118 118),Z270⟩,⟨Z1344,(R Z5363 u96 96),Z1344,Z1344⟩,⟨Z2151,Z5996,Z2151,Z2151⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7120 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z537 u12 12),Z4686,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1472 29),Z5489,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6360,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3458,(R (R Z7266 u104 104) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z920,(R Z4825 u72 72),Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5603 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6660 u116 116) u119 119),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3684,Z7498,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4006 u72 72) u96 96),(R Z7734 u108 108),(R u1 Z102 1)⟩,⟨Z1148,(R Z5267 u96 96),Z1148,Z1148⟩,⟨Z1943,(R Z5771 u60 60),Z1943,Z1943⟩,⟨Z2991,(R Z6963 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z343,Z4476,Z343,Z343⟩,⟨Z1364,Z5388,Z1364,Z1364⟩,⟨(R Z2188 u108 108),Z6064,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R Z7150 u104 104),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨Z557,(R Z4727 u60 60),Z557,Z557⟩,⟨(R u93 Z1494 93),Z5519,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),(R Z6420 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3506,(R Z7314 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z954,(R (R Z4846 u60 60) u72 72),Z954,Z954⟩,⟨Z1753,Z5638,Z1753,Z1753⟩,⟨(R u113 Z2615 113),Z6734,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3739,Z7537,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3800,(R Z7589 u104 104),(R u1 Z11 1)⟩,⟨Z993,(R Z4871 u72 72),Z993,Z993⟩,⟨(R Z1813 u103 103),Z5675,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2752,(R Z6813 u118 118),Z2752,Z2752⟩⟩,⟨⟨(R Z165 u12 12),(R Z4210 u96 96),(R (R Z7772 u104 104) u119 119),(R Z165 u12 12)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),Z5318,(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨(R u39 Z2001 39),(R Z5814 u60 60),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z3033,(R (R Z7023 u116 116) u119 119),Z3033,Z3033⟩⟩,⟨⟨(R Z429 u13 13),(R Z4547 u96 96),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1406,Z5430,Z1406,Z1406⟩,⟨Z2243,(R Z6154 u119 119),Z2243,Z2243⟩,⟨Z3335,(R Z7207 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4789 u72 72),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5550,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6544 u108 108),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3586,(R Z7358 u119 119),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z35,Z3855,(R (R Z7614 u108 108) u119 119),Z35⟩,⟨(R u88 Z1032 88),(R (R Z4901 u60 60) u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1830,(R Z5712 u96 96),Z1830,Z1830⟩,⟨(R u49 Z2902 49),(R (R Z6858 u104 104) u118 118),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4350,(R (R (R Z7803 u104 104) u116 116) u118 118),(R u65 Z227 65)⟩,⟨Z1321,Z5342,Z1321,Z1321⟩,⟨(R u109 Z2110 109),(R Z5866 u60 60),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 Z3079 128),Z7082,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u76 Z500 76),Z4650,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1443,(R Z5459 u96 96),Z1443,Z1443⟩,⟨(R u109 Z2319 109),Z6240,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3413,(R Z7243 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4811 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1594 93),(R Z5585 u60 60),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),(R (R Z6608 u104 104) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3639,(R (R Z7383 u116 116) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,Z7703,(R u65 Z68 65)⟩,⟨Z1105,(R Z5232 u60 60),Z1105,Z1105⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5744 u60 60) u96 96),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2976,(R Z6910 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4426 u96 96),(R (R Z7844 u118 118) u119 119),(R (R Z295 u72 72) u78 78)⟩,⟨Z1350,(R (R Z5370 u60 60) u96 96),Z1350,Z1350⟩,⟨Z2158,(R Z6003 u108 108),Z2158,Z2158⟩,⟨Z3183,(R Z7129 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z542 76),(R Z4700 u60 60),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1477 29),(R Z5496 u60 60),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),(R Z6370 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3465,(R (R Z7273 u108 108) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z926,(R Z4829 u72 72),Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5611,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2574 u116 116) u118 118),(R Z6680 u118 118),(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩,⟨Z3708,(R Z7515 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4012 u72 72),(R (R Z7742 u104 104) u116 116),(R u65 Z116 65)⟩,⟨(R Z1169 u24 24),(R Z5282 u60 60),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1968,(R Z5776 u60 60),Z1968,Z1968⟩,⟨Z2995,(R Z6985 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4502 u60 60),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1375,Z5401,Z1375,Z1375⟩,⟨Z2197,(R Z6076 u108 108),Z2197,Z2197⟩,⟨(R u128 (R u120 Z3301 120) 128),(R Z7155 u108 108),(R u128 (R u120 Z3301 120) 128),(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4732,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1498 93),Z5527,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),(R Z6436 u119 119),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3525,Z7322,Z3525,Z3525⟩⟩,⟨⟨Z962,(R (R Z4850 u72 72) u96 96),Z962,Z962⟩,⟨Z1758,(R Z5650 u60 60),Z1758,Z1758⟩,⟨Z2644,Z6746,Z2644,Z2644⟩,⟨Z3759,(R (R Z7542 u104 104) u119 119),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3814,(R Z7593 u119 119),(R u65 Z20 65)⟩,⟨Z1003,(R Z4883 u72 72),Z1003,Z1003⟩,⟨Z1818,Z5688,Z1818,Z1818⟩,⟨(R Z2758 u56 56),(R Z6833 u116 116),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4242 u60 60),(R (R Z7777 u108 108) u118 118),(R u76 Z176 76)⟩,⟨(R u29 Z1267 29),Z5325,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z2035 39),(R Z5844 u60 60),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3038,Z7042,Z3038,Z3038⟩⟩,⟨⟨(R u65 Z447 65),Z4556,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,Z5438,Z1410,Z1410⟩,⟨(R (R Z2266 u12 12) u60 60),Z6180,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3351,Z7216,Z3351,Z3351⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4796 u60 60) u72 72),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),Z5558,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2495 49),Z6560,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3613,(R Z7365 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R Z7625 u118 118),(R u1 Z39 1)⟩,⟨(R u29 Z1051 29),Z5195,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,(R Z5718 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2927 113),(R (R Z6864 u108 108) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z244,Z4365,(R (R Z7809 u104 104) u118 118),Z244⟩,⟨Z1328,Z5350,Z1328,Z1328⟩,⟨(R u109 Z2122 109),Z5956,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7088 u108 108),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z512,(R Z4662 u60 60),Z512,Z512⟩,⟨(R u76 Z1453 76),Z5464,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2324 109),Z6260,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3427,(R Z7250 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4815 u72 72) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5591,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6624 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3647,(R Z7390 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z87,Z3947,(R Z7709 u104 104),Z87⟩,⟨(R Z1119 u24 24),(R Z5244 u60 60),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1917 109),(R (R Z5751 u60 60) u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2983,Z6922,Z2983,Z2983⟩⟩,⟨⟨Z300,Z4434,Z300,Z300⟩,⟨Z1354,Z5376,Z1354,Z1354⟩,⟨Z2179,(R Z6012 u118 118),Z2179,Z2179⟩,⟨Z3229,Z7134,Z3229,Z3229⟩⟩,⟨⟨(R u76 Z546 76),Z4705,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1486 93),Z5502,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R Z6384 u118 118),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3491,(R Z7280 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z931,(R (R Z4835 u60 60) u72 72),Z931,Z931⟩,⟨Z1734,Z5616,Z1734,Z1734⟩,⟨(R u49 Z2578 49),(R Z6696 u119 119),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3726,Z7520,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4022 u72 72),(R (R Z7748 u108 108) u116 116),(R u65 Z126 65)⟩,⟨(R Z1173 u24 24),Z5297,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5781,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2999,(R Z6993 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z357,(R Z4516 u96 96),Z357,Z357⟩,⟨Z1381,(R Z5409 u60 60),Z1381,Z1381⟩,⟨Z2209,Z6092,Z2209,Z2209⟩,⟨(R u128 (R Z3313 u96 96) 128),Z7175,(R u128 (R Z3313 u96 96) 128),(R u128 (R Z3313 u96 96) 128)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4773 u72 72) u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1502 29),(R Z5533 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z6500,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3533,(R Z7326 u116 116),Z3533,Z3533⟩⟩,⟨⟨Z971,(R (R (R Z4856 u60 60) u72 72) u96 96),Z971,Z971⟩,⟨Z1762,(R Z5654 u96 96),Z1762,Z1762⟩,⟨(R Z2652 u60 60),Z6795,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3764,(R (R Z7547 u108 108) u118 118),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,Z7602,(R u65 Z24 65)⟩,⟨(R Z1010 u24 24),(R Z4888 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1822,Z5696,Z1822,Z1822⟩,⟨(R u39 Z2803 39),(R Z6840 u104 104),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z190 u72 72),Z4276,(R Z7784 u116 116),(R Z190 u72 72)⟩,⟨(R u93 Z1287 93),Z5330,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2043,(R Z5851 u60 60),Z2043,Z2043⟩,⟨Z3044,(R Z7047 u116 116),Z3044,Z3044⟩⟩,⟨⟨(R u14 Z466 14),Z4572,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1414,(R Z5443 u96 96),Z1414,Z1414⟩,⟨(R u45 Z2300 45),Z6200,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3361,(R Z7220 u108 108),Z3361,Z3361⟩⟩,⟨⟨(R u80 Z758 80),(R Z4800 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1566 29),Z5571,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),(R Z6580 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3617,(R (R Z7372 u104 104) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R Z7692 u118 118),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),Z5206,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,(R Z5733 u96 96),Z1838,Z1838⟩,⟨Z2942,(R Z6875 u118 118),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z261 14),Z4394,(R (R Z7820 u108 108) u116 116),(R u14 Z261 14)⟩,⟨Z1337,Z5358,Z1337,Z1337⟩,⟨Z2145,Z5976,Z2145,Z2145⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7100 u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z531,Z4672,Z531,Z531⟩,⟨(R Z1461 u96 96),Z5472,(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨Z2329,(R Z6280 u119 119),Z2329,Z2329⟩,⟨Z3452,(R Z7258 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z904,(R Z4820 u72 72),Z904,Z904⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5597,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6640 u108 108) u119 119),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3672,(R Z7493 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3994 u72 72),(R (R Z7718 u116 116) u118 118),(R u1 Z91 1)⟩,⟨(R u88 Z1132 88),(R Z5259 u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1934,(R Z5758 u60 60),Z1934,Z1934⟩,⟨Z2987,(R Z6951 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u39 Z309 39),Z4450,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1358,Z5381,Z1358,Z1358⟩,⟨(R Z2184 u108 108),Z6036,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3235 u64 64),(R (R Z7145 u104 104) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z551,(R Z4722 u60 60),Z551,Z551⟩,⟨(R u93 Z1490 93),(R Z5510 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2381 u78 78),Z6408,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3498,Z7310,Z3498,Z3498⟩⟩,⟨⟨Z936,(R Z4839 u72 72),Z936,Z936⟩,⟨Z1749,Z5624,Z1749,Z1749⟩,⟨(R u49 Z2588 49),(R Z6723 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3732,(R Z7531 u104 104),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4038 u60 60) u72 72),(R Z7752 u108 108),(R u65 Z130 65)⟩,⟨(R u88 Z1180 88),(R Z5304 u60 60),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u39 Z1983 39),Z5788,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z3017,(R Z7002 u108 108),Z3017,Z3017⟩⟩,⟨⟨(R Z375 u16 16),(R Z4530 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1388,(R Z5416 u60 60),Z1388,Z1388⟩,⟨Z2232,Z6116,Z2232,Z2232⟩,⟨Z3320,(R Z7180 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4778 u72 72),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5539 u60 60) u96 96),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2435,(R Z6516 u118 118),Z2435,Z2435⟩,⟨Z3561,(R Z7346 u108 108),Z3561,Z3561⟩⟩,⟨⟨Z983,(R Z4861 u72 72),Z983,Z983⟩,⟨(R u39 Z1782 39),(R Z5662 u96 96),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2682 49),(R Z6800 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3771,(R Z7554 u116 116),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3795,(R Z7581 u108 108),(R u1 Z6 1)⟩,⟨Z989,(R Z4867 u72 72),Z989,Z989⟩,⟨Z1801,Z5670,Z1801,Z1801⟩,⟨(R (R Z2731 u118 118) u119 119),(R Z6810 u104 104),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩⟩,⟨⟨Z160,(R Z4048 u72 72),(R (R Z7769 u104 104) u108 108),Z160⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5315,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u39 Z1996 39),(R Z5808 u60 60),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z3029,(R (R Z7016 u108 108) u116 116),Z3029,Z3029⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4542 u60 60) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,Z5426,Z1401,Z1401⟩,⟨(R Z2238 u108 108),(R Z6140 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3327,Z7204,Z3327,Z3327⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4786 u72 72),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z5546,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6536,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3581,(R Z7355 u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,(R Z7609 u104 104),(R u65 Z29 65)⟩,⟨(R u88 Z1021 88),(R (R Z4895 u60 60) u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1827,(R Z5706 u60 60),Z1827,Z1827⟩,⟨(R Z2809 u56 56),(R Z6850 u116 116),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z218 u13 13),(R Z4326 u96 96),(R (R (R Z7799 u104 104) u108 108) u119 119),(R Z218 u13 13)⟩,⟨Z1309,Z5339,Z1309,Z1309⟩,⟨(R u45 Z2084 45),(R Z5860 u60 60),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3049,(R Z7060 u104 104),Z3049,Z3049⟩⟩,⟨⟨(R u76 Z489 76),(R Z4611 u60 60),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5455 u96 96),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2315 109),(R Z6220 u119 119),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3397,(R Z7240 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z830,(R Z4807 u72 72),Z830,Z830⟩,⟨(R u93 Z1591 93),Z5579,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),(R (R Z6602 u104 104) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3633,(R (R Z7379 u108 108) u119 119),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R Z7699 u116 116),(R u65 Z65 65)⟩,⟨Z1091,(R Z5219 u60 60),Z1091,Z1091⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z5740 u60 60) u96 96),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2965,(R Z6897 u119 119),Z2965,Z2965⟩⟩,⟨⟨Z283,Z4414,(R (R Z7835 u116 116) u118 118),Z283⟩,⟨Z1346,(R Z5364 u96 96),Z1346,Z1346⟩,⟨Z2152,(R Z5998 u104 104),Z2152,Z2152⟩,⟨Z3158,(R Z7121 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z538,Z4692,Z538,Z538⟩,⟨(R u29 Z1473 29),(R Z5491 u60 60),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z6364,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,(R (R Z7267 u104 104) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z922,(R Z4826 u72 72),Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5605 u60 60) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6664 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3688,Z7512,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4007 u72 72) u96 96),(R Z7735 u116 116),(R u1 Z103 1)⟩,⟨Z1160,Z5272,Z1160,Z1160⟩,⟨Z1946,Z5772,Z1946,Z1946⟩,⟨Z2992,(R Z6964 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R Z347 u72 72),Z4486,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1368,Z5389,Z1368,Z1368⟩,⟨Z2189,Z6068,Z2189,Z2189⟩,⟨(R u128 Z3293 128),(R (R Z7152 u108 108) u116 116),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z558,(R Z4728 u60 60),Z558,Z558⟩,⟨(R u93 Z1495 93),Z5520,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z6424 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3512,Z7317,Z3512,Z3512⟩⟩,⟨⟨Z958,(R Z4847 u72 72),Z958,Z958⟩,⟨Z1754,(R Z5644 u60 60),Z1754,Z1754⟩,⟨(R u113 Z2616 113),Z6735,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3741,(R (R Z7539 u104 104) u108 108),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3810,(R Z7590 u108 108),(R u1 Z14 1)⟩,⟨Z997,(R (R Z4873 u60 60) u72 72),Z997,Z997⟩,⟨(R Z1814 u103 103),(R Z5677 u60 60),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2754,Z6815,Z2754,Z2754⟩⟩,⟨⟨(R Z166 u12 12),Z4216,(R Z7773 u104 104),(R Z166 u12 12)⟩,⟨Z1254,Z5320,Z1254,Z1254⟩,⟨(R u39 Z2002 39),(R Z5815 u60 60),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z3034,(R Z7024 u116 116),Z3034,Z3034⟩⟩,⟨⟨(R u65 Z434 65),(R Z4549 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5432 u96 96),Z1407,Z1407⟩,⟨Z2247,(R Z6156 u119 119),Z2247,Z2247⟩,⟨Z3337,(R Z7208 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4790 u72 72),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1553,Z5554,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z6548 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3589,(R Z7362 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3857,(R (R Z7618 u116 116) u118 118),(R u1 Z36 1)⟩,⟨(R Z1039 u116 116),(R (R Z4902 u60 60) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1831,(R (R Z5714 u60 60) u96 96),Z1831,Z1831⟩,⟨(R u49 Z2908 49),(R (R Z6859 u104 104) u119 119),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4352,(R (R (R Z7804 u104 104) u116 116) u119 119),(R u65 Z232 65)⟩,⟨Z1322,Z5345,Z1322,Z1322⟩,⟨(R u109 Z2115 109),(R Z5867 u60 60),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3082,Z7084,Z3082,Z3082⟩⟩,⟨⟨(R u76 Z501 76),Z4652,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1447 76),(R (R Z5461 u60 60) u96 96),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2320 109),Z6244,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3417,(R Z7244 u119 119),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4812 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1595 93),Z5586,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2521 113),(R (R Z6612 u104 104) u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3641,(R Z7385 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R (R Z7705 u104 104) u108 108),(R u65 Z69 65)⟩,⟨Z1114,Z5234,Z1114,Z1114⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5745 u96 96),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2978,(R Z6911 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R Z296 u72 72),Z4429,(R Z7846 u118 118),(R Z296 u72 72)⟩,⟨Z1351,(R Z5371 u96 96),Z1351,Z1351⟩,⟨Z2159,(R Z6004 u108 108),Z2159,Z2159⟩,⟨(R u128 Z3197 128),(R Z7130 u108 108),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u76 Z543 76),Z4702,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5498,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6372 u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3467,(R (R Z7274 u108 108) u119 119),Z3467,Z3467⟩⟩,⟨⟨Z927,(R Z4831 u72 72),Z927,Z927⟩,⟨Z1712,Z5612,Z1712,Z1712⟩,⟨Z2575,(R Z6682 u118 118),Z2575,Z2575⟩,⟨Z3715,(R Z7516 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4013 u72 72),(R (R Z7743 u104 104) u118 118),(R u65 Z117 65)⟩,⟨(R Z1170 u24 24),Z5293,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5777,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2996,(R Z6987 u118 118),Z2996,Z2996⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4506,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1376,Z5402,Z1376,Z1376⟩,⟨Z2198,(R Z6080 u116 116),Z2198,Z2198⟩,⟨(R u128 Z3302 128),(R Z7160 u116 116),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4768 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1499 93),(R Z5529 u60 60),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6440,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3527,Z7323,Z3527,Z3527⟩⟩,⟨⟨Z967,(R (R Z4852 u72 72) u96 96),Z967,Z967⟩,⟨Z1759,(R Z5651 u60 60),Z1759,Z1759⟩,⟨(R (R Z2649 u56 56) u60 60),Z6766,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3761,(R Z7543 u104 104),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R Z7597 u104 104),(R u65 Z21 65)⟩,⟨Z1004,(R Z4884 u72 72),Z1004,Z1004⟩,⟨Z1819,(R Z5690 u60 60),Z1819,Z1819⟩,⟨(R Z2760 u56 56),(R Z6834 u118 118),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4243 u60 60),(R (R Z7778 u108 108) u119 119),(R u76 Z181 76)⟩,⟨Z1278,Z5326,Z1278,Z1278⟩,⟨(R u39 Z2037 39),Z5845,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3041,Z7044,Z3041,Z3041⟩⟩,⟨⟨Z455,Z4562,Z455,Z455⟩,⟨Z1411,(R Z5440 u60 60),Z1411,Z1411⟩,⟨(R (R Z2267 u12 12) u60 60),Z6184,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3352,Z7217,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z755 80),(R Z4797 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1557 29),Z5567,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),Z6564,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3614,Z7367,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R Z7689 u104 104),(R u1 Z40 1)⟩,⟨(R u29 Z1057 29),Z5196,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1835,(R Z5720 u96 96),Z1835,Z1835⟩,⟨(R u113 Z2933 113),(R (R Z6869 u116 116) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z247,Z4366,(R (R Z7810 u104 104) u118 118),Z247⟩,⟨Z1329,(R Z5352 u96 96),Z1329,Z1329⟩,⟨Z2133,Z5960,Z2133,Z2133⟩,⟨Z3105,(R Z7089 u116 116),Z3105,Z3105⟩⟩,⟨⟨Z525,(R Z4663 u60 60),Z525,Z525⟩,⟨Z1454,Z5466,Z1454,Z1454⟩,⟨(R u109 Z2325 109),(R Z6264 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3428,(R Z7251 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4816 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5593,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z6630 u108 108) u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3649,Z7490,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,(R Z3963 u60 60),(R (R Z7712 u108 108) u116 116),Z88⟩,⟨(R Z1121 u24 24),Z5248,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1920 u103 103),(R Z5752 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2984,(R Z6924 u104 104),Z2984,Z2984⟩⟩,⟨⟨Z302,Z4442,Z302,Z302⟩,⟨Z1355,Z5377,Z1355,Z1355⟩,⟨Z2180,(R Z6016 u119 119),Z2180,Z2180⟩,⟨(R Z3232 u64 64),(R Z7137 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z547 76),Z4706,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1487 93),(R Z5506 u60 60),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),(R Z6388 u119 119),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3493,(R Z7284 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z932,(R Z4836 u72 72),Z932,Z932⟩,⟨Z1735,Z5618,Z1735,Z1735⟩,⟨(R u49 Z2579 49),Z6704,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3727,(R Z7523 u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4025 u72 72),(R (R Z7749 u108 108) u118 118),(R u65 Z127 65)⟩,⟨(R u88 Z1175 88),(R Z5300 u60 60),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1975 u118 118),Z5782,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3011,(R Z6994 u108 108),Z3011,Z3011⟩⟩,⟨⟨Z360,(R Z4518 u96 96),Z360,Z360⟩,⟨Z1382,Z5410,Z1382,Z1382⟩,⟨Z2210,Z6096,Z2210,Z2210⟩,⟨Z3317,Z7177,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4774 u72 72),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5535 u96 96),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2420 109),(R Z6504 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3536,(R Z7327 u118 118),Z3536,Z3536⟩⟩,⟨⟨Z979,(R (R Z4857 u72 72) u96 96),Z979,Z979⟩,⟨Z1763,(R Z5656 u96 96),Z1763,Z1763⟩,⟨(R (R Z2653 u56 56) u60 60),Z6797,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3765,(R (R Z7548 u108 108) u119 119),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R (R Z7605 u104 104) u108 108),(R u65 Z25 65)⟩,⟨(R u88 Z1016 88),(R Z4889 u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1823,(R Z5699 u60 60),Z1823,Z1823⟩,⟨(R u39 Z2804 39),(R Z6841 u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z194,Z4286,(R Z7785 u116 116),Z194⟩,⟨(R u93 Z1292 93),Z5333,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,Z5852,Z2045,Z2045⟩,⟨Z3045,(R Z7048 u118 118),Z3045,Z3045⟩⟩,⟨⟨(R u14 Z476 14),(R Z4580 u60 60),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1415,Z5444,Z1415,Z1415⟩,⟨(R u45 Z2306 45),(R Z6204 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3372,(R Z7221 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4802 u72 72) u96 96),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1567 29),Z5572,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),(R Z6584 u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3618,(R (R Z7373 u104 104) u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R Z7693 u119 119),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z5207,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1840,(R (R Z5735 u60 60) u96 96),Z1840,Z1840⟩,⟨Z2946,(R Z6876 u118 118),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z262 14),Z4401,(R (R Z7821 u108 108) u116 116),(R u14 Z262 14)⟩,⟨Z1341,(R Z5360 u60 60),Z1341,Z1341⟩,⟨Z2146,Z5980,Z2146,Z2146⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7101 u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z534 u12 12),Z4673,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1468 29),Z5476,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z6284,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3454,(R Z7259 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z906,(R Z4821 u72 72),Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5598 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6644 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3675,(R Z7494 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3997 u72 72),(R Z7720 u116 116),(R u1 Z92 1)⟩,⟨(R u88 Z1133 88),(R Z5261 u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1936,Z5759,Z1936,Z1936⟩,⟨Z2988,(R Z6955 u119 119),Z2988,Z2988⟩⟩,⟨⟨(R u39 Z310 39),(R Z4458 u60 60),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1359,Z5383,Z1359,Z1359⟩,⟨(R Z2185 u108 108),Z6048,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3237,(R (R Z7146 u104 104) u116 116),Z3237,Z3237⟩⟩,⟨⟨Z554,(R Z4723 u60 60),Z554,Z554⟩,⟨(R u93 Z1491 93),Z5512,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6412,Z2382,Z2382⟩,⟨Z3500,Z7311,Z3500,Z3500⟩⟩,⟨⟨Z941,(R Z4840 u72 72),Z941,Z941⟩,⟨Z1750,Z5633,Z1750,Z1750⟩,⟨(R u49 Z2589 49),(R Z6724 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3733,(R Z7532 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4039 u60 60) u72 72),(R (R Z7754 u116 116) u118 118),Z139⟩,⟨(R u88 Z1182 88),Z5305,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u39 Z1984 39),Z5797,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z3018,(R Z7003 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4531 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1390,Z5417,Z1390,Z1390⟩,⟨Z2233,Z6120,Z2233,Z2233⟩,⟨Z3321,(R Z7181 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4781 u60 60) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5540 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2456 u64 64),(R Z6520 u119 119),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3564,(R Z7347 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z984,(R Z4862 u72 72),Z984,Z984⟩,⟨(R u39 Z1783 39),Z5663,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2687 49),(R Z6801 u118 118),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3773,(R Z7559 u118 118),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3797,(R Z7582 u116 116),(R u1 Z9 1)⟩,⟨Z991,(R Z4869 u72 72),Z991,Z991⟩,⟨Z1811,Z5671,Z1811,Z1811⟩,⟨Z2742,(R Z6811 u108 108),Z2742,Z2742⟩⟩,⟨⟨(R Z163 u12 12),Z4202,(R (R Z7770 u104 104) u116 116),(R Z163 u12 12)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z5316 u96 96),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u39 Z1998 39),Z5809,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z3031,(R (R Z7017 u108 108) u118 118),Z3031,Z3031⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4543 u60 60) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,(R Z5428 u60 60),Z1402,Z1402⟩,⟨(R Z2239 u108 108),(R Z6148 u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3328,Z7205,Z3328,Z3328⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4787 u72 72),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1533 93),(R Z5548 u60 60),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6540 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3582,(R Z7356 u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3850,(R (R Z7612 u108 108) u116 116),(R u65 Z31 65)⟩,⟨(R u88 Z1026 88),(R Z4896 u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1828,(R Z5708 u96 96),Z1828,Z1828⟩,⟨Z2893,(R (R Z6856 u104 104) u108 108),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z221 65),Z4332,(R (R Z7800 u104 104) u108 108),(R u65 Z221 65)⟩,⟨Z1315,Z5340,Z1315,Z1315⟩,⟨(R u45 Z2095 45),(R Z5861 u60 60),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3050,(R Z7061 u108 108),Z3050,Z3050⟩⟩,⟨⟨Z495,Z4619,Z495,Z495⟩,⟨Z1441,(R Z5457 u96 96),Z1441,Z1441⟩,⟨(R u109 Z2316 109),Z6224,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3399,(R Z7241 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4808 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),Z5580,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),(R (R Z6604 u104 104) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3635,(R Z7380 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R Z7700 u118 118),(R u65 Z66 65)⟩,⟨Z1095,Z5228,Z1095,Z1095⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5741 u96 96),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R Z2970 u60 60),Z6906,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z292,Z4418,(R (R Z7837 u116 116) u119 119),Z292⟩,⟨Z1347,(R Z5366 u96 96),Z1347,Z1347⟩,⟨Z2156,(R Z6000 u104 104),Z2156,Z2156⟩,⟨(R Z3181 u64 64),(R Z7122 u116 116),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4698 u60 60),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1474 29),Z5493,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z6366,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3462,(R Z7269 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z923,(R (R Z4827 u72 72) u96 96),Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5606 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6668 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3691,Z7513,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4009 u72 72),(R Z7736 u118 118),(R u1 Z104 1)⟩,⟨Z1161,(R Z5274 u60 60),Z1161,Z1161⟩,⟨Z1948,Z5773,Z1948,Z1948⟩,⟨Z2993,Z6982,Z2993,Z2993⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4493,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1369,Z5398,Z1369,Z1369⟩,⟨Z2192,(R Z6072 u104 104),Z2192,Z2192⟩,⟨(R u128 (R u120 Z3295 120) 128),(R (R Z7153 u108 108) u118 118),(R u128 (R u120 Z3295 120) 128),(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨Z564,Z4730,Z564,Z564⟩,⟨(R u93 Z1496 93),(R Z5521 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6428 u116 116),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3517,Z7318,Z3517,Z3517⟩⟩,⟨⟨Z959,(R Z4848 u72 72),Z959,Z959⟩,⟨Z1755,Z5645,Z1755,Z1755⟩,⟨(R u113 Z2617 113),Z6737,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3756,(R (R Z7540 u104 104) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R Z7591 u116 116),(R u1 Z18 1)⟩,⟨Z998,(R Z4874 u72 72),Z998,Z998⟩,⟨Z1815,Z5678,Z1815,Z1815⟩,⟨(R Z2755 u56 56),(R Z6831 u104 104),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z167 u12 12),Z4226,(R Z7774 u104 104),(R Z167 u12 12)⟩,⟨(R u29 Z1255 29),Z5322,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2032 39),Z5816,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3035,(R Z7028 u118 118),Z3035,Z3035⟩⟩,⟨⟨(R u65 Z441 65),(R Z4550 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,Z5433,Z1408,Z1408⟩,⟨Z2253,Z6164,Z2253,Z2253⟩,⟨Z3339,(R Z7209 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z724,(R Z4792 u72 72),Z724,Z724⟩,⟨(R u29 Z1554 29),(R Z5556 u60 60),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R Z6552 u118 118),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3591,(R Z7363 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R (R Z7619 u116 116) u119 119),(R u1 Z37 1)⟩,⟨Z1042,(R Z4903 u72 72),Z1042,Z1042⟩,⟨Z1832,(R Z5715 u96 96),Z1832,Z1832⟩,⟨Z2916,(R Z6861 u104 104),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z233 65),(R Z4358 u60 60),(R (R Z7805 u104 104) u116 116),(R u65 Z233 65)⟩,⟨Z1323,Z5347,Z1323,Z1323⟩,⟨(R u109 Z2116 109),Z5868,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u128 Z3085 128),Z7085,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z505,Z4653,Z505,Z505⟩,⟨Z1448,(R Z5462 u96 96),Z1448,Z1448⟩,⟨(R u109 Z2322 109),Z6252,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3422,Z7245,Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4813 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1604 u96 96),(R Z5587 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2522,(R (R Z6616 u104 104) u119 119),Z2522,Z2522⟩,⟨Z3642,(R Z7386 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R (R Z7706 u104 104) u116 116),(R u65 Z70 65)⟩,⟨(R Z1116 u24 24),(R Z5236 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5746 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2979,(R Z6912 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4430,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1352,(R Z5372 u96 96),Z1352,Z1352⟩,⟨Z2170,(R Z6006 u116 116),Z2170,Z2170⟩,⟨(R Z3209 u118 118),(R Z7131 u116 116),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u76 Z544 76),Z4703,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1484 93),(R Z5500 u60 60),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6376 u108 108),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3488,(R Z7275 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z929,(R Z4832 u72 72),Z929,Z929⟩,⟨Z1723,(R Z5614 u60 60),Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R Z6684 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3716,(R Z7517 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4014 u72 72),(R (R Z7744 u104 104) u119 119),(R u65 Z118 65)⟩,⟨(R Z1171 u24 24),(R Z5295 u60 60),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1972 u104 104),Z5778,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2997,Z6990,Z2997,Z2997⟩⟩,⟨⟨(R Z352 u103 103),(R Z4514 u96 96),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1378,Z5403,Z1378,Z1378⟩,⟨Z2199,(R Z6084 u118 118),Z2199,Z2199⟩,⟨(R u128 (R u120 Z3304 120) 128),(R Z7165 u118 118),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4769 u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1500,Z5531,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6444,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3528,(R Z7324 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z969,(R (R Z4853 u72 72) u96 96),Z969,Z969⟩,⟨Z1760,Z5652,Z1760,Z1760⟩,⟨(R (R Z2650 u56 56) u60 60),Z6770,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3762,(R Z7544 u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R Z7598 u108 108),(R u65 Z22 65)⟩,⟨Z1005,(R (R Z4886 u60 60) u72 72),Z1005,Z1005⟩,⟨Z1820,Z5691,Z1820,Z1820⟩,⟨(R u39 Z2801 39),Z6837,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u76 Z182 76),Z4246,(R Z7779 u108 108),(R u76 Z182 76)⟩,⟨(R u93 Z1281 93),Z5327,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2039 39),Z5846,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3042,(R Z7045 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z459,Z4564,Z459,Z459⟩,⟨Z1412,Z5441,Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z6192,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3357,Z7218,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z756 80),(R Z4798 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1564 29),(R Z5569 u60 60),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),(R Z6572 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3615,(R (R Z7370 u104 104) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R Z7690 u108 108),(R u1 Z41 1)⟩,⟨Z1065,(R Z5197 u96 96),Z1065,Z1065⟩,⟨Z1836,(R (R Z5722 u60 60) u96 96),Z1836,Z1836⟩,⟨(R u113 Z2934 113),(R Z6871 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z249 14),(R Z4378 u96 96),(R (R (R Z7818 u108 108) u116 116) u118 118),(R u14 Z249 14)⟩,⟨Z1330,Z5353,Z1330,Z1330⟩,⟨Z2136,Z5964,Z2136,Z2136⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7096,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z529,Z4666,Z529,Z529⟩,⟨(R u76 Z1455 76),Z5468,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2326 109),(R Z6268 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3430,(R Z7252 u118 118),Z3430,Z3430⟩⟩,⟨⟨Z883,(R Z4817 u72 72),Z883,Z883⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5595 u60 60),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z6632 u108 108) u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3651,Z7491,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3989 u72 72),(R (R Z7714 u108 108) u119 119),(R u1 Z89 1)⟩,⟨(R u88 Z1122 88),(R Z5255 u60 60),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1924,Z5754,Z1924,Z1924⟩,⟨Z2985,Z6948,Z2985,Z2985⟩⟩,⟨⟨Z305,Z4446,Z305,Z305⟩,⟨Z1356,(R Z5379 u60 60),Z1356,Z1356⟩,⟨Z2182,Z6020,Z2182,Z2182⟩,⟨(R Z3233 u64 64),(R Z7138 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z548 76),Z4707,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1488 93),(R Z5507 u60 60),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),Z6392,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3495,(R Z7285 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z933,(R Z4837 u72 72),Z933,Z933⟩,⟨Z1736,Z5620,Z1736,Z1736⟩,⟨(R u49 Z2586 49),Z6714,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3729,(R Z7526 u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4030 u72 72),(R (R Z7750 u108 108) u119 119),(R u65 Z128 65)⟩,⟨(R u88 Z1177 88),Z5301,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5786 u60 60),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3012,(R Z6995 u116 116),Z3012,Z3012⟩⟩,⟨⟨Z366,(R Z4525 u96 96),Z366,Z366⟩,⟨Z1383,Z5411,Z1383,Z1383⟩,⟨Z2229,Z6104,Z2229,Z2229⟩,⟨Z3318,Z7178,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z605 76),(R Z4775 u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1504 29),(R Z5536 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),(R Z6508 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3538,Z7343,Z3538,Z3538⟩⟩,⟨⟨Z980,(R (R Z4858 u72 72) u96 96),Z980,Z980⟩,⟨Z1765,(R Z5658 u96 96),Z1765,Z1765⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6798 u104 104),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3767,(R Z7550 u108 108),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R (R Z7606 u104 104) u116 116),(R u65 Z26 65)⟩,⟨Z1017,(R (R Z4891 u60 60) u72 72),Z1017,Z1017⟩,⟨Z1824,Z5700,Z1824,Z1824⟩,⟨Z2805,(R Z6842 u116 116),Z2805,Z2805⟩⟩,⟨⟨(R u1 Z195 1),Z4289,(R Z7789 u118 118),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),Z5335,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2048,(R Z5854 u60 60),Z2048,Z2048⟩,⟨Z3046,Z7050,Z3046,Z3046⟩⟩,⟨⟨(R u14 Z478 14),Z4583,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1418,Z5449,Z1418,Z1418⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6208 u108 108),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3375,(R Z7222 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z776,(R Z4803 u72 72),Z776,Z776⟩,⟨(R u29 Z1568 29),(R Z5574 u60 60),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),(R Z6588 u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3619,(R Z7375 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,Z7695,(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),Z5213,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,(R Z5736 u96 96),Z1848,Z1848⟩,⟨Z2952,Z6890,Z2952,Z2952⟩⟩,⟨⟨Z263,Z4402,(R (R (R Z7823 u108 108) u118 118) u119 119),Z263⟩,⟨Z1342,Z5361,Z1342,Z1342⟩,⟨Z2149,Z5988,Z2149,Z2149⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7105,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z535 u12 12),(R Z4682 u60 60),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1469 29),(R Z5478 u60 60),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z6288,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3455,Z7262,Z3455,Z3455⟩⟩,⟨⟨Z907,(R (R Z4823 u60 60) u72 72),Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5599 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6648 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3680,(R Z7495 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3998 u72 72),(R Z7725 u118 118),(R u1 Z99 1)⟩,⟨(R u88 Z1135 88),(R Z5263 u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1937,Z5760,Z1937,Z1937⟩,⟨Z2989,Z6956,Z2989,Z2989⟩⟩,⟨⟨(R u39 Z320 39),Z4462,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1360,Z5385,Z1360,Z1360⟩,⟨(R Z2186 u108 108),Z6052,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3263 u119 119),(R (R Z7148 u104 104) u119 119),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z555,(R Z4724 u60 60),Z555,Z555⟩,⟨(R u93 Z1492 93),Z5516,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6416,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3503,(R Z7312 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z944,(R Z4842 u72 72),Z944,Z944⟩,⟨Z1751,(R Z5635 u60 60),Z1751,Z1751⟩,⟨(R u49 Z2590 49),(R Z6725 u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3735,(R Z7533 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R Z4042 u72 72),(R Z7756 u116 116),Z141⟩,⟨Z1186,Z5306,Z1186,Z1186⟩,⟨(R u39 Z1987 39),(R Z5799 u60 60),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z3019,(R (R Z7009 u104 104) u108 108),Z3019,Z3019⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4533 u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1394,Z5418,Z1394,Z1394⟩,⟨Z2235,Z6128,Z2235,Z2235⟩,⟨Z3323,(R Z7182 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4782 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5541 u96 96),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R Z2457 u16 16),Z6524,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3566,Z7350,Z3566,Z3566⟩⟩,⟨⟨Z985,(R Z4863 u72 72),Z985,Z985⟩,⟨Z1789,Z5665,Z1789,Z1789⟩,⟨(R u49 Z2688 49),Z6803,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3774,Z7578,Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30081 ok30081)
