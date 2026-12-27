import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s24431 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008895937198424092) (lf 57349) (lf 57349)) (node (lf 999886538786652302) (lf 7084333437505344225310) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1035937878814244998) (lf 954875278705459276) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282160192310947151912) (lf 1071934784021987342) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 9740205152083657170950) (lf 14362001475) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11068532865973856059404) (lf 105560632983592) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 52232238784527) (lf 1130533258238197772) (lf 52232238784527) (lf 52232238784527)) (node (lf 2072827) (lf 135253084110880) (lf 2072827) (lf 2072827))) (node (node (lf 1712271) (lf 864774698855563288) (lf 1712271) (lf 1712271)) (node (lf 9002839869819446395028) (lf 117659287601196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 712777) (lf 936838890701586468) (lf 712777) (lf 712777)) (node (lf 3195173) (lf 1108015263859441732) (lf 3195173) (lf 3195173))) (node (node (lf 118208171548823) (lf 7822203199355556839452) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559197) (lf 864791191529979958) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 135255768916076) (lf 15101321375) (lf 15101321375)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 954870334929666092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625756967207516209176) (lf 100066161770526) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4899512329) (lf 963886876006727764) (lf 4899512329) (lf 4899512329)) (node (lf 130307900154029) (lf 675621310113693716) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7453250302387237781643) (lf 7084252369413516525592) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 639016) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461298487368) (lf 1130534357884059662) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 17249042656) (lf 16510779424) (lf 17249042656) (lf 17249042656))) (node (node (lf 7748434236364146507923) (lf 83570400542744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 864786793483468846) (lf 135802102669463) (lf 135802102669463)) (node (lf 614427) (lf 134151559929894) (lf 614427) (lf 614427)) (lf 3375413)) (node (node (lf 18143619768341) (lf 105563585773596) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575599) (lf 7896107289032050409536) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 101164196823048) (lf 843877) (lf 843877)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 12885450816) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049378) (lf 9298077834343338311710) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15772262603) (lf 698139315229851656) (lf 15772262603) (lf 15772262603)) (node (lf 16040902830) (lf 828752501456273430) (lf 16040902830) (lf 16040902830))) (node (node (lf 112711552835723) (lf 8264852997332330070040) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 7527082324569524437036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 1062934734277804054) (lf 5704933445) (lf 5704933445)) (node (lf 3211529) (lf 7305793448880598712356) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283283) (lf 7379409283991684235292) (lf 117110136283283) (lf 117110136283283)) (node (lf 516147) (lf 954858786031042606) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 16846340280) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3547567)) (node (node (lf 101165338640532) (lf 85769423798300) (lf 101165338640532) (lf 101165338640532)) (node (lf 17248559289) (lf 9298113881832055013440) (lf 17248559289) (lf 17248559289)) (node (lf 893029) (lf 891813890416492552) (lf 893029) (lf 893029)) (lf 3506557))) (node (node (node (lf 4764917767) (lf 116553870327843) (lf 4764917767) (lf 4764917767)) (node (lf 2751782949) (lf 10604118046) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939107644646129676) (lf 134150821576712) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104664461525) (lf 140748494503968) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9961448981879698046982) (lf 9297933715856727310360) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1387141674136125476) (lf 105564659515436) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 135804116164807) (lf 16375832608) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162391) (lf 1108015261711958052) (lf 3162391) (lf 3162391))) (node (node (lf 7822230220957885309060) (lf 1008892084880736284) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056371) (lf 109963242962996) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 1071965573368102982) (lf 14832804045) (lf 14832804045)) (lf 3539277)) (node (node (lf 85837127663781805736280084) (lf 864777994169024542) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 112713432342661) (lf 1135017065582280776) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 882782497342226444) (lf 7449927751) (lf 7449927751)) (lf 954846689523949592)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774706001822973982) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35736342749213) (lf 783713204097630238) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120453701) (lf 117661435084876) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 828752500919402510) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268778629) (lf 15033172035) (lf 10268778629) (lf 10268778629)) (node (lf 15906218155) (lf 109956397858856) (lf 15906218155) (lf 15906218155)) (node (lf 100948774286038799349235726) (lf 85221680873486) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1711436586065690716) (lf 135253218344992) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1712265) (lf 7896107267041817853976) (lf 1712265) (lf 1712265)) (node (lf 30239992635415) (lf 138550008840236) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510256153) (lf 134151425712164) (lf 6510256153) (lf 6510256153)) (node (lf 3227943) (lf 1108015264664748112) (lf 3227943) (lf 3227943))) (node (node (lf 100615985488019) (lf 810733700068573212) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 7896125297933001785398) (lf 16980091061) (lf 16980091061)) (node (lf 6510338081) (lf 140754334629998) (lf 6510338081) (lf 6510338081)) (lf 3408225))) (node (node (node (lf 2483101701) (lf 11543273516) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 7822284265248361283614) (lf 417827) (lf 417827)) (node (lf 598025) (lf 14227996756) (lf 598025) (lf 598025)) (node (lf 1135037413930598604) (lf 135249862590484) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 42334217674763) (lf 8264843990133075312664) (lf 42334217674763) (lf 42334217674763)) (node (lf 11745452199) (lf 123152819290152) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078755400) (lf 101165472841748) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17248813248) (lf 7231871364596804927524) (lf 17248813248) (lf 17248813248))) (node (node (lf 29139004497941) (lf 8265105198911463276568) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 900815588220796974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 140754334040102) (lf 1810635) (lf 1810635)) (lf 3408183)) (node (node (lf 2214797335) (lf 7896107269240841109532) (lf 2214797335) (lf 2214797335)) (node (lf 12819226783) (lf 7822338327135587500096) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1071931485487104008) (lf 1990885) (lf 1990885)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 13422362691) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 86868935426078) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 747682759421771784) (lf 1679437) (lf 1679437)) (node (lf 7584211025) (lf 8707601875600417259542) (lf 7584211025) (lf 7584211025))) (node (node (lf 11611119757) (lf 810731499300388888) (lf 11611119757) (lf 11611119757)) (node (lf 1581229) (lf 98967589650476) (lf 1581229) (lf 1581229)) (node (lf 134704470319301) (lf 91269867290656) (lf 134704470319301) (lf 134704470319301)) (node (lf 3326217) (lf 7674737337554715590692) (lf 3326217) (lf 3326217))) (node (node (lf 99516071190661) (lf 7895918118056491204636) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178124558540946620442) (lf 117659421818926) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 936856482887630916) (lf 8389402717) (lf 8389402717)) (lf 3260741)) (node (node (lf 1269787) (lf 954848890426392604) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 117660629778496) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 8707745983091911983112) (lf 7315693605) (lf 7315693605)) (lf 734173610880778264))) (node (node (node (lf 13355786375) (lf 13087146062) (lf 13355786375) (lf 13355786375)) (node (lf 3154485291) (lf 1135001672419213352) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 140747891343368) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135041812513980596) (lf 140748628738080) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671480971) (lf 7822203197156533583896) (lf 10671480971) (lf 10671480971)) (node (lf 101716973740181) (lf 918828887218683948) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 16846340128) (lf 135804116066455) (lf 135804116066455)) (node (lf 3391773) (lf 135252279607334) (lf 3391773) (lf 3391773))) (node (node (lf 30238650327059) (lf 6641602571436743295004) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548349) (lf 112162266251316) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 1062963871671484496) (lf 14832738461) (lf 14832738461)) (lf 3490127)) (node (node (lf 990878240020267148) (lf 1008893184392364062) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172896167502018) (lf 116561655005256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 135249325719564) (lf 16040911047) (lf 16040911047)) (lf 1135014318682636312)))) (node (node (node (node (lf 1335429) (lf 10603749406) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 7379508364282998194206) (lf 53330676293663) (lf 53330676293663)) (node (lf 5436416071) (lf 963886874261880910) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023324234301610) (lf 8781388847497343172622) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 900803497552822404) (lf 917571) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12684992653) (lf 109958679560232) (lf 12684992653) (lf 12684992653)) (node (lf 62127843434573) (lf 101165472792590) (lf 62127843434573) (lf 62127843434573)) (node (lf 141304224719085) (lf 134154377887776) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3422724115) (lf 918817892102406168) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 7527091332868290822190) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510157849) (lf 138001058676774) (lf 6510157849) (lf 6510157849)) (node (lf 3375405) (lf 1108016366055440492) (lf 3375405) (lf 3375405))) (node (node (lf 118209782210711) (lf 9297978754052024352796) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 116560447045686) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600452128) (lf 630578716770140168) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 918833285130780707) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 9298023791147809767454) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 14362214486) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298226494919463764140) (lf 8781532965983954173972) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9887797112474035109892) (lf 6346391613663047041048) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11745419407) (lf 16912449576) (lf 11745419407) (lf 11745419407)) (node (lf 15101206729) (lf 1130517865612050452) (lf 15101206729) (lf 15101206729)) (node (lf 3195139) (lf 8781397866791225835556) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 1008889886931681304) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703129) (lf 918829986730311726) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 138001998348358) (lf 1827019) (lf 1827019)) (lf 3506491)) (node (node (lf 1677893641) (lf 109961632350236) (lf 1677893641) (lf 1677893641)) (node (lf 175926223028284) (lf 112163071557696) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 7674584199774221926408) (lf 1990887) (lf 1990887)) (lf 3449251))) (node (node (node (lf 1006706695) (lf 112163272900684) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 954849989938020382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162629) (lf 1130511267736879112) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577896691) (lf 747687700647411744) (lf 16577896691) (lf 16577896691))) (node (node (lf 112710479093893) (lf 83568118530072) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282405043) (lf 9297978762848117375020) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 108862053597216) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260685) (lf 1107994370990719012) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670533) (lf 86871887822876) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548443) (lf 138550143057966) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 1130534361507938372) (lf 6241820701) (lf 6241820701)) (lf 3211591)) (node (node (lf 1302683) (lf 9298122869240100470812) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 918844280381472840) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1153030365385375752) (lf 15906676901) (lf 15906676901)) (lf 878296495538143256))) (node (node (node (lf 11208417415) (lf 1008922877850550356) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 11677319208) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 85221546655756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 135805995245751) (lf 130854232637472) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11745353871) (lf 7896017195049270280216) (lf 11745353871) (lf 11745353871)) (node (lf 134702859493557) (lf 963864884029276204) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108003719927611542) (lf 101166076878884) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3359007) (lf 135255769415788) (lf 3359007) (lf 3359007))) (node (node (lf 84023517438318590189256710) (lf 7822194192156302082076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8389140541) (lf 12080234548) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 138005219770448) (lf 6510338135) (lf 6510338135)) (lf 3244369)) (node (node (lf 1302559) (lf 7084324430306089467934) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 1008916275210747976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 7305649320498383061004) (lf 15503777959) (lf 15503777959)) (lf 864780749122306076)))) (node (node (node (node (lf 1597575) (lf 1597480) (lf 1597575) (lf 1597575)) (node (lf 53330676293657) (lf 810734801861902366) (lf 53330676293657) (lf 53330676293657)) (node (lf 4899528713) (lf 14362001486) (lf 4899528713) (lf 4899528713)) (node (lf 62129722466349) (lf 8781532962685419290638) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476770955) (lf 702645107438092312) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 13690830888) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 1130512367651176462) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445872513900345000124) (lf 135255768793120) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013707411) (lf 112160387203096) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 7527136368864564609070) (lf 105015777091735) (lf 105015777091735)) (node (lf 761931) (lf 1130512369261789222) (lf 761931) (lf 761931)) (node (lf 3359023) (lf 140753864867950) (lf 3359023) (lf 3359023))) (node (node (lf 7896026202252887867526) (lf 7896071240443822080028) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309039) (lf 12214730806) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668572) (lf 675614713043927048) (lf 140752589668572) (lf 140752589668572)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 864791188308672547) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 9298059819944828796958) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 110514207752328) (lf 16912449648) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040935654) (lf 1071939182068498454) (lf 16040935654) (lf 16040935654))) (node (node (lf 10537246859) (lf 7526983234382605828120) (lf 10537246859) (lf 10537246859)) (node (lf 16040452239) (lf 7822203208151649861676) (lf 16040452239) (lf 16040452239)) (node (lf 16309199059) (lf 135250333302804) (lf 16309199059) (lf 16309199059)) (node (lf 3482023) (lf 891813892295540772) (lf 3482023) (lf 3482023))) (node (node (lf 99516071190675) (lf 711654505716105244) (lf 99516071190675) (lf 99516071190675)) (node (lf 105565532897432) (lf 112161863598126) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056403) (lf 138004548485228) (lf 2056403) (lf 2056403)) (lf 3440961)) (node (node (lf 101715094462601) (lf 9298077833243826683932) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223011872) (lf 1135012667535769664) (lf 175926223011872) (lf 175926223011872)) (node (lf 1925315) (lf 828753600028393480) (lf 1925315) (lf 1925315)) (lf 3391869))) (node (node (node (lf 1543626759) (lf 1008918477656555596) (lf 1543626759) (lf 1543626759)) (node (lf 1035923583015338118) (lf 9298122870339612098590) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 1130517864806744072) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 936838887815544864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 25840603750411) (lf 774702704026288152) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308953267) (lf 7822284272944942678060) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 129752774836256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178773) (lf 1098992669294198820) (lf 3178773) (lf 3178773))) (node (node (lf 7822122132367603810436) (lf 900805692213231644) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564827) (lf 864790092018352180) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 140750642700356) (lf 15101305045) (lf 15101305045)) (lf 3342663)) (node (node (lf 18143888187405) (lf 1134992876326748188) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 954873077803106376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 6051171644292049518604) (lf 1892455) (lf 1892455)) (lf 900827138058944536))) (node (node (node (lf 40134926082057) (lf 14227767363) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 900819985864507432) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1130512367516958732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 135805928128694) (lf 891820483057057824) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1171597) (lf 864774696573861912) (lf 1171597) (lf 1171597)) (node (lf 134702322458773) (lf 9298113870836938735660) (lf 134702322458773) (lf 134702322458773)) (node (lf 712789) (lf 891802894427799588) (lf 712789) (lf 712789)) (node (lf 3211553) (lf 7674737355146901635140) (lf 3211553) (lf 3211553))) (node (node (lf 100615582834835) (lf 94568469331996) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094009373) (lf 123157382692916) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 134156257550444) (lf 6376054815) (lf 6376054815)) (lf 3277145)) (node (node (lf 86441664369572614550798358) (lf 774706004842872862) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 98531217821732469624815622) (lf 954875276826361932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 925769) (lf 6051198666989325418510) (lf 925769) (lf 925769)) (lf 954848888547205148))))) (node (node (node (node (node (lf 90117) (lf 10469531676) (lf 90117) (lf 90117)) (node (lf 999903581552459926) (lf 7527055295275178770462) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466154191170060422) (lf 9298113888429124780108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 135249459937294) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205152083657170948) (lf 14362894422) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 90673421238057828838834188) (lf 1135012667535654952) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028331806735) (lf 1130534357749841932) (lf 61028331806735) (lf 61028331806735)) (node (lf 2056435) (lf 140750642249760) (lf 2056435) (lf 2056435))) (node (node (lf 1155209) (lf 105563317338136) (lf 1155209) (lf 1155209)) (node (lf 9002857884217955877012) (lf 123156845821996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 712729) (lf 1130517866685792292) (lf 712729) (lf 712729)) (node (lf 3309861) (lf 1108015263993659462) (lf 3309861) (lf 3309861))) (node (node (lf 100615582834823) (lf 7895990175650529263644) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980123837) (lf 9298023804341949300790) (lf 16980123837) (lf 16980123837)) (node (lf 14967038111) (lf 138005219999852) (lf 14967038111) (lf 14967038111)) (lf 3162463))) (node (node (node (lf 1089541) (lf 94565516730412) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 7379562407478526738462) (lf 303139) (lf 303139)) (node (lf 4899512329) (lf 9298122900026426048596) (lf 4899512329) (lf 4899512329)) (node (lf 139104127590605) (lf 738671705165398036) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 7379400274593406222360) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 116555749425192) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396644407632502292552) (lf 140754333843470) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17249042624) (lf 17181868064) (lf 17249042624) (lf 17249042624))) (node (node (lf 1220629) (lf 10201186328) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 9298023799943902789678) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 138005085208614) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3391797)) (node (node (lf 13745439023113) (lf 7527172387765978988572) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 900825486107148352) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 882780298318970888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375473))) (node (node (node (lf 11074117765) (lf 13087801408) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 112160789856286) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980235) (lf 698140414741495816) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 7231862349700968775702) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10537246853) (lf 711652311524687896) (lf 10537246853) (lf 10537246853)) (node (lf 12953444525) (lf 7822230229749414133804) (lf 12953444525) (lf 12953444525)) (node (lf 46734814781461) (lf 135250333319190) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 7674728330355460833316) (lf 3227913) (lf 3227913))) (node (node (lf 86321931657349) (lf 7526983236581629083676) (lf 86321931657349) (lf 86321931657349)) (node (lf 516139) (lf 9298113871936450363438) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 17181925560) (lf 1810525) (lf 1810525)) (lf 3178821)) (node (node (lf 828746454143238280) (lf 1134992876326469660) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 116561118134336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 827461) (lf 1062950676256882696) (lf 827461) (lf 827461)) (lf 3539325))) (node (node (node (lf 4765048839) (lf 117653516173347) (lf 4765048839) (lf 4765048839)) (node (lf 2751782921) (lf 138549069316126) (lf 2751782921) (lf 2751782921)) (node (lf 130305886871693) (lf 138005084962824) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664461493) (lf 101166210138144) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9961593097067773902854) (lf 94568200896536) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1387141674136125460) (lf 7822320301741961707564) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 118211661586583) (lf 16509042715) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211543) (lf 1108016361223602212) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 85769423487004) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 918833285265195060) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 138005085470790) (lf 16980353237) (lf 16980353237)) (lf 3359055)) (node (node (lf 85837127663781805736280076) (lf 900806791724859422) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111478853765) (lf 13422411848) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 936825693675978764) (lf 7449927719) (lf 7449927719)) (lf 963853888912908312)))) (node (node (node (node (lf 1106053) (lf 864780749256523806) (lf 1106053) (lf 1106053)) (node (lf 53328528793629) (lf 9297942726354516951070) (lf 53328528793629) (lf 53328528793629)) (node (lf 4899528773) (lf 1135019264605814860) (lf 4899528773) (lf 4899528773)) (node (lf 16040943819) (lf 7231862345302922264590) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490004101) (lf 15033983072) (lf 13490004101) (lf 13490004101)) (node (lf 12684992677) (lf 954873077803057192) (lf 12684992677) (lf 12684992677)) (node (lf 100949364644900102929465358) (lf 738675560569667598) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1711436586065690684) (lf 140750776483872) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 114358739894408) (lf 8265042148516679974936) (lf 114358739894408) (lf 114358739894408)) (node (lf 34638307581975) (lf 7527082325669036064814) (lf 34638307581975) (lf 34638307581975)) (node (lf 696393) (lf 135250937339940) (lf 696393) (lf 696393)) (node (lf 3309863) (lf 1153051260938453072) (lf 3309863) (lf 3309863))) (node (node (lf 118208171532435) (lf 98966515908636) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 112162400469046) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 16846340340) (lf 53332689952801) (lf 53332689952801)) (lf 3473761))) (node (node (node (lf 4630585349) (lf 13087637548) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 7896071241543333707806) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 138552693194836) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413930598572) (lf 828752501322055700) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 24740957888517) (lf 702645112269930520) (lf 24740957888517) (lf 24740957888517)) (node (lf 11745452175) (lf 15033172008) (lf 11745452175) (lf 11745452175)) (node (lf 123709085556937) (lf 138001058529300) (lf 123709085556937) (lf 123709085556937)) (node (lf 141304157438144) (lf 7305658340891777351716) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 46731190542357) (lf 963853890657894424) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 7896107279136445759534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 107764488822852) (lf 2056413) (lf 2056413)) (lf 3424567)) (node (node (lf 1677910025) (lf 8265042150715703230492) (lf 1677910025) (lf 1677910025)) (node (lf 864796144030826654) (lf 7896125303430559924288) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876163) (lf 135249057284104) (lf 1876163) (lf 1876163)) (lf 3539313))) (node (node (node (lf 13221798021) (lf 13423370312) (lf 13221798021) (lf 13221798021)) (node (lf 30239724216359) (lf 1134993975838097438) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 101165472743432) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194641) (lf 1071957876451164182) (lf 7584194641) (lf 7584194641))) (node (node (lf 13758603405) (lf 864774695634141208) (lf 13758603405) (lf 13758603405)) (node (lf 12886327468) (lf 7084369473998944649260) (lf 12886327468) (lf 12886327468)) (node (lf 117112149942421) (lf 12349300768) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 8707755005684329529380) (lf 3178765) (lf 3178765))) (node (node (lf 117108257235077) (lf 8264852999531353325596) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564861) (lf 123156980039726) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 1130517868833275972) (lf 6510321693) (lf 6510321693)) (lf 3293509)) (node (node (lf 237595) (lf 9298113862040845713436) (lf 237595) (lf 237595)) (node (lf 680003) (lf 1135012667536048192) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 8781532959386884407304) (lf 6778560549) (lf 6778560549)) (lf 711652308504789016))) (node (node (node (lf 10134610055) (lf 639043) (lf 10134610055) (lf 10134610055)) (node (lf 11745468587) (lf 11543085096) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 140754333794312) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135041812513849524) (lf 108863999754272) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 11745222795) (lf 783709905562746904) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025331) (lf 9298077842039919706156) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553951430) (lf 17181138976) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3440925) (lf 1108015261846175782) (lf 3440925) (lf 3440925))) (node (node (lf 47832446984211) (lf 7084324429206577840156) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575925) (lf 954862082686828596) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 1130533262801600592) (lf 16980353181) (lf 16980353181)) (lf 3539279)) (node (node (lf 990895282651873428) (lf 86868935114782) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7822338331541218279556) (lf 963880278936961096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 140746883858444) (lf 16040911015) (lf 16040911015)) (lf 10201096216)))) (node (node (node (node (lf 1597573) (lf 13087522846) (lf 1597573) (lf 1597573)) (node (lf 35736342732825) (lf 7527082316872943042590) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453641) (lf 116555749425230) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 1098968478561632270) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 16912449603) (lf 1006739467) (lf 1006739467)) (node (lf 15906349229) (lf 13422362664) (lf 15906349229) (lf 15906349229)) (node (lf 53331750412361) (lf 882790748645785614) (lf 53331750412361) (lf 53331750412361)) (node (lf 141304224719037) (lf 135253889515552) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570207763) (lf 7896125281440327368728) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 7896026214343152943150) (lf 101717107957911) (lf 101717107957911)) (node (lf 794649) (lf 882796796832153638) (lf 794649) (lf 794649)) (node (lf 3391789) (lf 135256306712684) (lf 3391789) (lf 3391789))) (node (node (lf 6715326495144419672198) (lf 7527136358968959959068) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592311) (lf 9298122883533751631926) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490641) (lf 5534689829625983565832) (lf 141302345490641) (lf 141302345490641)) (lf 3162467))) (node (node (node (lf 2483200005) (lf 954862082686738484) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 105563719991326) (lf 1351717) (lf 1351717)) (node (lf 114362699792580) (lf 138552827412566) (lf 114362699792580) (lf 114362699792580)) (node (lf 1135037413527748780) (lf 1108015260638216212) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9887797121270128132100) (lf 6641539518842936737816) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040452263) (lf 7084333445201925619756) (lf 16040452263) (lf 16040452263)) (node (lf 123159329734856) (lf 1062934734143586324) (lf 123159329734856) (lf 123159329734856)) (node (lf 3219847) (lf 1107976778804412452) (lf 3219847) (lf 3219847))) (node (node (lf 83418980732527781374738436) (lf 1134990677303492632) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105565532897460) (lf 7822338317239982850094) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056415) (lf 114361558589520) (lf 2056415) (lf 2056415)) (lf 3350935)) (node (node (lf 2214797321) (lf 918820091125661724) (lf 2214797321) (lf 2214797321)) (node (lf 1441187619047702560) (lf 954868679756595264) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1892547) (lf 8707601867903835865096) (lf 1892547) (lf 1892547)) (lf 3187075))) (node (node (node (lf 1543577607) (lf 954875276826345539) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 9298113863140357341214) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388872717) (lf 891797947497889800) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662547) (lf 101166075904032) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552966797) (lf 83570400231448) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 7379562415175108132908) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 138001997414432) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326221) (lf 1153030367264423972) (lf 3326221) (lf 3326221))) (node (node (lf 117110136348821) (lf 774704900767809564) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056381) (lf 7527136372163099492404) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 138005085454404) (lf 8389369933) (lf 8389369933)) (lf 3227975)) (node (node (lf 1269907) (lf 117658213859356) (lf 1269907) (lf 1269907)) (node (lf 1728707) (lf 8265060189303468556360) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 8781587002582412951560) (lf 16443547845) (lf 16443547845)) (lf 810731500307120152))) (node (node (node (lf 13355901063) (lf 116555749425187) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 954862082686615592) (lf 15772016811) (lf 15772016811)) (node (lf 8707800064226900869260) (lf 738675560435449868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 135805189939383) (lf 16376070176) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 96217938911371) (lf 98966247473176) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 11543363628) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553853078) (lf 882795697320525860) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3408159) (lf 140753461772398) (lf 3408159) (lf 3408159))) (node (node (lf 84023517546404981246148614) (lf 7895981168451274506268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074925) (lf 954862084565925940) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 140754334384208) (lf 6510338127) (lf 6510338127)) (lf 3342673)) (node (node (lf 18144022421519) (lf 7527046288075924013086) (lf 18144022421519) (lf 18144022421519)) (node (lf 1630279) (lf 1135017065582559304) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 1107975677682155532) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 864776894858919964)))) (node (node (node (node (lf 1204363) (lf 864785690951942188) (lf 1204363) (lf 1204363)) (node (lf 10625612834976808796184) (lf 9297969747952281223198) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 5436416069) (lf 138546787516494) (lf 5436416069) (lf 5436416069)) (node (lf 68726792233005) (lf 8781587005880947834894) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 6346382606463792283672) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 116553870327848) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418185) (lf 936833944174329870) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445872513899808129212) (lf 140753326932000) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161191059) (lf 954846689524039704) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 864786791201767470) (lf 135802505339063) (lf 135802505339063)) (node (lf 778315) (lf 936839992360697894) (lf 778315) (lf 778315)) (node (lf 3408175) (lf 140753999085678) (lf 3408175) (lf 3408175))) (node (node (lf 7896026205551489900678) (lf 8265006121918684200988) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228309023) (lf 7527172407557188288576) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942032) (lf 8781325793804024987656) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342697))) (node (node (node (lf 10000343173) (lf 918839882200670272) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 109961766567966) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114362699792520) (lf 129752774959212) (lf 114362699792520) (lf 114362699792520)) (node (lf 131407344877742) (lf 135249996808214) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11610988683) (lf 711652309242986520) (lf 11610988683) (lf 11610988683)) (node (lf 96218744414351) (lf 7895990184446622285868) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 140747421474836) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 936849888569327652) (lf 3514795) (lf 3514795))) (node (node (lf 117108257235091) (lf 6346391615862070296604) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565532881048) (lf 95665028448302) (lf 105565532881048) (lf 105565532881048)) (node (lf 1728667) (lf 130854233006190) (lf 1728667) (lf 1728667)) (lf 3473729)) (node (node (lf 101715094446217) (lf 112160655638556) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575609) (lf 12885540928) (lf 12953575609) (lf 12953575609)) (node (lf 1925283) (lf 8707610875103090622472) (lf 1925283) (lf 1925283)) (lf 3416479))) (node (node (node (lf 2617368583) (lf 1008918479804039244) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981061849222) (lf 117658348077086) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947140) (lf 1062934733338279944) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104664576213) (lf 1071946878649925664) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 43432789794827) (lf 7822194189957278826520) (lf 43432789794827) (lf 43432789794827)) (node (lf 8929043885775664726162) (lf 7896071249239915102252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653250196) (lf 138004547862560) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195157) (lf 1107999868548939812) (lf 3195157) (lf 3195157))) (node (node (lf 7822230220957885309074) (lf 918820090991149084) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2056383) (lf 9298023803242437673012) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 1130517868967493702) (lf 15101305037) (lf 15101305037)) (lf 3375437)) (node (node (lf 33537050976269) (lf 10469900316) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115941660810297348) (lf 963880277192065096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909415) (lf 6051198665889813790732) (lf 909415) (lf 909415)) (lf 918817891968114712))) (node (node (node (lf 9740205143286557491204) (lf 14228676692) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538124849165) (lf 918839882200645672) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523139599) (lf 936833944040112140) (lf 44535523139599) (lf 44535523139599)) (node (lf 1112522164304265398) (lf 936856480001851424) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14026924173) (lf 7822284261949826400280) (lf 14026924173) (lf 14026924173)) (node (lf 6936804533563976614036) (lf 116559775957036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510272585) (lf 1130512369127571492) (lf 6510272585) (lf 6510272585)) (node (lf 3244321) (lf 8781541999571487998020) (lf 3244321) (lf 3244321))) (node (node (lf 118207768879251) (lf 7084333436405832597532) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107757) (lf 12080513076) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 138005085782124) (lf 6375989279) (lf 6375989279)) (lf 3359067)) (node (node (lf 86441664369572614550798350) (lf 9297933719155262193694) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 118210990497927) (lf 112157702864972) (lf 118210990497927) (lf 118210990497927)) (node (lf 925737) (lf 6051207674188580175886) (lf 925737) (lf 925737)) (lf 954870333855924252))))) (node (node (node (node (node (lf 155653) (lf 13087506460) (lf 155653) (lf 155653)) (node (lf 999903581552459918) (lf 783713201815928862) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035945575395639430) (lf 116561923440716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 140747018076174) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268778631) (lf 123156241973344) (lf 10268778631) (lf 10268778631)) (node (lf 11611234469) (lf 12885426216) (lf 11611234469) (lf 11611234469)) (node (lf 61028197523471) (lf 138005084995596) (lf 61028197523471) (lf 61028197523471)) (node (lf 2056427) (lf 936857579513495584) (lf 2056427) (lf 2056427))) (node (node (lf 14026907785) (lf 900803493592891416) (lf 14026907785) (lf 14026907785)) (node (lf 9002857885867424645268) (lf 1135001672419770412) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510256201) (lf 1062939682415673380) (lf 6510256201) (lf 6510256201)) (node (lf 3162407) (lf 1108016363505303622) (lf 3162407) (lf 3162407))) (node (node (lf 118207768879239) (lf 783712104586002460) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685058221) (lf 900819986267308086) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 140754334613612) (lf 1843297) (lf 1843297)) (lf 3318163))) (node (node (node (lf 872488965) (lf 107213927350316) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 7527136360068471586846) (lf 319523) (lf 319523)) (node (lf 663625) (lf 117661971955796) (lf 663625) (lf 663625)) (node (lf 139104127590573) (lf 101165002129428) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740957888523) (lf 702645109988229144) (lf 24740957888523) (lf 24740957888523)) (node (lf 11142112669538808283150) (lf 14227767336) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12396716465226540220488) (lf 738675560972320788) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 141304157438144) (lf 17181884448) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 29139004465171) (lf 7896161310237346398232) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 105564793733166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 135251071557670) (lf 1827037) (lf 1827037)) (lf 3424565)) (node (node (lf 1677910037) (lf 900805692616146972) (lf 1677910037) (lf 1677910037)) (node (lf 12819292335) (lf 109964048269376) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 891787497707929608) (lf 1892581) (lf 1892581)) (lf 3408241))) (node (node (node (lf 13221601413) (lf 109956397858851) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682161262724) (lf 954849988058923038) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772246155) (lf 85221278220296) (lf 15772246155) (lf 15772246155)) (node (lf 7584211053) (lf 7305649325995941199894) (lf 7584211053) (lf 7584211053))) (node (node (lf 11610988677) (lf 9297870665461944008728) (lf 11610988677) (lf 11610988677)) (node (lf 1433773) (lf 7896017206044386557996) (lf 1433773) (lf 1433773)) (node (lf 5704818709) (lf 140754333909014) (lf 5704818709) (lf 5704818709)) (node (lf 3260681) (lf 1098986072224333860) (lf 3260681) (lf 3260681))) (node (node (lf 99516339658901) (lf 711654508266242076) (lf 99516339658901) (lf 99516339658901)) (node (lf 1007679) (lf 116559910174766) (lf 1007679) (lf 1007679)) (node (lf 6510321749) (lf 891820488761327684) (lf 6510321749) (lf 6510321749)) (lf 3195205)) (node (node (lf 101165338640520) (lf 10469621788) (lf 101165338640520) (lf 101165338640520)) (node (lf 565315) (lf 963875880890449984) (lf 565315) (lf 565315)) (node (lf 827429) (lf 7305793433487435923464) (lf 827429) (lf 827429)) (lf 3383707))) (node (node (node (lf 10134560903) (lf 117660831105102) (lf 10134560903) (lf 10134560903)) (node (lf 2751766537) (lf 918828887084204072) (lf 2751766537) (lf 2751766537)) (node (lf 121510062301381) (lf 135250333204488) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104664330421) (lf 1062940778772611104) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9961593105863866925062) (lf 6641611576436974796824) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1387141674136010772) (lf 9298059827641410191404) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 135804653068487) (lf 16510050336) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277079) (lf 936849888703545382) (lf 3277079) (lf 3277079))) (node (node (lf 47830836387863) (lf 10469310492) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056347) (lf 7822338320538517733428) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 138005219688518) (lf 14832803997) (lf 14832803997)) (lf 3408207)) (node (node (lf 121506572181645) (lf 918821190502776862) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289221) (lf 954873079682203720) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 1062926485121400844) (lf 6912794663) (lf 6912794663)) (lf 1008895936929988632)))) (node (node (node (node (lf 1138821) (lf 89620801503262) (lf 1138821) (lf 1138821)) (node (lf 35736342749209) (lf 95668115193886) (lf 35736342749209) (lf 35736342749209)) (node (lf 40136939708425) (lf 13691125836) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 7305649321597894688782) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187370117) (lf 917539) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611185293) (lf 963880277192015912) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 747682759824424974) (lf 1712209) (lf 1712209)) (node (lf 1711436586065559612) (lf 1062963868517138464) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 1204243) (lf 900803495874592792) (lf 1204243) (lf 1204243)) (node (lf 1396149973036711974) (lf 98967723868206) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 696345) (lf 140754334023716) (lf 696345) (lf 696345)) (node (lf 3326247) (lf 1108016364176392272) (lf 3326247) (lf 3326247))) (node (node (lf 100615985488007) (lf 7084369465202851627036) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091053) (lf 12214452278) (lf 16980091053) (lf 16980091053)) (node (lf 6510321745) (lf 17181925620) (lf 6510321745) (lf 6510321745)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 918829986595848227) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 8265006123018195828766) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 123159664394326) (lf 110514274869385) (lf 110514274869385)) (node (lf 1067481769849749676) (lf 7305649324896429572116) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 42334217805837) (lf 85772107743256) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 138546787516456) (lf 16040452267) (lf 16040452267)) (node (lf 14027432137) (lf 882790749048438804) (lf 14027432137) (lf 14027432137)) (node (lf 3162371) (lf 7674593222366639472676) (lf 3162371) (lf 3162371))) (node (node (lf 46732801155093) (lf 9298122867041077215256) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107974297) (lf 900815590502498350) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 138001864130628) (lf 1810587) (lf 1810587)) (lf 3359035)) (node (node (lf 18143619751945) (lf 900805694897848348) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 918839884616663104) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 140746615422984) (lf 1876131) (lf 1876131)) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 112155421147171) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 10603839518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 138001058430984) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662171728) (lf 8781532967083465801750) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13758734477) (lf 900803493189976088) (lf 13758734477) (lf 13758734477)) (node (lf 1466419) (lf 7896026213243641315372) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 107762541953056) (lf 134705007206597) (lf 134705007206597)) (node (lf 3195149) (lf 8781541981979301953572) (lf 3195149) (lf 3195149))) (node (node (lf 117110136316053) (lf 711654510547943452) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548467) (lf 1135002771931398190) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 1062957274601717828) (lf 6241820749) (lf 6241820749)) (lf 3342661)) (node (node (lf 253979) (lf 116558702215196) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 12885819456) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 7674737322161552801800) (lf 16443613413) (lf 16443613413)) (lf 89620398538776))) (node (node (node (lf 11208351879) (lf 963886874261880899) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 900815587817930792) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 1130481581190922252) (lf 130305886822541) (lf 130305886822541)) (node (lf 1103514964915290292) (lf 114361557975072) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671480967) (lf 9297942723055982067736) (lf 10671480967) (lf 10671480967)) (node (lf 99517816152213) (lf 112161729380396) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917328870719638) (lf 17181925408) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3473693) (lf 1071964475802632260) (lf 3473693) (lf 3473693))) (node (node (lf 47832447049751) (lf 7527046286976412385308) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 98963563331636) (lf 4362575917) (lf 4362575917)) (node (lf 9298167940976408625308) (lf 1130534362313244752) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3178833)) (node (node (lf 990895282651873420) (lf 10603528222) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8412634141899923931268) (lf 9298122893429356281928) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 6125057699778824273932) (lf 16577781959) (lf 16577781959)) (lf 13087473688)))) (node (node (node (node (lf 1138823) (lf 112163272884264) (lf 1138823) (lf 1138823)) (node (lf 53328528777241) (lf 810734799580200990) (lf 53328528777241) (lf 53328528777241)) (node (lf 598087) (lf 1135023662652096590) (lf 598087) (lf 598087)) (node (lf 68727060930637) (lf 1107975677816373262) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885804043) (lf 16913031292) (lf 2885804043) (lf 2885804043)) (node (lf 15906218125) (lf 1008918473160097832) (lf 15906218125) (lf 15906218125)) (node (lf 62127843434569) (lf 1130511268139532302) (lf 62127843434569) (lf 62127843434569)) (node (lf 141304224653533) (lf 140751447654432) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3422740499) (lf 918817894384107544) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669491) (lf 100067235512366) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691792315561036808216) (lf 1130511269750145062) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3457325) (lf 140753864851564) (lf 3457325) (lf 3457325))) (node (node (lf 7895918115861830975622) (lf 864776895597117468) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592303) (lf 117659958689846) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474257) (lf 666607513789169672) (lf 141302345474257) (lf 141302345474257)) (lf 3178857))) (node (node (node (lf 4630683653) (lf 12080021539) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 900806792127774750) (lf 29140078370853) (lf 29140078370853)) (node (lf 936859236700815496) (lf 15033303136) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856929871) (lf 738672804677025814) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9887797121271134789642) (lf 7084261376612771282968) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12819226767) (lf 7379481350381815316524) (lf 12819226767) (lf 12819226767)) (node (lf 5839167571) (lf 1130533258775068692) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 1153012775078117412) (lf 3227907) (lf 3227907))) (node (node (lf 83418980840614172431630340) (lf 10201464856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864792845495992472) (lf 918829989012013102) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 138002669437008) (lf 1826971) (lf 1826971)) (lf 3375425)) (node (node (lf 84122774184073) (lf 7896125283639350624284) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047702560) (lf 963875879145553984) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1892515) (lf 8781388844198808289288) (lf 1892515) (lf 1892515)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 954875284275494988) (lf 2617319431) (lf 2617319431)) (node (lf 819750800901554310) (lf 116558836432926) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162573) (lf 1130512367248523272) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662515) (lf 882795691481792544) (lf 16443662515) (lf 16443662515))) (node (node (lf 7527046286980775231620) (lf 10200875032) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 7527136367765052981292) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 114359611818016) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162383) (lf 8707800041680603316260) (lf 3162383) (lf 3162383))) (node (node (lf 117110136283269) (lf 810733698323644444) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 864790089736650804) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 135253084823620) (lf 6241755165) (lf 6241755165)) (lf 3260743)) (node (node (lf 1269899) (lf 1008892085954936860) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 918844282663174216) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1108015259832909832) (lf 16443547813) (lf 16443547813)) (lf 864780748853870616))) (node (node (node (lf 13356032135) (lf 116555749425219) (lf 13356032135) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 12080021544) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 1130494775330652172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 135805928259798) (lf 16510287904) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 96217938911367) (lf 7379517368183718068248) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 7896161321232462676012) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 891802890870751259) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3473695) (lf 16510779576) (lf 3473695) (lf 3473695))) (node (node (lf 84023517546408279781031942) (lf 774704905331245084) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074909) (lf 116560312827956) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 1071986464089030764) (lf 6510338079) (lf 6510338079)) (lf 3375445)) (node (node (lf 34636831121423) (lf 7822194193255813709854) (lf 34636831121423) (lf 34636831121423)) (node (lf 47834058006599) (lf 13422690376) (lf 47834058006599) (lf 47834058006599)) (node (lf 843817) (lf 1108015260101345292) (lf 843817) (lf 843817)) (lf 918820090991370268)))) (node (node (node (node (lf 1597579) (lf 918841537910636588) (lf 1597579) (lf 1597579)) (node (lf 10625756950164884652056) (lf 98966650126366) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 44535120437257) (lf 917582) (lf 44535120437257) (lf 44535120437257)) (node (lf 110016382146554406048989228) (lf 1108015260235563022) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 6420169582758764707864) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 117653516173352) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1062934733740933134) (lf 62128917192781) (lf 62128917192781)) (node (lf 9335178535360133824700) (lf 135255903027232) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013723795) (lf 963853888912998424) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 7822284274044454305838) (lf 101717107859607) (lf 101717107859607)) (node (lf 778267) (lf 1130517866820010022) (lf 778267) (lf 778267)) (lf 3506479)) (node (node (lf 7896026205551422750854) (lf 864776897878818844) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243487) (lf 900825483825446976) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668560) (lf 738665108095631368) (lf 140752589668560) (lf 140752589668560)) (lf 3244397))) (node (node (node (lf 11074084997) (lf 954868679756505152) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 918821190637289502) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362699776136) (lf 698134917183275016) (lf 114362699776136) (lf 114362699776136)) (node (lf 131407344877742) (lf 140747554947094) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13758472331) (lf 7822131139562495524888) (lf 13758472331) (lf 13758472331)) (node (lf 105015105872015) (lf 95669054717996) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 738675561106538518) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 1062950678135930916) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626131) (lf 6420178592157042720796) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 11677581358) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 138004682702958) (lf 2056395) (lf 2056395)) (lf 3506497)) (node (node (lf 828746454143238280) (lf 954848888547295260) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559225) (lf 7896161332227578953792) (lf 12953559225) (lf 12953559225)) (node (lf 1990851) (lf 8781397851398063046664) (lf 1990851) (lf 1990851)) (lf 3441021))) (node (node (node (lf 4764852231) (lf 112163273179212) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 1008893185466564638) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344237589254090412032012) (lf 1071941932593037320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104664576181) (lf 134151424737312) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 25840603750407) (lf 7895981166252251250712) (lf 25840603750407) (lf 25840603750407)) (node (lf 1482805) (lf 864785693971841068) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 130852286480416) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 1153035864822644772) (lf 3227925) (lf 3227925))) (node (node (lf 7822230218758660702340) (lf 85767141785628) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466539) (lf 105565196386356) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 1062958374113345606) (lf 16980386013) (lf 16980386013)) (lf 3457357)) (node (node (lf 51129237020685) (lf 138548935098396) (lf 51129237020685) (lf 51129237020685)) (node (lf 117111747322053) (lf 1008916274136858696) (lf 117111747322053) (lf 117111747322053)) (node (lf 843847) (lf 6051207673089068548108) (lf 843847) (lf 843847)) (lf 918841536568459288))) (node (node (node (lf 9740205152082650513412) (lf 1135024762163740707) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926403915789) (lf 954868679756480552) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806791) (lf 1130517865075179532) (lf 61028331806791) (lf 61028331806791)) (node (lf 135805122822326) (lf 1062957271447273504) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1171593) (lf 7896071238244798824472) (lf 1171593) (lf 1171593)) (node (lf 9002857885867424759972) (lf 963864885774172204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794711) (lf 936838887815544859) (lf 794711) (lf 794711)) (node (lf 3277089) (lf 8781587035567761784900) (lf 3277089) (lf 3277089))) (node (node (lf 87421443301511) (lf 7527055294175667142684) (lf 87421443301511) (lf 87421443301511)) (node (lf 8389107741) (lf 138550545711156) (lf 8389107741) (lf 8389107741)) (node (lf 12913153249393488019486) (lf 135255768793115) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3391835)) (node (node (lf 86441664369572064459407374) (lf 94568603549726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1035945575462789314) (lf 1135019264605536332) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7583899689) (lf 738668406630514702) (lf 7583899689) (lf 7583899689)) (lf 963856087936163868))))) (node (node (node (node (node (lf 155659) (lf 89620801191966) (lf 155659) (lf 155659)) (node (lf 18144022470681) (lf 7822203200455068467230) (lf 18144022470681) (lf 18144022470681)) (node (lf 1646665) (lf 963882477960216652) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 6125057700878335901710) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004103) (lf 123158389456992) (lf 13490004103) (lf 13490004103)) (node (lf 11611234445) (lf 918844280247222312) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644900102929465414) (lf 138005219213324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2072701) (lf 1062958370958917664) (lf 2072701) (lf 2072701))) (node (node (lf 1712269) (lf 7822320290746845429784) (lf 1712269) (lf 1712269)) (node (lf 1499191) (lf 11543642156) (lf 1499191) (lf 1499191)) (node (lf 794709) (lf 1071946881670430756) (lf 794709) (lf 794709)) (node (lf 3211559) (lf 8781713142954398154832) (lf 3211559) (lf 3211559))) (node (node (lf 118209782161559) (lf 95667980976156) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058205) (lf 109963377180726) (lf 12685058205) (lf 12685058205)) (node (lf 6510338129) (lf 138005085798510) (lf 6510338129) (lf 6510338129)) (lf 3375457))) (node (node (node (lf 1409359877) (lf 1135001672419213347) (lf 1409359877) (lf 1409359877)) (node (lf 352291) (lf 864777995108745246) (lf 352291) (lf 352291)) (node (lf 5436416009) (lf 1135023662652325972) (lf 5436416009) (lf 5436416009)) (node (lf 139104127393965) (lf 1062930883167911956) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42333143932939) (lf 7895909108658213191704) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142328850567594852366) (lf 14362001448) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716473473078771784) (lf 747682760227078164) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 141304157438144) (lf 828753601907441700) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 46732801122323) (lf 116558433779736) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925158) (lf 7527172397661583638574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 138005219426342) (lf 1810643) (lf 1810643)) (lf 3359031)) (node (node (lf 18143619768329) (lf 7822320292945868685340) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292319) (lf 918839882334961728) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 1062924286098145288) (lf 1925349) (lf 1925349)) (lf 3457393))) (node (node (node (lf 11074183301) (lf 954873085252239432) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 963857187447881758) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053954476615417994) (lf 738675560167014408) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856946257) (lf 7674584207470803320854) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13758472325) (lf 86871619387416) (lf 13758472325) (lf 13758472325)) (node (lf 1581231) (lf 9297969755648862617644) (lf 1581231) (lf 1581231)) (node (lf 12544200348022960848916) (lf 90170355646496) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3293449) (lf 1107993271479074852) (lf 3293449) (lf 3293449))) (node (node (lf 117108525703317) (lf 7822131141761518780444) (lf 117108525703317) (lf 117108525703317)) (node (lf 417835) (lf 9298122879135705120814) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 1130512371275055172) (lf 6510321741) (lf 6510321741)) (lf 3227973)) (node (node (lf 101165338624136) (lf 7896161312436369653788) (lf 101165338624136) (lf 101165338624136)) (node (lf 581699) (lf 9298122889031309770816) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 7674728314962298044424) (lf 7315693637) (lf 7315693637)) (lf 734172511369134104))) (node (node (node (lf 11208302727) (lf 123158389325902) (lf 11208302727) (lf 11208302727)) (node (lf 1333088032240467976) (lf 94565516541992) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 130306155323589) (lf 138005219180552) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135041812513980628) (lf 135251070599200) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9961593105864873598982) (lf 7379481339386699038744) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101716973740197) (lf 109962706092076) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 16509788192) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375389) (lf 1062950678270148646) (lf 3375389) (lf 3375389))) (node (node (lf 47832447000599) (lf 6420241642551826022428) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150015983770) (lf 918833287546896436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 140754334302278) (lf 16980353229) (lf 16980353229)) (lf 3457359)) (node (node (lf 846763051944411276) (lf 954849988058611742) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377182341) (lf 9298113886230101524552) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577847527) (lf 1071933684510359564) (lf 16577847527) (lf 16577847527)) (lf 107212585173016)))) (node (node (node (node (lf 1204357) (lf 107212987547678) (lf 1204357) (lf 1204357)) (node (lf 53328528793625) (lf 7084360459103108497438) (lf 53328528793625) (lf 53328528793625)) (node (lf 5436416071) (lf 138552156323916) (lf 5436416071) (lf 5436416071)) (node (lf 15772246187) (lf 7674584203072756809742) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490135177) (lf 1335408) (lf 13490135177) (lf 13490135177)) (node (lf 15906218149) (lf 1008916274136809512) (lf 15906218149) (lf 15906218149)) (node (lf 53331750412365) (lf 1130494775464869902) (lf 53331750412365) (lf 53331750412365)) (node (lf 14020088513050138345532) (lf 1071971067906097184) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1543675923) (lf 109961363914776) (lf 1543675923) (lf 1543675923)) (node (lf 1396149973036711958) (lf 7379517380278345973806) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 794697) (lf 101166211096614) (lf 794697) (lf 794697)) (node (lf 3457321) (lf 1153052360450097232) (lf 3457321) (lf 3457321))) (node (node (lf 118208171532423) (lf 7896026204447548293148) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091037) (lf 7896161326730020814902) (lf 16980091037) (lf 16980091037)) (node (lf 6510223393) (lf 17181925622) (lf 6510223393) (lf 6510223393)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 95665028186147) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 864777997390446622) (lf 1400995) (lf 1400995)) (node (lf 114912455614601) (lf 1135024762163953750) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413930401964) (lf 7674584206371291693076) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9887652997285959254020) (lf 711652306692849688) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12819226791) (lf 917544) (lf 12819226791) (lf 12819226791)) (node (lf 15101206733) (lf 936833944576983060) (lf 15101206733) (lf 15101206733)) (node (lf 3187075) (lf 8707610890496253411364) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465157) (lf 117657945423896) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288719513) (lf 109962840309806) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 108864000450630) (lf 1827027) (lf 1827027)) (lf 3391803)) (node (node (lf 2214797333) (lf 9298059818845317169180) (lf 2214797333) (lf 2214797333)) (node (lf 1441187619047702560) (lf 9298077853035035983936) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1925351) (lf 828752500516749320) (lf 1925351) (lf 1925351)) (lf 3252619))) (node (node (node (lf 1105927) (lf 112161125417036) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 7896161313535881281566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140421) (lf 882790748243132424) (lf 51132727140421) (lf 51132727140421)) (node (lf 1666398940054569010) (lf 1108015260772433942) (lf 1666398940054569010) (lf 1666398940054569010))) (node (node (lf 95118293049477) (lf 918817891967893528) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 819749697698054188) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 138001863180320) (lf 134704470204565) (lf 134704470204565)) (node (lf 3244301) (lf 1098987171735978020) (lf 3244301) (lf 3244301))) (node (node (lf 99516339626117) (lf 9297870667660967264284) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 11677859886) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 1130533261996294212) (lf 8389369941) (lf 8389369941)) (lf 3162439)) (node (node (lf 1286299) (lf 963856089681149980) (lf 1286299) (lf 1286299)) (node (lf 1630403) (lf 138551351017536) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 8707754990291166740488) (lf 15906676933) (lf 15906676933)) (lf 774702703288090648))) (node (node (node (lf 13355835527) (lf 963886881576763476) (lf 13355835527) (lf 13355835527)) (node (lf 15772000427) (lf 1008901980485435432) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 1130484879725854732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135041811574325428) (lf 129754720993312) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 11745222791) (lf 95667712540696) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447589) (lf 954857684640317484) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 747687708499165220) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3490077) (lf 140751448506448) (lf 3490077) (lf 3490077))) (node (node (lf 84022336846697872777953286) (lf 774704903049543708) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575901) (lf 1135006070466002996) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 138005085552720) (lf 1826911) (lf 1826911)) (lf 3211601)) (node (node (lf 8117414155484147122316) (lf 6641602572536254922782) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670170696942895236) (lf 117661166649416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 828752500785184780) (lf 16577781927) (lf 16577781927)) (lf 89620666974236)))) (node (node (node (node (lf 1204359) (lf 1335336) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 7822230222052832739358) (lf 53330676293661) (lf 53330676293661)) (node (lf 4899528713) (lf 14227767374) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930605) (lf 1153011674090078222) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722763) (lf 5829873772398985314328) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 1135019264605519912) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 891797947900542990) (lf 62128917192783) (lf 62128917192783)) (node (lf 141304224653501) (lf 1071986461069115424) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10134659219) (lf 9298077831044803428376) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 7379562416274619760686) (lf 105015777091751) (lf 105015777091751)) (node (lf 778333) (lf 891803996086911014) (lf 778333) (lf 778333)) (node (lf 3522861) (lf 140753999069292) (lf 3522861) (lf 3522861))) (node (node (lf 7896026205551489900690) (lf 7822284264148849655836) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362592287) (lf 1135007169977909302) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095056) (lf 828743704423596040) (lf 123709958095056) (lf 123709958095056)) (lf 3211625))) (node (node (node (lf 4630814725) (lf 12080144436) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 900806794409476126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 936859236700815496) (lf 138553498501216) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856700463) (lf 101165136347158) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9887797121271134789636) (lf 7379409281792660979736) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16040583343) (lf 7527055302971760164908) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 138005085061140) (lf 14430150867) (lf 14430150867)) (node (lf 3260675) (lf 882806693040783396) (lf 3260675) (lf 3260675))) (node (node (lf 86321931657363) (lf 138548666662936) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717040857240) (lf 9298077843139431333934) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728715) (lf 129754721378412) (lf 1728715) (lf 1728715)) (lf 3408193)) (node (node (lf 101715094462613) (lf 918820093407363100) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223028256) (lf 105560633098304) (lf 175926223028256) (lf 175926223028256)) (node (lf 1990891) (lf 1153011673687425032) (lf 1990891) (lf 1990891)) (lf 3375485))) (node (node (node (lf 4764803079) (lf 963882476215304259) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981531652258) (lf 963857189192777758) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458639373) (lf 936833943771676680) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880275) (lf 891802890870751264) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 7527046284777389129752) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 864785691690139692) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 114357464334368) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244303) (lf 8781587017975575740452) (lf 3244303) (lf 3244303))) (node (node (lf 6641530511650192507012) (lf 864776894657396764) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564843) (lf 7822284277342989189172) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 138005219672132) (lf 8389369885) (lf 8389369885)) (lf 3293511)) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 112163608428616) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1153052355618258952) (lf 15369543845) (lf 15369543845)) (lf 900803493190197272))) (node (node (node (lf 1122313) (lf 116561319690324) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 864791188308672552) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1130511268005314572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 135805928259766) (lf 17181376544) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 783713206178758790) (lf 100065759117336) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 954857686519414828) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510272597) (lf 891802896575283236) (lf 6510272597) (lf 6510272597)) (node (lf 3490079) (lf 17181868216) (lf 3490079) (lf 3490079))) (node (node (lf 87421443301523) (lf 9297933718055750565916) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107765) (lf 117659824472116) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 1130534364192292972) (lf 6376054863) (lf 6376054863)) (lf 3424597)) (node (node (lf 52231030431767) (lf 7895981169550786134046) (lf 52231030431767) (lf 52231030431767)) (node (lf 98531217785703672605851654) (lf 138551887888456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 925797) (lf 1153052355886694412) (lf 925797) (lf 925797)) (lf 89620667285532)))) (node (node (node (node (lf 1597587) (lf 94568939372588) (lf 1597587) (lf 1597587)) (node (lf 10625756967207516225560) (lf 7822239229252087496734) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 598085) (lf 16912449614) (lf 598085) (lf 598085)) (node (lf 139104127639725) (lf 1153052356020912142) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 6641530511643681980440) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 123151745400872) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 1071941932995690510) (lf 62128917192777) (lf 62128917192777)) (node (lf 141304224555201) (lf 140753461166112) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 14161207443) (lf 1008889885857792024) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 7896071250339426730030) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007691) (lf 1062940781927301158) (lf 1007691) (lf 1007691)) (lf 3522863)) (node (node (lf 1253401) (lf 9298023790048298139676) (lf 1253401) (lf 1253401)) (node (lf 12953575607) (lf 7822320312737077985344) (lf 12953575607) (lf 12953575607)) (node (lf 140752589652176) (lf 747672307484590088) (lf 140752589652176) (lf 140752589652176)) (lf 3309933))) (node (node (node (lf 13221568645) (lf 963875879145439267) (lf 13221568645) (lf 13221568645)) (node (lf 810742502000967812) (lf 918821192918990878) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5302231115) (lf 698136016694919176) (lf 5302231115) (lf 5302231115)) (node (lf 16040935598) (lf 6125057705276382412822) (lf 16040935598) (lf 16040935598))) (node (node (lf 95118293049483) (lf 7895918115857467949080) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 7084360466799689891884) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 747682760361295894) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 135252279590948) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670547) (lf 7084261378811794538524) (lf 117108525670547) (lf 117108525670547)) (node (lf 499755) (lf 7896161322331974303790) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 16846323896) (lf 1663131) (lf 1663131)) (lf 3522881)) (node (node (lf 84122707067016) (lf 963856087936253980) (lf 84122707067016) (lf 84122707067016)) (node (lf 141300197728441) (lf 954868681635692608) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 1153012773199069192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473789))) (node (node (node (lf 2617434119) (lf 13690830915) (lf 2617434119) (lf 2617434119)) (node (lf 22542605918217) (lf 1134993975838375966) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 1130534357481406472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 134706483601589) (lf 135250936365088) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 43433863667727) (lf 774702706307989528) (lf 43433863667727) (lf 43433863667727)) (node (lf 29140480991253) (lf 9298023798844391161900) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839052823) (lf 138004682096672) (lf 5839052823) (lf 5839052823)) (node (lf 3277077) (lf 1099008062457217060) (lf 3277077) (lf 3277077))) (node (node (lf 7822230220957683957892) (lf 954848888546983964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466523) (lf 7822320306140008218676) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 1130533262130511942) (lf 15101304989) (lf 15101304989)) (lf 3490125)) (node (node (lf 85835946946058649289785356) (lf 774706000279437342) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 125907840344261) (lf 109958679609416) (lf 125907840344261) (lf 125907840344261)) (node (lf 843815) (lf 738667307118886924) (lf 843815) (lf 843815)) (lf 107212584894488))) (node (node (node (lf 79791760605869319544422404) (lf 1135024766928781398) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532865973856059428) (lf 1008911876090232872) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535523106831) (lf 1062934733606715404) (lf 44535523106831) (lf 44535523106831)) (node (lf 1024123) (lf 1071964470836232224) (lf 1024123) (lf 1024123))) (node (node (lf 14026924169) (lf 8265006119719660945432) (lf 14026924169) (lf 14026924169)) (node (lf 9002857885867424759956) (lf 9298122878036193493036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272537) (lf 936838892849070116) (lf 6510272537) (lf 6510272537)) (node (lf 3178789) (lf 1099008064604700740) (lf 3178789) (lf 3178789))) (node (node (lf 100615985504407) (lf 783712102304301084) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953559221) (lf 864791189248278582) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 135255769178220) (lf 15101321431) (lf 15101321431)) (lf 3473755)) (node (node (lf 855771350710796430) (lf 6641611579735509680158) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 963880284776317062) (lf 13690847308) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 598057) (lf 101164599476238) (lf 598057) (lf 598057)) (lf 963877533110681628))))))
set_option maxRecDepth 524288 in
private def p24431 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41ae7ff906981ca419e8158752a0cb15940f45047806a131408783db02e61d0c3d986e09fab180c30e45b58b6616d40104757a08e1d5a270c4e10a810a262f283c7060e0c848298e470e1a137c399875907f102761558289013a09d232ac65506cd0a4e1498fd4a0c708b412d50619fde01ea0d6c4cf05ee19b2041c1ad1cb10206302862c800302040008082a0bf0c7c12d505d878a00ac1ed4fb1836e3ec282dc4f30c51416632886910ccd415e37486f29fdf3fbc3a2505583e63962829c2250bca093a828c757208e0932827c4dd0cf1410613185df035601fc36486c70e661e143cd870b0c0219148208ed6a09b0a441438366a0973dbc3a8504985ee0572823c7850e1541160cf81bb1c5e137c0878170a08714c42375041844a093c12683071db60a742f38f53207f16dc321503d9fba1e5281dc4851dad40e60d98e5889e716dc33344f189e214bc2794f9980ea3e6281bc4b709dd40d626283da8e0b0f3438250339d760bdc76c4171878e0fe40b89031a04a1d52817c7850d8d40b62f680690805409e11290268e131c24815c7af0dad40a60058194a04f177c02f824e87fb0f3c1fe50258f421b92182c06f08010c06182834d0601408e2ac90218afe165a7b6c0751ed9407e0c0858309dd40760a3856509a92b1e1b8836b06da2b1a0cdc1b11c49065e0cd8017032d406e1158043047d19be08b81568cd715642cb46338cde16a4335462f8c66169c31750198f7e1c563d487148e831a8c2ce47178e821c5a80bc5d7048d18ee302863aa02b1944809c5d30cd108161a8834b0b020812808c55d0d45403e1d28324a01b045c0ca500b8b9e11b431950098e661e6a11bc223005e09f411b467d8d021a9233cc6790b6219f27f1c3491fc61eda79ec1d11e7a1502803c13f200d09762f7825c8b3f0f342ac855b07e116762cf85250b391cae3d8872aa00f15941db50058cee19d419184ec83db073c0f646598b02165a25cc4b90cb10ba61748156a00708bc13680209fd3015c7f450018bca3ffa31ec2b30bd618f27ffc3c707ed3ff62f486389ff70f1c03183f89ff30b441b34ff786060cea7fac04902b13fce32086be9fe301f4380c7011fdf1ed43604fed8c821e527f5cfdd0ed93fa61e383f700fa3f9e3a787b30d7d3f963de87778f621dda3d2c67f0f49195e2df86830cae15027f1c7c50e593f861ca83b091a7234c2ff890c9fbf0dbc1d946898a921a221ecc3c507b13f763d9874e9fb714b429f84709fb3088c11b468b8cfe1a2a344c67f0d113f4e2e686911fa618aa7ebc3c50b86106c1ec4fd585120d9a7e9c6a3058618fa7e8c6650d313f3e08b81588e3f0e9c38f4fcd8ac20f742384fcb839a0e7406f81fa9f6b0e547da4fc98cc2196c2df4fc786f6186c3474fc58b223f0e1da8fc18f1a1e3c39e420383a2080a7dfc5530c2a1e9234dc5670d35058634086990d3619442e685be82b7056c00781609f7b001c002845301613eee115803d0baa0bd412246b380920faa358c0090d661ac2305c60b088d101603983cf09d217b42024fb98b8a08da266c22d063a096a264c4c9099a150233dc5ed0ca20c8433d432785a20c9a7dbc04902b93ed61b883b49f67006c0ca4fb1822e06627d7c3cd0456012c0104fad896e15027d5c7b50db5327e6508c9f0a813ea62eb804b07d93e9e3c2874a9f4b1ed43804fa38ca219ea7d0c11906cd02860ea80a09ed30abc15483668ef31e843bc46f19ed21bc21ffc3cf07fd3e7e1e784009f330f3c7cc4f8d8036067237acf8d0de11ae635c86f49f3b181431c4f9b9eee1eda7ccc5f108013e5e2f7825a9f2b04740c94f93822e064a7c8c4ab0b2d3e3e1c581ea8ec715cc2a584890b221d8c7c6c7c50f0d3e2e0a8813f00413e2609d814b00413e1e2db866883d715940f54f858ac2134a7c1c5ed1f030f3c2024f7f9ed616427bec3cf0be210127b3c1cf1ecd3dee11685f104b93de62ad84ab08e11b3e3d786ce9ecb073c7b24f778f8a1d8a7bac7491ee71e8436f479d8f5e1e727b8c6810d353dbe3da87449edb17c412d47678dd21e2235cc6b90ecd1c4e3dd87129ed71ee43c44f698f8a1eda7afc1cf1ebd3d9e2b48f65870207b27b1c74b0f0a1c0a377c5690ddd1bae39287b10dd53d7e2b58f5e9ec31d143da87969ebf0e3c0f64f5d86ee1a327adc6050c553d662d885b70c713d5e2d285a70c713d5635d87c09ea7179c33b4f518bf62a4a7a7c64d0f4f1ae43d34f3786f23cda7a6c7b91e970dd43c94f4986563d1e1ae82c09e8b08bc11883668f2719fc3c94f439e660eca7a0c7370dd31eec3744f3f9e660ec279ec11f04051c8e39b87bb0e453cee1e883d30a813ce630b82809e6f155c30b868e84d70b44135838506cd3cd60e5855703c13cce3dc87369e630e1c0a283b69e5f07b40f4838702b93cb6167830e8f27155c346473f829a071a38fc1d102fe080a382c5d307dd19063d987048c7f18fc2d786408d7b1af439f46af8d7a1c7a2d1c6af0f26168a1d0c3a10d451c663e287189e57045c0104f2983a20812793c4b709a91e96326868f0f4a1ee63dd87b89e4b1cd4791c7c50de11bde3c786f69e430d0c14046ef839e034c1c581ec8d771aec37743b9892e15cc2c841eb839e051c0f543b7839e07aa19ec3b9067a0eda78fc1cb0a960dbc10b81e09e3b07342ba839703f1) (q (ReplayFast.packedGroup 6 0x193a3bdc7c50ef51c9e3e287268dfb1e8437e47718f5e1dc237dc7af0df51b363da86cc8afb1ecc2be46ad8f661ab2327c7ad0c9d15f63c1857c8a471dfc291477b8ef6148a397c7810a451ade3be852286931cbc1a440098d6e002235ac6b500111ab6356800899fb1794031847f1ffd1e4e0e790648f0b17a41fe474b80ba41e23a4c06320a51cc61e7902c860b0f3c18245c98456405a25cc683097108de2e482368e5b018c800460b87a2182a34dc6810d351ace2bd8fca84eb0f34359412183a60482117c22f04e90966116825884af08b412b444787a2111a370c2111e39079e0e781e683d3073c0f441ef839e07ba123c22b048d09161158244848308ac12042438456090a12ac22d04a90fae1e683ea87e30f341f846118d0a184234cc6810d31100e1e7840285b708c416d423f845608fa100c1d1040107fe0e881fe8d3b1a0434e43ed86fa1e4a1f4c3cd07d90c261e683e882e301c40b842bd8bda420204ec22f01390aee03a8f7a85130f347d4405f80ba018c70340058dc20c24764828900c63ab4116805d1c1e001402f806519fe340c75d831d04aa03c415e82bb1f2a0d9c19b837f06711c2e01085b304b11b8602f800503723aea36fc17700410c2e07480208613017c75d8edb1db213a433d416f822e412202fcebb000a017c6d88eda826710b47cf405f9c8e41d47238ead00be38bc76e873080bf017c14480051daa10b476183c5080e177c1128d0119fa043c2628e59006a1d2c3a187490f0a1ecc3d0870b0d5a1b8436f800920aa04cc7a98e0f012a0c2412880d902dd0c261ba830906160d2439687c50e420b827a9c0fd00093b76002808f1da91b5e29183490dae1e0276bc41f204d3b5602f8289000a01a47cf85ed1db5396601a90268e9f01a43a2c5e91f3d0a263a28289033e3aec76d8edd099b0c8426647458512391c8398289033e1cc68198ebb0e8a3b72135c3a504d51b5e3c7873085133b2400286d7082a3aec76d8edd037636c475684cd05120c8418d874e9b63019c1fb474f8bf6391c0028cff01fa383c72c81ff03e6230a386c7330e191d161e0833a86230c441b346d79d9217740028e2f1d76105476d8edd0dae13340dc8e47208a41fa36bc4150bba0f1c18383211c8e137c83d903107f113361e0833887b7076405843238bce19d212dcfed0c0105c611683231f2d020e81e8600800b36c475d800500ae4234764400587b636c475d82631d5a3db46d89039010638bc76485dd078e36c420c800509ba0fe43a987af0dae1d3c3d986bf07b6098c7568ebb02e201c403684f11c1e01ec3cd8003053a0acc81d80e482e310ec6d88ec908320f6c1318ead045a3aec1fb84f1063a13340db82550bd60ac476b8e0f090a2412041cdb1004e020c76485dd078e36c420c800509ba1b141fc40059b623b2420c83db04c63ab41168ebb000a0c740388fb104b6095471785eb056242540138ed71c1e1d3c3a984850f661ebc35f86d702e2067c03d41719b620f6c1318ead00e208b475d831d04aa0ac4707829d032e07c407340059b623b2420c85dd078e0f6c1318ead1c8e1d140368e0f0356137c1fc874f1cb21ecc0f986bf02e2001403d479b845a0c7c2f782568e8b36c41ed82631d5a3aec1fb8eda8db708b412d825906223da2362c74f0f661afc03d43f7845a417a1edcdb1085236c436d8ead00aa1b6c75683db1d760fdc6d884dd1db63b6476e84e90ca2391c3628e2f2066421476185c30056410476a85cd0d2219a236dc3db1eda3aea362c1ab0ca2009c84886c5021e1b0436483070f6a1ccc7a987450db61e6c76b85db204e3b0c81a8ed50b82191430050358ba6416434884bf202a0b7409a5027878a170c81a43db9d760fdc26e8db11d920f1c2ee805707f21d443a787b50f661d1435f8ed9212238bc76d90851d86170c015807f0a1a0f6a363cf41075d0fde75d8db11db63b64328909f1d5a08942ef8055204e391c1908fa31ea617b476b8ec9087641441e38e0f00d63ec471790910d921b1c39987850eb21c2c1fb824d0c6e2a42813cedb1db2427c75680550356409c848807f1c5e00ac8428ec2a04f427c75685df0d921b1c39987850eb21c2c81383071f4617b4764908f878e423a84fc5ef063e3e8a805c2952015427600d815ea13701d47be5099844a0a8c1264609878a0f6a127c225049d0276304809ca12f0c7419c5051844a41e4151905084bb01c4116832304b9425615882b31c1e41e476b50938b9a4162362c05321221b1483d508b845a422a7b6c22d1eda0c7c76d5091804e06c403f508f89be0fe2846c055211a08b4756508d80aa014c7568e4721170c747b6508981361502843c06f1f01421632881ad8ba606b282fc5ef20bd420e3038540a0131b248048600a0f7043c0d2817289cb06ec83d44e189ca1382840c3cf00e613a42014401879e01a4200507f81fa383a36ac7b30da941f600d80f6a0f700ec04846e58f8a1cb41a446c58dca1e84362506f835241ba473c8b720f6239a82ac10f034a131401a8134a08b4154822504da09a042a834c48520d241e283dc3a903fd41e62f084851ffd41de328867689b708b47b644d789ae149c26d507583523962839ce2f03423962838c031021e13140ec8132a0df01741e384df03e60fe40b88753000e1ebc36b80e087df0f341f7506d8546) (ReplayFast.packedGroup 6 0x1d4423f83c71d9a163c086c4a70bf62342073c1db01ce3a9c75984cd1d69039e0028065020611fc1e38007080e33f43a8875320561dc4086858f094e17ec0ba80e711a206bc6ed41db811e001a0b3c00702ce076c21980691f063b1a0edc007000a10b472b8e4503e63b4476781db17a2023c48f416782c60f6c21681671d6d0f6e75c8ed11da606e42664035806a024c22983da81c30f1402d822501c1043602d82251bbe024c07181f1032a40340868ec91c4523d61a781ec91cf173c1f84111820604447548ded1ec233ea3b9c093064600c422987430e8e1b54367877101ca02cc251829d04ee163c16583c11cc11b4e25180b10da61dca36bc1030dae163c72946d79bde3d4c67d467b8bd23e020bace59153e234427f8a9c82cf390c763867b1d8904462c78e5081cf016c049847f19fa3b6c3a983072056065c0f880e281c3024c0188940800f039c003806708061b5c0708111000a05d40488023007e00e401d81671d8237c4191845301261d1c3678bdd0161234e0a08120864700c476c41db8ca20c8a0bac0670806024401f80391c1d059e23f890517b6059c0b28b851eba28d2003c00701cf04446fd86d701c237f407381a90bf6234a003c0e113461b5c0888005000e11fc7228cf71d56395c0f980e7035222dc47381ff04960e9c47a40e794f23d747cb400781c2040c4d186d70222377402c8e35000e076c6f685dd01261cc2003c0050222038436b89a31bba2a240818e35120a016467e87530eaa40ac8128e4901c6039c003809304962f4c0ba4e498dae05945ed4e359cae06a44824ddd81c2040c4d186d7022200147228e3f1c6a383c6ee805d19fa00fc049875320561dc40718a891f52083c25384a30c96112476a8e489f5317ec4864f97919a2a340b289e294f32334546816714f11ad635a80e49f2b14c42cd4cf580ce024248fccf50352247c71588ba81c3040c0704f7b87020eda7b6c3a303fd3d761d381fe9cab0b4c0904dd985ae04824a0ce551db11cc67ff906701c51ad681586b481c325040888005084a03846ec8e0b1bf61cc4706806109be00c42ee8ed91e93412c1fc4f398ac23b2e269853708e13b0e2ad84710f5b14c42cb421f80ce33fa070c9a3000a2504212819f0222383c3d6803b1d8601647608df11cae33d476580311db2024c0f987430e8e1b5436786fb01c202cc10f8e2d853a09dc1d682ca8f5b00140888941084a268c7078ec31d8237c472b8e2d00623b647ba87ac9d8711fc26f8bda9c1f377471a8e451c86163c23f845319f700c476c84a319f31dc43a349418222250436b80051bf600fc0cf87311c1a018426f85dd07f21d543bc8cf90b1e37f267cc515097e383a398c7311c292f4e26f8ddc9283268c36b8111000a33e40dd8bd30b3a340c7158cfb08fe391472b8bdd03e6250267dcbdb134a28d45ee83c119f608245ce4e2b8b0208025eecdf11cae07647164bd3800a1b5c01f811117a611fc5ee4bd39be233d47158ecb03d215a45e94bdd97b62f747618cfb19e93b3602d82251c46377c71a810f005a024c3584e2b9be2395c67a8e2d03b226aa67dc4df1c6933e6088800513461b5c75c847f17b6137c7204cf58b1e395a5e8c48308fe3b32382c4cf0e09268e03483fe8daf109400245a183fe0abc1d382548903110c050447b99ee33ec2a041dd874a3d220edce3f03e63942089c3d90b423ffa088ce2b007e003c03280051e723d747b6819503320e9c5e8811102e2044c7068cff1a01044e23f8ed0822307c401d8039007e008c00281111bb2382c6fc84531e5237f4292853103b207a423889a2822311fc23d848119ea33e46f88ec11c5a3aac04983c51db2089402d87430e8e1ab436a86cf022604447de80e103ba076c14f82a10dad2f467b680651c56003c0cc8195074e001401f80391e7200ec5e889049cab1ab43a14bd1800a3ca429285310b0207a42388bdd134a2f4410a8e5508a6377a7b6c0891c553ce60328f389ec337b42298ea89ebb01941ff4f599ec23c727a9ceb708a637ba79cc3ff0822106c7604ebd8bbe093a715c06507fe001404881b9036a10947048eb91ca638ac2c7805d0bba11fc7ff87510ea63dbc3b8877d094e128c75b864b08923b5475e490989fa144c484472d9dba1cb279bc5dd1ffd3cbe3b884a69e3b170c3004edd9fd6129a76dc72d0eaf1d5c3a44ed988a63f5a765c44908a611547608ecb1dab173c1f44ec9805a1ac2761c58f17b93aee05c80209d5b3d641914e59822e40340cc83a71c8f16047944e2f8abe0e1c0f64e0f87de174c7094d038abe07a2680c47f08fa3842384c0e50e12093267fc2b311ff17ac12c48a99ee600223e2c8ff1182082445444038be2100a3ddc1a5208d1ed62f790048f6719fc7df47b1839e3cba3d7c5e120a11eb60d790708f5318147e947a186f63ce2174c11905d11e3e1118fb88f1b19fc7e347838d023f420f0c1cb03c107ee0e681fa8477088c11d4239844608e20f1c1cb03c5077e0e581de83fb07340fe41f9839a07e2128c22504a10fe61e383f8849b089412647818cfe3cda3bfc67f1eb91a3633f868c8d1f19fc347477d883e3962397c78f0e5d1da63c7878c8ebf1e3c3b447338f1e1d7a369c7330da51b2639986c88ebb1ea43ae470f8f521c3a392c7b10e491ade3dd86b686931eec1a4464f8f8a))) (q (ReplayFast.packedGroup 6 0xa5e01a8dd511a2091c6fa8025034601fc35f8641052e23441238df503463c4401a8dd51f3e17c40808eeb0ef23872468c0350852375214bcf11006a375403a806f1dd62a7c70e4247806a375421480351baa091c02888d0848f2e1414b8ee10b8a091c78885db034600d46ea807f205e1e643008649020e3c225c2c0351252375214bc247034600d46ea80f91c3a014403e80f91c3a00d46ea805100863c4435f8641052e3bac54fc2a308f1091e01a8dd500563c040148ee1004e38cc0118f130bae133c17c83f1019a091a14bcd831afe0a5c77840838bb6192423e80828e0b01243824a9d88be1d742914a9585e6091253cc5cb07b11de62f180250ef126ae0808f0892b3178c126492983663a6247fc0750db5234607c8e1c8ef30a8c03e8ff30499068e7888779001600d46ea826304ca3bac7788ee10096011c0218f011c6637d421188ff1e06015c0d18e4f063a095414e82b11c3a024c83441a3806a37540d188d091ff00d46ea82651dc23bc41318eeb1b0635fc2f886db05160bbc12085d51e251de678880351baa360c6bf87791bea23fc4ac8ee104c610647758ef112523c0a4acc03504ca375247fc0351baa23fc0cf80251b0635fc13182651dd63bc47708941002e01d4038806d1e06393c70e81a301261d2c719875105e61b3411f815704ee075c0574941923e1b6c2d2824504860b9c1428f6906ce0c5c12a48ff806a37546c18d7f11fe3c0c13182651dd63bc4770892980ea17c436d891f85160bbc11f490b8be2096247fc0351baa23464518f090ee6233e0808e1c8ee700943b948a38bc2015c012847d0d8a3ffa3b9c0510ee51de601a8dd50ef2099477041a7834e3a623bcc0351baa3bc43bc82631dd51de66c18d7f052f0a5c1468243203616942d382e70db63da400a8257045e0c5c1b347738d8a1d2a14bc2ef052d1b2e35686cb0165020e0418ffe8edf1754122476d8a4a13ba394c14d1e4d1bf60bd81208da701940dc80908da33e943cb8600894f14bc2cb44a3898a182214bc297047d09ae2e58fd91ec61822110d06304b20914135824281c3175c122403582123c2421280351dd6087c78880fd1c3a0384781874b090a1d4c3b881091e1219241108e98877f175c12142218b1e129a070c72902123c2474c858f077e38cc74c81d901fa387478480351dd6087c7888483005a024c05180670da611242298f01007e10b41f584030f26408c4d54035877e38cc07e8e1d094604240818f091d3237d40d781d90b1e00b41108f030eda0384727803503e61b4437e821c8edb03f470e84a302123c2474c81031bea0efc71981af03b2163c01682211e0603843b681b91de11db64518d03121500d61df8e33020637d401680fd1c3a024c74c81d902123c24251803501623c04224803f05120fac770879304c22562110c09300b633f423f87510ea61b3481586fb015e039471682208e630a34121472d87823c5a394c1031be91b5e11c8ee08b4309dc1468ee104c21e3a272c03d047d128e21285a0877f03f470e803b09ca393c0da84a31e0604240818f091d3237d42c7840f08fe1b5c775821f077e3c4236bc09308fe103c02e8117036a01942f28cfd0e5a1d4c3ac902b0e1a038c0f88193060e17ec12744a380ca3a6408481031e1237d42c7809101c33c2407e8e1d080e10b4780832308a603843a38eeb0ee2087c25184831e21139674c84e50b43042478444e581fa38740f98059084a040c6fa809309ca3c0c23f85dd0e611396246816301fa387403484e51dd6087c2d08f110906192452444e580d2139421680e089cb13947784515828a0e1c266c569076d03862668ef11c3a023c7808f0902063a646fa830b0b1e03842298323119e2a543a3859d0d9e0f047de821314f513361308ee11de23eec78944798bbe098c126430f8d821afc7d2864104723f64126824f06e60b7c134839906921ca4187447380aa098c848430b88e614a423c42bf822e0c2c80641db857e23fa073cf590645017e030908e800f001c02f800501ce38340ed84cd1bf6137c10f8d01123a06a46fe44cd800e017c0b88e14822700c422984a50ede1db47b78fdd0225128616882fa87b717bc12c42d985b212e2088c7470645001e02f83db000e36c472f400780be019c1ed8cff000a36c4088847f000e101c2c78ee3077f19241df43db9ca6001c02f80670222101c75f85ef02e2096414e85dd20de39021ead04b0e950efe76e874a82eb133c1f8416785e20efc19d4111800e039c21983d502cd039e02f80671ef9023628984fd1255017e0738dfd1c0e001c002858f0222383402f8e09011a05d46fd84df035224a42ce8e2b078222fc47e833b0412229c0818e2e82eb382470a84cd1c2d02362f28407033e02340dc81bb1bf637e426f83f90ea61d543b890250ef241ec28a8307097e131470a8e0b1c26174c7d183f10bce11247088d010c921282088c0691f063852086c4511fad039e0038407000a039c0b383d5086601a4086811100b6001400383d5086601a4081810d080e1b5c3b98f831be504362418f810bda17a477140e7800a11fc07381db021a394471f84df03522472086c00707e610cc002847f080e33f43a98771020604342898503094e17ec54e410d800a11fc67e87530ee205d4086858f1ca6397c8428e5c82eb001467e87530ee2) (q (ReplayFast.packedGroup 6 0x16943364fa9874e05fc0ff4fa38b0606041004f978b0606041014f83874e06340ff47e58aea28ca3e4c7c904221f927a9c607088d3b161c786989a03154c6808ec49d7f15ac75f4eaf8ad63d4a6d9cdb304c63aba7bec6a71e293d762b58f5c9dc7051c3c9478d870e3b8a397c72f0f193d9e0a384d2898313043bd4f618abe3cc27aec1451ea53d660658f5e9ea70e3c1db4ecf86f6185c34587bd0f7e1c9438a8ece9ea312bc3a04f3f819607a2795c6a30b313c5e7a88bf4854b1c641524f13846a2a4a788c5490efd3c261c18f709e0b0dfc19883c29e0701b412a4f0184d21864778c0ad05013bae13480df054d0b961b9823505c93b8e0a281e69dc317441214dd5873a18dc2bd843f01be375276dc0df0d5f0a9c357848a92531734494862c9db30bdc3344ed7863a01c47c946f78dee0a9a769c07104a91c762e882408def1bdc38e4ed18ab23772767c23504fe0d1e1a382e09d9b048c0f34ec981963d9a763c26905013b1630d8ec18aa61a3a75fc38f1ee13af62a9878c9d730e3c0f542e387620d041714eb7887e117a129c253201d3ace1c580c903ce04dc0a18cfd0a520214010900301fa0282755c4af0ab6165a754c0c50176008274cc2d105fd397625780cd0c4e384272cc4711caf173c1f7472f8e5e1f02727cf3f0d1939261678e2e9c8b3ccc34747338e66116a717c3771c5d390e2e983e89c8317ac12b4e3f9e7e3832719c38b1c6538d625d81209c67157c67e41fd8af6037c0fe4e2f85c61c943de868c9c5b12dc2764e2381923d7a70ec24b0619385e06481e69c2b2f442ce4e13887e122a708c7ad08e9383e0a682fe9c1b153c3bf4e0b8d72122a704c5810e3d376e1d48dda9c0f17b41fe4bd185922f426eacdd5091537f609481e09bf7153c346451b8a36117a0a9c153076d37e61d181011c8d37d630d89d897a312c45e8855d0d3e37746f9cbf50a0230c26f8c3f51e092f462578bd11819377e2af8f7a97a330e460e8b0706f6186c2a9843f091a377c34787bf0eba2f4422f4def8a5e13426f6c2cf0dc9377e1bd861b0aa612342af838103da028c22f875d0f7e1a3a6eec57f0b31376e0788e469bab1ae40fe46af8d5e1daa6c1c5ed08011cce39987c09b0317541204d7d888e1502680c7bf0eba117a67ec0c903d933ee26a84d117bb012476a4bdb8b9a19a42db862897a7011c11f4bd1815a276a5c2ca370bfe27aa4d5c9ad0bfe258a490c55f1ec91dd62af81ec8e5b01cc1ff439f873e0cbc1e14701836a403236bc03d048515f6380800083cb01040af81cf03ca1502150c06b1e55091e3bd8775098d046608c82da834f01ac83e819c8153171401486c10d7e3e94320878f047211e41b98269048d00d601a80a90572069a123c5df00aa11e412782cf0732076e1a4871b054d06b601390911fde3b5a057c06d03b500d62be80351baa06b4780802b015e091c7758e1d00a235f46c082a100fa1b047b78fa51de21b5c0cf81b71d32393c0f98f13124218241ec84571dc23f6436186fb053e141c056821c8daf3bc415080351baa387402881ad1e0200ac03e86bf0c82091c77589ab049e0c1c2e186d70e5a0cd236bcef1054200d46ea8e1d00a206b4780802b00fa1b047d280af05ba0bcc36b49ab848e177c7754931860e3af2494c5b70cd924860d68f01015e172c22b8ee0854300d46ea81ad08463c020d6c57d03590a7e2e280290bbe014436086bf1f4a19043c7823908f2093c1678373053e0a84468c6e50e220a022bec2471dd600d41318dd4835b00d46ea84290afa1afc32080af048e3bac01a8dd51c3a01440548479053a3bc478981ad0b6240fa210c0270842128a057c0af1de1233e2eb804b048516860218242815f3c5c1e080af048e3bac01a8dd51c3a0144719842908e61afc3208479053a1b047d280270216168416540af806a37547198027048e3bac21484730d82387402886bf0c8211e414e86cd1d321cb40838df5012607640578277059509ee2eb827a8ef3160c79442218bae012c11047219242123c498464f808a0faa273c4e71f0118d62eb804b07e11836142860d045d1136015807e848f02a415981a78c7e02a20d1c5b70b4e19b2054c0351baa3c440d182471bea23440548e4f0c9e3bac0d38e1d0b461afc7788fdd211618d20d3cf11034623442268ee10b8a176c0d386010c9226aa0d3c8d1034600d46ea8799205e069a327c0351baa3c440d1805511a2091c6fa87791c3a113477085c503ee26aa2d1c02500a201f20aec11705e60572226c44d0b4518d63a58f028b4723440d1857d806a37540d3c929000102a646880351baa091c6fa80250346014c0d380a91dc211362be844d1e0115f63608f6f11a200d46ea82471bea00942e184a31c663c4c22bc04705f21dba226c5d700963bc4789829785ea091213dc04b07dd02a601a8dd500a623441238df51e22068c2e281f71e1202a4781827b0d7e3f743a588ce84f7068c46880351baa091c6fa8053004a069e0d3807e84f31e64817807c83ef00942ed81158c92402403e40a98b8a088c01a8dd500a623441238df5004a3c442ed81a31afa36040d5807f0d821afc8178f6f1f4a1e643c782390c0209e413d80a91e0210ac14b40a9878a128c1ec8609089a115c05484c10a0e13e4356811505c61c843bd864f0dca168c0fb86350af9) (ReplayFast.packedGroup 6 0x7dc14f83bf03e61fc4406444b86a214b4317862d0b9a1a62206c1d303aa16e42dd802087f31f2466a43bf84c2323216fc06900ce07d4084853f0a6a14b429d808705be001440f847a85bf07dc78b82610822345a14fc261199107de1308d1a83b307647f540958a7614b4269853502c613b40fb8225012a0a5e1308cf6844b098467941f784c232920fac28f1dc1072629d852d09a614d40b184ed1a2e344c653809589be13140d28924800307d404a8d690002316c2178d5d0bba101c0e981d103921d0c7ee805f198235fc0328d37064206e40c941c983ea000462d81c91a9a089468285cb006e101c0e981cf0c12128c25f8cb3007605640dd8d36800307240fa800100ee10e20f2cfef212100060e48d4d044a341401b81f5080e09940fb800100fe06cc66c4001800232cc1128d05012a35a40fa8265039235342e58037080e0d9429f81d30a6a14ec3608f6f1f4a18241ec82390f1e12fc16e8d7f03ca31fc0568101193a07d404a8d69039e0744258840519b233040f98507129507de04a8d6900a207da000c2251a0a07d413281c91a9a172c01b84070362128c3a686c9000108960e48d4d03ea101c112800b004600f40238c5b19660a5c6ae81b10efa1d34364847300f6347c028890b0562327214bc22503ea00f41f981c9087108966bc822518b63eec69b4225839235342e1822b03ea101c0e981cf03aa00ac1128d5d079e049c0108cdd009e01cc0d68cc1196606ac03f86c11ede182425f90011af108960e4807703ea0fcc21c421d8baa0a5a0fbc1011939072604a8d690392041c63f41c98392341402585d71a6e0a5c6bc41c9812a35a40fa843118b600940e48cb3009202546b481f50862316c0128d79039232cc0e981cf099e057c17b8d36839302546b481f50862316c13285c50856357402b85dd080e30ec0e490910d7e3f746bc8d371afe401402f84dd061e427c68f41f5812a35a40848c5b02d710a478b40a7881a3ffa04ac0a718fe040c0538c7f012a01141e681f7193a05ac6828c3b0392316c014805103ea0efc0938d1f201a0a7c03e41f583ee327462d816b1a0a00a46ae847f082634dc0fa82651fd107d62f085e51aea347c6bf82b30f35049e0e981d5045a01d4010409582d634146a685cb006e0f14246852d0a7e11bc0fb8c9d0446029c63f8c3b0392073c0ea810318b6107402883bf00fa089436086c304ee3dbc7d286fb01aa29e430482390082113c22583731966130c16f812d0262049c358809519b2234414081f50e2208742c5877a877f05ac1328d04844b172c01b8ff11fb107de05380f918fd05ae0538c7f091a0a34021853f039e14b40ea80d5077e11ba053c7cd193a40cc05389e91a3d029e4278c5b049233740fb822b109e316c3e68c9d091a14fc29680a308ea074c0e781d5014e3ebc6a68453102a256c01080470e123362053c02500aa01f435f8fdd0c821b04112853f0a5a028c23a81cf03a201bc0358d5d19820f1c2f2874907f205b40b589e51272029c35841f7909e316c01287cd18760724682842704ca171481a8d1f00aa07dc054807ca06b1f3464e89e9856227a2819c84f201b109c62d425f84be01f2427c7cd01fa32723fbc1d303aa40323e6c1d303aa40d462d903b1a3e1fdc241847f1aea35741e785e900d23e7c04580210456341481982610f9a33623fbd03518b61fdc0348d5d010e207e2088f168fef40d462d848d0a7e14b4051847503a6073c0ea87f71a9a114c42790388fef028c1b181d306a2073c0ea900f1f5e1fdc427829b015a207a81dd03518b6123429f852d014611d40e981cf03aa08b4033900f1a9a087c2298d75090640e642889b30042336401d870983b232ca122c297048a0bcc26a45e38546178c2418708a06b01dc06b80a3091a042a819c089011e16d47cf4d61839e074467c8995128a08344524cf999f2289c10388f899f3084c10488ba99bb098c68f4cd1801603da649ccf907b129fe2e082630c0127a60ea81d100da03da4b0ca7f12c208244f44c898aae0df4347480b8d66200679283b28fe3120c23f8d608fab106c64947c9991231c46688cdd1992024c23e85e100ba41b23e3c1cf03a21f243f887c7043220023e4c7c90faa081c40547c984261f22818c075121540b621385c504ca07da813c5350a76405e03a85f121163e04683c3f709dd327e1328d06992f14fc29a852d0a76326c64f847d192d3f5e20a8c52915322a409a4d45883e10546a245ad8b5616b401048078b9e00fc2188fd68fdf171436847cd839e074440387cd040e1fba807c1d303aa0f3401f8020a01b08ac01e80209f0f3e1c31540818b9e0202804c05d20d53b66024866e8103119c04046518a5a14ec6258c6118d231942e690930ca21a4476c84d2a00b015c1fc500185f2057a3fdc4c50ff53fce1e683cf08713fb62e78fd6863f0c7c33b4feb83e6225a7ebc46707d116d60e981d50b6915f62be82369fa73f4c025803f188d3f4e627803d19e53f461cb83b28f07158c1c48782844317c403a82209f970bd41204fc7815a078a7dfc5cf0b9a13427dec5490e733d0c347472b8e561ce204fc565013e025c2a0835303d937f62a58dfc9f733d7c0208eae831f062c0c780209f6312dc2694eb7879a0f4423746638a8e3ada32ec65d0cc616fa0c8c3a70b060644101466d8b62)))) (q (q (ReplayFast.packedGroup 6 0x5940fc42b982fe0e9c192424d86e237ea0e4c55703c505d62b481ec824f189c34d40f78056170c2ee80f700fe1b0435f8f6f1fba182427c900481ef177401585c30a1a140c7a486088107015423c4063809205d2027c0370b961822017c5cd20b5008e031808280230b7c0008fd7005e16bc2d285d9002217dc630840d0391004616f80231fae314c01785b30022013c07b8c57024e0efc62e404f809e176438387510f2e3ffc30083bf18ba121431b8c3f049a01b4624402385be314c20a802f00460b7c62982b90bb203dc3a88fff077e040462e8485187d0efe2f38c6481ef00bc2d785a500023dbc7d2846b0b1618b2011cc5705be314c20882b9005e16d407b80228573018c02e8c4913d230fa07bc1d503a211f423f8c5d01ee30fa011c02305be314c01785af0b4a17640088001039e3ffc3a88f6f1f4a162c316844906b2313c7e9804907c20f942e28239188226940988bd881ef0ae407b42df805e17b4632402f805e0b7c20f8c4e85bf00bc16f842518ad0b7e01784070002173c23383e9001610547cf8c52805f0efc16f802f18c1049e32485db0c021e54320800b009e020c629812700de312484c8c3e881b0044000828f0b161fbc623402f98d2317462b86490bb60004348801118963194328901520160b7417a8c3d188e00bc2e286d104710b7e1df8c5d0bb600042dd85e1051e162c62386ff0e063f747d38c6918c216b434885b708f6199c62782df07c63c5a16fc40d05be314c02f874b188601ac61f446b88ce11aa2f0c00118d23184328869108ce18ba2ddc0010b9a31822d6c01100021734348862b0c5209dc147844908ce311c2258c4e84b7096c126446b989e11242358359006230f22c5c011000209dc14a828f187a311c017878e8a5b01ac07b444b8b9600dc22544a380c61eba0e4c1c90c5511ee01b85cb14f2182422484bf20b5113e01b85cb1fb1112e1ec8f631fb1103e10b8211112d0fe610588a0877f3e74000435f88fe3fa21acc5c307b10b7e2158fec853f3dfc34741a18086068214cc691052f0f04351423b809607d20e4c69118d100460008011039208ec2e8828f1f960a5c63082631a410a5e000823b0ba20a3c12082dd039207d402580470016004414f83f718ca330c6aa8cb90b8610847ba905484770724008819504760a640e48011032a08ec4f48c3f053e310c03a8c531fae1774622906f053a0a5a14cc3f718c908ee0e48011032a0a7c11d8298853f074c29a853b03a201c40b8831d211613ac0ce423b84ca00440ca81c904760a7c65281b108520b7c005804519fe31cc64f8359204e33da1acc8a30ee600140808c8a85bf014c1328011032a072411d829f194a06c401383cd085214fc29a852d0a76049c23d85dd0d8a017a14fc5cf079a0124093829f1cae0fc4233843a853f133c684423b8852065429a853b202e10e478b41c98022072411d8c4a839300440fa80470086008c02581c90202312c6488051085232a469581b120c21df20e4c1c913d2042a0e4c1c9189507de07b810a832b07dc0ca429984ca32f214bc0110f36319211dc26519e107de131826519dd07261318d0e832b31241308c468327061c0e04011832600440ca821f1a7607dc78b81c9047634bc0848d3308fa023c6b0423b879e022c09341f780ce08b4807841f1a55072603382c7011616d412c4195802200e40ca41a18ba20a64121419599e2098468741939996004629a853b002206e40ca8193045a0fdc80784ef011e100c0e44193832a064c1e787f7002207dc0d0808f044b107c78b41f7885a07662ff8f1683430894689419381fa00440478011037214d429d84ed032a074c0ea81931e2e35144038faf000e0a5c20781f6832b021400841939a2e025620a8f16802300440e981d10072025465e806503260c846854095812a0044033806504c232fa04ac011012a06540d0831d0642098469241a18a6a14ec1308d07197d06560e985350a7607440c98261197e0fdc26d84f4812b074c0e8819504c232fc1fb8cc2807300f40fa4011853e008c01f803d007200442d78605034209dc310861f012a31c46638ccd0b96042466a81d904761c0c7d3832283b30b745ed8ce0812b04240058039007600fc0458f1701fa0b247cf8d61192e02543f881d883430a7c16f8109007200ec01e803f06b2022c07e81a085bf0a7c01c803f021214fc29684710c5e33ac3488ce080230a7c008853f007e14b401c803b021211c401e835106be0b7c22543598a7e0d4429a852d06be11c42cd82df878218bc19d86910605068629f852d08e23c5c04a81a105be07660d081cf03a231ec0ec8c9a85bf07443ea81f31182126445c4095995a106c6574011853e002c01c803b007a00fc29f852d0212022c164847100220ce416f85ed07ee025216fc16306b20d7c19585f10393351478b4011853e00ec01e835106be00442e68ff6812b02540e4401186a20d7c3148ff70022004c32e833a853f058c29f852d021207d407e82df0122040c2da840d077e113c23884a30c5a0b140ea81d3012216d4296825907f2008429a85970f8e0a7c66343f9880e0f3c31d83f91ac2325c3f881f70009128e0e981d50b59113e29a852d0a76403c21684ed0b2e08b400387c7053d0efe0b185350a76074416382c9078209642258fdb201e10b427680070c76) (q (ReplayFast.packedGroup 6 0x188c330869c9c17037c7054f358b0a1aa409347c9829a1f2276bc5651ecd03de02b80f69bc708346f1495b8276256a2c5c5590b151b0e1ba86c289cf01cc273430f80660c3a054c26301510afe03582be8f770f143dd429f8a920a7a729c36f1ca53b161bd868c9d830de40f14ea78dd235a2731c01500160352385c22d0e15397628389469ca71b1c0f146fd82721bf270ec5750ae2296a6fec5d307e137b67aa8ebc9bc70e5c16f4dbf872e3f7a6dcc3ab06cd17c62f885be9b6f144c487c50f121d1fbe23687ee82e305c42754daf86e23f12384c70907d5367e1b78fc49b3b0e2434e4d7f9f820cf26bcc4591bc535d62b5869c91a715242a589ae897312ec46942d585aa12e23b9c1d10ee513d61e985bd0b6619dc27a4d6986de078a37ec4bd0df93586144830904ea174c18044f38b9a13cc3184d5d9e4a216a384c04b0e11355627e8a4f8a0e293a6a6c4fd0a0e309232ec3890cba1a726a2cd211fa1097612e84ea9a77143c5d04bed8a1e2fb269bc0c70041234e16988d28daf174436b46fd85a61bf2682c2f31a09197e2a4854b0a8e26e225cc65f097130f661e8e529a67233c26982f909a1103e2078211042e24e2697c5490a9615144e5440f881e2782695c36f06e213f44e8484f8082213a45ac6e90c75103e105895687f3103c1fc840f116a085449f440f8432103a1fcc20f07f134962e783088fdf173c3f740918076213c0484d2186de0db41b889769a3f144c68f45e3812609842f14885872e221268fc4fd124b141c49247c785de1f1a68dc1bf05e6071268bcd1704c209946dc4d179b5e098c7534d138a26143c4664709870a011402487089a1f0d741a783029a1713f45dec5071779342616981390241341e0c084ec9a0b0a2417a84d68fef3d143fb83669a0315d43bd48bd8a26141c45e4cfd8a0e294a67bc3711e8629e20bac0cb02e9314e30d8c5299e715d41cb86f58b221bd40fd48fb8a2623ea5cfc50f0a0e2e7a678c3991c3923ee28388fa99df186c1bd8d0099c315942f04cdd802e002c0af4cd98c763d0442d45ad815a18642d64cd5919e1c7480d830a9997406c5e981e6999317e478b4cc78baa19a2362c5650d89330e2b281ec9983033c0a181e6997f09543ea8071037903462b4814301a132f61b88e0d19733ccc7f040d181a207a2395c36b0769195e2f68656824f0e34093430d859e0e4c53f872b0619329e1c683668e370dd4653451d8ba218a21a4c3e500990a9e15386af0e3614741a44cb3873237b2657c54f025a38ba1d7c2cf075d32b61bb871099530e0c34c45ad9d8e23042d64ca79e9a1cdc1d943298b9a3e1a15ccfa902fe0ca415c4ca598f614dc7e6455186ea154409881e0993f155c0988e2e8e870e6c3a14c9d8b4a19a2391c6e903c1038602580e0875f0ebc39182e09937010c3b74c9786da0a0240fc389103e1a72648c3890cca158c34e4c8d87ca05547c24c8b98ae00f417d47f18b66179c3f8802098ff12dc63dc3dd1f0931ce2e6862a8d1740643454c5785f6315c1214c718ba218aa3d5c7170f5531a625b856107ba1342632c18d03120082630c5611f5931766cf82611b39216e1b683b490b3216442d80208b43315c2d082fa98b71edc6fd4c5785f6175417f4c5386f60a0480c868e8ee70b443b943db84d20f6a152c2a50f6d207e17e85d1103d30fe09580f48def17b433b43db8c6e1bda194cc3f06510c9619283db0651313e29c852b09a5312e6d082631cc531263548782988f1aa47b84c3d84c2398a119c2331879094e0c18252988b16cc2dc863898870df479a432585a20c925edc0a317b53106101806b1e512a7e54f8dbe987f17bc0368258987b048c17d4c3b8496398a5edc6bb0391019e0339062953f09846db4a7f87260eca0efc12303bd29e61b8868c83bf028c0ef4193865a064a0b0cf3b02c11f2633287c893d30d5c14d49e5808a134a118c2310fed1b7e0be86de934b185c134827e92b705dc71a490b8c261a2a484cf2503f1234625b901c81eb155c1be88d103c103ce07a80f291ff08cc17d48d19eaa0fb2460c7150dd922e61ee8fb08ebf1d7c39e48a980e209623e6c5610f99228e1cb880105bd221e1da88859e4a07ea079c0f30041213e09c8020903f0bf417f80470485203644288870b7d1fde16980208def1acc1ce86f68fe309c416047098e120c0a3f7c04507e11f5603382548f9b0f7423747c987ba135a3e3c2e706cd12162b284848f5f0e4c7a1479b8d7a0ed23b9c3a706cd1cc6021873082a70e1c0a9474382da15e40fc47118c2a3b02384c35d05351026176829a8227102408940f7881603da011c4110045178e02d85e28e07177c53f409f839e027a380c3711f7906b620f81ac8dff157472e46fb8be223fa368c05d20d1039e20d80e6814f015c05346c5896e3d9a331c48f0cc51b0e10a8dfc88e710a4239469b80aa2a7a135c03704d5194628789088c770de42d641c986fa0722313c03714f118862ea8fca89cf17a42734609836e3b5a2fbc0650e0117861c58cfc82a715940a945d98746391a2e5c38103d5018e2e980628b9315ac762440380ea100a2ddc04b0b9116de1d18f968b6b151c24e85908b5b15547e3458b8b021662242c3b703da025c7c5447b8f720fb223cc0c90f1911ae0658ee2881b0e1c0f543bf812600b445442df8af2) (ReplayFast.packedGroup 6 0x324c6558c4d1a6235042f78d1108e6098c11d425b807a34fc2eb8a950a5614e426a827b0d021a846c64245885a268a11dc6bf1efe1792058c48d0a6614ac2cb803d091a08ec31a80b104571a043508d42816300f42eb804b0a5614e4122403d8586123401e80770a3a02c421e8f9881630fdc01e82c308ea1a1432585c101623454131870304b61e5414e86410456115463b873101f2169464a869b0c8508ae01e80770586123430e8475087a2a1a058c2c307ee192c28e803d08ea3f1c7b787970e06349a057c07519fd00f6161848d0c3a02bc23a803d1a8e31541158d5f0c96040c63c83230e8e1b3c63c803108a2334c25480fd19323c5c049808f0162085448a422b85861234252403d87ee00f41b282f31aa208ac3418685079e17a462785be85e70b0c325847505e6040c6418cdf0062163c25442f385861144325822b0d061a141e785e90b7e17541794365807a0f3c34286830456317c2f483650b7d00f601e84c485630ac481844c59f7e31321b2c5d518c500f601e85d51aa600f42ea82c308a2191c179c2c3091a187429c852b09a230042628cb705e634fa01ec03d04860a34057822b145a00f412182770a660f3c115852b0d0a14f41b286570b820b0c22886030f3e3e9c1918c86852f1a0414b42c3858614760578d31015e19dc6b142c38586147433b899b1b0d096e131805504b51476161899b1a790b0e161851d0c7a04241fb8c4d0be23dbc6968d3f0efa115c65545f18c8a11d411587970e0634442f885d51a7d147631e810907ee19143b887970f2a190433b851d18c619dc3e2869b1a451f161fb8f6f0bb6170423a894b04c6015412783070f89252e68a8c8f07b203e463a47c58cee1bdc6c547718cee0fdc23a8c631b161c0c18f8d228c7b04241fb86450b8202bc23a8d4718aa34c431e8f6f0f2e1c0c68c831f1ac918f623a83d918f2326c6b1451d8a6614e480b43f792961f146bd42c39ade02bc6ad83cf0d0a14f41b285330a5608ac2ea86571ae102be7de861d0a3a02bc1618d6f0b8611d434285d519621cc46b58c7d08b20f643a3879d0ee209dc3018d6d0c7a347413183f68ee3188469a43f798b23eec69a42c387ee02bc161845108a63ef430e8cb119023d5c39842c39f7a18741f9847515162f5421b80fd1f7a0fcc23a861d15162f5421b803d07ee1a0431f8f5717f61cc4121847f058631b4351877095173ef430e8cb10d02192c6c282971a711dc634283f70c7a02bc08983231ede1e5c05785c30bba11d465180fd1ee9129630e8cb08227017423f811287ef02bc1fb8fbd0c3a32c46bb845107e611d43258bfb17aa11fc21b80fd19410fde7de861d08fa19245fd8fbd0c3a02bc1f9847d08ea0fdc658864917be10dc229810319010fde228864717f502be7de8d4b0c3a11d405783f7192a20543a987711962353c32584a518ee313c39844a588aa12921fbcd2d0a3a03f462882631a2a01b41fb8d56815f3ef46a5851d08fa11fc6a88c95015e345413180fd18a1190e3218d50902b017423f8f368a3b3ef4545861d0d0a1a0440a851d1a9d20565458815189f17546a948159516355c54585c11f7a352c3428683045620542df85ef0bce34540118d50902b3ef45458d4b0c3a205422a873118ed2a2e6378123189e3ef41f98475086613145454c6f9f7a187465a8c6f08a62a62637ccb518de3ef430e8fcb08ae35ec0d08c849f97114454c4cb598de115c7de8d6e85e70d4c29582f30376056c08181ec87b300c41ec4cb18d0a1a0428e4c6f9f7a32c4637861d153131be2288453196a06846374fbd8f8a354c7e580f71f793f2e08483f30d0614cc29c87c518c6362c13187b51a453ef60848c62863f1a0c2f7831e9eeb3dd430047c58baa1f127bacc6b04c634a254ac04715291f16341868108ae1f12633cbe30c6e2fd23e2cc4f0ccd187629e852b08e20684237447588ea1874214841518a911d6084861d08ea175c7de44758c3a00e4084803d080e14f42958243051a11d41448fbc8c3b101c29e852b0852319c01c8109020611d414487c4847714f4295823b1eea11d2301c6030c8a1872633c22b083e31442eb8533079e14ac342853d06ca195c6334fc7805604322f8c6850d060f3c2f8415d808e0572693c3cf0d0a14f41b285330a5608ac69386570baa348a37bc6830ded3efe33b8c6298e3170c211905c8cef1a0c34086768bcb1afc7ee904f0bc919de17a8cc68ceb1a0c33a867709ba0c1c3abc7570bc928b6342853d06ca14cc2958d571a8e0f3c32b43d988b20f624a5c6850d02252a4cdc6851ff9252e1478c70889b108c22647c5883e10946a543f987f21f144a5820d040e266a4a5ca2d0426252a7decfbd0822106c6a34fbd9ab6102c6a54faf8b4a19d2649c6850d0608ac1e685d70b7d09ee13d84ab0c6912a622885c7192612a2305c60b0a810a7e24e8615053d39461c081e684b7177c12d4c5d98ba09941318e509f5b0e5c2ba8fc487b7037c1ed4f9d86f6185c14f4f878aea152437a4c9b85ea326a7bfc3070c821d2212fc02904bd3dd614688ce8bcb17947fd4f679e3e085c3634cc38702330a7b1c5370a5213427aacaf70c3630027a6c57f1c593d2630c8a689e4f15647934f459f7e18a434290829e87310c82b81f89c1f0b441968e0e9c8b0dc430b8e4510b53d062c286a88cc3))) (q (ReplayFast.packedGroup 6 0x7222f3c20d114517962ad84af0b3517560bc81830799171e2f582b30622095a2e0c0450fde0fc4150c5d30d39026e303809b088d000600082a08b7f000432e4231800208c22dec0010fed16e6000884e8123000404845ab800231922b6c0010dbd03ce00080f2890b0004242418f8002063a29ec0011f1114e60008f8a8a570004754451d80023aca15fc001057d13160009002894700047e44475800216fa010c001004102a602a80a904bd10862088edd102904ce016810f0d9501a6034813283cb07942104401807e0faa1b0c02900a601fa14bcd8309d9008e011829706c200f434183530d02100417d9013007a0d841a982fb0a561a0429c84d30c65100638282251a590a5e0118d3e84bf015412f4023852e008a1e9cc19169218dc618431f98ce2cba011cd8f1a8600f4686802304c209946948db118d5008e6a1831f1a5210046b383d31b1210542518ca3007a34342e28023020235ca1e9c4011ace1a0c299853907a634a43da8d8e87a7363c01e8d0d04c210541e944019b1e17b423a840118d511d615e8cc51a8600f4686802904ca014c0d5842900fe1afc320831f0dee24c469443d38bce19d208dc11b1e7a0d2c1db43cf896e13421e6c001017a34da1dec00101863aea094c12908e90b6e45788cb0412226200fc00f205100760e38313037d004e009893b042a22c2009c20b041e226a000c63d0002204c301888b0fbe14f400f8013079e0f341e9808f003a3b5c40284350a960dbc25683bc803b180c28e888a8003007400082db00260f3c1e984fd0da21ffa16dc4c505b5000616d81d10a7a000427e856d0d02158c79d8583110515b600983cf07a61b4443f44f586de29fa16dc6031116004c27a82da8a7b180c00f888b0422204c00984f5110614f426284f710f514f600e885d003d13660788fa8898b054c00985ab0b7a07ac33484d8877b3f447e083bc87a3160c26143bd898a1642009c013003b180c44540138b8e004c28987d88027180c00986a911163fcc622801d1d3e179432481091d29007e0098842803b2194009c2c9002500667338e9d0546380a009c3bd100a004c301888b042a00643f640139056180c445801d0a96004c00c801f07a21e24374837903c2048c34743d187a2123430185d51115007e00085130fd100761de88048027180c44583d10026006425685c7108d004e1de80190c06222c2b68013003a03542dc85ab0c5a007c0ac83cd0a7a170471387fb1cf917062dc85ab0c5a14f47138de50d0a02b4410453d8a7a1424410861910ed14f63e886190fcd0ef61e88ec902123fcc2e043bb84ca2a7a16dc5070a79006600c801f00260074163870b07a204242d58243077a206400f85bd1a2e0654197833105b60eea2e0c60309650f462e0863c877b180c44583d10a561a042dc85ab0c563adc1de43d18b8e212c0848ff2877b16e434085ab0c6214ac1e886571ad50eee1dd83bd058e2142433c0cd08e1211e42385090fb121963f68219108513661e683d3028e136242ec2171009130e07884c290b3114c2288de490ab0e5c42d45ad9cf635e4746446f86f216b21e8c3d1079a123423784c490a316e400e8367059208ba412c54b06de3eb240ec75d0f15203e45a8788901b123c2c847df8ae615d440744f5879e160c0c0819109e91f761b8877f1c5e1f0c1a0879a8f8b3ccc7e84669871e19a23cfc38f03dd13662b284d88efb15a479f477984963ba23b8c37f06623c141aa82c918ad1cc61b88e4e8e070ddc71f46d18b06341a34dc08f038d1a3e1e683d30ac6134a342c685025602b43e8468590aa04ac3ee467788163c5a333c7890f723832301c3cf079a180c31e4657912a195c42e861b1049195e30a86171039191e1678c9e8c8715fc276463d8b8e212a30ec3a30ef117c634086a28b8f171c20f83cf079a10542128ef88b8f0424214841f079a0f3c2d9c4151b8915b642a85090fb9130e1d48f28800315b41e683cf1cf2000426184191b46042473d456d8002102c00084c3079e3a1421181091b49130e00083cf079a106c2088e78895337b431d43178aae1ccc64440018952171c34380010b5616f43338e90800317c430e84a910e20c5c425837d0aae075c0e586870cfe16e42d985ab003e006400985bd003a12b442c856d10ce2034314843f0e2218543db87c10002336c35d8f3b188615bc261877a8c3b212c1e783cd0c0712c421944a98952222c2f8c5c70aae16542eac5910ade15d42b88573079e0f4c40788650a2617522f2c5130fcd165623d8788862f171c2ca86870d420c5a2eacd070fbd16562ea8317079a164c2ca8ccf199a3cea2ebc123188517561e68e7a8b8f212c24685c1879a0f3c219445588aa39f229ec4fd10dd1476283887a898b1314428849d10d11316247849710b912a61e683d30ab2134c252c12301e90c5e1e68e8286230c5c188412d8b4a16bc3164129825a04a44af447594e6255409588c888af0144213807c881f171430043f781261b421ecc6651c1d0d961bd86170a921a3a17ac209042622ba179c5c707b10b0e2ff85f913d509ee74484df1c75096e2698e4309a908ee21284151d0908ae2078960816302c455485f9151d02c62fd85ff17e100f6058822b007a038469a82f51add08ae01e80e104b60bd41158475007a038412d845705ea12bc144842b0862) (q (ReplayFast.packedGroup 6 0x25e124874f060a380c02d801880ff005c74080371ede04343dd407785ba09dc25f84490bbe005c7408f1d0c3200d44948ea080d31eec00b8e81020603f46f48e030646412c2084065820637a202ec3d51d39012e0808e02806703e47014029806a0bcc01940199cce3a7400c8958804f087c74e401780523a2400b8dab004e01fc20384311d26012c72f80690ea640ac03b8e0300ba11fc0548065036a040c6f4809301c607c42fb8f9309ba0c1c04b8e6704c21d5a04bc0291d12177403f840700ee380c00b8dab015210c4749847f020637a40499009053a025c73a40a9802e36ac03f84311d2600a474480771c0611fc278827b0152399c10f8e9d011e192448e8513084102a601480171b5601fc13d804b1cbe101c744802704c21d5c73a83071d4206ec17b833680ef005c07e8daa80d3005c6d5807f08623a4c0148e890822017e07e8e028053005c0348daa802f009c110807f004e0f7c00b8e930052397c54a8e748053017c73381151d121774132802906be380c03680f2802f01fc203802708d2119c6f48035002e397c132857d033e06ac1168e3a802f1194234807f07be0f7402f8e6700ee009c02480f3152a005c03881c50f62056202fc07f080e009c2ef82631cea0ac436086bf1f4a3f7418683dd015210ac23484671d1237a401a805f046e38ec0ae8e5e815301fc18683df1cea009c0548a951cbd02a6749830d056240bc3cc82630bbe01fc2038077081e02a4325803508da042a186c221004d0ac603f84070096097c72f422d822e01241ee846908ca1ec47e7404b809639d208ac075022903ce013804919ca03cc1328e750f8e397a079c0f319fe3a72079c1151d12177403b807f080e009c0248ce5087639d43e38e5f056237a40798e3b0356017c7f3836081e708b40138049022e182418e8255053a03cc1fb8e028563009c234822180c63a8208ac07f080e33942158e9319fe3a742ed86490442397c1328029081e1e6481784570562380a03fc0270e0a3a82030c5dd015e3a22019c1071bd1009e73a807f00c23a2473a80af006636ac714802719c6339c2e28265022a399c02a8473061e1b0435f81631f4a19040df8239049e0b74183833507823a9208ac0331b5609942e280611d1239d40578e29036210a4013908b00ea38ec0df8cff119a014c74e842b022a3a4a057c5df0bb6399c0578e9c80c339d471480331b56018403fce5f0097012c10e8ea080c3015c2ee83f3036210a40138ce319ce1714132807f0d821afc7528fa51fba0f0411c900500be0b7413d830f1cce0c7419940339c521bec72f880100d23a2473a8ea50bc60f043aa8759204a1c3401980611c7606e484b83391cce0c1c130874880c3018426f907b060e023c19c40338df6397c40080691d1239d42f18755204a1d447d58ea507823a842e98e29006600fc36983ef1c7609ec27884bf021e01840d2907b17422a3409a82610619178e2ee803f00be38ec369843101fa3a4c2088e0280d31bec0348e5e885b3e647334069885a0424749806901fa040c7cc85e91c0637a473385e31d39200621287bb82123a4a37dce751f763a82209c7a91d490d7e209835e884f040474940a9815203e46f440a981ae338c67380fd1b560154213902d01511886749874f1d3910ce75086211ce9059e74085c3080e339467485fb1d4a39d47508fbb1cbe0984733821f1d3a03f47018433085e422c26d86fb1d2638ec183869305e2059c24180590c6606ec25f8e29009e1eec3a384fd1e5d10ce084843283bf14c42978fcd03be31ea3f4c67f0c2a1fa231ec38f1ae90f5e10081ff0a4a18f20ccc00f0016066218bcaab154e13fc46a42f587ae0c5a16dc2db100224e417a89e09003081c10689568fe30dc4400466186de084439a87371e461ba437081a503c10c361b5830c875f0dac1d745e786d6179a110c03d04410f3e2ac83ce87b30e241ec415d836e0572208c4111029118e2b386608137118c04d474f885e1d3a0b0c68102c117be2f787f0875f0e4c1d747099a4a1c22442c21119e5220e1bd89a48f8f00f44a0479b807a1f1a3b5c5f9155d145e2a48ab089170e5428b851909161abc3b5833f0f3519d633a878690ff1a04653487b8962196243bc1df037d21c62b98fc490df0dbc7b348699afe16d2432c54b0771217624b882490a30dbc2aa81e0902f205c2fd888e909f11fc210484b82121672423c4af0fd91c8e091872290871a8c2c5482b870a0a6a3e2c54904220dc43e2877e904319ac2ac8dee903b0b3c65748198a9229e23cfc56b0f3d204e1bd829e900b09a47f147ff896219aa3fdc1af0366365a3fbc1af036606a46c947ed8ab638423f4c1cd0af610fc54e47e7910a0cf23efc4911c251ca633287288e4316143ef872112291f7e24b849d12211f660b6839b1e591f5640081f88fa315641ee8f790a6e134a36fc01500161b7a3dac67f0a9e1ada39cc5810bc91c2e1ca8cd88def0ea407881fe8daf151c10883970c361b5a36fc5810ada03b410044859e52310424246d786e21ce2365c4d51db21342347cf230dc11a1640e845a8d071ee434646759e461aca334ce0b0d651976258859c812f0c743ea4001812e010400046579e5218f61a581ec8c63233c36b830a8c5701bc1ff46038c0a17a423a45eb861616ec00243bf86e23f420e4cc43077e) (ReplayFast.packedGroup 6 0xace1cb87d481a71fcc41e82b3107612ac63d80d30a6e206c3e6837b12150b9e33f81cd07960f2410687f30abe07a471980cb103620ec2a9872e845b048c13d822c856720f43e8883a84f719fc0e683cb07920aca12fc1f9072e2102127c89304be073412782790ade09ec15f8ddf02460b8c43c82478cfe0f141e583c90a9e091a171c6ef04f214c4255815307ba1f341948820857f19fc0e683cb0792200c159c55705631dec3db83ec84f7224c12f824f09561d02127c23f04f614942bf88410cfe07341e583c9049e200c2ab837d0ef61edc42f87111121093e7b28ddf1c66028c15887db10ae13e412742b18cfe0f141e583c90aa61dec3ad87b708c23af430a882284f712c411f867f039a0f2c1e485970cd6150c2af877b05621edc13d837d100509ee13d871110e90ac642987f506fa09ea12fc25f0cb909ee33f83cb0792153c3bd8c5a84f3156c7c8425f875a1a8a12bc08f037d093e065814710a5092604781c2848712c4810423f8af621aa11cc615191108de09181be845f200c235885e845b377c40142218b0638b210fc51311f108761e483cb0d6d03d62b080f507da048c3e08bdb1d9507d61b887af14f107962ae869c809703cc47a80a08087010c02541ad826e03ca0d0c5810152080a0c7c36d076105c62c8857502df141c52a416782fe3ea40de80e901da01f208dc1cf023615020b0c10302bb09c4050415986aa3d1a014c8170051000640b8000822b205c36f4113902e1752086c8170c0503de40b848481e7205c1de40e7902e0f32071c8170b7d02be40b85b88123205c04840a9902e16aa053c8170ad9025e40b85ee8107205c0b0407f902e063a03ec8170a7901de40b853880eb205c295406d902e1472034c817057d019640b84a280c3205c23a4021902e008202fc6550d31017672c884680b736cc13282611b75015e1c38174809f185c02740558ae6125c7e24053892e18dc06f848b1109013e24b85490f49012e42c8de0808716b442c845480730984734403787762a7c1318eb480671ef43e187250d7a0b8a017c8cf0057011c26b40298a7a3e4a013c4db02e1006602c80930d69005e00b8e810032108c6d5841b0f75006673a8019002e009c01784371d0236ac015802900a609e40138dab0032005c017843700a601847498e8100523c74324864b1d3a00d475283c100661b0435f8fa50c8201a402d82ca8067005c0138e811b5600ac014807c805f005c74080271b5600ac014802f1d12015c03e802f1d12177400b8027091a3a046d5802b0052338c67386c10d7e40bc7b78fdd0f3231c41ac8033200a3c742a6843f096a15dc29187a70202041c7018de90e960bcc326402f815e012c01480171d02009c6d5802b1d4201440d68e29006e31c41ac84bf089200e4360902f1f4a1e6478e8ea51cea00bc01a82f30c3237a43c78041043a397a01cc0271b5600a400b8e8100a206b471485a3089a37a40cf81ab008239d40b78e3a806f009c6d58029002e3a0402881ad1c523a843a686c90b4611346f481ab008239d471d821d2116397c12f8e668067177405340278052005c7408033006a0424749864b0086177c2ed80271ccd00ce01c8e5f00663a747508605002e3a0401485cd1d4a1a447ad862904ee11242254033802e3a0401485c30bb600cc30087951fba00dc749804381ce019201bc019085e00dc7444033802e3a0401c8e5f005200643248e931d4a10bc74480fd1d42380c348874b009e1d42014c033006a00a402a8daa8053010c7338ce519d2099473a80291cbd015600c801702cd010e13182611b5600e472f40338032005c0198e6704c6010a019c019002e00cc72f82650087059c6d540339cea005c74085c319ca00cc67f8e9d0c8a1f1c0218de905e611643a3879d1faa09dc2194033802e3a046728ce9002a002c03680751c063a2473a891f00660a341428de90b8e01741794033923e08fc12182e70b4a169c7b48257045e0c42014c5d1051e07d4120800d00160bbc17386db1ed216bc117831104a900660148ea5003236ac00b8e81005601547b783591d26114c6f4810d006a017c03f85c300ee3a742ed86010f3240bc22b803280ef005c74080191b5600ac02a8f6f1d26043403b803480ff005c74080191b5600ac02a8f6f00523a4c324810d1d3a00d475280778f523a82014c0191b56015400b8e8100563dbc1ac84491d4a31c425f8ea1005200be348802e80d3005c7408277051e397c132844e80bf09940d08e5e80ab00646d580171d02339467487070ea2015413182650bea39d47338e5f1f323a24053805f1d3a33fc02d80150016390448f860d0621017e3a5847d084e380a02ac7070d8200646d580171d02170c07b8e891d4239d475280af0782014c22681e5033e06ac7148e3b05ee422c19a8e67060e093a029c05500a6399c8458e3a80b70a7415980831ccd013e7b78fa50c4e013c2278449097e09dc27940378e96017a00cc0371d12006473380171d02087c08180fd02123a746f48e031d2619240894037885a006600c86fb1cbd00662ef80171d0209840348e89006e1e5c78e8019006a192c32286208033098401b8ea10e0e092407e8e0300b6104c00c403780d23a2400b8e81006e09842e18f6f1f4a0d64027878f0472112413b80770f2a190403f8035025a025c749832300c9))))) (q (q (q (ReplayFast.packedGroup 6 0x2e3460b881d183d12ae1ab8c410989128e2838a2888b710fc260845a891705ec010448587f610d223ec637124511d62838bc088e7141c57a40cf819e008209fc4bb027d09ce16082730c5911b6312861f00c111a631b87de88cf0dd40f1442f872a10ba232c38b1981118680c87a083b714840ed445d8de21aca145c28505160d9a22bc39317291156090802081a70e5c52d401981a600620e4c0d3039100260698008889f034c356444d81a61ac2021c0430b5910de0d58e3c8867193c13a8d0288630e54438442f87262c4a216c395169110861678cf0809f0dec027441b86ee0a7a1f0c57318310f362a589d085730b4415c43cb9e0609540388f6c879332e438843c78af618dc06f86b30d721f7a1a1ccd90c3202b431d83431182325a186c54906190f161ca8fc48767125c7ce413380b2036437487b902650d161ce849701be3e1a186cebd1ed62032182c3971aba1042099c0d306fa155c62181e30e2204ca09fc13f18f50ac640785b484bf0f8421e41518ac2039c1f28eca81a7108406981d1060a097c340856302a2217c21788810b0612dc2a084410a26143c3f58849203e31a436885ed00c90546069842d02a20c141e383c90a261fac27e888110d6123c3b180d71f45097e4498305079a054433f83050a96072c1e583c90561034e40880d3060a15d40a8854b03960f2c1e488930cfe0ac2069c42101a6158c20d83050aea10b40a8850f10920c3409188b910be097c7848f7110820e34414839719b1097e21683050c26097c448430d82a21e0c41b83750ac610b4182854b03960f141e583c903c21b9c374877b0e6e0d146ac8cbb0766133c654884081a70c341d680d30d510c3620d842108620c142ba850f0ac610b40a883050a9621044248891061a16443c486e903c2048c45c885f0c760b24414430d861a0c12218c563060a05441ba85130fd61ca441b442188420c12217c4fd0609106e20d8304885b05441828217108210b40a88305042a0e8c3f58f97083510b60a8830504162042215c08f07ba12b421e442786de08240b685790fa9104610486b287ef181c7b843238c6e0e74775415181a6054444440018746160c000861c83df0e2c06481ee82a3054440142e786d629fa0a8c1510841097e1e283c90a8e127434285b4845f0f742568f6308e105460a8822f1d72224a117c5130fd505461e283c90a9208bc12f856502a6144c3e981510a1e13f43bf8793076e1f5c3f187bf01460e2c45c875d0f9e0c8c3ed415184be054c2a4867f07960f243e9850f09fa1dfc3eb87e30f6e05443e581cd1a01097e28983f6845f097c173822f08410b9e2c785890a9219fc1e283cb07920b9c208877b0eb6109a208c58f05ce07342088420884f11740518ee30f1a21e441b882907163b341e283cb1c1a3f94263425f84be1086283887884bf172c42081eb06d2152433f83cb079210840e68575072e097a210c1eb0696106c7cb8810883713f444044119f1e07ac77184111011104e0f58ee308230d341a580c301720d82025c77d019615a406881370095103e0a286fd0f1a03cc0c28085037d05462c184b7027e05441ad809f00fe00841fd822086b7160c25b8565039e0804794865700fe0d6c84442e78c360b9a1fbc5070fc10fb61c58e1687af160c1ac820107ae195a1efc5830c3a0e8c7af8eaf0003000410143d7817201fa1eaccb91d790f362b9886a877b12f40c5813d1ca90eee0bc818301e50d864ad8359014e07fa1afc35907ad012e0f6834b06b207fc32b817d0096029a1acc0ed01d2008219bc6bd10b50ca60768f828647186c230431180ee1e4a025c53100950b8e07682e281ef0e041d180f6861f0e3c2b585c10f3e012403183f10b9e18f2186c49710d50c16069888885e7140478b42ef895e1962173c3c50792154c3998ebc85c703a403b877c857f01f401083e509a509ee1fe83ff0b4a002c1f4424789da17b418242378aa61cc2069c89101a617e4424421d86e2124412340d38962034c2c0866b043a08dc069855d10f509e6810824da0221672123c6370f6508de1e283cb112621e42a7824d09f214343de88810fd61ddc0478181046e131a121c679002d03d61ee80f4843b090c258821c84872104069850d09f222042db87ea843b034c2c0866b10f1034e408821d01a612c4420823f8d3e167210ec4b101a6157481088810a061fac448859710d608fc1cb821d039a091c401836f04f2217c37f882910aa1cdc37481df048509e61b783cb079212442aa8cd704bf1dec127c7350765091e1c781eb048713e443c421d81a615740e683c507960f2411f886b043a210410682090fd6200c258838f03d638cc7af8f59112221e441480a30b82217c248854d0c32352454e421d81a61a7c32e40d3912608fc12781cd0796034c10e82bf0abe3d94051889110d6091c43c82e310be154c24887e8843b093c13d8841043a097c2a9854f0fea090c3fc425f841a19fc0e683cb07921dec39a83be84870dc42558559041a408445187fc843b21041b8867f039a0f2c1e4855f04be1ed410e855305de0b9c0b282790486215a13cc27907ba14c40658f7885df157c42984b102ea40841c3886d0bce20ca173c397041a1f5212fc20d045b1cdc1df40d384f619fc0e683cb0792048c0d2822d05ce097c37987b90f6a08742a980d306e2) (q (ReplayFast.packedGroup 6 0xb1450646fb858a261a37ac2c516911bc62478c188da7171436984ff0db51b7e2fd89ec8db717ec55346d389fe30c2368c2c7130d0f862b883e08d7f1cd442d46998cca13522e2c03b0b891a266bf83b8831718645e5403b8316160c261803a8cfb0dc414f418b8c1a19f4108818a8cfb03dc2ba85130076240c49a85b50f221af442a82c511c5198646f863b115519264fc861b14bd12d61d28ff887bf15cc525426b81d603bc010418b81ee2f3408dc5fb150903ee1b786611fa103de163803a81371e2433a8c1c809f18dc0274041815a10fc2478cee807700ec020809b1232085410789bb14860f7c08d85830322303c5b480f717162074602403b8082026c01d88ef042a083c4c38a0d07be046c2c1819116a22c3407b8b15103a2d1201dc09b0d7e00ec0c5861d01ae24d42c180f7124e0f7c49b811b124623cc31b80fb0c91062e01d8935093a231c2ba86bf0316388c471892304bb09a41ce843f0c6e3b6a0c5c03b126e24d446389230c2a15d406f8699008f1d943dc86888077026c02086bf0da2187406b83a30b06080c0c580f7032231041ef811b01e60d6431f84b51ca23d942b9848f1f6e00ec02385270cfa18dc3ef8f770f460c440d985110a1209746e58dbd1b6a2e44125826a8da30104107860c8d7f010404d85130d7e24d449186370ae6187406b87df1eee1e8c24e83110592238a35fc5130d7d1b2610588c68d7f231c10588ac8d5b18646fa45658c3630e2218c1631e85010602085c4827b040474740418aca010203fc5130a0e236a021c5730ece19d2020c4310082026c164862f027a1ab41d185830c3a03a4101810101f201fc02180491ca11ab616488bd0d92330c35a81071d1904f62188041013604f430e80d70a261ab209ec513112e231409e86be8d93144c46144318d92151c2ba85910f121ee4020851311da10c4368850702a623a2368c8eb08362392364c5470aea16443c38f230d6613ca35fc51311751ade2878513116d183e30784468d6b185430c89fa808301046db46b1938a1acc4a8467d926a142461446078aea0ac2020c607008219f404d460f8c1e0d9a356c5470d5a1e1c2c8857312451ab67bb89230ae624d434cc7df0c6e23ba020c0410c0f144c30389230f0e1a562b986748c0f3c8c47789230d66231a020c09b0d0207441d185830c3a080c074807f09e2158c25b83e30a823ec422386070082010a342c5130a1e141c483467d82021872310c0490c4102fe26280be860b082418240538422014a213c39b084d08be2b0822e8cc3152c33046758a8e2032324c48f0c91066e3fd819a88130e1420443b38ae60eca0d0c3a70341170e1cb85c28cbb08447d64129833e04a232bc20b104919361ca8397140517be1ca8397141916561ca83971411026e2e2809b0acb12742478c1c8a47123c24e8bb68a43267424b8994897b12f45d6848f176d12f624b849d174d0ef630a870084df09b4137844680133dcc0044335873a178a015c2890055026e2e2809b066a0ef41ea851312460e542a385731b5e24da218c89d11da08e447543bd8b8a0f541de8e23066a026c27985470ae620343c886bd0cba0f5e1ca885a877b0cd404d83bd167226ec5ff836f0a9610c21dec4f3066a026c1de83d58a2623ba1dec5470ae6144c29188ac866b2c9431f85850d52026c74f8bbb0c6e2f32188c6190c9904f62b985470b2a203207dcf9b1c19027e1b68fe0813717bc1088219118e0ef42c281910136046c19a86a51dde04f42c184b70346027c07680fb062104f631985850d563bda04dc585027a026a1dec5ef071f086410b88ac86b70dc41ea41a38aca160c1ad80c30cad046e2c183bd0236030c05c835900fe080208dc583077a046c1af807f06b214820a7c903041e28ca08dc387029e079a04dc5830d023afc2b58f5f1f72026c08d83d6827b160c0e786a50cfa15ac1c78f5f1d5e3ee41eb813d200e046c25e809b0345197628988e28cab2c1c30a8b088a433ca41ab85210cad0aee01f83f084bb0aec12e46498ae6384a320c53b06cd18f634a861f1af918b629290428c5317b483b462784da0282310ced50e0a1a72308c56308da1a7430880648c1b144c46346098a9615144e64605915614244e44603807e37f2130c00504c23b920cdc19b1b4111ee23d86f283a7074c7d046018a92151c48b40bf804202fc05045f58852107c6e345ef8a26240a2f4c507177d178e06f856c8bbb141c5e145db8cea0ee22eac5630e5117460a68c7e8b9b17b421d45c78612174c3844141828231ea2e2c5131231170e1c98a2081c7159c07145bf8a0e26f22dcc50f0a0e269a2d7c50f135d0fde7068f6b0771020e1fb8082894b129463f45ad9e4a1caa2d5c50f1469168e2a4854b133d13ae2a58545132d106627784eb030a1d12123c1810b06091c80f440b8832102c2118da4883339e420c8da28b1300fc02481be8a470dbc1e240c18a460304010457d872e1caa2b6c5750de9068e0d1863c8a9b141c58e45398a721b1229ec5270ed914e672188d088130d7420445238a46008225ac4b516e114ae070876f09a1148e26284808a4314a4050451d84de0a6a25ec01b097a35f2245c7910d7a1caa067c185091502fe05f80ce8a1b141c5d944f38a26248a278c5070a26249a26fc36b1f89131e2898507123513062838bf8896b) (ReplayFast.packedGroup 6 0x11e43698913125621a447e44cd8a92151460a44318862295c51585d113ee11e426645d187ae1cdc3dc836514b23d74266c513117d10c616583d588f2015c2e240c181822c321aec69b011e048c21881c4847b048c1ae40c187aa00bc40680c1099a2834105823d0b96261a11eca0d041608f43e744cd87aa03044068809059213322a6cc8b0e7d1336198814d0d3613342878ab4899b0cc40a6869b0a1e2cb41d98b28847b1a1c0fac585028a394406186a10ee103061ea802f018207d41088217127a1034116c507140d07d6500820b12f6054c2a640c1805e0f544068a0d0aea15240cf84cd018220bc5908985072e0dc412785071e461b840fd81c90dd208b20e4c0590e920782060c02f07aa20342668a0d0aea152427e850f0a0e200c1c2880f072e0dc43f881f903f60a7c0b180d7168a053425c81c9065a128412481c3047a2c9c04280c08393067c0e481f513061f5c59541c980b20dc44be8b11105a29fc0b487370dd207220fac5d103ea2c3a407c54d101e25ec58b837d094a0a7c58c48038aea1524401839706e2391414f8abb156a2ae42e88ab69007200c2a6880f0ba22c5a266ca0d0d0e16143558549070e051420684cd08f2153431783971d36141c7aa8e45157120361ea802f16a22034506820b1eba261a406cb5109fa141c4068b3f07b2090a1aec33106fe07e40fd816301ae06f43ca808501120d742408230901f13f458f480d8baa20262838b4490072c644bd82b1156520061dc8a048ffb15242a28b4287f3015c1fc402f805e1fa653885fb169d1f3e28389808b6316c464e402f805e2dec330c5fb14e90a964ec8975173227244b1826906f60e6412582a51bf504ae4e085fb12b901563308914805f01542c287cf02560e8c1bf85b706620f0c16486a11a9a05343328c91060200bc770412b825616145dd87970cf21aa45e6863f0fd11fee27e8d3a8ff317544cb47f592ca1fce2fd89da8ad31b4c3a941ed92223af446c40f78c6e2eea000c0f70ad23dec00081ec8f9f144c3a94465985217ec552435b960e17ec535405586b60154586435b80aa0eb42c286a908ca1fcc3e7835b131602fc2b547cf8fe6119402a87ce8fe701545b883ed16f51f3e025898a8f8f141c5ba446580aa144c47943ed8ae60dbc10b854b0f8d0d6e4c58b6916fa02fc1ad8ac8817f0fb42f08465026e14a405f405580aa1fcc3e780af130d1f3e3e78057130e1fce10b83d502561e5c12147eb89fa143c15c87c9135116ee28984fd114d08be26389050cca08ba02ac3ad0b0a0154057812b0d5216ec4ed87970cf218fc4e287e98c6e3c6a3a5c5f9136116ee02a812b0a96085c3cb84fd18622e5427a873d0ed20ee460c42b989fa141c4e3412b874e0ae202ac0550fd604ac71185ba825704ac02ac0550da61fa40eb85ba80ab01543a586ef068d1d2e3f586d30e951fae02b834700ab085c28980548e971d2c3f4c8ad02a61f6e28389268e97075c10b87db0e9624623f1c513125d1f862b989c48fbf0ee44e147db922e1c2c47047d7895a03d22ddc3950da6171448c892f115a24d42a3849d0ae2085c6cf412b825616ec36985c5115a1f56497815309ee249a2ddc12b075a16142b38f590b7622b44bc89db0c2608641eb89c50e76125c31b8f4e8257085c1ca83ad0b0a0154624812a8fa71b4c49b405586de152c1ca893500aa248a095c36f0a960ed4437873d02561da461483b9182d02be798878d018602e405747978f2e05243cb81810fa302240df47cf8da623ba3e5c5730f8f125c1e247bb86da25e23dac50f0a0e2fa21b9c51311490d1e28988ac83fb0e740fe42bf8ac20afa13fc373068e09fa3d9c1130efe039a38ec38119951b1e1cb86c688ab02240dd845488ef406c23b45eb800a1c742f5444187ba11047e64133872e08247da87350e6e3c8c0fd813303f11106220830b18e608ba345c2e3034509fe345827e8f63003c005819c8beb10942fa47af80d63ecc29647a99b86098c77347a59c4206ac6ca4415882a37323d1c00d19a11e86045808700411e7e08b8ff48e9f34943a7426f84de15023cec1c505ee06fa110c67920ee17b41104075830605e403a479980e207123cbcfa30dfa0d62057c0a70a4e1494101820106aa03b41ac80af02411e5664581bc8d8f0824363478f9cc6035403e89e48eff0b5c09d8e348ef719cc1954777820e10d2375c3791e010b9609885510dd60b923b3c76718691dbe3328c688b770e2462344778b761c7423b476d811e12b408542b9865a0ae23b3c5fb1555188e06b8d5d03f5038e31180e286bf023c0e24247848e3e8a05fc0c906b20d7c0be80be8ecb02ec03a80cf010a0712114c6a904511b1e1b786c6867f18dc248843f0af60e743ef86af0eca0cfc3dc87108b930214010446981be11a209cc139029200822b5c56b1e623ae4114cebf12521722004c0090269089e11382290dc91d8e2ae869f0b351d6e1be837b11351d661ca87308eaf12c4664425d892215ec12e475586fa1a0a363c6c70aa10c0e16883028ea724d42fd88d48ea312c413c474f8c6a0a6a3a6c62503c916ce21485b28e97238c25488ac8e93043c0e44747858e2ce2399c9c50c762bca397c49d0cb9146e24e851b05611ca61ca83bc8e1b2b7c14f8adc8a37186428d4335891e0cd2384c271096919d633a8c188e0b))) (q (ReplayFast.packedGroup 6 0x2c02119c449037b1b4c497412b805e0304004801314b60b346048331073a15d476481bd0256273c617835d0a1e2faa095c1bd1d920e1c2ed8af1037a3b241c3833106fe04ac1198bed0a0e023c39f8c22837b3b240de8afd12e6152c14141bd837a141c2878c210f922faa0dec39d0aea06f42a5823d0b22127c6a687c917dd0b3600987e284670de4134839d039a19fc3c087b70f7e1f0437287150d760b34441823303c10a0e2ed8af0837b3b24095c9cf12e60f6c4df403b8f06347a009c009018200bc009812b05920a0c105844900760cc40de89db041625e4105825d13890a8e134817085070b24141844900760cc40de837f0b0a1a841e183550a9a0a8c4fc85fb13bd0a8e2a38269054602b41a28c5314bd0d16056846119f90a8e4a685fb12710a0e22487cf007505c675e837b0c360a0a095c0c102560024009802f059211ec224803b066206f41a289db0a8e0cd41ce837f0b0a1a84782839f06aa0a8c2a68cbf02e2175c60d447b8592112401d85d51eba0e74198847b13b605c431d8b0682e315d42a386e70dd23c8c3c481f902e2058c24c81c5011e141c5f2447b889200ec7ae83458a8e0cd42ba85b50f121ba439942a385460d1423d84a9159e30ec533447b972e30ec5564345889218bc4ec89750c3639ba151c39d0aea151c24e85b50ada1e243c586e90f721e9c151863b04722b4461d8a688547112431782a30bf6254a151c6ad06220a8c732412b8012004c060802f02560b244a889fd08de2982095c00900261124252803a802700240608013068a11ec105812b1376129619881bc8257145410582c912f20dfc1988585094a1a841648f0506aa15341cf8515025512962ea851504160a9628389cc8257082c152812b009e141c4e5447b80120d1400980c1094a11ec19881bd0cbe13c223dc58508f612dc0a686a11f0a0f943b8447b866206f41ce86091852276c23d8c1b0aea14141ae8bde88f71acc23d8c388c130cc40de876e89e330342ed8bfe894b175425285d5066206f430484f0854b0a9406f89c08faf143c571476f9a5e13c62ed85070bf62a6a11ec7890dd21e1c79183791d820784051823c837b1bf40a2878d0172030c07980cf010a06f21a2c01300120d14105820f0b8a3b2445643458012004c06085c51d9213c427985490d660d144ed87550de513c62788513126d13c62e284f10ede36da009c009018200bc3eb80128a9b05342a647d786621f3c2c286a10c7e10c477947cf8baa05ba3a4c0890b9110c6526863714c10b0e1618a3a80270024060802f0e92171476484310f9e1f5c16480128faf1f5c10a88c5009e22ea3ebc5c51d921f5a3a4c7490862298428988bb076623123ebc94f009e25123e7c8c3042a25323a4c2c913f91186134846106c90a0e3db87bf0dca1c5416688ff05051c4e2878ba48dbb082c10889a0832705340c946b78a0e2be234dc50715f516ee10b89508b57141c4fa43d58da624aa1e6c6d3117d0e1e2a483cc86e70224010422f8a9215146134223984e142449940d98a9215145294009805e002411782190422085c06c88bf1292103452740d9845e085c10880d90446253219fc21112a108be1178a2f178a082c111899c845f0364515820f041623f44cc840d177908ae06f833e81b3161406c8223870e05d420785c481bb141c4cb40d98bf608aa004c0091862030401783d50b560024117839d0aea014c1b98d2b076a1cd439b873d1e461ba4389876903f61b842da80d901ba26fc2a580fb10de35a4087802d0a0e04d436c86dd089e1b3c111887d110602ca1b9c0c1005e0f542d58009045e014c1ce857506e6152c07d836f10de0ed439a87371e461ba40fd86e11ad2036406e810f005a16ec25f81350db2218c22745bb8a0e30421b9c5bb0fd621a44da422f978a26642a585db1769087e36988fc801303042d5802f07aa087c117800906e630742f1c36f0b7f0e7440544c197e631fc60544a58a0e30a21b9c39d13b20dc4127829f9e461acc4e04009873a15d4029829f0a9603ec1b7865710de0ed424e849f0e6a1cdc79186e903f61b846b480d901ba043c01687370246152c283813500121b64227884d18fe1d545f0429f80a60e744e1854919ed08be060839d045e2f2c4ce85490a0e2efc2878ba3094a12f42f18bb6845f15d4060822f0a96176c5dc837d0a0e143c14f8bb3173a12945d3422f933e0d144ca421f8b5600bc06083d5043e08bc1b98507098230a42ea85c4898303ec283850f185217543b7890c86e7144c28388ab0baa2722117c0c100a608bc2e285d506e6195c24e84c0845f0304029839d0aea0dcc2a580fb06de195c43783b5093e1cd439b8f230dd207ec3708d6901b2037408780a3005a08bc2ea85070013218400443738b7e17541b9421f843e144c28389010baa2efa10fc0c10b5600bc1ea821e8ba3176c5dd421f8ba2152c2ed821f0baa14322e8c5130a0e1fe445045ab805e03041ea85ab1292295c51583ed148d16ae01780c107aa17445198a61072a16ac35b83ed147a0ef452545ab872a1a6c25b874907da21bc2d5812318f51d264a2894f0ae6125c2a4837107891ade4a183bd129d174601780c107aa174421885d50d6e141c52846b78862175434dc507128e0fb452245d1805e28ca218c5c5117a1dbc35b43d5886215d416583d500ae) (q (ReplayFast.packedGroup 6 0x13f41318a5881eb02ac07a854b005a017c51084f50e6e1d5453140f5805a0a0a052c02d02e100ee3db87c11e461aec113402d8072046c206814d007602941cb802d07b20cb407a810f10b61cd479186e102c6092409a854911a617e44ec4135823600e4016832d029a0294206839700760f6407a810f10b61cd479186e102c6092439b87b91d8a16ba087c11b05ba00e4206803b014a00b41ec80f51a4212fc14e819f01ca043c1df83cc821f13f461740f5821e088c69083970aea0b7401c84bf033e03d434683bf07861eda07ac4fd15fd00b6052839700760b7401c811b081a12fc14e819f01563484016885b0e6a1cdc79186e90f7203d40a2835d0a9239143a189ce81eb03941e68b97084e30ba016c0a505ba00e408d840d015634841cb803b097e0a740cf8223005a0f5437083bf01ea043e27e897281eb0e5c2ba81c9049d02ae08d82c70689029601d8039023610341638575014a0f642d1810f0b220e1c3fd80ab091a03d425e410f823600e416380a507b22b843c487b90559029601d803902361034163857507ca02ac2a580a506ca16441c3848d0ff612a407a84fd175502ae27e8998814b00e4163811b00760f942068575014a16443fd87c9097902963c38f23014a26343a18998814b1e2437487871e4615d425f82dd0072067c1bc81e303c202ac052810f073629dc2fd8b80821f07ec0fc8059021e04d436c844f107205b441f403b85ba00e408d840d029a12fc14e819f0baa064c01d83971a4205a41be85491c8a0efc1e6850f135a1b5c63f89b6879b15241cb85750d7e0f0e0e4868e877f1ba439b8d4486fb0e5c42d873d0ed20df42a585170bf627621bec397097e0df44ec8cd90a1e13021bec19f01ca1f7a0b4c02d077e1cdc3dc8818805b15d41cb83d503f61b841118ad1079a25dc582882702d21cf4729876910de00b41dc801880770b7401c811b081a0b1c2ea85a30aea053425f819f06fa0f0c1bd8ec50f6e1f0479186bb0ed200ec5c0899d0736089a01dc2dd00720b1c2d185750b223c8c0cf85210076089e0e481f880770e6c01d41c99e4619fc0e681fb044e07221e1cbcb0bf62a0a1bec57512d62b7c1be870d0a1e0f0a166c39705990e1e27e8bc686cb1e1c3c483871e461ee4207836517021d0c5e2440f978e05b45c143e589fa2b6a1eacf231a42093a1e6c97709ea2b421e1cad318fe2b521c3c5750f0e1e2479187b90dc207e41cd8b81170626343c08aca855b0b1c156435d93220d945cc43459e821e0a19bc40f1aa90b3619b8790855f1954576411b8072046c2078d4c855b2f341b28bce855315242a28af8854713f4239411b8d36017c08d816e8507017c1638a328237046c152409b8c761ba404d411b82360a7416e8039033e141c61480e58a960e5c2ba885b10ba21bc39a87371e461ba437081fb1d82016408780ab014a04d407286d50db109f65d6863b0dd21e2429185908237046c1638bcc82370b1c08d426394ae0ecc52342538b860ed2121c50712e1088e2a4854b12ed07b628387d682e3017c4fe416185fa00f404641418a0e2a92086c50713cd0236168825302720754384407f8dee130c29880f101120584053405f807213641d48f97048501562838ba880730b7409582c5007100ee4c6886516fd00e601c803b00aa13f436985c5079a244c1ea88dd125a15d4409403b807217140de803a80730b74095828300be19443428d130ac205c425b807f1a6636b47308cf5007101fe675826304ca39dc7348e61055e023202fc28319d633b416e812b017a01542568e95058e07b43d0810301fa05046f586311c0a22f403f88fb1cc20e5c13e84c71d361c04241849708fe3a7c1118e8b056e0ab41c4856701c6017c08641ed850612b474a858705ba04ac163805503da035c07c82a30f061102151c8bd0fce23ea0f6c28305ba04ac16384ad00ae015408580a303da0f7421e41ed895a3a542c688bd00fe23ec1cb836d098e0ed424b87371d4e18120a0c4bb028102f613880eb088602f4050418d895a3f320a2c9d10e862642071c5a50b4e038a054c41f0b650236154879a80ab0b7409580f1028a054c14181450f0602a4046857105ba04ac162805481530b7409583a9015207fa0aac3790a960782054c08d09ba0b74095814503da06340c480e7046602a40aa83e51e7212b432841ed85060b7409582c7067239da0a2c1450119015636980550eb61f4a02ac6d30c021c842c887890dd21ee402a87d303da1c441d988d6850716140de86a8811b02340dec2dd058e04aa046c2a3037a0a0c15185850d56194460c84ad011a125c74a42a385ba0f44095428385ba04ac1e8803a847b24d424b8922846709c42404171896e32320a2c4dd1a3d04ae27e801280771614354803a8027004c00480c1005e296c095820f041605140b8847913a505c645381531249051652d820b041e0e740e6837f02e20cc4119823d15fa30bc4e7867f0a2a05143c68c0701460a8a11eca5b041e082c0b8823303ea25cc4e8804f137d08ce52d820f041605c47ae89d282e3237449588a71d92244c12e891c8257002416480c1005e00240098a5b073a15d40e6837f025611241198331047a18bc1418afd185e09a433f84a9139e05143c680a302e10a0e580849d08de18647ce8e8d13a2041c3c6423d98623d742ba89d30562) (ReplayFast.packedGroup 6 0x2c92098c11702bd046e06b8886821f05e43bf40e5975e0cd459140db8a8e0cd2055c7c515c9010e0b182b2803300645e680ab01ca010c00c80db12d62acc2a585db15ad036e05580e50086006459283db177502ae07280430aea006406d80ab0a96043c56e827d017a13f45e281310a1e2e8a087c0ab01ca010c00c810f15c215d41588bb0821f006406d80bd021e04c4389410f89fa2f22072c043041602ae00c89a0808700640208a328033055458380db0156046c00c8155021e0394021870b1819010e59d8b35008618ea087c98512ea043c1eb41558032046c055815502de2af41f68af282df036c055811b0032055442e834317fe152c42a87370dd235a4051839710de048c32b849f091a21746528be282ab05544b3805312dd055642a873500823c8c35889868033046c055801902aa05bc583839702ff3364606416f82aa006408d80ab12ea26dc16686951381055600c80db01cb10ac2878bf48033046c05580db097e05540b7801906de152c1cb85751f8616d41dc8ae88033152c14e83970aea067c42e80e50686215443787350e6e04bc0928f230dd21b840fd8d69109a00620b7c575005a05fc4b6896902de16d20bfc57510aa1cf43b485b51375055608d80ab01b6055414e819f02fe2bcc24b865682ff152c1cb8575097e217407288550cae21bc39a8737091a127c091812f024a3c8c37486e103f635a40518019194a21120aac0db09fa02f44e981310a1e26c2098c08f07ba12b463f843507f601f208dc04114c202ac08d854b00821a24526410f853e1cd2076c04113f9037606085db16a9036e08780db008203b406e8a29132e2efc56c860717510376275802d01ba04c437686e90eba1e240aa8575097a16420aac9f1145e2894056851a826304c40aa40ed821e036c2758507132e2efc0168b5717660ee424b87890dd2119c5cf80a301d9043e087820b01b62682087c041021d05be1cb848a81b703c40b7854b06de036c2838af715de125c32e40db815603c40b7817f0a0e064c60983970b5a15d41cb81fb01b61b8402c830510e60dbc0cf865710de0ed4249812f024a1cec226870f0d821c1c03d8aa3046a099c2ef83af04a1064e283836f0a960e5c2ba885d10aa1cd439b886f1e461ba409781250dc207ec0f182cb053a218400c417f805a141c5b9885d16d505be12189cd015603c4166854513b60ee44e2416d8d2a0ee451f40e9808203a20b3c395100216520aac551157d04c631d8155175204c45a940ed895a03b208dc04112a102ae02080aa81e301040b740ed95b229f411a85ea81d300b450e40ab8422046a041c3e309ae3604026404b887e33ba020c4fd0106012c09a80a50826274c5808c0900823062041c135014a020c27e80ab172a03a45e440ab809604d420980a509fa020c0558b89159a263c22b821719b103a67d4832902fe0cbc074877f06e6059a055cfa9065205fc074877f00fa1f44010408389fa0c1c0258135014a02ac0418b0118122f2416383d318621bc40de83110f561baa052cfa301da03a403e80f0810713f4183804b026a00b405280ab042e020c39b873d0dd21da478f812301e20f8433a8c0881e3060412b816c8157104c0e889d313ba160c7cb8181096e3e8c3408563206e0d2c2a080e904423d4c34e40a5805e0f445bb4083842e0b9a025c135005a012c078802f0326020c05584fd16920ddc33f89d3172a2c0478881cb0149064e2b0871f1f520ca40bf853101d21ecc3bf8477004201f40448348810704d404184fd186602ae2c18181096e13b480f816d0c5231a2041c193005a04d4078802f0b0a072427e80f10c7e020c2db838307a62e545808463154e0f2c12080aa81071aa40418bc8839304d4078863f009616141d686a909fa020c1e989d3042e3a7a041c6810ac2074404141bd964a16dc5a44193826a03c43f4417d8bf629c2041c5831f2e060425b84ed203e31841a585ed010505de4ee8c3907da307a0b8c9d318320fb4618416d896e091a078c4c30dee02f40784169805a1614114415392fe1d644e141358a0e1192057c6db186102ae11a824b1d6102961cc82cf100901fe5e78bbb179a013c570402d814a01fc2e286d30faa02ac03f85c5005a0e3c27e821e814b0b7403f812b005a161405583f907a2015c1c7851309fa23f203fc0a5005a0b7401786f7098602bc1d48f97015601fc05e80f1026a085c15c40f182fa05dc29782be80ff00b416e80a5005e130c29985250a5e03c437b807f015e0ea47cb81d10156161409a82170572053439f84d309aa0bac178836704e2029c3c783e30966042a09ac2dd005e130c29985250a5e01fc1d48f9703a2342c3fd814d0e7e134c26a82eb07c60bc41b3827106c10296052813502a60cda0a2ca5f028a18640838f0a828b297c24e8a40826b00b405280ab023716ec519410f9cba085c25140f58f62398c7c680d481570b7405580a514c2029436f40ab858e00ba052c0a5005a02ac0a982110bb902ae05580f502a607d476485c51a3d03d6016820f041622b405582dd0b0a00b4163801309ba0cc41bf81f10d420e7c782835509f203d40a687710f621e5207ac20b139902ae0de802d0422083c0528f5d120502960de86dd0059017e2fd8964805b0b74095802d0072046c02f840d12a200e408d80f503260294055802d00be)))) (q (q (ReplayFast.packedGroup 6 0x14001815302aa3e3c0b481750bd215d40e680051c4611e41628f8f0bc2150c0238055031611d465687b71eee11a4286418b893a2c8c58e867f0c2a32b43db87bf0eba116c58d417582a600140aa8f8f02d2128a023cb53141e2d6c5ac80c116aa18542ba804708d105a60aa8153000a388c1628f8f042217842a1822d0eb2298a0b3ca410c9a1cc20aac9a1067e054e00280bf09fa054c05289d282a7001405f801905ba0ae42dc819103020ccc1af4003800a1bbc4d080050dde0cfc22480050dde000a046c32d011905463fb87a4828b193c3a741418a9e3922095c57b0cd1003e005800e80030e04000403d807a0a2a08dc36b1fc104361048dbe81f7082c07d40d1872e055204dc277013502de16e812a80270b7400940b5833e1b4a03dc6810c7900961c68610801f003c0a84003800a0b140f880cd01a21a1c13b819f0b0a1a9c31f8025133a086c4ca897b0df218dc3668df7016e000c05a402593b6034434385850d4e001400c82c5019a152403d80a5004a125c0a940258c7e261c01289c480f718fc16e86870c663c644c380518c6e2712012c00504ee067c31b8df71e1e04240808dd71c3e014401280b70d9a1b0403d84fb13a5034606882171762085c0618bce81a326ec4ee80c39e6a001200cc2c5005d001600c80050b96026c08680d1018625e42a58af315da0cd41638abc821b043404d8b06821b0014215809b0bf22b9a068c09b0082034410589fc8137006400280ed0856030c086820b0aea046c158809a82372ffc60683db0e8d043600280ed0856006400280c30b96276c4dd89c504ba1b42079c619028903c6391878881a3006400285cb12ca0064068800481db07643b58a9281d317fc5fa40d18b961fca061c04114c2010436f4005800a1a6a027cb75046a2a92021c431141900b65e984e5038d001600c802d000a3b243da80d10c6618bc38e804f0a0e309c5b98f550085013e28380190f6a0014068804f01850346764856b07823abc09b8f5f01e60c3c04781c500e61dda061c02d16e9013e0a08ecf1855001606180f10a0e0a943da820b0aea00b40a08c29046a0ac402784ad19aa001424b8c16818700b43e3404f980a2a644dd820b05c9010e55182351dbd00ce66e81c5022e067200cc04315c2010c0198019005a1614027868701a2186c07480c3021a18cc0b440c381862e7a074c0410086013c06887fb011e3af43df875d0f6e1c9c30d8019005a342c0a38793037e028c1dd866316fe289c5aa87d91769034602180330032143c78b84fd1756043402a404f8086006406880e9009e043423a40c3828e1e4c061853881d30344021803300323ae40d68b9e81a3010c0b38386809f00640218f17179e3ae402740ab8c36062a021c0ed01a200cc00c802d0236063c0c9804302ea1f1435b40438326151c0168ac7042215d4074873d0ed2164424c82a3008602aa074c0e9032700b456383970422141c1278ac31e461b840b181c109fa2b120c7cac10f8a2baa08dc01901a200cc75c82a3035a07b2021c08f028e010c0df40ed81a203b2086c1470d8a07043c983e30172033a074c39704221caa068c193037a034436b854706da1cbc1088fd10e7a1da434a8c1a81a300640c980d1008203a4086811a82d318bc7be410d9d7a1ef4392861b021a070428389e7046a09fa086cebd0f861af40bd8187030a03cc771810d143e0e4c0c7410d9d7a1ef439281690219046e0de8019032603440198041005a16140e4811b0383051c25b81eb0f2607040df834d0172021422a41c9808206f400c819301a200cc016858502f606140798ee3023718cc08d41bd8032064c2a380d1006600b475c81bd035a072428381e30932123c5ec41e3872e08442ba84de8393141c2878b5e837b00640688eb9006601040e481ad9d5e3d7c0d680851d720c3c1fd843883270344019801902ea00b4020803302ce290c0c985070f8a300a0c9c50716c905d60a386c50f26011405c8539019e095a0b4c36d046a0b841a0870282cf00640198eb902d1046e3178a5f0d56186478a40d99e42063a068c0411c3a00cc00c80d901a23ae427e811b181105166068617181d034606c802d0b0a034435286331d45046e619830d183103661088019008200cc2c280d9028e3ae43c986a70c5e046c5308617020e163c785411b828a290206cc21100823552068c03302d20062019c2cb006600643be813701a2032c235826b0eda2e7a027c505177e17f453e4033803205d41a783690efa04dc0688f59019611ac019804f0aea0e5c06c82a90236064a06cc175069e0da43be813701a23d64065846b072e15d406c85490326035c0fd86830de503661cb857501b2059c3118193837a12347e24167845e133402987fc81b309ac3b681bd091a19742a2822f0a2e17f45f3404f806600643be81231eb211ac020802d01b2013c4f787dd13f5013e020801908d63d6406c803302ea0da43be813701a2032c02781671496297c3e58a0a82cf1a343e0876902ce33da027c04104d61db40c98a35146e0ecc51c40338422006423580410b560064020846b1eb2084406c817506d21df409b812301a2032c01681e304d607d434680331432285402780c083eb084467e41e3808208443b681c99e2e064e282819314a106f624085c90215064e2fe89e682df023c21d4155873a) (q (ReplayFast.packedGroup 6 0x1af40868a60801301645be8b7700022de45bd8059131600ec421800880771d0424684af096200ec05b8a17142a284c5088615087e0bd205bc4af09f202dc561403b8aae0dc40cf84bf018227bc56083970af2082401d8238818312fc05b8a151426087416289fe816f155c1b8819f072e15e4104803b047220c41628133161502d6257866a80ff156c4334077967e2d1c3238b1280b300043b3855d06b601644c58077143a0b145868b710412178a03bcb7b16ee045470482c510f60ffc33c8b0d0c7e2d845b886371be10166000876700b21bfc03b89d314b630c460c8c0904120f1c37a407780021d9c37f805900ee01fc4e28951137615dc052c6fb02361d7c234407f80021d9c37f82c502fa046c39a8f231eee01fc208809b8bf62a8203fca4d1486010c2bb85f9087e12442438a3b07e612c40b7407786d6307453089db00ee0b145a74077841216fa02cc0010ece157470482c510f637cc02c80658bf22fba02cc0590a022cba02cc11b0e6a1c9c02c85f9170d01662fc84211525015e27c89cc80a713e42fc8be8808f30c4020c4f9185100e65288209139100661ee87cd0d221342009c57f1e55002627c8b74800b185c30a8ad4800704646dc4001824a004c0018001000a08641088217115a231c49780a500ae1df43458191126e23cc0918927028223da002c0050006000410a800900720f4400c4009800a000c01c8041059200140018001042a03ec0eb800906ea23bc49a8923125e08f4471847d0ae6064430e826911ee035c0aa40418002001410a80da8073000410a86c8800b000c1a38167000a00e41e88bc901b602d40658039000a0f4426185311a1613ec0c68ba4800b059c00986ef000a1a1c03f8b248073000c0a78000800b00145e7816713b9001605287f48003000400180388003144c00280030082000407d83d111e1001600282c7000100160208003000a2d7406488f2800b00144c580418a26004c020813506ea000c072854b1b6e24d42798c7f01e20ee2020c00500a500be03282d8800b144c0528003007223cc0b38003000224dc27e8903125e1f141e888c68003144c00188ef0a2600040098003115a00140178903072a21bc07d8123125e31fc487402f8006011c49a80fb125e08f431f847d027a1872002c0030fb500060238001000a004c07d82e3034624ba000c047005e0104009813f124e13dc706892f0f86000435e890307ae1bbc4714041808e004c37780410135011e02380030c19011e001804711de030459e8059130e152c36186e90f120ee45a74059808e000c47780c10026059c59285e7169214245a280770a222cba023c0470a96000c28989350bb6248a023c04700a7000c1a3404782ce02dc0b4817100b205b40298013073a15d41b5804701be306403b851117c501de06584ad00ed01665e680f71776016424b80c282e302dc0b8816d00a60e742ba836b008e037c2848c1682db000c0b6417182ce2f0c2a2805882d305a40b8805396f6014c5b841718006179c0b6c93500a6248a0b4c167000613fc48140059f1e001209fc6ef000901de0c6844318fe0f7409f87a1090a01da0b3cec90025055616783990d5e147c0ed82a682a7406c5e981e8825f11a435c81fc80df0ffc396806f03fd04ae3d88588824f05e46ec412589fe03ee26e80e5800600662c280191269036e0018902819303ec50e40a59eb2004a004c0b70012082c44f409b9eb224da00cc5fb062d004e0018568801302dc01788b28007001416280050592000c002809b0b0a1aa40048019018213f40098b5d0aea082c2a5836f16f620d41e28133093a2df40938b688033002406880030416152c27e801900b32c942e88bcc8033000c1ba82dd0aea082c064808f0a96026c0cf857d01b61cf41598e5301261da40b1805910de048c097812503860ccc18381730dc61b3422680b30b6a2232004c005014a006427e8008814b04ac27e80a501ca000c10b871b03ae05dc5a840e581ca04ae1c884fd025628cc7cb8bc882570e442f78f970859039606485850d52001409380e509fa02940018375011e152c0eb872b0e6e1cf4374876903c2048c095817102a605b45264153830206fa095cb3d0d2a2ce2072c4fd0006085c052ca33179202942ee40198032287206ec0a70a59036e2ba8397008d032600282c5000a0b242878003174a2cbc5fa83ed17c502fe2fc8bcc80ab10fc24440478422221a001c005059200140018047017e178423c82c51c463e3c37785430192036c2f4857501ba015420d80e51771036e5078a2f146228943f2841a8193011c00285e10a861bbc7c78e23058a11e400180c90256054c1cb815502ce036c67b8c1a82cf2cec5a68b410cce1a520aacb35181630045fd845d1c19054e0608b6701b62db2095c12b06d61cbc1cb815300a633dc5fe4153966e2ccc1fb8b30825715d4060805316de19f45b140c9808e0014064838b03ce048c2f085431c4611e405f8003025628643ee8a5e825700142f085430dde388c1628479017e04ac1b58167093a054c1ca83c5077a0f7a0a9c0051f1e08b2095c0c114361ca450940c38a3204aa023c9a113b6011c2a489dd008e151c06189ba808f000c023836b02a61f844e28497078a261a023c9db008e00140aa82c50182014c4c44155816e054e1628004808f001400c89508007) (ReplayFast.packedGroup 6 0x38b427784b10bda0ccc0118671062a0c6c08f863f0d46009429f887e8007003c0a680c10ab2051c09d814b007a0b1416481c502c600440049023096e1d940c080cf030a061c24684af096209b412a852b1a2e007400189e3150e2a240698dd51521000e031814d01523e7c00185b0803b33ec14d838d1e2e17e46068aad0b2a08da008c03d0182071416282c90022382408d80a519923b4c33c8a8116421de45c04011801e030416482c5007a07140b18011179e1bfc001801d096210ec21e8405099e3bd200ecba317362c5c5ce80531445000e1c686810ab204ec0a5814d080e1884054872d00e6033c0c383cf098a075432d8002802303043438741095e12c442180bf025d003e06b800f002200f416282c9003a0a4405d8287038e06fc053807501821ffc29785330a6a13541d5836705d60cca00ec00f002200f416282c90182046c25887ff038e06fc811810b0a6a03740d3826d003a0c6443f8740802300f4162800d001603140608559096200aa007c03d058a0b2406b80910016031406081c7037e003c0088681071a18fc0b3804d07ce018401782550666175433c8c9107fe0b542f9846c805f0c740c3832107fe17cc0174061871a187c28e402f805e01820b3cd0501c20a1419984d306260c64320402b8cb207da007c4af001d004601e81c701ae02440088d050055004616480d70122030401e81c7037e210c78b80c503de00443d8832d001202fa008c57f096e061c1998023070a047c14d86131e8a10a4008402b81c200ac2698653198d05860c38332829f0c8400b411f86c609ba06bc55901810246060803d038e024429784d509a6174c1f484af019a1fb414c859c81233aac12d803d0cd6041c75581bf0a6e14ec25b872d01ae0e1404840d7807a06fc08f866b020e040429b86270042060c0e382c90665024601181c71a0a024414d8d0f099201b2048ced500db02a478b403d816204240a7855d204201b4164803d0012058201ec0d70162053c2ae8167071a042407e8103011e022404282c5059203cc09e852f0a6a189c3a48231012234240bc82fb075600f206bc0b101fa040c08480d7027a189a0b3c1090cb1058604782c902ab02fc78b414f816204240a0c2c90e8104fe2948f94827b14a43d641358a7a4082097cba31736288c58b822b173902c604780b081af022404282310212023c06c85270a5e165c05840c98592001e4ce8007139d012e0208a56800f140c3a98041000e012c064841301ad012e0038041075a04bc2098eb908d633847718a4914be1d0451f89f901461234025412f8082001c4a6811b0a0226b2003c04109ba0eb40f8812f0182157475c800707b2053405a8c910cca14bc26b866b02663aac4038ed50f6206fa099c4b101e504be06083ad0e8212c417941259ec21d4a079c59d2022165a052cfa3048e149c08086588137011c6fc8ddb0c7e049409482c9013618dc31780f31e0e124405241299bb605f2092c5d90b0204043b1411b8b021ffa08cc2d102c23a62033c0670f32418a086c08d0941034e53684b101a503ce15780f30aca303207dc96d0c2e26e2078c6b513e6185c52040e98c9228fa072c9750d5a26da06dc4b50f6216f206cc1b908a90006000884e8163000405840d780022972069c00114dd032600089d48187000461a40b79dc6051c08780b907761d240df40b5829a1a62056c33b02520b6c712409f893612544d940778ea6084c1038cf9144a12445174065933a08344a6405f886e36b202ccbcf041a084c4a740538af604ba027c4291b41011e2ad82ee801300043b380470012013c4e980530aba21ec0328c3080a7376c7048b771086072c217836d00ee09a404f873500a632cc33f8c3280a72e4c3818b8e809f011c00480d316ee274c52d8209021a1cdc3748551184a043439b86e9041233641b68c09183212bc2bd87e70cd60acc06b81df02c602dc5f789a30475011e0008767000f001c0048047009e014c02bc4b1049a21ea027c5810ab219ac43d84af0e96015c02785f917c5015e2fc8bd6808f011c2ac887b1be5001e004805700b2017c00380ad09f22952056c559149a013c52184af0e8219ac2ce852f0a6200642fc8a3a809f0db42aa8491015a186421f845f0ec21af438b80d8800f0db41cb85790412043466c84f90fce0acc39b80d702c61ba405a8c05095e09dc05b804f19aa001a05ac10d0e6e1ba42bc836d04120acc0b187e701ae09dc05a84af0cd6077c05b84e51346001c11d8f12816f21dc08540b584120e5c66c80a58bf62a6202cc66100af002453089db072e08240238057095e05fa02bc209072e0db4335810d19b21cdc60686e903be00ee0748aae8013000401d8c2d007601646198059001200ec0528ddb1c1210bc2c080570aae1cc2052cc3313a63d2c3e186bd021a296a02bc7310e06154c4e380b5136900ee000805900ae30dc02b803b00b21d0425885f917ed015e000800900ae02947a587c30d7a046c58182c51695029600089d680af002402c86a300ae3d2c3e186bd09f2046c08680a51bb6162c05b40a58e0a27f202bc0590d4602942c58056814b25e402c803b001225442bc8741095e271405289ba807730c401d8059187100ee00480590076030600087668077276c7a584f90f861af401d8ddb108602de1b58fe1168900ee4ed8f4b0f86))) (q (q (ReplayFast.packedGroup 6 0x18fc00181071bce00dc7388459032e0c4c74b8319052500ae7198003059200ac0258030805700ac0268942807b12bc03f4031859238cc162803100a600c4023893e80630834103803d133225ec4ca81651ba9007600f80110b0214c4162863f000202447198003059209dc08480fd00fe00740258e1b0062017c106820703e600f44bd8dd51329017e4a88053842628ca018c031040e01361098a24809701dc03280330922250c1068992806725141068994806325f44a180df1365007e00885810afe14c4162863f000202447198003059239fc0d98dcb0212040c07e8efd00fe38643138077003e3c5c4d1809f1df611fc4e0401f8f4206bc0d4803280230b1431f80010122004400f8eed00623bf4084804a8063007c00882c50c7e00040488031009706cc6e540318062109478b40339c62045c726401f803e042405340318022022c07e8103021238cc00182c505920ce4018813f0b361794313855d0342014a018c2c900060cec1c2833901fa17c40188e2b031212ac3b9403185920244719804c803f0b2400f848d01e5007e16280910c7e004400f81b31ba5007e258822480230b1431f8e710592000c008814f06710076084810301fa3a3c6f38e010062114c04980b30d9e0442008c2c50c7e02440538109006d0006164801101e60004024801100ea02447198003058a0b2429985350afe18fc00e801f05d2012c019803700860f4c06882df1e461cd419e800f801e2f3201bcda9035638e2019c033006d012e001819700d20c648264037836606a46cd401f803a0b1431f857f0002004403a80911c660b2401b801f1ce2010c1e981651c6d00de0248003032e1e7c034866f099e042c1c282d1051a0bf200fc01f0067010c106800f00790076052801c803f06a4725401d8002018c0818011027a03f4313857f00ea17dc29280911c66000c1648741071a079431085cf0f420aec25c833b003a012c739401d85b639ca000c01100b2167403a80911c66000c16282c9006e03f401f801f014a0cec00e85250afe18fc3a08245071a017c348803305b60002019c0330097011c025405f89aa239c0f2401d8676038401f85970cd615742cf806107d600742d2808704b1016629384a680af395c42340338c7e00067378e6d1bfe39ac02a8000803b098461e8077003a0164019899c803f007c1c280370206004409e80fd0c4e0b24052805f06020bfc14482d30f41007e01b801100060b24052833900ae007c02fc6030cca1d0202bc05f0c6900de1648075002202440cd82c50006015c02f80a5067218d401b801f02161e8c6fe405f8ab219ac29786990e81015e19d819a809b011c0264037819a03141468dfd003f0e141814011895e12c41448107021201d40488e3300060b2400f8011009209d45ee84cb07d215642d380370b26008c08f829b06a20e142a081570036111a01bc05700bd007e25784b10512041c0848075012238cc00182c50592007c76a83eb07d215642d285d3115201ec2cc8ed10a5e065c01b84d50d9610241c2814f05f901ee1f485d307d6156476a82890b26008c03d819b0ab20cec6ce86a280f7132c337811f1055007e024801f033601ec2e3833a80f73c9c768833b0d460a646484075800607442c080a9020e040425784b11c8e0804102828906ae01d41d381451daa15640068199096e3b4403d8f4481531604053c2c901e5029625782c90dfe1d02048c0030ea501d61a589e880c3056c056405783b20b6a01bc03705b5015632586451d1d014e16d8753003a012a026c9a1040e28ca025c5fb0079011e106821312a100f64ce80398426081c517402b841a081c4c9401d8ea60164109820d06e2250c49e83c9129900463fb8151036206946cc4003807200ac1c2801d018200442588003007a0b142ae86ff008e170421e40478dfe12c4085843d0f460fc46fe874c8073030400884b1028100ce49f897b132608ac4ca402b803a03047198011000600f4164875100560ccc01981c680570b24162803d000600440608e33096200e43a0838d0dfe011c0df8cdd087a1704024909d0055011e37f838d0962060c03a802b087a0034136863507e2189414d40398592004406085250265007606080110592015a008c2c91992004405f8ba28023000c01c82c5007a3324061801d0b8e014c023811507fe02a40084047808e000c162803d1992030c00e8053181a1654026804a808f014c66480c31c66032200ec0470039014e01c8cc9018638cc01e82c513561e5c2bf8eab181a16545c2804d86de08241da87370dd2214409181bf02c60acc2bd8c1c807333240618e3300060b14164800916f602941b58595009a00e45288b411016304a026c2c5059200f40018cc9018638cc00480a5009a0fcc2bf8eab181a2dec2ca80552042157402987030d8e297a02ac59516f60dac24683b10e6a1cdc7bb86e900c225344c289c10af6037c02a40618aa20824530404d801215fc7558b7b009a02a41f582750b1205840e3405393b2261465e89c8809b2f9451b86c7135900be2e981e4804b2ce431b8bfe803b12bc06687ed1d86042c3d18e56802301045f540038592030400186ff1ea1003e07b8b248007003c0a681470592000c0048bcd0bf6003c0a681470592000c0048a848007003c00181b7029a03042ac82c50592408c768857f096e) (ReplayFast.packedGroup 6 0x94293801280231a8c3178ddd0a4e00940138c5d00223a6a013c8cf00a900962bf84db004e190a006c01d0ea600c401b800100e6003408480250c5e00e413d803d000a0134351803b00ea3a2a01ec031006e024c6d380751d0d00e6000800d0c5e04240188037066601c40088005009a0244201872d1a363172012c753003a01cc0608031006e00941998389025600ba012c001006e1d4c00e8073001a04240128031006e024c01c40258e5a0ff40df812d00de0cca006c03700620094006808b07d600f2039c01d0ea6025c2d280c10962023c00080730005025e01b8031018212c4047800d087a0fc4045c0c100b200dc199805f0e810036006800b0f6206fc09c8332810f1694039cf81210e022a038c16b044a3722035c90904a501a609b8d0280530d3c7ab82c0803b1d4c014801d00d200dc0848741018101a6047803700a20214084810301fa03040188f5f00b204f40ae83ff007e018e0498090807f100403e803e803b1d4c0e280290062012c08b819d00e201cc03186790039018e0608753009600042af812502a6051c03184330006345c0838f5f0c5e18cc00882251dfd018e0608037096210d4016c30f0e81007606081c50062012c08b819d00e201cc03587b1000203d408584b100c6312c68b802d1dc20be4176801d0f52019e002804d80d20132031c06700c6012a033c031006e00e4019c09f12c900a60608753006200dc000857f00a20294016809b096204240838101038a06140bd8029001a09c404385370066111401380971a2e0b041a583a10eea00bc05380a2805305ec0c2804b0052008413a80a70096050c0168ef50cda019c68b80a2814f13a403640a5806e1d4c02880c1024a1bf405280fd020604243a4813d02b9029637e803700a203042bf803100020714025873f030a052409c826b04e2026c25881071ac2057429b8033088a009c04b82c102b20e8400e82f900da345c15e80a392ca005c04fca85041227b204bc2b70832025c31c409b806e09e40604069841201a2031c0631de9023601b805080df0bdc029406981ca25e430c80fa800b00dc0008bcf000a2b7430b80ab181901961b787ba80ab3a0c03c8dac806300dc0188050808308946d1403b812a374201cc0391b4619dc6d2403980ea01e473c4037806e17ec01c800100760044020803700ca030402a806906f63b1c051892115321bac4b240698e2a1efc75e8a9880ab0004535403b800200ec535803b00823b2401b805500ca27b44b287810f6e1c641918aa0808300e401b85fb156100ee2fd8036807300dc0608757047e030201bc0371872030434f8e14806f00dc6068065018200e4134861b06f63af43df871500d20a04051892113b500e60008b06806f03042ad8bd1006e4084618803b0856010201bc08d126a03042ec8739155e0f0407e83a30136137460e84f91852046c01c806f006e370204dc0c10ab62f448108c30811b3b24060855b17a2023404d8935013e408452b409f8d3e30e461889db2046081c61f8c28813724d40328ec9011a0b1c1e08a6109ba059460e89db01be081c6ff87af1c6d023670a80c08117398c0854065858e2d3c163817c80c30e24340855b095e0b441968061011a01942d088cf08e20c2c348813e80d30de47784025816200941e0884a804b009404780b10376042402c8069007d0096045808f004a268c048c095044a39e203dccc90122258a01fc03f07d6156412d4025804a01ec047808b01273324003809182aa0824161408b8372023c05881090afe016414b8134806714a4019408784d60572034c0b1010a022404781b90376021a02bc05700d1021e755852f095e1d0403f80e71a123764199407f895e1674755852f0ab601a4423869109aa395a012c0b10376157c1db834d1a06041405c8059004901ee05881b90376160410183551c56022407f835900b2048203cc4231e2d01de2858f1680eb105c78b4069895e3b0a032c32d0219007600e881e80c30cb408c4009875a002202fc5630169015604d80c080a700746ce405180020b2a027c60f0a81013607880e88097071c0cd8752808f14ec29b84e109c60caa021c5f5087a3c5a01ec5f51e2d00be76a802f07d100e61fa8f16806f01e478b40038876000c78b40338a621662018cddb018100ae0af81be804b021406c401f8b523eba00ec55d01810046008801d1e922a5a00ec6170c2a2992008cc0d14ce186c556400f861234941504003884a10a420a40018182000401282c9058a000c719809100220074021800f067a1cd47918de304f20f4a000c2c9058a000c71980910002004400e8109020e12bc258831f081640c400f876b18ba01e41478da31b2211646d3402585920b140018e330122004400e80a9021204042588e47063e0e9c19c804e803f0094606401d803a084c007401d803a276c0288128803b007403280330c6e24f4106897a803b00e4103821319f218dc500401180020244162863f002214c42bf8581003e00f40158031003a3a3c258841f17ad007600080110a6200f40188c0d003e0074162863f012215fc2c0802b1b5209dc24680371cb60a3c02a8e96806f1074132844a80630244008857f0b020004298803d0056007c162863f00623a3c22884531d2e0a546f34031812200442bf8581000214c401e802b003a007c29a8533058a)) (q (ReplayFast.packedGroup 5 0x29542ad902109f2296a004c0c1000a12bc01b8009011e097c028800b0efa032c09b826b0ed9002e01b8051001203042578741001a023c06084af04be3aac29a85330b3a1db43f6869700150036060855b095e16740048059027a00dc3a0801900a2023c810825f01f200340e281bf06663374001909b0cf63e042e681dc801b044c1998131038d002e15582b504d60d9c0e9811d037d002606084af0b3a00dc00480fd02060224042805100ae08cc03e807f0d450026060855b095e408401b80031f321cb431581c500a200741994005806200dc00080c10ea600340078011003612c4084810100a20054004800b000a004c7cc801c802701b476a8012800b00dc028803101820014010840300da0fa400f8093002d00861d2801d00da0fa4014802e803b381c3c2872d03b9002e1d2800b07fe01b42c4804900960c740118013003a0082011c5cf010209ca010c2f315b500760ec8a810c3229ea00ac187037e0054005804900da3e647cf87450ce6077200ac187037e2f4c1d2801d00da3e6400a815f19ba0b5c3bd8f9e802b01b47cc8187038a008c2bf85591da212dc1e790370ce60c543518f9f0d26005402781950066333403c8040803b061c1d283e904ea169c7688f4d1ffa3e6435182c1069e00ba00dc0110182000400e81030086011406a801b0042061c811802a8043007400880010206010c02280d50132000c73180f9011a0e9433d909b0581007601b8051018204f402c8011006200dc00e810b02ba023c042803f01360ffc031401d8022030401b800101fa010c0018021003a16241f88279010d00760088037030e002400e402181de03ac07e80c10002408c087807d04f6020c135401d979213e45e140118022030405b8037003a12c40168042803b03042af81cf006e10cc021806d020e04047cc877500a20d341a5834f06a60b043a28785002a15fc023860a8023030407e810302120224042877500d204f4010834f0141003e0068753001e0214084810301fa03040008059027a00443a48139024d004619682d1014205741ab834f191606d4192400f8ea6003419681c50e7e061c00780112136000a008c0c109623584396806c801f0cb40e28183009604e40a48179030e00dc02883a504d609c41938ead05810036060801d001a049401b8332801b003400780c1096200dc13c400f80220034060801d006e1574810810900621d4c19985d50712003c0128155004e01dc4e64027841201dc52a402582d60102008c0c1001a15fc01b801101e5004e04a816b1b9d004601b80c1000218bc084800d00620044009802500e2233c02d807a804b00c400080668027) (ReplayFast.packedGroup 3 0x4057809b018212c407640018a061d4c06080050012049404680c1095e3aac009862d001a031c2ce8059001e0044005856f0ab64084018803700021d0403080e300a619e41f7879d02c6000c1cb8015000e00d421d84e7002d000e33c80350006139c5e680178c8a192c786401580ca08240354013801a0304257859d00b2003c00887ef0085003606084af0b3a01640078011006e0032008c0c1095e04f42ad8103011e022402e400f806e017c351400d80a2030425787ed0216027475585350a66156c8108031006e02f407782b5027206fc06d83890e81002e01880c1095e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24431 : (runProg 6 (evenMask 217) (s24431,get4 s24431 0) p24431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h44 h52 h60 h63 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u59 := (R u60 (R u52 (R u44 Z3060 44) 52) 60)
  have u58 := (R u60 (R u52 (R u44 Z3066 44) 52) 60)
  have u28 := (R u60 (R u52 (R u44 Z3072 44) 52) 60)
  have good : Claims4 f s24431 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4170,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z772 u80 80),Z5224,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1814 u103 103),(R Z5798 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u52 Z2651 52),(R Z7078 u80 80),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z4691 u63 63) u127 127),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1119 u24 24),(R (R Z5369 u84 84) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1986,Z6084,Z1986,Z1986⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7451 u59 59) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z5008 u120 120),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1357,(R (R Z5498 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6371,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3489,(R Z7761 u59 59),Z3489,Z3489⟩⟩,⟨⟨Z545,Z5108,Z545,Z545⟩,⟨(R u93 Z1529 93),(R Z5659 u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),(R Z6683 u59 59),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4344,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z803 u8 8),(R (R Z5257 u63 63) u127 127),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u44 Z1833 44),(R Z5839 u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2770,(R Z7173 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z244,Z4910,Z244,Z244⟩,⟨Z1165,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1165,Z1165⟩,⟨Z2051,Z6156,Z2051,Z2051⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z7486 u58 58) u59 59) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z455,(R (R Z5032 u103 103) u120 120),Z455,Z455⟩,⟨Z1396,(R Z5538 u120 120),Z1396,Z1396⟩,⟨(R u45 Z2310 45),(R Z6438 u58 58),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3563⟩,⟨⟨Z566,(R (R Z5147 u63 63) u127 127),Z566,Z566⟩,⟨(R u93 Z1581 93),Z5711,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),(R (R Z6782 u28 28) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4551 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z931 u84 84),Z5283,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1905 109),Z5962,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7309 u28 28),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z283,Z4932,Z283,Z283⟩,⟨Z1200,Z5434,Z1200,Z1200⟩,⟨(R u44 Z2138 44),Z6274,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3352,Z7522,Z3352,Z3352⟩⟩,⟨⟨Z495,Z5063,Z495,Z495⟩,⟨(R u29 Z1473 29),(R Z5568 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),(R (R Z6528 u28 28) u59 59),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3620⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5168 u103 103) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u88 Z1650 88),Z5736,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u52 (R u49 Z2523 49) 52),(R Z6830 u28 28),(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4621 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u52 Z993 52),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1949,(R Z6018 u58 58),Z1949,Z1949⟩,⟨Z2989,(R (R Z7410 u64 64) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R Z321 u8 8),Z4964,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1329 u28 28) u58 58),(R (R Z5463 u63 63) u127 127),(R (R Z1329 u28 28) u58 58),(R (R Z1329 u28 28) u58 58)⟩,⟨Z2229,(R (R Z6338 u58 58) u80 80),Z2229,Z2229⟩,⟨Z3422,(R Z7559 u59 59),Z3422,Z3422⟩⟩,⟨⟨Z511,(R Z5083 u84 84),Z511,Z511⟩,⟨(R u93 Z1495 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z6586,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3679⟩,⟨⟨Z694,(R Z5197 u84 84),Z694,Z694⟩,⟨Z1751,(R Z5766 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2587 49),(R Z6936 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4195,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,(R Z5231 u120 120),Z780,Z780⟩,⟨Z1819,(R (R Z5806 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2714 113),(R Z7084 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4707 u63 63) u127 127),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u88 Z1125 88),(R (R Z5374 u84 84) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1999,(R Z6110 u80 80),Z1999,Z1999⟩,⟨(R (R Z3179 u58 58) u64 64),(R (R Z7459 u59 59) u80 80),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z5015,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1374,(R (R Z5508 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u44 Z2255 44),(R Z6390 u58 58),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3501,(R Z7810 u59 59),Z3501,Z3501⟩⟩,⟨⟨Z550,(R Z5119 u103 103),Z550,Z550⟩,⟨(R u93 Z1533 93),Z5674,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u44 Z2442 44),(R Z6700 u64 64),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4367 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5261,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u52 (R u44 Z1838 44) 52),(R (R (R Z5849 u63 63) u120 120) u127 127),(R u52 (R u44 Z1838 44) 52),(R u52 (R u44 Z1838 44) 52)⟩,⟨(R Z2781 u120 120),(R (R Z7200 u59 59) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z257,Z4916,Z257,Z257⟩,⟨(R u88 Z1175 88),(R (R Z5408 u84 84) u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z2056 u8 8),(R Z6190 u28 28),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7491,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z471,Z5042,Z471,Z471⟩,⟨Z1409,(R Z5543 u103 103),Z1409,Z1409⟩,⟨(R u109 Z2315 109),(R Z6448 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3574⟩,⟨⟨(R u44 Z572 44),Z5151,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1593 93),Z5718,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R Z6789 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4587 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,(R (R Z5288 u103 103) u120 120),Z936,Z936⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨(R u52 Z2846 52),Z7315,(R u52 Z2846 52),(R u52 Z2846 52)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4939 u84 84),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z5442 u63 63) u127 127),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2170,(R Z6298 u80 80),Z2170,Z2170⟩,⟨Z3359,Z7531,Z3359,Z3359⟩⟩,⟨⟨Z499,Z5067,Z499,Z499⟩,⟨(R u29 Z1483 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),Z6539,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3637⟩,⟨⟨Z618,(R Z5174 u120 120),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5742 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6843,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4636 u103 103) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),(R Z5325 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1963,(R Z6026 u64 64),Z1963,Z1963⟩,⟨(R Z2994 u124 124),(R (R Z7422 u64 64) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u72 Z328 72),Z4972,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1336,(R Z5473 u103 103),Z1336,Z1336⟩,⟨Z2235,(R (R Z6344 u59 59) u80 80),Z2235,Z2235⟩,⟨Z3452,(R (R Z7586 u28 28) u59 59),Z3452,Z3452⟩⟩,⟨⟨Z524,Z5089,Z524,Z524⟩,⟨Z1500,(R (R Z5624 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z6610,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3686⟩,⟨⟨(R Z719 u80 80),(R Z5203 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1759,(R (R Z5773 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u113 Z2613 113),(R (R Z6944 u59 59) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4251 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z5237,Z787,Z787⟩,⟨(R u52 Z1824 52),(R Z5817 u103 103),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2731,Z7091,Z2731,Z2731⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4719 u63 63) u120 120) u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1135 88),(R (R Z5378 u84 84) u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2033,(R Z6126 u28 28),Z2033,Z2033⟩,⟨Z3195,(R (R Z7465 u58 58) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z414 1),(R Z5021 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5523,Z1388,Z1388⟩,⟨(R u44 Z2260 44),(R Z6408 u28 28),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3527,(R Z7844 u59 59),Z3527,Z3527⟩⟩,⟨⟨Z557,Z5136,Z557,Z557⟩,⟨Z1553,(R (R Z5692 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2459 u64 64),(R Z6716 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4433,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5266,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1857,(R (R (R Z5859 u63 63) u120 120) u127 127),Z1857,Z1857⟩,⟨Z2785,Z7253,Z2785,Z2785⟩⟩,⟨⟨(R Z269 u8 8),Z4922,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 Z1180 88),(R (R (R Z5417 u63 63) u84 84) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u72 Z2074 72),Z6204,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3319,Z7497,Z3319,Z3319⟩⟩,⟨⟨Z478,(R Z5047 u120 120),Z478,Z478⟩,⟨Z1451,(R Z5551 u103 103),Z1451,Z1451⟩,⟨(R u109 Z2319 109),(R Z6500 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3595⟩,⟨⟨(R u44 Z580 44),(R (R Z5156 u63 63) u127 127),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z5724 u63 63) u127 127),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),Z6798,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4592 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z962,(R Z5294 u120 120),Z962,Z962⟩,⟨Z1936,Z5992,Z1936,Z1936⟩,⟨(R u113 Z2921 113),(R Z7398 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z291,(R (R Z4944 u84 84) u103 103),Z291,Z291⟩,⟨(R u93 Z1281 93),Z5452,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),(R Z6314 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3376,(R Z7537 u59 59),Z3376,Z3376⟩⟩,⟨⟨Z503,(R (R Z5072 u63 63) u127 127),Z503,Z503⟩,⟨(R u93 Z1487 93),(R (R Z5586 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),Z6556,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3644⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5181,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5753 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6855 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4656,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z5339 u63 63) u84 84) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,(R Z6042 u80 80),Z1972,Z1972⟩,⟨Z3041,(R (R Z7440 u28 28) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u72 Z334 72),Z4985,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1346,(R Z5482 u103 103),Z1346,Z1346⟩,⟨(R Z2239 u108 108),(R Z6358 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3460,(R (R Z7725 u28 28) u59 59),Z3460,Z3460⟩⟩,⟨⟨Z534,Z5095,Z534,Z534⟩,⟨(R u29 Z1504 29),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),(R Z6624 u59 59),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3691⟩,⟨⟨Z724,Z5211,Z724,Z724⟩,⟨Z1763,(R Z5779 u120 120),Z1763,Z1763⟩,⟨(R u113 Z2617 113),Z6950,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4312 u63 63) u84 84) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z796,(R Z5243 u120 120),Z796,Z796⟩,⟨(R u52 Z1828 52),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2750,Z7133,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),(R Z4905 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1140,Z1140⟩,⟨Z2041,Z6136,Z2041,Z2041⟩,⟨Z3207,(R (R Z7481 u59 59) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5028 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z5533,Z1392,Z1392⟩,⟨(R u45 Z2299 45),Z6416,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3536,(R (R Z7850 u58 58) u64 64),Z3536,Z3536⟩⟩,⟨⟨Z562,Z5142,Z562,Z562⟩,⟨(R u29 Z1564 29),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6764 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4469,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z5275,Z907,Z907⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R (R Z5871 u63 63) u120 120) u127 127),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7303 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z275 72),Z4928,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u88 Z1184 88),Z5424,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z2115 109),(R Z6226 u59 59),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3335,(R Z7513 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z488,(R Z5057 u84 84),Z488,Z488⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5558 u63 63) u127 127),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2323 109),(R Z6516 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3616⟩,⟨⟨Z599,Z5163,Z599,Z599⟩,⟨(R (R (R Z1632 u24 24) u28 28) u64 64),(R Z5730 u103 103),(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R (R Z1632 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6807 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4602,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z985 u84 84),Z5301,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1943,Z6000,Z1943,Z1943⟩,⟨Z2942,(R Z7403 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z314,(R Z4958 u103 103),Z314,Z314⟩,⟨(R u93 Z1293 93),Z5457,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,(R Z6330 u80 80),Z2187,Z2187⟩,⟨Z3412,(R Z7543 u58 58),Z3412,Z3412⟩⟩,⟨⟨Z507,(R Z5078 u84 84),Z507,Z507⟩,⟨(R u93 Z1491 93),(R Z5604 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),(R Z6567 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3651⟩,⟨⟨Z682,(R Z5188 u120 120),Z682,Z682⟩,⟨Z1735,(R Z5761 u103 103),Z1735,Z1735⟩,⟨Z2575,Z6887,Z2575,Z2575⟩,Z4084⟩⟩,⟨⟨⟨Z161,(R (R Z4671 u63 63) u127 127),Z161,Z161⟩,⟨Z1101,(R Z5353 u84 84),Z1101,Z1101⟩,⟨Z1976,Z6068,Z1976,Z1976⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7444 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z5004 u103 103),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1353,Z5492,Z1353,Z1353⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6367,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3470,Z7733,Z3470,Z3470⟩⟩,⟨⟨Z541,(R (R Z5101 u63 63) u127 127),Z541,Z541⟩,⟨(R u29 Z1508 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R Z6678 u58 58),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3729⟩,⟨⟨Z747,(R Z5218 u120 120),Z747,Z747⟩,⟨Z1789,(R Z5789 u103 103),Z1789,Z1789⟩,⟨(R u60 (R u52 Z2645 52) 60),Z7039,(R u60 (R u52 Z2645 52) 60),(R u60 (R u52 Z2645 52) 60)⟩,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4187 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z773 u80 80),Z5226,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1815,Z5800,Z1815,Z1815⟩,⟨(R u49 Z2682 49),(R (R Z7080 u59 59) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z4692 u63 63) u127 127),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1120,(R Z5371 u84 84),Z1120,Z1120⟩,⟨Z1987,Z6088,Z1987,Z1987⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7452 u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5011 u63 63) u127 127),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1358,(R (R Z5502 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6372,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3495,(R Z7789 u59 59),Z3495,Z3495⟩⟩,⟨⟨Z546,Z5109,Z546,Z546⟩,⟨(R u93 Z1530 93),Z5661,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),(R Z6684 u59 59),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3750⟩⟩,⟨⟨⟨Z35,(R Z4355 u120 120),Z35,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z5258,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u52 Z1834 52),Z5841,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2777,(R Z7188 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z247,Z4911,Z247,Z247⟩,⟨Z1167,(R (R Z5399 u84 84) u120 120),Z1167,Z1167⟩,⟨(R Z2052 u8 8),(R Z6168 u64 64),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z7487 u58 58) u64 64) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z459,(R (R (R Z5035 u63 63) u103 103) u127 127),Z459,Z459⟩,⟨Z1406,Z5540,Z1406,Z1406⟩,⟨(R u45 Z2312 45),(R Z6440 u58 58),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3564⟩,⟨⟨Z567,Z5148,Z567,Z567⟩,⟨(R u93 Z1582 93),(R Z5713 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),(R Z6783 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4552 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z932 u84 84),(R (R Z5284 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1906 109),Z5966,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7310,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4933 u120 120),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u88 Z1229 88),Z5436,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2145,(R Z6286 u59 59),Z2145,Z2145⟩,⟨Z3353,Z7523,Z3353,Z3353⟩⟩,⟨⟨Z496,Z5064,Z496,Z496⟩,⟨(R u29 Z1474 29),Z5570,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R (R Z6532 u28 28) u64 64),Z2329,Z2329⟩,Z3632⟩,⟨⟨(R Z615 u108 108),(R Z5170 u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1655 u80 80),(R (R Z5737 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 (R u49 Z2525 49) 52),(R Z6834 u28 28),(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4625 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u52 Z999 52),(R (R Z5312 u63 63) u127 127),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1960,(R Z6020 u58 58),Z1960,Z1960⟩,⟨Z2990,(R (R Z7412 u28 28) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4965 u63 63) u127 127),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1330 u28 28) u58 58),Z5466,(R (R Z1330 u28 28) u58 58),(R (R Z1330 u28 28) u58 58)⟩,⟨Z2230,(R (R Z6341 u59 59) u80 80),Z2230,Z2230⟩,⟨Z3424,(R Z7562 u59 59),Z3424,Z3424⟩⟩,⟨⟨Z512,(R (R Z5084 u84 84) u120 120),Z512,Z512⟩,⟨(R u93 Z1496 93),(R Z5617 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),(R Z6592 u58 58),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3680⟩,⟨⟨Z695,(R Z5198 u84 84),Z695,Z695⟩,⟨Z1753,(R (R (R Z5767 u63 63) u103 103) u127 127),Z1753,Z1753⟩,⟨(R u49 Z2588 49),(R Z6938 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4210,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z781,Z5233,Z781,Z781⟩,⟨(R u52 Z1821 52),(R Z5812 u120 120),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2719 113),Z7085,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4708 u63 63) u127 127),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u88 Z1132 88),(R Z5375 u84 84),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2001,Z6114,Z2001,Z2001⟩,⟨(R (R Z3180 u58 58) u64 64),(R (R Z7460 u64 64) u80 80),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5016,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1377,Z5512,Z1377,Z1377⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z6394 u59 59),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3505,(R Z7811 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z551,(R (R Z5126 u63 63) u127 127),Z551,Z551⟩,⟨(R u93 Z1534 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2444,(R (R Z6704 u58 58) u59 59),Z2444,Z2444⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4368 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5262,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1845,(R (R Z5852 u63 63) u127 127),Z1845,Z1845⟩,⟨(R Z2782 u120 120),(R Z7204 u28 28),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z264,(R Z4917 u120 120),Z264,Z264⟩,⟨(R u88 Z1177 88),(R (R (R Z5411 u63 63) u84 84) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2067,(R Z6192 u28 28),Z2067,Z2067⟩,⟨(R (R Z3316 u120 120) u124 124),Z7492,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z472,(R Z5043 u120 120),Z472,Z472⟩,⟨Z1412,Z5545,Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R Z6494 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3575⟩,⟨⟨(R u44 Z574 44),Z5152,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1604 u127 127),Z5719,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2509 113),(R (R Z6791 u59 59) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4588 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z941,(R Z5290 u103 103),Z941,Z941⟩,⟨Z1925,(R Z5986 u28 28),Z1925,Z1925⟩,⟨(R u52 Z2852 52),(R Z7349 u28 28),(R u52 Z2852 52),(R u52 Z2852 52)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4941 u84 84),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z5443,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z2171,(R (R Z6306 u28 28) u80 80),Z2171,Z2171⟩,⟨Z3372,Z7534,Z3372,Z3372⟩⟩,⟨⟨Z500,Z5068,Z500,Z500⟩,⟨(R u93 Z1484 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z6540,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3639⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5176,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5748 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z6844,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1966,(R Z6028 u64 64),Z1966,Z1966⟩,⟨(R Z2995 u124 124),(R (R Z7435 u28 28) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4975 u120 120),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1337,Z5479,Z1337,Z1337⟩,⟨(R Z2236 u108 108),(R (R Z6346 u64 64) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3454,(R Z7625 u59 59),Z3454,Z3454⟩⟩,⟨⟨Z528,Z5091,Z528,Z528⟩,⟨(R u29 Z1501 29),(R Z5625 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),Z6612,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3688⟩,⟨⟨(R Z720 u80 80),(R (R Z5204 u84 84) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1760,(R Z5775 u120 120),Z1760,Z1760⟩,⟨(R u113 Z2614 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4252 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z789,Z5238,Z789,Z789⟩,⟨Z1825,(R (R Z5819 u103 103) u120 120),Z1825,Z1825⟩,⟨Z2734,(R Z7092 u58 58),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4731 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1136 88),(R (R (R Z5381 u63 63) u84 84) u127 127),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2035,Z6130,Z2035,Z2035⟩,⟨Z3197,(R (R Z7466 u59 59) u80 80),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z415 1),Z5023,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z5526,Z1389,Z1389⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6410,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3528,(R (R Z7846 u58 58) u59 59),Z3528,Z3528⟩⟩,⟨⟨Z559,Z5139,Z559,Z559⟩,⟨(R u29 Z1554 29),Z5696,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2469,Z6748,Z2469,Z2469⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4443,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,(R (R Z5267 u63 63) u127 127),Z883,Z883⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z5862 u63 63) u127 127),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2786 u120 120),(R Z7285 u59 59),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4924,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 Z1181 88),Z5420,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6214,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3320,(R Z7499 u59 59),Z3320,Z3320⟩⟩,⟨⟨Z481,(R Z5052 u120 120),Z481,Z481⟩,⟨(R (R Z1461 u84 84) u124 124),Z5552,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),(R Z6502 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3613⟩,⟨⟨(R u44 Z583 44),(R Z5157 u103 103),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5725 u103 103),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u113 Z2513 113),Z6801,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4595,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z979,Z5296,Z979,Z979⟩,⟨Z1937,Z5994,Z1937,Z1937⟩,⟨(R u113 Z2927 113),(R (R Z7400 u28 28) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z293,(R (R Z4948 u84 84) u120 120),Z293,Z293⟩,⟨(R u93 Z1286 93),Z5454,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),(R Z6316 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3380,(R Z7538 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z504,(R Z5073 u84 84),Z504,Z504⟩,⟨(R u93 Z1488 93),Z5599,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),(R Z6560 u58 58),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3645⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5182 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5756,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z6859,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4657 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),(R Z5345 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1973,Z6046,Z1973,Z1973⟩,⟨Z3045,(R (R (R Z7441 u28 28) u58 58) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z340,(R (R Z4990 u63 63) u127 127),Z340,Z340⟩,⟨Z1347,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1347,Z1347⟩,⟨(R Z2240 u108 108),Z6362,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3462,(R (R Z7729 u28 28) u64 64),Z3462,Z3462⟩⟩,⟨⟨Z536,Z5096,Z536,Z536⟩,⟨(R u29 Z1505 29),(R Z5634 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),(R Z6628 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3696⟩,⟨⟨Z729,Z5213,Z729,Z729⟩,⟨Z1765,(R Z5784 u120 120),Z1765,Z1765⟩,⟨(R Z2626 u116 116),(R Z6957 u59 59),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4327,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z798 u8 8),Z5245,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u52 Z1830 52),(R (R Z5833 u103 103) u120 120),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2754,Z7148,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z227 65),Z4906,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,(R (R Z5390 u84 84) u103 103),Z1146,Z1146⟩,⟨Z2042,Z6138,Z2042,Z2042⟩,⟨Z3208,(R (R Z7482 u64 64) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z441 65),(R Z5029 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,(R Z5534 u103 103),Z1393,Z1393⟩,⟨(R u45 Z2303 45),Z6418,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3538,(R (R Z7851 u59 59) u64 64),Z3538,Z3538⟩⟩,⟨⟨Z563,Z5143,Z563,Z563⟩,⟨(R u29 Z1565 29),Z5708,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2485 u80 80),Z6775,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4519,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R (R Z5276 u63 63) u127 127),Z908,Z908⟩,⟨(R (R Z1869 u108 108) u116 116),Z5935,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7305 u59 59) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4929 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1186,Z5425,Z1186,Z1186⟩,⟨(R u109 Z2116 109),(R Z6231 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3337,(R Z7514 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z489,Z5058,Z489,Z489⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5562 u103 103) u120 120),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),(R Z6518 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3617⟩,⟨⟨Z605,(R (R Z5164 u63 63) u127 127),Z605,Z605⟩,⟨(R u88 Z1637 88),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2517 113),Z6813,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4604,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z986 u84 84),(R (R Z5302 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1945,Z6010,Z1945,Z1945⟩,⟨Z2978,(R Z7407 u80 80),Z2978,Z2978⟩⟩,⟨⟨Z315,Z4959,Z315,Z315⟩,⟨Z1304,Z5458,Z1304,Z1304⟩,⟨(R Z2188 u108 108),(R Z6332 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3413,(R Z7544 u59 59),Z3413,Z3413⟩⟩,⟨⟨Z508,(R Z5079 u84 84),Z508,Z508⟩,⟨(R u93 Z1492 93),Z5606,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),Z6572,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3671⟩,⟨⟨Z688,(R (R (R Z5189 u63 63) u120 120) u127 127),Z688,Z688⟩,⟨Z1736,(R Z5762 u103 103),Z1736,Z1736⟩,⟨(R u52 (R u49 Z2576 49) 52),Z6903,(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩,Z4087⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4672 u63 63) u127 127),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1112,(R Z5364 u84 84),Z1112,Z1112⟩,⟨Z1981,Z6070,Z1981,Z1981⟩,⟨(R Z3049 u124 124),(R Z7445 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u72 Z383 72),Z5005,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1354,(R (R Z5493 u63 63) u127 127),Z1354,Z1354⟩,⟨(R u44 Z2247 44),Z6368,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3471,Z7737,Z3471,Z3471⟩⟩,⟨⟨Z542,Z5104,Z542,Z542⟩,⟨(R u29 Z1509 29),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2397 45),(R Z6680 u58 58),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3733⟩,⟨⟨Z748,Z5220,Z748,Z748⟩,⟨Z1800,(R (R Z5792 u103 103) u120 120),Z1800,Z1800⟩,⟨(R u60 (R u52 Z2646 52) 60),Z7054,(R u60 (R u52 Z2646 52) 60),(R u60 (R u52 Z2646 52) 60)⟩,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4188 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z774 u80 80),(R Z5227 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1817 u103 103),(R (R Z5801 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z172 72),(R Z4694 u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u88 Z1122 88),(R (R (R Z5372 u63 63) u84 84) u127 127),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1996,(R Z6092 u58 58),Z1996,Z1996⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7453 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u72 Z392 72),(R Z5013 u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1359,(R Z5504 u120 120),Z1359,Z1359⟩,⟨(R u44 Z2253 44),Z6382,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3498,(R Z7792 u59 59),Z3498,Z3498⟩⟩,⟨⟨Z547,(R Z5111 u120 120),Z547,Z547⟩,⟨(R u93 Z1531 93),(R Z5664 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R Z6688 u64 64),Z2435,Z2435⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4356 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5259,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u52 (R u44 Z1835 44) 52),(R (R Z5842 u63 63) u127 127),(R u52 (R u44 Z1835 44) 52),(R u52 (R u44 Z1835 44) 52)⟩,⟨Z2778,(R (R Z7191 u28 28) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z255,(R Z4913 u103 103),Z255,Z255⟩,⟨(R Z1169 u24 24),(R (R (R Z5402 u63 63) u84 84) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2053 u8 8),Z6178,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7488 u59 59) u64 64) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z465,Z5036,Z465,Z465⟩,⟨Z1407,(R (R Z5541 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R Z6442 u59 59),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3566⟩,⟨⟨(R u44 Z569 44),(R Z5149 u103 103),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1590 93),(R (R Z5716 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R Z6784 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4557 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z933 u84 84),(R Z5285 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1917 109),(R Z5970 u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u52 Z2841 52),Z7311,(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨(R u72 Z285 72),Z4935,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5437,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u44 Z2151 44),(R Z6292 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3355,(R Z7528 u58 58),Z3355,Z3355⟩⟩,⟨⟨Z497,(R Z5065 u103 103),Z497,Z497⟩,⟨(R u29 Z1476 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2330 45),Z6534,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3633⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z5171 u63 63) u103 103) u127 127),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5739 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u52 (R u49 Z2526 49) 52),Z6839,(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4628 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u52 Z1005 52),(R Z5318 u84 84),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1961,(R Z6022 u59 59),Z1961,Z1961⟩,⟨Z2991,(R Z7418 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R Z323 u8 8),Z4966,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1333 u28 28) u58 58),Z5471,(R (R Z1333 u28 28) u58 58),(R (R Z1333 u28 28) u58 58)⟩,⟨Z2232,(R (R Z6342 u59 59) u80 80),Z2232,Z2232⟩,⟨Z3427,(R Z7580 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z519,(R (R (R Z5087 u63 63) u84 84) u127 127),Z519,Z519⟩,⟨(R u93 Z1498 93),Z5618,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),(R Z6596 u59 59),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3682⟩,⟨⟨Z715,(R Z5199 u84 84),Z715,Z715⟩,⟨Z1756,(R Z5770 u120 120),Z1756,Z1756⟩,⟨(R u49 Z2591 49),(R Z6941 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4222 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z783,(R (R Z5234 u63 63) u127 127),Z783,Z783⟩,⟨Z1822,(R (R (R Z5813 u63 63) u120 120) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2720 113),Z7086,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z182,(R (R (R Z4717 u63 63) u120 120) u127 127),Z182,Z182⟩,⟨(R u88 Z1133 88),(R Z5376 u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,⟨(R (R Z3181 u58 58) u64 64),(R Z7463 u80 80),(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨Z406,(R Z5017 u120 120),Z406,Z406⟩,⟨(R (R Z1382 u28 28) u59 59),(R (R Z5520 u63 63) u127 127),(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z6400 u64 64),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3506,(R Z7813 u59 59),Z3506,Z3506⟩⟩,⟨⟨Z555,Z5127,Z555,Z555⟩,⟨(R u93 Z1535 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u44 Z2446 44),(R (R Z6708 u58 58) u64 64),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4385,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5263,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1848,(R (R Z5856 u63 63) u127 127),Z1848,Z1848⟩,⟨(R Z2783 u120 120),Z7206,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z267,(R (R Z4920 u63 63) u127 127),Z267,Z267⟩,⟨(R u88 Z1178 88),(R (R Z5413 u84 84) u120 120),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u72 Z2069 72),Z6194,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3317,Z7493,Z3317,Z3317⟩⟩,⟨⟨Z475,Z5045,Z475,Z475⟩,⟨Z1442,(R Z5547 u120 120),Z1442,Z1442⟩,⟨(R u109 Z2317 109),(R Z6496 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3589⟩,⟨⟨Z576,(R Z5153 u120 120),Z576,Z576⟩,⟨Z1606,(R Z5721 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3833⟩⟩,⟨⟨⟨Z87,(R Z4589 u103 103),Z87,Z87⟩,⟨Z959,(R (R (R Z5291 u63 63) u103 103) u127 127),Z959,Z959⟩,⟨Z1931,(R Z5988 u28 28),Z1931,Z1931⟩,⟨(R (R Z2864 u24 24) u64 64),Z7358,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4942 u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1254,Z5448,Z1254,Z1254⟩,⟨Z2179,(R Z6310 u80 80),Z2179,Z2179⟩,⟨Z3373,Z7535,Z3373,Z3373⟩⟩,⟨⟨Z501,(R Z5069 u120 120),Z501,Z501⟩,⟨(R u93 Z1485 93),(R Z5582 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),Z6550,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3641⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5177 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6848,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4058 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4651,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),(R Z5330 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,Z6032,Z1969,Z1969⟩,⟨(R Z2996 u124 124),(R (R Z7436 u28 28) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u72 Z331 72),Z4977,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1341,(R (R Z5480 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2237 u108 108),(R (R Z6348 u64 64) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3455,(R Z7693 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z531,Z5093,Z531,Z531⟩,⟨(R u29 Z1502 29),(R (R Z5628 u103 103) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2381,Z6616,Z2381,Z2381⟩,Z3689⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5207 u63 63) u84 84) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1761,Z5777,Z1761,Z1761⟩,⟨(R u113 Z2615 113),Z6946,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4280 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z790,(R Z5239 u103 103),Z790,Z790⟩,⟨(R u52 (R u44 Z1826 44) 52),(R Z5821 u103 103),(R u52 (R u44 Z1826 44) 52),(R u52 (R u44 Z1826 44) 52)⟩,⟨Z2748,(R Z7093 u59 59),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4732 u63 63) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1137 88),(R Z5385 u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2036,Z6132,Z2036,Z2036⟩,⟨Z3198,(R (R Z7467 u64 64) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z420 1),(R Z5025 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1390,(R (R Z5531 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u44 Z2264 44),Z6412,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3531,(R (R Z7847 u58 58) u64 64),Z3531,Z3531⟩⟩,⟨⟨Z560,(R Z5140 u103 103),Z560,Z560⟩,⟨(R u29 Z1555 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2475,(R Z6749 u80 80),Z2475,Z2475⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4465 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,(R Z5269 u103 103),Z894,Z894⟩,⟨(R Z1866 u108 108),(R (R (R Z5865 u63 63) u120 120) u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2790,(R Z7293 u80 80),Z2790,Z2790⟩⟩,⟨⟨(R Z271 u8 8),Z4926,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u88 Z1182 88),Z5421,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u45 Z2084 45),Z6216,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3321,(R Z7500 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z483,(R (R (R Z5053 u63 63) u120 120) u127 127),Z483,Z483⟩,⟨(R Z1462 u124 124),(R Z5555 u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2321 109),(R Z6504 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3614⟩,⟨⟨Z593,Z5159,Z593,Z593⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5726 u103 103),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z6802,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z983 u84 84),(R (R Z5297 u63 63) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1940,Z5996,Z1940,Z1940⟩,⟨(R u113 Z2928 113),(R Z7401 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z298,(R (R (R Z4951 u63 63) u84 84) u127 127),Z298,Z298⟩,⟨(R u93 Z1287 93),Z5455,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),(R Z6318 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3382,Z7541,Z3382,Z3382⟩⟩,⟨⟨Z505,(R Z5075 u84 84),Z505,Z505⟩,⟨(R u93 Z1489 93),(R Z5600 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R Z6562 u59 59),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3647⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5183 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,(R Z5757 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z6876 u59 59),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4659 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1091,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1091,Z1091⟩,⟨Z1974,Z6052,Z1974,Z1974⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7442 u28 28) u59 59) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z343,Z4992,Z343,Z343⟩,⟨Z1348,Z5488,Z1348,Z1348⟩,⟨Z2241,Z6365,Z2241,Z2241⟩,⟨Z3464,(R (R (R Z7730 u28 28) u58 58) u59 59),Z3464,Z3464⟩⟩,⟨⟨Z538,(R Z5098 u120 120),Z538,Z538⟩,⟨(R u29 Z1506 29),(R (R Z5637 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),Z6674,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3707⟩,⟨⟨Z732,Z5215,Z732,Z732⟩,⟨Z1770,(R (R (R Z5785 u63 63) u120 120) u127 127),Z1770,Z1770⟩,⟨(R u60 (R u52 Z2637 52) 60),(R Z7029 u59 59),(R u60 (R u52 Z2637 52) 60),(R u60 (R u52 Z2637 52) 60)⟩,Z4155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4336,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z799 u8 8),(R (R Z5246 u63 63) u127 127),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1831,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z1831,Z1831⟩,⟨Z2757,(R Z7165 u59 59),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z4907,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,(R (R Z5391 u84 84) u103 103),Z1148,Z1148⟩,⟨Z2044,Z6150,Z2044,Z2044⟩,⟨Z3209,(R (R Z7484 u59 59) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z446 65),(R Z5030 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z5535,Z1394,Z1394⟩,⟨(R u45 Z2305 45),Z6420,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3542⟩,⟨⟨Z564,(R Z5144 u120 120),Z564,Z564⟩,⟨(R u29 Z1567 29),(R Z5709 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6779 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4527,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R Z5277 u103 103),Z926,Z926⟩,⟨(R (R Z1870 u108 108) u116 116),Z5954,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7306 u64 64) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z277 72),Z4930,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1191,(R (R Z5430 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u109 Z2122 109),Z6238,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3339,(R Z7517 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z491,Z5059,Z491,Z491⟩,⟨(R u29 Z1468 29),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),(R Z6520 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3618⟩,⟨⟨(R Z612 u80 80),(R Z5165 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u88 Z1643 88),Z5732,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2518 113),Z6814,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4608 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z988,(R Z5303 u120 120),Z988,Z988⟩,⟨Z1946,Z6014,Z1946,Z1946⟩,⟨Z2979,(R (R Z7408 u58 58) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z317,Z4960,Z317,Z317⟩,⟨Z1307,(R Z5460 u120 120),Z1307,Z1307⟩,⟨Z2189,(R Z6334 u80 80),Z2189,Z2189⟩,⟨Z3415,(R Z7545 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z509,(R (R Z5080 u84 84) u103 103),Z509,Z509⟩,⟨(R u93 Z1493 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z6582,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3675⟩,⟨⟨Z689,(R (R Z5192 u63 63) u127 127),Z689,Z689⟩,⟨Z1749,(R Z5763 u103 103),Z1749,Z1749⟩,⟨(R u52 (R u49 Z2578 49) 52),Z6918,(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩,Z4088⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4685,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1114,(R Z5366 u84 84),Z1114,Z1114⟩,⟨Z1983,Z6072,Z1983,Z1983⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7448 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5006,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1355,(R Z5495 u120 120),Z1355,Z1355⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6369,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3472,Z7744,Z3472,Z3472⟩⟩,⟨⟨Z543,Z5106,Z543,Z543⟩,⟨(R u29 Z1510 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2407 u63 63),(R Z6681 u59 59),(R Z2407 u63 63),(R Z2407 u63 63)⟩,Z3735⟩,⟨⟨Z750,(R (R Z5221 u63 63) u127 127),Z750,Z750⟩,⟨(R Z1812 u103 103),(R Z5794 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u52 Z2647 52),(R Z7068 u80 80),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4190 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z778,Z5228,Z778,Z778⟩,⟨Z1818,(R Z5803 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2713 113),Z7082,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4696 u120 120),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u88 Z1124 88),(R Z5373 u84 84),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1998,(R Z6096 u59 59),Z1998,Z1998⟩,⟨Z3158,(R Z7456 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5014,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1360,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1360,Z1360⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6386,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3500,Z7808,Z3500,Z3500⟩⟩,⟨⟨Z548,(R (R Z5114 u63 63) u127 127),Z548,Z548⟩,⟨(R u93 Z1532 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u44 Z2440 44),(R Z6692 u58 58),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4361,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5260 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u52 Z1837 52),(R Z5848 u120 120),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2780,(R Z7197 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z256,Z4915,Z256,Z256⟩,⟨(R Z1172 u24 24),(R (R (R Z5407 u63 63) u84 84) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2055 u8 8),Z6182,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7490 u28 28),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z469,(R (R Z5041 u63 63) u127 127),Z469,Z469⟩,⟨Z1408,Z5542,Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R Z6444 u59 59),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3572⟩,⟨⟨Z570,Z5150,Z570,Z570⟩,⟨(R u93 Z1591 93),(R Z5717 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),(R Z6788 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z934,(R Z5286 u103 103),Z934,Z934⟩,⟨(R Z1920 u103 103),Z5974,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2843,Z7312,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4936 u63 63) u127 127),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5441,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R Z2161 u58 58),(R Z6294 u80 80),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3357,(R Z7529 u59 59),Z3357,Z3357⟩⟩,⟨⟨Z498,Z5066,Z498,Z498⟩,⟨(R u29 Z1477 29),Z5575,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z6536,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3635⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5172,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5741,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6840,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4632 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1010 u24 24) u28 28),(R (R Z5323 u84 84) u120 120),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1962,(R Z6024 u59 59),Z1962,Z1962⟩,⟨(R Z2993 u124 124),(R (R Z7421 u59 59) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z325 u8 8),Z4969,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1335,(R (R Z5472 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2233,(R (R Z6343 u59 59) u80 80),Z2233,Z2233⟩,⟨Z3451,(R Z7583 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z522,Z5088,Z522,Z522⟩,⟨(R u93 Z1499 93),(R Z5621 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),(R Z6600 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3684⟩,⟨⟨(R Z718 u80 80),(R Z5201 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1758,Z5772,Z1758,Z1758⟩,⟨(R u113 Z2612 113),(R Z6942 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z4108 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4224 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z784,Z5236,Z784,Z784⟩,⟨(R u44 Z1823 44),(R (R Z5816 u63 63) u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2726 113),Z7087,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z185 72),(R (R (R Z4718 u63 63) u120 120) u127 127),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u88 Z1134 88),(R Z5377 u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2032,Z6120,Z2032,Z2032⟩,⟨(R Z3182 u64 64),(R Z7464 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5020 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1383 u28 28) u59 59),Z5522,(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z6406 u28 28),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3512,(R Z7814 u64 64),Z3512,Z3512⟩⟩,⟨⟨Z556,Z5132,Z556,Z556⟩,⟨(R u93 Z1536 93),Z5687,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u44 Z2453 44),(R (R Z6712 u59 59) u64 64),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4405 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5264 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1851,(R Z5858 u120 120),Z1851,Z1851⟩,⟨(R Z2784 u120 120),Z7207,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4921 u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u88 Z1179 88),(R (R (R (R Z5414 u63 63) u84 84) u120 120) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u72 Z2071 72),Z6202,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3318,Z7496,Z3318,Z3318⟩⟩,⟨⟨Z476,(R (R Z5046 u63 63) u127 127),Z476,Z476⟩,⟨Z1445,(R (R Z5550 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u109 Z2318 109),(R Z6498 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3591⟩,⟨⟨(R u44 Z578 44),Z5155,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5723,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2511 113),(R Z6795 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3854⟩⟩,⟨⟨⟨Z88,(R Z4590 u103 103),Z88,Z88⟩,⟨Z960,Z5292,Z960,Z960⟩,⟨Z1935,Z5990,Z1935,Z1935⟩,⟨(R (R Z2916 u58 58) u59 59),(R Z7390 u59 59),(R (R Z2916 u58 58) u59 59),(R (R Z2916 u58 58) u59 59)⟩⟩,⟨⟨Z290,(R Z4943 u84 84),Z290,Z290⟩,⟨(R u29 Z1255 29),(R Z5450 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,(R Z6312 u80 80),Z2182,Z2182⟩,⟨Z3375,(R Z7536 u58 58),Z3375,Z3375⟩⟩,⟨⟨Z502,Z5071,Z502,Z502⟩,⟨(R u93 Z1486 93),(R (R (R Z5583 u63 63) u120 120) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),Z6552,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3642⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5179 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5752 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6851,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4652,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),(R Z5335 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,Z6036,Z1971,Z1971⟩,⟨(R Z2998 u124 124),(R (R Z7439 u28 28) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4978 u63 63) u127 127),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1344,(R Z5481 u103 103),Z1344,Z1344⟩,⟨(R Z2238 u108 108),Z6350,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3456,(R (R Z7711 u28 28) u64 64),Z3456,Z3456⟩⟩,⟨⟨Z533,(R Z5094 u103 103),Z533,Z533⟩,⟨(R u29 Z1503 29),(R Z5630 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R Z6620 u58 58),Z2382,Z2382⟩,Z3690⟩,⟨⟨Z722,Z5209,Z722,Z722⟩,⟨Z1762,(R (R Z5778 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u113 Z2616 113),(R Z6948 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4126 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4310 u63 63) u84 84) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z793,Z5240,Z793,Z793⟩,⟨(R u44 Z1827 44),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2749,(R Z7094 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z221 65),Z4904,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1138,(R Z5388 u84 84),Z1138,Z1138⟩,⟨Z2038,Z6134,Z2038,Z2038⟩,⟨Z3199,(R Z7479 u80 80),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z434 65),Z5027,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,Z5532,Z1391,Z1391⟩,⟨(R u45 Z2297 45),Z6414,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3534,(R (R Z7848 u59 59) u64 64),Z3534,Z3534⟩⟩,⟨⟨Z561,Z5141,Z561,Z561⟩,⟨(R u29 Z1556 29),(R Z5703 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6753 u28 28),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4467 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,(R Z5273 u120 120),Z906,Z906⟩,⟨(R Z1867 u116 116),(R (R Z5868 u63 63) u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2797,(R (R Z7296 u28 28) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R Z273 u8 8),Z4927,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u88 Z1183 88),Z5422,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z2110 109),(R Z6224 u58 58),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3323,(R Z7512 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z486,(R (R Z5056 u63 63) u127 127),Z486,Z486⟩,⟨(R (R Z1463 u84 84) u124 124),Z5557,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),(R Z6514 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3615⟩,⟨⟨Z594,(R Z5161 u120 120),Z594,Z594⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R Z5728 u103 103) u120 120),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6805 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4599,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z984 u84 84),(R Z5299 u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1942,Z5998,Z1942,Z1942⟩,⟨(R u113 Z2933 113),(R Z7402 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,Z4957,Z300,Z300⟩,⟨(R u93 Z1292 93),(R Z5456 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2186 u108 108),(R Z6319 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3385,Z7542,Z3385,Z3385⟩⟩,⟨⟨Z506,(R Z5077 u84 84),Z506,Z506⟩,⟨(R u93 Z1490 93),Z5601,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),(R Z6564 u59 59),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3649⟩,⟨⟨Z671,(R (R Z5186 u63 63) u127 127),Z671,Z671⟩,⟨Z1723,(R (R Z5760 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2558 113),(R Z6880 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4083⟩⟩,⟨⟨⟨Z141,(R Z4660 u120 120),Z141,Z141⟩,⟨Z1095,(R Z5352 u84 84),Z1095,Z1095⟩,⟨Z1975,Z6064,Z1975,Z1975⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7443 u28 28) u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5001 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1349,(R Z5490 u120 120),Z1349,Z1349⟩,⟨(R u44 Z2243 44),Z6366,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3465,(R (R (R Z7731 u28 28) u58 58) u64 64),Z3465,Z3465⟩⟩,⟨⟨Z539,Z5100,Z539,Z539⟩,⟨(R u29 Z1507 29),(R (R Z5642 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2393 45),Z6676,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3710⟩,⟨⟨Z743,Z5216,Z743,Z743⟩,⟨Z1788,(R (R Z5788 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u60 (R u52 Z2639 52) 60),(R Z7033 u64 64),(R u60 (R u52 Z2639 52) 60),(R u60 (R u52 Z2639 52) 60)⟩,(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4338 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z802 u8 8),Z5251,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u52 (R u44 Z1832 44) 52),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u52 (R u44 Z1832 44) 52),(R u52 (R u44 Z1832 44) 52)⟩,⟨Z2769,(R Z7169 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),Z4908,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,(R (R Z5392 u84 84) u103 103),Z1160,Z1160⟩,⟨Z2047,Z6154,Z2047,Z2047⟩,⟨Z3306,(R (R Z7485 u64 64) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u65 Z447 65),(R Z5031 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5536,Z1395,Z1395⟩,⟨(R u45 Z2309 45),Z6430,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3543⟩,⟨⟨Z565,Z5146,Z565,Z565⟩,⟨(R u93 Z1580 93),Z5710,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6780 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4529,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z930 u84 84),(R Z5281 u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u45 Z1873 45),Z5958,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7307,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z281,Z4931,Z281,Z281⟩,⟨Z1193,Z5432,Z1193,Z1193⟩,⟨Z2136,Z6242,Z2136,Z2136⟩,⟨Z3351,(R (R Z7520 u28 28) u59 59),Z3351,Z3351⟩⟩,⟨⟨Z492,Z5062,Z492,Z492⟩,⟨(R u29 Z1470 29),Z5566,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R (R Z6524 u28 28) u58 58),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3619⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5166 u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1645,(R Z5734 u120 120),Z1645,Z1645⟩,⟨(R u113 Z2521 113),(R Z6817 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4619 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z992,(R Z5308 u120 120),Z992,Z992⟩,⟨Z1948,Z6016,Z1948,Z1948⟩,⟨Z2982,(R (R Z7409 u59 59) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z320,(R Z4962 u120 120),Z320,Z320⟩,⟨Z1315,Z5462,Z1315,Z1315⟩,⟨(R u44 Z2198 44),(R Z6336 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3417,(R Z7558 u58 58),Z3417,Z3417⟩⟩,⟨⟨Z510,(R Z5081 u84 84),Z510,Z510⟩,⟨(R u93 Z1494 93),Z5610,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6584,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3677⟩,⟨⟨Z692,(R Z5193 u84 84),Z692,Z692⟩,⟨Z1750,(R (R Z5764 u103 103) u120 120),Z1750,Z1750⟩,⟨(R u52 (R u49 Z2579 49) 52),(R Z6932 u80 80),(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩,(R Z4092 u103 103)⟩⟩,⟨⟨⟨Z165,Z4688,Z165,Z165⟩,⟨(R Z1117 u24 24),(R Z5368 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1984,Z6082,Z1984,Z1984⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7449 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u72 Z386 72),Z5007,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1356,Z5497,Z1356,Z1356⟩,⟨(R u44 Z2249 44),Z6370,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3488,(R Z7760 u58 58),Z3488,Z3488⟩⟩,⟨⟨Z544,(R Z5107 u103 103),Z544,Z544⟩,⟨(R u93 Z1527 93),(R Z5655 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R Z6682 u59 59),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3738⟩,⟨⟨(R Z771 u80 80),Z5222,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1813 u103 103),(R (R (R Z5795 u63 63) u103 103) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u60 (R u52 Z2648 52) 60),(R (R Z7071 u28 28) u80 80),(R u60 (R u52 Z2648 52) 60),(R u60 (R u52 Z2648 52) 60)⟩,Z4168⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24431 ok24431)
