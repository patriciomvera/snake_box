import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s31480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 828752497295687716) (lf 57349)) (node (lf 11611234443) (lf 17046986878) (lf 11611234443) (lf 11611234443)) (node (lf 7181295691) (lf 900814488306450476) (lf 7181295691) (lf 7181295691)) (node (lf 15503777959) (lf 9372081028500401651824) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490069641) (lf 3219847) (lf 15838576720) (lf 13490069641)) (node (lf 64325255864341) (lf 13422952520) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 11677581358) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946257) (lf 2056272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161207443) (lf 810734798842003486) (lf 1098987168514834502) (lf 14161207443)) (node (lf 94905178124558540946620442) (lf 819740898383806492) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 9371909859828724056118) (lf 778323) (lf 778323)) (node (lf 2056427) (lf 107761266884616) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 116553870237760) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 8264925058224903012382) (lf 46734412161093) (lf 46734412161093)) (node (lf 8657838173) (lf 9371954905720602493000) (lf 8657838173) (lf 8657838173)) (node (lf 3326217) (lf 891790796914212878) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3457359) (lf 9003056033251550101540) (lf 1089541)) (node (lf 130303739125925) (lf 819742003264143390) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 9298077842039919706156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 882783600545136654) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743115) (lf 107212853870620) (lf 135255768875116) (lf 95117487743115)) (node (lf 134702859460773) (lf 1008923973939626070) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400518164) (lf 819754092523339828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753663541480) (lf 17181925504) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10537312389) (lf 1080950779504255006) (lf 140746079010896) (lf 10537312389)) (node (lf 9224227824150015983770) (lf 1134992876326354972) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 1008918473160097856) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 891787498379329544) (lf 2089087) (lf 2089087))) (node (node (lf 855771350710796430) (lf 13423108168) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 1008893184392560670) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 123158993305676) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 140747421515796) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3178841) (lf 7305793449980110340134) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 1135001673762045996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062970472097415308) (lf 138550008840236) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091565) (lf 10403102742) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7527046280383705464964) (lf 131951059927107) (lf 9002902921859335503928) (lf 7527046280383705464964)) (node (lf 93696104703966975552176150) (lf 86871887822876) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254295) (lf 9371864822732938641460) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 1107994370387132486) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256777044239291965446) (lf 1008900885470511148) (lf 1153051255569743960) (lf 10256777044239291965446)) (node (lf 16980091053) (lf 10469621788) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1144030862041055296) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 90169349013516) (lf 2105473) (lf 2105473))) (node (node (lf 1351717) (lf 116553870327875) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 10603839518) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 1144031961552699470) (lf 7047258149) (lf 7047258149)) (node (lf 3408175) (lf 108861718052886) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 140749837434936) (lf 11208302727)) (node (lf 3691405331) (lf 918834389206007862) (lf 3691405331) (lf 3691405331)) (node (lf 62127843434573) (lf 1008901980485582894) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438094895) (lf 1130512369261789222) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 711647915559436422) (lf 954848888547205148) (lf 1044942872669454404) (lf 711647915559436422)) (node (lf 1515577) (lf 783712102304301084) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 9372080995515052818484) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310421687) (lf 1153055653616320539) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782145159) (lf 1080962874132160564) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325175) (lf 9298167905236374257692) (lf 17114325175) (lf 17114325175)) (node (lf 6510338079) (lf 7822338331533634011208) (lf 6510338079) (lf 6510338079)) (node (lf 141304291885280) (lf 8707908114877520871436) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1035923583015338118) (lf 1144030862041055299) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 139648580960286) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 8855446079352376918102) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 747687704002871332) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 7305793448880598712356) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 810733704497758236) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 963864884029161516) (lf 15772246155) (lf 15772246155)) (node (lf 132506789404873) (lf 1107960283042897928) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3441021) (lf 17180917840) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 13691387980) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 8265096203806836424750) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279995991999184976) (lf 16846225512) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 46731190509573) (lf 900806791725080606) (lf 1062958370959065158) (lf 46731190509573)) (node (lf 1548443) (lf 7896026204447548293148) (lf 1548443) (lf 1548443)) (node (lf 1007691) (lf 131953610063926) (lf 1007691) (lf 1007691)) (node (lf 114852675792889672658419772) (lf 127552476479496) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946329101) (lf 123151745310784) (lf 1946329101) (lf 1946329101)) (node (lf 97926681115941660810297348) (lf 8264952079822667284510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8657838161) (lf 139651399532616) (lf 8657838161) (lf 8657838161)) (node (lf 3244303) (lf 1044913185855504398) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 107763280150566) (lf 4630585349)) (node (lf 846771849111306380) (lf 954849992085504030) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114897932) (lf 11543363628) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 85221681332238) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552835723) (lf 94567664214060) (lf 140753863966836) (lf 112711552835723)) (node (lf 9002857885867424759956) (lf 16107307120) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 98961281515572) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 107762542116932) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408773) (lf 1134996726899245086) (lf 1108013059601662032) (lf 14295408773)) (node (lf 4362575901) (lf 918820091125661724) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 1144026463994478656) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186634616894) (lf 9445624753240890982408) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191210140077751713934) (lf 1144024264971190339) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217821735768226848834) (lf 109961766567966) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 9372026965513663807564) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 6125057705276382412822) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3359067) (lf 891803991590617126) (lf 1105927)) (node (lf 131403384971431) (lf 95667175931950) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523106831) (lf 98967723868206) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127393965) (lf 1044920335768289302) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 138548129792067) (lf 1062950674377605176) (lf 1171471)) (node (lf 101717107859607) (lf 774704902110019612) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 116560312827956) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 130852286480464) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671546503) (lf 918829986596020270) (lf 9445831973799331790956) (lf 10671546503)) (node (lf 4362592311) (lf 8265096193911231774748) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 1135024762163740736) (lf 15101304989) (lf 15101304989)) (node (lf 70927023743073) (lf 108861046964236) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 810742502000967812) (lf 131948912164931) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852103) (lf 9371900839435329765406) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778560549) (lf 16107044942) (lf 6778560549) (lf 6778560549)) (node (lf 3522863) (lf 135249997512726) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 127556503011396) (lf 13355835527)) (node (lf 16308936883) (lf 12214992950) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 1144009971319963694) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 1044926383417786406) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783713206178758790) (lf 1008895937198424092) (lf 1153029265336959044) (lf 783713206178758790)) (node (lf 4362543157) (lf 8855220867485170778140) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603593) (lf 1008906378532094006) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310192311) (lf 6125057697579801018376) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12416376969) (lf 918834384642531382) (lf 12416376969) (lf 12416376969)) (node (lf 1144019320927797406) (lf 9372026939125384740892) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8523604047) (lf 9371864833728054919240) (lf 8523604047) (lf 8523604047)) (node (lf 3195139) (lf 6789140487533087719438) (lf 3195139) (lf 3195139))) (node (node (lf 2617548809) (lf 1144031961552699459) (lf 2617548809) (lf 2617548809)) (node (lf 128106595147973) (lf 7896017206044386557996) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 9372026971011221946454) (lf 7986798663) (lf 7986798663)) (node (lf 3522875) (lf 107763145932836) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 891802892078989348) (lf 1335429)) (node (lf 59926403964941) (lf 918820095554846748) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710789) (lf 1135001672419377196) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992019110461640) (lf 137998105247756) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624270987) (lf 3359103) (lf 16509747288) (lf 13624270987)) (node (lf 134702322573477) (lf 117657408553038) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 9298122879135705120814) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107241) (lf 15973179502) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981059645083369476) (lf 86866653634590) (lf 9076843028238220197958) (lf 10182981059645083369476)) (node (lf 1564827) (lf 9371765730346996776988) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 109956397858880) (lf 1810643) (lf 1810643)) (node (lf 141304224719085) (lf 8560117987306438590472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990878240020267148) (lf 548928) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377247941) (lf 7896026205547059920926) (lf 125908377247941) (lf 125908377247941)) (node (lf 140752589668572) (lf 1144026463994495052) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326229) (lf 6125057704176870785044) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 127554489745446) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 783720902826508332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 116559775957036) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 1130534357884059662) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95118293082253) (lf 9664225344) (lf 882806687940509752) (lf 95118293082253)) (node (lf 1499191) (lf 17046831230) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 1080962874132135988) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 1130533261996294212) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230220957683957892) (lf 94562496806956) (lf 1153052355081388112) (lf 7822230220957683957892)) (node (lf 8389107765) (lf 8855355975473992138780) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 131948912164928) (lf 6510321741) (lf 6510321741)) (node (lf 141304358953151) (lf 1098953083654373384) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6510092317) (lf 963882476215304259) (lf 6510092317) (lf 6510092317)) (node (lf 127008023060679) (lf 8265060166213724373022) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 1008922871206674510) (lf 1925315) (lf 1925315)) (node (lf 3277089) (lf 738672808166719510) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 1044926379995103270) (lf 4764803079)) (node (lf 855780147877691534) (lf 1135002773273673774) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929465414) (lf 8264961095818015064110) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368015970476) (lf 16845668388) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961593105864873598982) (lf 783715955829489692) (lf 9445840952411284226104) (lf 9961593105864873598982)) (node (lf 135801968418967) (lf 7895981168451274506268) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215052822) (lf 9371909858729212428340) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513849524) (lf 127553751547992) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14429642887) (lf 1008901980485607470) (lf 14429642887) (lf 14429642887)) (node (lf 4228309039) (lf 9371900838335818137628) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1135030259721961536) (lf 16980353229) (lf 16980353229)) (node (lf 70926889525313) (lf 828739302619283468) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 8412526040113556504708) (lf 139646433083459) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 8855446048566051340318) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 117661971955796) (lf 15638241445) (lf 15638241445)) (node (lf 3473717) (lf 1044917583902081046) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 13288276038) (lf 7305658333200028598407)) (node (lf 1482805) (lf 116557896908864) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298487368) (lf 9371846805035894243374) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1144046262788374758) (lf 1130538757541249062) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 79724123619464) (lf 10469269532) (lf 8707908145663846449220) (lf 79724123619464)) (node (lf 499755) (lf 6715425576528734748700) (lf 499755) (lf 499755)) (node (lf 1549291054346977364) (lf 109963377180726) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1144050111280234678) (lf 8560027915313891016712) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12349259924) (lf 12215148598) (lf 12349259924) (lf 12349259924)) (node (lf 581699) (lf 774706001621647390) (lf 581699) (lf 581699)) (node (lf 17114603743) (lf 13422411848) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 8781388847497343172622) (lf 3350935) (lf 3350935))) (node (node (lf 7046750217) (lf 1135030259721961539) (lf 7046750217) (lf 7046750217)) (node (lf 127556839325892) (lf 9371756731943835041836) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577798375) (lf 131956428636256) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 127554355527716) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3539277) (lf 9002902910864219226148) (lf 1597575)) (node (lf 11068532857727317475340) (lf 10470162460) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 7822338316140471222316) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 738675560569667598) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 3473791) (lf 135255500439656) (lf 42334217805837)) (node (lf 134702859493557) (lf 138548129792078) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762089264516544363790356) (lf 9371954891426951331886) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011731837160) (lf 16846323828) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295408787) (lf 963877533244899358) (lf 129749620555856) (lf 14295408787)) (node (lf 2056371) (lf 963856087936139292) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 1144024264971190336) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131196) (lf 8560172030501967134728) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1302559) (lf 109956397858883) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 918821190502973470) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 9298113888429124780108) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 7305649324896429572116) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3408215) (lf 135251071254566) (lf 13221568645)) (node (lf 61026049777679) (lf 94567664304172) (lf 61026049777679) (lf 61026049777679)) (node (lf 990904631520952460) (lf 123156845821996) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091621) (lf 882786895388696596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112710479093893) (lf 9664315459) (lf 891813886658396216) (lf 112710479093893)) (node (lf 65424633258023) (lf 711654507326717980) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254355) (lf 109963242962996) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727329300565) (lf 108862053744710) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10256632915856606773254) (lf 918841537910636588) (lf 1071984262045827160) (lf 10256632915856606773254)) (node (lf 12685058221) (lf 954848888547295260) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 963886874261880896) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106302) (lf 1098953083654438920) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351843) (lf 13690830915) (lf 1351843) (lf 1351843)) (node (lf 1035937878814244998) (lf 954849988058923038) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876069) (lf 1008923970718318670) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 9002749780780306956310) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 12348751928) (lf 4764917767)) (node (lf 1071961176664227982) (lf 12080775220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929432590) (lf 918829986595995694) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 11141341222) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 96216999387271) (lf 107212853215260) (lf 9002902928456405270596) (lf 96216999387271)) (node (lf 9076653869361651925142) (lf 9371720694350722990108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 9371954894725486215220) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975031351) (lf 1130534363923857512) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145171) (lf 98960543318068) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 9298122869240100470812) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1144046255204073536) (lf 1826911) (lf 1826911)) (node (lf 141304359002337) (lf 76971720179724) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 100617059360903) (lf 1080980466318344259) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 131951999451166) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 131955623329876) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 91270471270436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13490004103) (lf 3162487) (lf 135253218738246) (lf 13490004103)) (node (lf 29140480991253) (lf 139647641436224) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716473473078755400) (lf 9371864819434403758126) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144046262788341934) (lf 16845930564) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1543675923) (lf 1144000075715338268) (lf 108857557385286) (lf 1543675923)) (node (lf 516139) (lf 7896017197248293535772) (lf 516139) (lf 516139)) (node (lf 778333) (lf 12214452278) (lf 778333) (lf 778333)) (node (lf 1040507) (lf 747672310840082440) (lf 1040507) (lf 1040507))) (node (node (lf 237595) (lf 109955995164736) (lf 237595) (lf 237595)) (node (lf 1630403) (lf 8855211861385427648542) (lf 1630403) (lf 1630403)) (node (lf 17114587295) (lf 8265105225299742343240) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 140747018862606) (lf 3547567) (lf 3547567))) (node (node (lf 7046897673) (lf 16107044931) (lf 7046897673) (lf 7046897673)) (node (lf 127556839325832) (lf 819749695416352812) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040911047) (lf 139653010145376) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 135250937036836) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 8560118002699601379364) (lf 155653)) (node (lf 15772000427) (lf 17046683715) (lf 15772000427) (lf 15772000427)) (node (lf 5302214667) (lf 918828887084367916) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 139654889193596) (lf 1908841) (lf 1908841))) (node (node (lf 900799099506311300) (lf 3375485) (lf 15972810832) (lf 900799099506311300)) (node (lf 93089501971846011145191444) (lf 112159850348620) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 1135002771931119662) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 1269848) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7748434236364146507923) (lf 89620801388574) (lf 1107994367903793222) (lf 7748434236364146507923)) (node (lf 1564861) (lf 7527091322972686172188) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 8855446061760190873654) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 108860778528776) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 117653516083264) (lf 1269907) (lf 1269907)) (node (lf 97926681115943860034904130) (lf 95668115193886) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 70925010280529) (lf 131954818023496) (lf 70925010280529) (lf 70925010280529)) (node (lf 3195149) (lf 891790797451083790) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3490127) (lf 9076870031144286797860) (lf 872488965)) (node (lf 130303739125901) (lf 86871082795038) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 9371864818334892130348) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 891797947900542990) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787531) (lf 89620802043934) (lf 140753327095916) (lf 112709673787531)) (node (lf 134702322458773) (lf 14362476630) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 8264961099116549947444) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753663525096) (lf 891820488761327684) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12147990677) (lf 10603487262) (lf 1062977062656868432) (lf 12147990677)) (node (lf 1548349) (lf 1144000075715313692) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1080976068271767616) (lf 2056403) (lf 2056403)) (node (lf 70927023792239) (lf 891787498916200456) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 999886538786652302) (lf 13422362691) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 47834058006599) (lf 1080950779504230430) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 9298167931624653324364) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 7305739396888977145876) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 882796791798988838) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 95667175817262) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523139655) (lf 139649520484396) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057627309) (lf 891797948437413910) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7527046286980976582794) (lf 1335440) (lf 9445624779629170049080) (lf 7527046286980976582794)) (node (lf 93696104730989123407757334) (lf 9297870667660967264284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003847) (lf 1008905279020580916) (lf 65426781003847) (lf 65426781003847)) (node (lf 134706483601589) (lf 8255111248) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671546515) (lf 1008900880973979692) (lf 1108019656671527000) (lf 10671546515)) (node (lf 16980091037) (lf 1134992876326469660) (lf 16980091037) (lf 16980091037)) (node (lf 15101305045) (lf 1008923970718318656) (lf 15101305045) (lf 15101305045)) (node (lf 70927023841393) (lf 7305649320498383061004) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 3557138469) (lf 117653516173379) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964805) (lf 1134993975838097438) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 1080987063388209230) (lf 7852630117) (lf 7852630117)) (node (lf 3440943) (lf 10067050518) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 108864805060676) (lf 13355786375)) (node (lf 7717969971) (lf 100065222443062) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412361) (lf 1080959575597252654) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735787) (lf 91269867634726) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 783705509597364358) (lf 954870333855924252) (lf 1062957271447371844) (lf 783705509597364358)) (node (lf 35737953558581) (lf 7822203199355556839452) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553853078) (lf 918834384642506806) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135805995245751) (lf 1153055653616377972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551422750854) (lf 12080930868) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 9371954881531346681884) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 8855355999663247949896) (lf 6376054863) (lf 6376054863)) (node (lf 1157564759124345056) (lf 6051198666989325418510) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1035927981061849222) (lf 14362632278) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 9372080983420424912926) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274567) (lf 123159664394326) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 8560036937906308562980) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 882795692824231972) (lf 1106053)) (node (lf 8633859947400709554314) (lf 819740903752515612) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 1008900880973955116) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789388489) (lf 10403020812) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 3473789) (lf 15570108504) (lf 11476770955)) (node (lf 101716973740197) (lf 1135019265948090444) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 116559910174766) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323242064) (lf 15838961772) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 46732801187861) (lf 918823944785068062) (lf 1071965570348023878) (lf 46732801187861)) (node (lf 2056381) (lf 8264961085922410414108) (lf 2056381) (lf 2056381)) (node (lf 614427) (lf 138550679928886) (lf 614427) (lf 614427)) (node (lf 114852675792889672658288700) (lf 129751499767816) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663780156267462668) (lf 123158389325888) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111747322053) (lf 8855247890182446678046) (lf 117111747322053) (lf 117111747322053)) (node (lf 106390194929471084095537232) (lf 9372081006510169096264) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3260687) (lf 1044913185855569934) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 108862791794726) (lf 2483134469)) (node (lf 1062952877763674276) (lf 1008893187614048286) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871749) (lf 1144008871808450604) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 1044920335231418382) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86321394720901) (lf 95667175841838) (lf 140753998184566) (lf 86321394720901)) (node (lf 9002839869819446395028) (lf 1135039057157390448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364932) (lf 954862082686713908) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662547) (lf 107760394633284) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295670933) (lf 1134993975838007326) (lf 1099008059235991632) (lf 14295670933)) (node (lf 8389140541) (lf 7822338307344378200092) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 116553870327872) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186097745982) (lf 74772696924168) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 4362330141) (lf 112155421147203) (lf 4362330141) (lf 4362330141)) (node (lf 98530627489893313900199942) (lf 918821190637289502) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892547) (lf 138552156323916) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 90170020102166) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 8560181054193896308774) (lf 1006706695)) (node (lf 131403384971407) (lf 954858788178526254) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028331806735) (lf 819750793988456494) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167116) (lf 1071941933532561430) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 43433863667727) (lf 139647641436227) (lf 1044936275599753272) (lf 43433863667727)) (node (lf 135802102669479) (lf 7527046286976412385308) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 9371900851529957670964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 130850138996816) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282224791) (lf 95662746656814) (lf 9445831974898843418734) (lf 12282224791)) (node (lf 4362592303) (lf 8855392004271011168284) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 1144031961552699456) (lf 14832804045) (lf 14832804045)) (node (lf 70927023743041) (lf 9395896332) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1026919682631049378) (lf 639043) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874311) (lf 8855401012569777553438) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 16912449614) (lf 15906709733) (lf 15906709733)) (node (lf 3375413) (lf 140747555733526) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 135253084520516) (lf 11208417415)) (node (lf 12282388627) (lf 109960827043904) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 900815588220796974) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735727) (lf 1071947981182058534) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 79724190736521) (lf 1008913529384468508) (lf 1044942872669519940) (lf 79724190736521)) (node (lf 12416639157) (lf 95667980976156) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 1080963973643763766) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805189939383) (lf 90169080578056) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12416360585) (lf 100060793167926) (lf 12416360585) (lf 12416360585)) (node (lf 8657575999) (lf 138548935098396) (lf 8657575999) (lf 8657575999)) (node (lf 6375989279) (lf 963880277192065096) (lf 6375989279) (lf 6375989279)) (node (lf 3219847) (lf 7305649321597894688782) (lf 3219847) (lf 3219847))) (node (node (lf 7046750245) (lf 15033720928) (lf 7046750245) (lf 7046750245)) (node (lf 110514274869385) (lf 8264952087519248678956) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 138552827412566) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 108862657576996) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3440973) (lf 8560181053094384680996) (lf 1138823)) (node (lf 59926403915789) (lf 85771571281948) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 1144008871808335916) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108541542600) (lf 1130531059214909452) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 17180917848) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 123154966773838) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 8855446057362144362542) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363565) (lf 15972917358) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182981059645553156100) (lf 107212987547678) (lf 9076897071433748742214) (lf 10182981059645553156100)) (node (lf 2056383) (lf 918820090991345692) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 954873077803057216) (lf 1810635) (lf 1810635)) (node (lf 141304224653501) (lf 7305793433487435923464) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 990895282651873428) (lf 138546787147840) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111747289221) (lf 8264961087021922041886) (lf 117111747289221) (lf 117111747289221)) (node (lf 140752589668572) (lf 8265096220299510841420) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162391) (lf 90169885884436) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 129753513033766) (lf 9463472261)) (node (lf 1062952877763625100) (lf 810742500590780460) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 9371900847131911159852) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 1107970730014720014) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112710479126669) (lf 13087408192) (lf 8560172056890246201400) (lf 112710479126669)) (node (lf 31339772796967) (lf 1144052853481914492) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 12080119860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 1098986069003108379) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 900814488306475052) (lf 1153055653616320592) (lf 1237015)) (node (lf 4094009373) (lf 112160655638556) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 639040) (lf 8389402717) (lf 8389402717)) (node (lf 141304358887647) (lf 1152996279988125704) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 158333969612828) (lf 1008918477656555596) (lf 158333969612828) (lf 158333969612828)) (node (lf 118210990497927) (lf 8855355976573503766558) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 1080980466318344270) (lf 1925283) (lf 1925283)) (node (lf 3375405) (lf 8560027923010472411158) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 9003056034351061729318) (lf 1543626759)) (node (lf 1071961176664260774) (lf 98965710700596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100948774286038799349235726) (lf 100067235512366) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 891802896575283236) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87420906365067) (lf 819744752848519196) (lf 891820483728162884) (lf 87420906365067)) (node (lf 105015642742935) (lf 8264916049926136627228) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 8855446060660679245876) (lf 135804116164807) (lf 135804116164807)) (node (lf 1103514964915290292) (lf 138004279394392) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14429905047) (lf 11677491246) (lf 14429905047) (lf 14429905047)) (node (lf 4228309023) (lf 8265105201110486532124) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 1144037459110920256) (lf 14832738461) (lf 14832738461)) (node (lf 70926889394241) (lf 8707691942095406694412) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1368103) (lf 963886874261880899) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 123155906297886) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 8855446078252865290324) (lf 16443613413) (lf 16443613413)) (node (lf 3506485) (lf 9076843001849941131286) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122313) (lf 3482023) (lf 127556637229126) (lf 1122313)) (node (lf 31339638579237) (lf 123154966773824) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396644407632502292552) (lf 918829986730311726) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9372026984762366017710) (lf 12349300792) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731948684) (lf 10940022812) (lf 9003056050843736145988) (lf 9731948684)) (node (lf 499739) (lf 810733699129049116) (lf 499739) (lf 499739)) (node (lf 1549287205854937160) (lf 112162400469046) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1112522164304265398) (lf 9002749773083725561864) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101165137297544) (lf 12214362166) (lf 101165137297544) (lf 101165137297544)) (node (lf 614467) (lf 774706002561171486) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 1135017065582280776) (lf 15101321375) (lf 15101321375)) (node (lf 3449251) (lf 9530179598) (lf 3449251) (lf 3449251))) (node (node (lf 3825508361) (lf 1144037461594194016) (lf 3825508361) (lf 3825508361)) (node (lf 110514207752328) (lf 819749694476828716) (lf 110514207752328) (lf 110514207752328)) (node (lf 15638257863) (lf 9298240000213807661152) (lf 15638257863) (lf 15638257863)) (node (lf 3506497) (lf 129753378816036) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 9076689887159191650340) (lf 1204363)) (node (lf 11068532865973856059404) (lf 1144000076923781148) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162573) (lf 7896125292435443646508) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 747682759824424974) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797112474035109892) (lf 3506559) (lf 140753058660456) (lf 9887797112474035109892)) (node (lf 101716973625493) (lf 139647641436238) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 131953073193006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 16510050422) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99516339626131) (lf 1008895937332641822) (lf 130849266401360) (lf 99516339626131)) (node (lf 1400987) (lf 1008892084880932892) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 112155421147200) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345000124) (lf 8707745983091911983112) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080563215) (lf 954873077803057219) (lf 2080563215) (lf 2080563215)) (node (lf 8412634141899923931268) (lf 86866653610014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 9371900864724097204300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 8560027921910960783380) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 140748629475366) (lf 10000375941)) (node (lf 11142112669538808283150) (lf 1008900884195442732) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1062962225558880396) (lf 9298167914032467279916) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057823949) (lf 81372115501076) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552966797) (lf 116557896908867) (lf 891813887195267128) (lf 112711552966797)) (node (lf 65424633159703) (lf 7526983236581629083676) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587159) (lf 9371846808334429126708) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329169461) (lf 1044943975603830854) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256777031044682629126) (lf 94563235029036) (lf 1099005860212703320) (lf 10256777031044682629126)) (node (lf 12685058205) (lf 963856087936253980) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 1080980466318344256) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 8707908112678497615880) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368227) (lf 13691805772) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 963857187447881758) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 1080981565829988430) (lf 7315726437) (lf 7315726437)) (node (lf 3506477) (lf 9076536757075279380502) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 127555697705016) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 1135006071808557108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644899552838074382) (lf 95662746632238) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574767) (lf 16845684774) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96217938927759) (lf 918820090991370268) (lf 9076689904751377694788) (lf 96217938927759)) (node (lf 9076626847213796245654) (lf 6715398554930970476572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 131953475846196) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 65427854778423) (lf 1130537662458789992) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 100615985488007) (lf 918833285130903604) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341855) (lf 9371909845535072895004) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 16912449600) (lf 6510338135) (lf 6510338135)) (node (lf 141304358904033) (lf 1044912086343876620) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 127005875364007) (lf 14228414548) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 9298239963929923944478) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 138552693194836) (lf 16443547813) (lf 16443547813)) (node (lf 3473719) (lf 6789149506826970382372) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9731907717) (lf 3252619) (lf 140750776959046) (lf 9731907717)) (node (lf 64324987412517) (lf 109960827093064) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 954858784151945262) (lf 1728595) (lf 1728595)) (node (lf 1144045712696983726) (lf 13288824902) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10134659219) (lf 774708756708950046) (lf 1044943972181082182) (lf 10134659219)) (node (lf 516123) (lf 8264952078723155656732) (lf 516123) (lf 516123)) (node (lf 761939) (lf 116560447045686) (lf 761939) (lf 761939)) (node (lf 2072827) (lf 8560036922513145774088) (lf 2072827) (lf 2072827))) (node (node (lf 253979) (lf 112155286855744) (lf 253979) (lf 253979)) (node (lf 1663171) (lf 94568603549726) (lf 1663171) (lf 1663171)) (node (lf 1144037465621446814) (lf 117661166649416) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3178761) (lf 7305793436785970806798) (lf 3178761) (lf 3178761))) (node (node (lf 1400875) (lf 1135039055815114819) (lf 1400875) (lf 1400875)) (node (lf 127556839309448) (lf 8264961094718503436332) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040911015) (lf 9372081019704308629600) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 140748495257636) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 8707691955289546227748) (lf 90119)) (node (lf 11745452171) (lf 1144052852273938499) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 94563235004460) (lf 15772262603) (lf 15772262603)) (node (lf 7584161865) (lf 10402988040) (lf 7584161865) (lf 7584161865))) (node (node (lf 1138699) (lf 3391869) (lf 16375513168) (lf 1138699)) (node (lf 93091568025198314593337380) (lf 954875280852942924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 1144009971320078382) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 2056280) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 86865915412510) (lf 1153030364848586822) (lf 1220629)) (node (lf 1548467) (lf 819740899323330588) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 123157516910646) (lf 778267) (lf 778267)) (node (lf 70926889558125) (lf 9127460872) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269899) (lf 117660831105088) (lf 1269899) (lf 1269899)) (node (lf 97926090784102505085681668) (lf 810734798640676894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510288977) (lf 9372026963314640552008) (lf 6510288977) (lf 6510288977)) (node (lf 3244301) (lf 8560181040999756775438) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 9445831934216913190948) (lf 1409359877)) (node (lf 103915460010125) (lf 918821195066474526) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 954857684640317484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1130512367651176462) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 86871082819614) (lf 135255903092846) (lf 95118293049483)) (node (lf 6936804533563976614036) (lf 15033565280) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 100067638165556) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990771) (lf 891820486613844036) (lf 1990771) (lf 1990771))) (node (node (lf 14295474325) (lf 10940039198) (lf 1071984262045827152) (lf 14295474325)) (node (lf 4362575925) (lf 109961632350236) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 13690830912) (lf 1728667) (lf 1728667)) (node (lf 115457138711704186634747998) (lf 8707754990291166740488) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 999903581552459926) (lf 13423370312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630687948871) (lf 10603724830) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876131) (lf 9371954907919625748556) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 8560181044298291658772) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 8560172046994641551398) (lf 13221798021)) (node (lf 91277957943849737030778894) (lf 900815592649981998) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028331806795) (lf 9372080991117006307372) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104127590605) (lf 85222218137622) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7527046286980775231620) (lf 1179715) (lf 101160975990840) (lf 7527046286980775231620)) (node (lf 101717107957927) (lf 6420241642551826022428) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 12080234548) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461525) (lf 127553751547984) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 1144008871808360492) (lf 1153055653616320600) (lf 12282159251)) (node (lf 1135011022027194524) (lf 1144000075715428380) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 15101305037) (lf 1080981565829988416) (lf 15101305037) (lf 15101305037)) (node (lf 70927023841377) (lf 91268860657676) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 99517413499013) (lf 123156241842254) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 8855392005370522796062) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 15033172046) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 127553416003606) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134610055) (lf 3228009) (lf 13153992772) (lf 10134610055)) (node (lf 12282405043) (lf 954863186225037366) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434569) (lf 11677466670) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192090799) (lf 91269867700262) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 783713206245908618) (lf 963856087936163868) (lf 1098986069003206724) (lf 783713206245908618)) (node (lf 3825655861) (lf 7895990175650529263644) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 100060793143350) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323415) (lf 1153056753127964699) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10134659209) (lf 12080144436) (lf 10134659209) (lf 10134659209)) (node (lf 17114325167) (lf 131951865233436) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 112163608428616) (lf 8523604055) (lf 8523604055)) (node (lf 141304291786976) (lf 6051207674188580175886) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 8486322024707295297670) (lf 14362001475) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 783720897457799212) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 9371954913417183887446) (lf 7047274535) (lf 7047274535)) (node (lf 3473723) (lf 9002758795676143108132) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 8560172045895129923620) (lf 1138821)) (node (lf 1417261) (lf 85771571167260) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1080958476085624876) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 16845471756) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 3506557) (lf 15838576728) (lf 13624254603)) (node (lf 101716973740181) (lf 1144026465202847820) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369477) (lf 8265105211006091182126) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161132323209296) (lf 16846258284) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10182981046450943836164) (lf 918821190502998046) (lf 1098987168514900038) (lf 10182981046450943836164)) (node (lf 1564851) (lf 100066027552796) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 139650191573046) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792889672121417788) (lf 134149546344456) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572181645) (lf 131952334995520) (lf 121506572181645) (lf 121506572181645)) (node (lf 112713432342661) (lf 98966650126366) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589668572) (lf 1080976068271784012) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195157) (lf 9076870019049658892302) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 11140726822) (lf 4630618117)) (node (lf 1062944631225090188) (lf 10604380190) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 7896161321232462676012) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 1130533258372415502) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743109) (lf 98965710725172) (lf 7305793459875714990136) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 1144046256412147824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990909030104334484) (lf 963869282075672628) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662515) (lf 1044942876092203076) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626117) (lf 783720897659125804) (lf 1153051255569743952) (lf 99516339626117)) (node (lf 4094074925) (lf 7896125283639350624284) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 117653516173376) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 1044909887320621064) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6509813789) (lf 954875276826345539) (lf 6509813789) (lf 6509813789)) (node (lf 98531217785703672605851654) (lf 7822338308443889827870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 139651667968076) (lf 1892515) (lf 1892515)) (node (lf 3178785) (lf 7231862349700968775702) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1044926379995037734) (lf 1543577607)) (node (lf 105015105872015) (lf 1008901983707070510) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 819750794927980590) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 1107970730551590934) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961448981879698046982) (lf 734173611149213724) (lf 9445777902016500924472) (lf 9961448981879698046982)) (node (lf 135802102669463) (lf 774704903049543708) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 8265105214304626065460) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513980628) (lf 134148203872283) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429708439) (lf 954858784151855150) (lf 9445840982098098176110) (lf 14429708439)) (node (lf 4362592287) (lf 116558702215196) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 1080987063388209216) (lf 16980353237) (lf 16980353237)) (node (lf 70927023611969) (lf 9395961868) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1026915284114751620) (lf 1597518) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 117658348077086) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 17046683726) (lf 16443580645) (lf 16443580645)) (node (lf 3391797) (lf 8560172038198548529174) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 140750642741316) (lf 13355901063)) (node (lf 16308953267) (lf 112159850332224) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192781) (lf 8855337970971087274030) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 1130537658029604902) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 79724123619464) (lf 1080953531236483100) (lf 1062957271447437380) (lf 79724123619464)) (node (lf 12416630964) (lf 9297942725255005323292) (lf 12416630964) (lf 12416630964)) (node (lf 53332287332425) (lf 12214337590) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280365782) (lf 6789140484234552836104) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 101165137297544) (lf 954863182198366262) (lf 101165137297544) (lf 101165137297544)) (node (lf 11806492703664705601592) (lf 139648446742556) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8523603999) (lf 1008916274136858696) (lf 8523603999) (lf 8523603999)) (node (lf 3260675) (lf 738668410120208398) (lf 3260675) (lf 3260675))) (node (node (lf 3825524745) (lf 15033172035) (lf 3825524745) (lf 3825524745)) (node (lf 128106595147913) (lf 98967589650476) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 139652339056726) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 11006509092) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 8707755005684329529380) (lf 1204359)) (node (lf 11068316684945203691532) (lf 954848892573876252) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551710733) (lf 109962706092076) (lf 59928551710733) (lf 59928551710733)) (node (lf 131957033582792) (lf 1130533258238197772) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1155085) (lf 3408255) (lf 129757942218856) (lf 1155085)) (node (lf 103916265447589) (lf 131951059927118) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610133) (lf 123156980039726) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419363561) (lf 16846274670) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10537312403) (lf 954849988058832926) (lf 9445840960107865620550) (lf 10537312403)) (node (lf 1466539) (lf 85767141982236) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 13422362688) (lf 2056413) (lf 2056413)) (node (lf 139104664395965) (lf 882780299124572168) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990895282651873420) (lf 139648916504640) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125908377182341) (lf 100066161770526) (lf 125908377182341) (lf 125908377182341)) (node (lf 17181712606) (lf 8855392030659290234956) (lf 17181712606) (lf 17181712606)) (node (lf 3277079) (lf 6789140490831622602772) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 130853024677926) (lf 10000343173)) (node (lf 1433647) (lf 94567664189484) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 117659287601196) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 10403086356) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552868493) (lf 109960827043907) (lf 8707746009480191049784) (lf 112711552868493)) (node (lf 31339772698647) (lf 6346391615862070296604) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653250196) (lf 1135006070465888308) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007157) (lf 1107993268392067099) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 918828892922937388) (lf 1153056753127964752) (lf 47832447049751)) (node (lf 8389107757) (lf 9298077833243826683932) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 138546787237952) (lf 6510321693) (lf 6510321693)) (node (lf 140204310388959) (lf 1044909887320686600) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 158336117096476) (lf 1008918473160097859) (lf 158336117096476) (lf 158336117096476)) (node (lf 1035945575462789314) (lf 112160789856286) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 14227767374) (lf 1990819) (lf 1990819)) (node (lf 3391789) (lf 8707601875600417259542) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 108863999754296) (lf 2617368583)) (node (lf 1071952929991475342) (lf 918833289694380084) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364581849158054887438) (lf 9371765740242601426990) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9298240007367613317292) (lf 1130512369127571492) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96216999387275) (lf 89620667170844) (lf 891820484265033796) (lf 96216999387275)) (node (lf 135801968320663) (lf 94568469331996) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 123157382692916) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041811574325428) (lf 138004547862616) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 100615985488019) (lf 1135002771931029550) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341879) (lf 8855401011470265925660) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 16107044928) (lf 16980353181) (lf 16980353181)) (node (lf 70926084087873) (lf 882782498684698636) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 3691372583) (lf 963886881576763476) (lf 3691372583) (lf 3691372583)) (node (lf 48933703852101) (lf 9298167906335885885470) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 123159530176596) (lf 15906676933) (lf 15906676933)) (node (lf 3522869) (lf 9076870023447705403414) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1188989884648439812) (lf 3506545) (lf 129755660517446) (lf 1188989884648439812)) (node (lf 31339638579221) (lf 1179712) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396716465226540220488) (lf 8855355985369596788782) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1080995317913796782) (lf 16845832248) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731948680) (lf 10469531676) (lf 9076843027138708570180) (lf 9731948680)) (node (lf 1007677) (lf 7527082315773431414812) (lf 1007677) (lf 1007677)) (node (lf 1549291054346977352) (lf 963870381587415094) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1144050110474928310) (lf 91268592222216) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12349259912) (lf 1135007169977540662) (lf 12349259912) (lf 12349259912)) (node (lf 680003) (lf 7822194193255813709854) (lf 680003) (lf 680003)) (node (lf 17114587351) (lf 1144024264971239496) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 130851414065166) (lf 3482023) (lf 3482023))) (node (node (lf 7046897701) (lf 1144037459110920259) (lf 7046897701) (lf 7046897701)) (node (lf 1044945627757707400) (lf 7379517379178834346028) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257831) (lf 9372026976508780085344) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 130852890460196) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 9445624768634053771300) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 783713206245113886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 8265060173910305767468) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 10403037198) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 130857722298476) (lf 9887797121270128132100)) (node (lf 134702591025317) (lf 14228258900) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974708232082422267924) (lf 138550143057966) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507124990184) (lf 16846340214) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117108525670547) (lf 1008893184392585246) (lf 134148203937872) (lf 117108525670547)) (node (lf 2056363) (lf 1080949679992602652) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 954875276826345536) (lf 2056415) (lf 2056415)) (node (lf 9445872513899808129212) (lf 9002893888271801679880) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572064459407374) (lf 963880282359513160) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670170696942895236) (lf 954849988058808350) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 117661435084876) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 8781388850795878055956) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3473751) (lf 7305739406784581795878) (lf 11074117765)) (node (lf 11142328850567594852390) (lf 1080958478233501740) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097464460) (lf 9371954890327439704108) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823917) (lf 1130533258775068692) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6346382602072256233604) (lf 117657408553027) (lf 8560181064089500958776) (lf 6346382602072256233604)) (node (lf 93694038668630720082395158) (lf 711654508266242076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 112162266251316) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724904574675183108148) (lf 1071965573368102982) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10256777044239291965458) (lf 954857684640227372) (lf 1108013059601662040) (lf 10256777044239291965458)) (node (lf 16980091061) (lf 1008892084881047580) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 14227767360) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099197104318) (lf 9003056017858387312648) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1400995) (lf 1135019264605519939) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 1008893184392675358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 14362001486) (lf 7852597349) (lf 7852597349)) (node (lf 3522861) (lf 9445471638550141501462) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 129754720993336) (lf 9597689991)) (node (lf 1466419) (lf 100065222328374) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 954858784151830574) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856700463) (lf 882796796832153638) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911371) (lf 85767142006812) (lf 9445624786226239815748) (lf 96217938911371)) (node (lf 9076653869361651826838) (lf 783712101364776988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 138550545711156) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13798700558169410289718) (lf 1108016360619688046) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532423) (lf 963869282075697204) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292335) (lf 8855446047466539712540) (lf 12819292335) (lf 12819292335)) (node (lf 6510338127) (lf 17046683712) (lf 6510338127) (lf 6510338127)) (node (lf 141304224686305) (lf 1098955282677628940) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 819750800901554310) (lf 14227767363) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166948361) (lf 9372026940224896368670) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 139652204838996) (lf 15369543845) (lf 15369543845)) (node (lf 3506487) (lf 7231871364596804927524) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 720976) (lf 110510650499205)) (node (lf 31339638464533) (lf 1008916277358231624) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 963865983540903982) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 16845946950) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 774706001822973982) (lf 1062958370958999622) (lf 12013707411)) (node (lf 417835) (lf 98966515908636) (lf 417835) (lf 417835)) (node (lf 761931) (lf 9371900852629469298742) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 9002758780282980319240) (lf 2089211) (lf 2089211))) (node (node (lf 221195) (lf 10939383872) (lf 221195) (lf 221195)) (node (lf 1728707) (lf 783713201815928862) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 9298122893429356281928) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 882783598196326414) (lf 3227913) (lf 3227913))) (node (node (lf 3154485291) (lf 16912769148) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 100067101294636) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 138554572243056) (lf 16577781959) (lf 16577781959)) (node (lf 3227973) (lf 7231952429390097743908) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155655) (lf 3227975) (lf 8781478931584518651940) (lf 155655)) (node (lf 15772016811) (lf 711654512695427100) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 954857684640202796) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960349040712) (lf 16845438984) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1006739467) (lf 3416479) (lf 16509747280) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 1080976070419546188) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 7896161322331974303790) (lf 14430134419) (lf 14430134419)) (node (lf 70926084153425) (lf 15570526312) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 46731190509587) (lf 107212987432990) (lf 1044943972181147718) (lf 46731190509587)) (node (lf 1548459) (lf 7822239228152575868956) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 9371954895824997842998) (lf 680011) (lf 680011)) (node (lf 114852675792889672658419804) (lf 9127526408) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 123156241842240) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 7527082316872943042590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8657838169) (lf 138551887888456) (lf 8657838169) (lf 8657838169)) (node (lf 3162383) (lf 78071231807502) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 101166210285606) (lf 2483101701)) (node (lf 130303739076749) (lf 86871082909726) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 1008900880974069804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930637) (lf 85221681266702) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479093899) (lf 107212988088350) (lf 140753461313646) (lf 112710479093899)) (node (lf 9002857885867424759972) (lf 1144037460319125600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 918833285130879028) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 107758045659163) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925125) (lf 10603749406) (lf 1099005860212703312) (lf 12147925125)) (node (lf 4362575917) (lf 9298059818845317169180) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 1135019264605519936) (lf 2056395) (lf 2056395)) (node (lf 115457138711704186634747966) (lf 9002902895471056437256) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 999903581552459918) (lf 1135017065582231619) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 47834057990151) (lf 1134993975837982750) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925351) (lf 131955086458956) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 9002902902068126203924) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7231862348606289805445) (lf 3342681) (lf 8707745999584586399782) (lf 7231862348606289805445)) (node (lf 96218744414351) (lf 918829991159496750) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806791) (lf 8264952088618760306734) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127590573) (lf 85222218203158) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7527046286980976582788) (lf 1597584) (lf 1044936275599687736) (lf 7527046286980976582788)) (node (lf 105015777091751) (lf 6715389547731715719196) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426781003799) (lf 1135006070466002996) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461493) (lf 130849266335771) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429642899) (lf 95668450885678) (lf 1153056753127964760) (lf 14429642899)) (node (lf 1564735) (lf 7896161312436369653788) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 14362001472) (lf 16980386013) (lf 16980386013)) (node (lf 70927023841345) (lf 7231871351402665394188) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125906229436549) (lf 123151745400899) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 116558836432926) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 1144037459110920270) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 130851950936086) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3260777) (lf 13154058308) (lf 11208351879)) (node (lf 12148170899) (lf 1008906381753581622) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192783) (lf 1135002771931004974) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 137999850078246) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 783713206245908614) (lf 963877533110681628) (lf 1107993268392165444) (lf 783713206245908614)) (node (lf 4362543159) (lf 8264925057125391384604) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 954863182198341686) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323383) (lf 76974940848136) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12416376981) (lf 1144013269854871604) (lf 12416376981) (lf 12416376981)) (node (lf 17114325151) (lf 9298239962830412316700) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 9298077857433082495048) (lf 6376054815) (lf 6376054815)) (node (lf 141304157569248) (lf 90169483231246) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 3825524773) (lf 1135024762163740739) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745161) (lf 810742495222071340) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 131955757547606) (lf 7449927751) (lf 7449927751)) (node (lf 3506491) (lf 101166076067876) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 8781532974780047196196) (lf 1204357)) (node (lf 24741897609229) (lf 900805697045331996) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 11543248940) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957033582820) (lf 85221547114508) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11476787339) (lf 3539325) (lf 15972810840) (lf 11476787339)) (node (lf 134702591025331) (lf 116557896908878) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158341) (lf 117659421818926) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132188991568) (lf 15972810779) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10182981059645553156114) (lf 89620801503262) (lf 8781695123058330501190) (lf 10182981059645553156114)) (node (lf 1564843) (lf 9297978754052024352796) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 918844280247222336) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 140746616209416) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 846763051944411276) (lf 1335360) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111478853765) (lf 9297969747952281223198) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101313244) (lf 13690847308) (lf 15101313244) (lf 15101313244)) (node (lf 3277077) (lf 6051207677487115059220) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 11140792358) (lf 4630683653)) (node (lf 1062952877763674252) (lf 1144001176435408926) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871693) (lf 8265096202707324796972) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091627) (lf 1071941932995690510) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112709673787525) (lf 10939924544) (lf 882806687403638840) (lf 112709673787525)) (node (lf 9002857885867424645268) (lf 16912613500) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364884) (lf 1008905279020466228) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880275) (lf 1130531062973005892) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670533) (lf 810742495423397932) (lf 1108016358136594512) (lf 117108525670533)) (node (lf 4094074909) (lf 8265060165114212745244) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 123151745400896) (lf 6510321749) (lf 6510321749)) (node (lf 141304358953199) (lf 1062924286098538504) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6510092319) (lf 954875284275494988) (lf 6510092319) (lf 6510092319)) (node (lf 98531217821732469624815622) (lf 7896125284738862252062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 9372081008709192351820) (lf 1990891) (lf 1990891)) (node (lf 3244321) (lf 7305649325995941199894) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 1107976775717748774) (lf 2617319431)) (node (lf 131403384938639) (lf 11678122030) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 7896026214343152943150) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855504637150434525356) (lf 11007123492) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593105864873598986) (lf 878288799225069596) (lf 9445831945212029468728) (lf 9961593105864873598986)) (node (lf 100617327796375) (lf 7822194192156302082076) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 117659824472116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 134148673929296) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159239) (lf 1008901984982138926) (lf 12282159239) (lf 12282159239)) (node (lf 8523358271) (lf 9298113862040845713436) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 15033172032) (lf 14832803997) (lf 14832803997)) (node (lf 70926889525345) (lf 7231952416195958210572) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1026919682161262724) (lf 138546787237955) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745223) (lf 9371909846634584522782) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 1144052852273938510) (lf 15638241477) (lf 15638241477)) (node (lf 3424565) (lf 8560181045397803286550) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3408241) (lf 13288210502) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 9664315456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192777) (lf 109962840309806) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452463) (lf 1107976778201088038) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79724123619464) (lf 1080949679992627228) (lf 1098986069003272260) (lf 79724123619464)) (node (lf 499763) (lf 9371729701549977747484) (lf 499763) (lf 499763)) (node (lf 12691792317210438565960) (lf 1144014369366474806) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1144050111280365750) (lf 738665111585325064) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10067542152) (lf 1008906378532118582) (lf 10067542152) (lf 10067542152)) (node (lf 565315) (lf 9372080982320913285148) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 1080973869248528456) (lf 15101321431) (lf 15101321431)) (node (lf 3293443) (lf 8560027918612425900046) (lf 3293443) (lf 3293443))) (node (node (lf 7046897703) (lf 1135030262339436640) (lf 7046897703) (lf 7046897703)) (node (lf 128106595131529) (lf 9297969755648862617644) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 9372081014206750490710) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 11006574628) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 8781541981979301953572) (lf 1335431)) (node (lf 11068532865973856059428) (lf 1008892088102420508) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162629) (lf 9298059827641410191404) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957033566408) (lf 698140415144149006) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 42333143932939) (lf 3441023) (lf 130857453863016) (lf 42333143932939)) (node (lf 103916265447573) (lf 1179726) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632900) (lf 9298167915131978907694) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347177) (lf 16375832692) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147925139) (lf 963857187447791646) (lf 127550328864848) (lf 12147925139)) (node (lf 1466523) (lf 954848888547180572) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 1135017065582231616) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 882780299661443080) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414155484147122316) (lf 139646432993344) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670172896167502018) (lf 9371765731446508404766) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17181712604) (lf 116561923440716) (lf 17181712604) (lf 17181712604)) (node (lf 3326231) (lf 7231862348601457147924) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 134151559610406) (lf 11074084997)) (node (lf 25841409253391) (lf 918828891647868972) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 8855446056262632734764) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639725) (lf 16845537300) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293049477) (lf 112159850332227) (lf 9445615772429915291704) (lf 95118293049477)) (node (lf 65424767508519) (lf 6641539521041959993372) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 1144013269854847028) (lf 1761367) (lf 1761367)) (node (lf 68727329415253) (lf 1153029265336860699) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47832446984199) (lf 918828887084392492) (lf 1062977062656868440) (lf 47832446984199)) (node (lf 8389107741) (lf 9371864809538799108124) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 139646433083456) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 1062924286098604040) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 319523) (lf 1008918479804039244) (lf 319523) (lf 319523)) (node (lf 963880284776317062) (lf 9298077834343338311710) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8929278100447367282850) (lf 1144030862041055310) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440941) (lf 8781388851895389683734) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 12348686392) (lf 4764852231)) (node (lf 1071961176664260750) (lf 98965710815284) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644900102929465358) (lf 900815587818078254) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 1107975676205760539) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 85766403784732) (lf 8560181070686570725444) (lf 87420906365063)) (node (lf 7010591510958326464662) (lf 9297933718055750565916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 9298167918430513791028) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 1130533264412213352) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 1144009971319988270) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243487) (lf 117658213859356) (lf 4228243487) (lf 4228243487)) (node (lf 9298167940976408625308) (lf 1135039055815114816) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304359002353) (lf 8560181039900245147660) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 30239724199943) (lf 1008922871206674499) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874309) (lf 9371954882630858309662) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 9371954912317672259668) (lf 15906676901) (lf 15906676901)) (node (lf 3359031) (lf 9076897045045469675542) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9731907719) (lf 3195253) (lf 130855172161606) (lf 9731907719)) (node (lf 64325255864371) (lf 138548129792064) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716473473078771784) (lf 112161863598126) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1144046262788374702) (lf 13154607172) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9731932296) (lf 1144003926019784732) (lf 9445840959008353992772) (lf 9731932296)) (node (lf 516147) (lf 810733700068573212) (lf 516147) (lf 516147)) (node (lf 1549291054346960968) (lf 1008906378532208694) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1024123) (lf 6789149491433807593480) (lf 1024123) (lf 1024123))) (node (node (lf 12349243528) (lf 109962102112320) (lf 12349243528) (lf 12349243528)) (node (lf 1614019) (lf 8264916051025648255006) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 116561655005256) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 135249460641806) (lf 3514795) (lf 3514795))) (node (node (lf 7046733833) (lf 16107462768) (lf 7046733833) (lf 7046733833)) (node (lf 1044945627757707400) (lf 7527091331768779194412) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577847527) (lf 138553498501216) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 134151425392676) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 1044925280483475492) (lf 7158066364012550996100)) (node (lf 11068532865973856010252) (lf 810734804009386014) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947140) (lf 112161729380396) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 16845488142) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720907) (lf 85771571191836) (lf 134156257230956) (lf 86321394720907)) (node (lf 134702591025301) (lf 1144030863249358932) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726246480931749908) (lf 139649654702126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753663541484) (lf 17181139072) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117110136283283) (lf 1008913529518686238) (lf 135247849783376) (lf 117110136283283)) (node (lf 2056347) (lf 10469507100) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 963882476215304256) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 9445615746041636225032) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014031999119) (lf 963880284506996808) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172895966150788) (lf 963857187447767070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 8855446073854818779212) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 129752305074196) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 8560118003799113007142) (lf 13221601413)) (node (lf 11142328842320922066958) (lf 11543904300) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854107422429315212) (lf 131952938975276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 747682760361295894) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7526974222789667537028) (lf 123156242235488) (lf 8707755016679445807160) (lf 7526974222789667537028)) (node (lf 93696104730989123407855638) (lf 8855148809891132719132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 9298077846437966217268) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576213) (lf 1130534361642156102) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10256777044238822162438) (lf 963864884029186092) (lf 1099008059235991640) (lf 10256777044238822162438)) (node (lf 12684992669) (lf 1080949679992717340) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1135023662652096576) (lf 6241755165) (lf 6241755165)) (node (lf 9408965512754617893054) (lf 6051171644292049518604) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1466531) (lf 1144026463994478659) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 1080950779504345118) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1135024762163740750) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 91269531746326) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 134152767569976) (lf 10134560903)) (node (lf 3691421747) (lf 900819990696493110) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 963865983540789294) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 891803996086911014) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 96217938911367) (lf 107212853329948) (lf 107758045757508) (lf 96217938911367)) (node (lf 9076653868811560468630) (lf 7527055294175667142684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 139650057355316) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310421719) (lf 1108019656671526939) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782210711) (lf 1008905279020490804) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 123155772080156) (lf 12819292319) (lf 12819292319)) (node (lf 8523620447) (lf 1144052852273938496) (lf 8523620447) (lf 8523620447)) (node (lf 141304291885296) (lf 1062926485121859596) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1035927981531652258) (lf 1135023662652096579) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259970569) (lf 138549069316126) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 9372081013107238862932) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359035) (lf 7305658340891777351716) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13490004101) (lf 3187075) (lf 15570108496) (lf 13490004101)) (node (lf 64325255864357) (lf 1080973871396290632) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 1008901980485697582) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 1269840) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 783715955963707422) (lf 1071965570347958342) (lf 12013723795)) (node (lf 1007659) (lf 9371756723147742019612) (lf 1007659) (lf 1007659)) (node (lf 761883) (lf 117659958689846) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 101164197019656) (lf 2056435) (lf 2056435))) (node (node (lf 1286299) (lf 13086867520) (lf 1286299) (lf 1286299)) (node (lf 1613893) (lf 7895990176750040891422) (lf 1613893) (lf 1613893)) (node (lf 6510338137) (lf 123158724870216) (lf 6510338137) (lf 6510338137)) (node (lf 3260681) (lf 8560172033800502018062) (lf 3260681) (lf 3260681))) (node (node (lf 11745468587) (lf 16912449603) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 9371765739143089799212) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 139654083887216) (lf 16577781927) (lf 16577781927)) (node (lf 3260741) (lf 7305739405685070168100) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p31480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c4307527587de49d23c9c87f0f2510ce1bb803f08650a3614b828d06411fee3fd84931102210c27b528581f204fa941c5ab0b5a007a219c435073510b6219842d0a554a06269852aa4ff054c0ba527d80a249ba93dc6ad064149e632e8dfe83c706ec0f1487990fe21e293bc5f307d249d62e78612a4e70b2c0f152718c3219d22e3c0290b8d47be2fa91eea4df0dc42f484bd075d49b61b388698af20692405c80b10d2181a935c51b086d49a62d7867a90d3215443445c786de171c2488388a4cf1c4c190521d952e2aa432c8ab089c70de41f5921c89c3138428c84e2a3af01bc8eb526588fe137a931c6a90bb216da33bc49307110b761bb867682770dc41d7813b0f2a202216dc2db061a0b72930c053033604ea92fc5cd0c251e2643d8788876b0de41da479590d61e52157c06907710aae1578305055549762a1925b8ade163a8ddc06f237549660a6857709bd495e092854f095d2f9e92a8cb5066a2f9a92ac32b064a0c9c5f75253837200f40e446d58d762d32368c5430b1d195636a85a10da1194632a859f0ca149462a3875d0b25493e44587b990e61ee2926c58f0ae21d7c2ca47bd8fee1ef2925c1fd048149262ee81d0894b129429548858482221444387c0a48f18643395245811202f2921c6a90d9d490635485d90d9d07961af836303c948e61ae82d6a2df090437c916e8f6b48e43da523f8112030237ad19706421ac413746f18de216a437a467fa102420c33f907ea4330c0490c8882a473221c44a411d823a48e22cbc3770a8615141cf45958b2e143c2ca523d913a1fa618087f70fd148ee15f88970fb321f43ec52398a9e453a91bc2cd09b906560bf8194a46b15cc2c75233811202fa918c18502fe02fa917c4810d6521de402888110ed038604480e0a45b06f4100801ea457005c2db43ad86e20eb2914c2650641489e0dd85fb0b6d1dee401887f0ef5489600a801b01c1488e2248a7aa443125c90fc889106321f4418521d80720e7290dc5ef0c1d486644987dea42f0d2c1b6521586561c22383c5330e0d0e1e1b7838687530dc41d4521390fe200a908c5170a5210e2384c6f70e111c1e37b8706a41b1bfc906520f86de16fc1eb8386a41b1aac295520b8d921c6a904c1a506ce0d8c073520787fe14c42105205829a15dc0d440c78af20d9c39e40c381860034063467986be19e2901c54b071610e2900c6fd0aea1ba439d51ff8d8a1afc2db51fd866a18b4386442990b621743f941a583020692211c42309fa10a28fdc52f09da162a437c53d0c4e21ba8fcd1f91aa635343a18d50a3f347e46fa87471be547e63a587511bf51c762a8871ca263119c3a48659226147de37d871b0e3a1aa42e985b6a3eb06e401b85db053a073a3b5c04307311da6004876b0ed10ef603683bca3e7458442b43bd86f213642fe83bca3e3173c1cb51ef83760b240f151ed86c21ce28f5c5cd0c1d47a635482cd0de5479e1368320a3cb152c21e473f8dfa1cfa8f1c3770372011400f51e188fe14aa088c5d508620e7a000c007000204423c6c8810f1938be7188e2f0a551f562ee80450735044608887d509e5477e35486f28f2317cc8ed4771908e04343b887908127061404951dd90ce21164358844876f0de41db51db86f20ee28ebc37923ad45b600d8162904345b441051d98dfa07942fd85ff0e7d475e30083b8a3ab17fc0f151578a92455a8e9c33f032504be097811d003d474608c8129003d473e0ff82568327153c0c951cd8a9612b28e5c379077947261bc86010779471e320822e8f0b21ec3c251c58a9e049425a51c38f66206e449881a8f1f21ac3c751c18d521b328d8c54508711f568d8878c8ef31de43ea51bf8df61c728dec8810ff546ee30081e2906f224c41b47758eea20828dcc8870f6920fe41b8893110520ee42e883e8ee71dcc41d51b7907e21743ee51a982fe46a28dac551087d46ce3fd91b19102210a05dc553017546be0a68174a35315548d447398dfa1ce28d6c7fb1102218a8d5c181030a03828d4c3430329193630c864c9123224434551a78f9e21f444451a583fe094a8d1c5f10c19185e2ce86ee8c2b18542ce8616a34316a42d78670a33f16742cf8670a33b1ddc44648919122224c43648718eea21c28c5c3332315466e8b08882a3331be42b486590e49465e0de81bf064146560ff822ea3271bec1a086490e3d45e637b9178a2f70d248bd479b910e1e6a8c8d18506d9069e06f81a68f9b221c3e6518f86f60df4295518d88fa133a8c5c5410c521c328c4c265230d2c9e1958329164d461e0ff8339064146168b287eea3070cec8c0c123229d45fe19c822ea2fb090417e82bea2f7097c15f51798a821c2a8bbc12b02ed19e60c0814b034919de2ec839c81cf19dc2d3867881cb039400980e6a2eb1fb41b65173913a45c61b687f58ef21fd23e4c7790f9145be8b5872aa2db21cc44c516b91321f1643987c48f7f224c3df40fb81f6007a8b4c181034d459e23f84ae90df1a2c386886f22cb221c44247a591261e928b1c89b0f5321743d45161912622428afc095045d457627e8456a2b70ce411551599122224c3f640bb82fe02ec8abc33f03291dde3bb87a0a2ab16bc2cf83430aaa453c0c9871f02461b4a0c9c17f024a064a8a9c5af0b4e45460c081a5029a052c379514f82fe064a346c65d0d19) (ReplayFast.packedGroup 6 0x1e5a95cc3bf1fda161480786771f1d403e0cd92b88ee31dc427b47fb80a60fac0318fed010205a40b58fad0336472c95c85f90896403a33bc7fb0ced4b162fc91caa40f161423b51fd86ce45562bc91689f77151421b411f823e040a7b7c02d23f93db635491d49ed73fbc2608ff89ecb0c0c16f4d79807235ae2e7839a912717942f690128f1f17c430940539ffa014c7b5878f1eca3db425f8f6f22aa3fb42c28d790b2a35ac90588929edf3ff48aa878f1fda014c7b28f6f240e3db27d8cfb1097a3eea961c809108a13d2029cffd22aa1e3c7f68feb1f56014c7f752c184ce040a95cca270342068c8c583030a1e2a4c8a792b8989b31f409a8c4ca57f17c494b52bd94ce04d455051559fda3ff48aa52bb8be249d295cca6f0362284a95bc10304d6099c176488191023f9a95ac55303214a562568521087104362a28439010f146c2c74053889212fc6b5400980a640247a18f991fbe0dbc016808701f204340db8008a03712fc260901aa4c720ac3fe52079ed6016425f85e3075e2024422858509e9462e2b981a2a02f06247cc50078b0a4042802c44b0892405a800c4a905b93ff603183b69f2b018c4374f698af206a272ac407012535b67298e550a5529f60cd8fb2910f07bc7ef487b88320e1a402c3870b3316641d6478f8f1e017c43d886f100a00d40198a7d1fd91e3e02f887b10de201401c878f1fd921ee4438fed100a00e4019887b006a29f603d8a7c90f7017c43d488780be0eda43dc3b72316404c1eb9008900b017c7f68887076e20140b490011ed23ffc2c283c9089235b42ca920b200e4a5430a88070cfa481a402c05f076e221c7f6816902ca21ec8008f6920063ffc7ca858500ae178c22483ad100a201c8de882b0cee11dc2398ffd0d0a10348bd9004a41f178c1d65207905611da306c5cb0c1947f620c920ea3170f2c1e0900ca2f717541cd488780be3fb41db917b110e47f42ca8d712416462a8fec3b723fa481a905c6950c29481e6b685851fdd221e7f6888723fb3fac8ecc4491ecd221e6b5888105aa3fac4438feea317224c7b5844b202d45ee7f691559fd60f247f7500b813e007a7b1d1a10dd93cfe2b9916894fb29ec80584491eda3d8c53e8f3ea01740447a18f9914fb16140c48a7d141e3dc62a48190912711242238f7090f721ec80883cb203d221e25e8ff891033fc40f78fd890fb17ec0f0478f8f1e40441e0900a8f1f0f541e4900880131e3c004487b87c20f2480948738c020eea437c5f3077504ee02c813a90d71bdc43748618376476242ec70122a9216e1bb926290ab1bdc8fe48538df6482a428c45f240d1c3e37b870e831705e40c5438386de0e0a1c2c36f0709213e171917a833b05ec0ce43af86e20eba0d3c363034d1c9e37c87268e5b1be439647298df21ca2392c6f90e491fde37b918a8e171bdc38543ab86e20eaa386c6f70e191cae37c872a8cef0f6c33b47ab8fee1eaa3d1c7f70f451f9642e87e49047217442d481790ba208a3f5c85d102d1e063f587808edf21543b7481590e620523e7c87d0f9d1f8e44387e28edb221c3b64811910e2042424c89310911f5e44987d68f6321ac3d8482b90f620aa3d7c87b0f5d1e0e44087828b3721842cd450d90a61432426c84d0a19212e427850c9093212428647e590a214323f1c84b0a190c063f183008fc31f94180476d8fc20c02004c76d00111dbe3b78008a56717b402d844907594a360bf928ca56317e41da529580ae4a5293ec549246949261e8927c855f0de415741e583760792917c1b92491481637f922ea3e30604902471d8df61c723b5c3770ed504461bb8110a2af0ddc8f8473d82fe455a081c18302051ace37f86b2841706f410547378dfa1cda39dc6fd0e75102e37e873c83c306ec0f041df8376077a1bdc37b0815063e0bf818e832305fc0c8419782fe065a0e8c1b903a1073e0dc81ce839706e40e541cd837207320eec1bb03b90e661bb8398873f0ddc1cf46238e02188a38dc6fb0e351c6637d87188e2f1bec38b43bb86f20eea137c1bf04dd12261be8488839306e40e441a38302068a0d4c181035106860c081a08e3f1bec38f5179866e45e21cdc37707350e5e1bb839685ab01ac16a529f8bfa4a7a8f7c06b23dd48061b09200818f1bf406347d586ee1f528c9c55123254abe0c48a188467050c00f422d845a0c1c11952ad80c6472a955c5fd23b519de0178676a31317e48ed44338baa10ca3f3c35d23111e863d0830110ba1f9a954c06124e54a9e39786f0a54b101c21e42c5858a0c8204dc189013547562fb92a485ab06ec16a91d4859706ec16585ff03bd49ce0dd9272905f221c417467786de16fc33b52a386e24a8a253c06f2391129625384a487130dbc1c452a58e5e1bb2950c1bb25414a8e25f83aea37706ec16591baa5430b248dd528180d2472a939c5ff24e5135e26b9280a53f0de403684d907754a762a584ae90ff17cc1dcc37900c60ee23c3c87f0f0d4a6e00d80e8a5331d6c2b885928fbf224c3ef8300a52f1aa437652958bce113c1d652938b5e19d2401c80310fe2104279529186f217cc1f683b8896b06ec8dd44b18962144425a479781f2124c09f84f30f2e1fac423528f8b9a1a5490d410d805a03e4249818902190e761bb839c8f131e24403528d8a9e0642945c60f0b3e19d2944c5cd250f)) (q (ReplayFast.packedGroup 6 0xd0c0c953a98f9e1eda98cc6bb26314e9e1b682f7050d4e960828498a7470ffc21248918e960d3c32c856911214e86418849aa73f076491c539d8c7a4e6e31985b6a73301ec07b5397869e1ca29cac2e9242d4d4e2b49352a7270cc435d870aa6b74d6c5d45391867e02c40c78115024201dc916934aa6af0d049ab538f8a8a163a9c3c0ad270d4e362b5835b26a54e2e174836ca713196c39553878142007a9c2c26505514e0e05a8649267d4e0628d843ca6ff103c24b537d88724dee2ea839ca6f31f944465377a3221c2a9bac36d230a1c329b9d2ef083d4dc605a80f6a6df0ffc20f52918a924a429b6c75b0b294dae2b887590b214a4639e914f00760294948531986624c6438553578a8e4d5a9b4c5d90735077e2fd81dea6cf19ac1b2825326cb019c12b535ba6b62a029a8c33f26a14d8e8b0872aa6b74d6c68a833f26b14d869ac8d14a6b74d3c9ad8d14a6bf120c081535d83d240c29add35126b306ac59253578eba4cd29aac75d0b294d4e32c872aa6a31524974534f9afe06bc68a534b8162063c117822902424d2a9a6c56b019606729a5c5d7039d4d2623f84dca68f02c48d453458162063a98fc541263d4d0e03b80e8a6830ffc22b533f810e10f299ec12b05514cee033801ea673196c448533780ba03a299ac641237d4cce44693319046162a997c643265b02d4117489191221caa995c5730cf14ca69278216a64f097c0ea87e10f8a08f291ec6f90db2097c91e52fb86c64bea992c5fd076920864108450a64715a41ff9316a6434834369531f84be4c7619886bb02160a1c3e987cf0eee22240c5870f012a1894117531b8cc21caa7eac6d91bcd3e3633080cb1faa4a6c7c65319a34e0a1a98bc72b1042115a98ac2ad062a08aa989c37f020a12b2988c837101d4c3e8cd870aa61b1fac44d530b8fca226a984c831092d48f691e872ca60f1b6439453058a3212aa981c25f0fbd4c062b78590a5ff0cb429b809925fb042c0c552fb81b63cfa97cc5430b214bde8cd8728a5eb1f2441252f39076226a978c5fd07714bbe3f5888ca5db176c0e552eb9116205421252e981620652973c4af0956010c8bd52e580820722971c5d103954b862a48194a5bf01b41db477b8ef60eba96ec5d125b700dc0e64f9587da3e520c6c03b026205fc0c6852a81f7019407d52d9811203da96bc0fd04dd4a6e032929b02c54b5612087c50fc14b4e03491888f2f019c3cb52d18b5e1b4a967c7df0f66086a949c5a925253e4601283dd1f214b3601e81cca547177495146ad8d5a09ba965c0410bb60a8c0e752c99072132a963c03f07314b0e2ee8045073d4ae61058320a567188410552a78b5e167c36952a3808a0e72800c04320014a4608a801ea4c30a6c0e751c980da1e428d6c5c9070d21ee2e4887aa03b1014311501b84ca0b62807c60103c1401e2f380510046111c1d6877b00e94016418884c9fbb176c0e74fb98bea497a7dac26506ba0b627d9c50f09bd3ec62fc869c9f5f0ce48ca4fad816a10ea7d4c14702053e6e2e881cc9f2f14642c74f9189260e227b1c05f010529f62ee81ce90fb48f439348278bba0732403c0370391201603192908883048c19d8553229d10ee21d851308811fee5518aa509ce2a723d8c6430d391e5e127887c8f1716fc07c8f6e8ee30164951400980123d9a30ec3210447088c30e80848b3300b420c85988ed31ee43f0459988ea20a441391bd24262012254c6831fe911de2ff81e081a3081c2db40cf81a200140674473833613245dd438590160eb20dbc7b10f1504ee254839e8013014c0048fed0892020454b41398b4e192a042c08b04150026042800881f346b4303408580c247247f5400980123d9a02ac5f71ec500be2f785cb0d22183a004cfed00a602040048449005e0154440816902d6403c7d4405588920fbc7f08fdd0b0a1662017c0091fda014c04083bf2566201c404882b0f2a2114017816902d601541f78fef1fda11241df8a7d201e11ca02ac16b02d217b41d08053077e0fc47f78139027500be7f78fed00a6002444083ef1fd2015c224805301020efc7f68585152211dc25f8f9302ca3eaa004c0531fda00241df8fdf1fc20fb41f585851fc63f7433b8f9102d62202004c05300fe02041df8fed036e01547cb816902d61e5c1f683ef200e40447d78f992012002407c8493005e0dbc3b8838509ee061c2068843017e02143b447979fde3fac3cb87fa9f2f22041f68fea94fb3eb47cb84bf01f2498209dcfb314fa3e6c25f80f9027513ce24984f2870b13dc8d983848b33015c1df808108ee3e440b28fb91f5111de017849309ee210c42091bd242616641c444738b0a11cc27a8477082e3ec433e8fb50be23ef62e5860e9f7312fc5484fb788da2aa27c7c36106413db693784bd2585219e2a387168d0f0c1c0ca413980aa014c1df8fed010205a40b58f6d089240148038faf1f32066c09c901b154504e607c85f71f1e13dc42088450f26219c09c82b1254e477c80e90190d0e16f43034f8f8916125480c85d923be1aa417586d29edb0efc7f6900f1f5e3e3c9598585100e2024415884508ee13d427b86830d0e3ec424a8fb71f7a3db47dc50238b761a143034f9d8baa0e7a3cbc05300c60efc7f6808102d205ac3cb92b9201e3eca3cbc0550896472c2fe85f91f3a3edc81182bb0982) (ReplayFast.packedGroup 6 0x137c26088090b060ddc1bc8e771cf60fdc02c880302d6124c71a4809830606144ce899f003d13ce741802b1d0e147c29288e91cb249cc74d89351c82137c27983bf079e21cc73d44f3898206042798e0500fe014a279c809030606140fb8e4f23c6010473b8e351f2246cc27949358306147c29281810592058c95084da92370f8473f48e983d607c472780371c0920262df85c11cee011472745b180a2013c0268e7b1cb24a847204583803e026e0dc81bb00fb393c0f58e588057382c04d85290306145c0c2807d0056007c1bb8e771cfe10e420c8e8306ee39dc2d885cb0a2e14942c186970c961c4474b84ab092226ba2c1ce7f0a3e145c74f858d0b0626da015ce8300fa1e5404d85cb02fe147c28b8181101238140158e7b07da184434b8e9f0b1a39fc2c1887b91d2246c0d58986805700ac1e48e7e805720247028e0b0372393c015807d126a1fe45f48e7710f639fa5f4c79524e924d60dd8e5900b617b40dc8e4f03060604909877124de0ebc7208e9b096e058c16681e71ce520260dc8e4f037607a472c47958306061494147858472396203ec7851cee026c7058e7f2422106403e85cb0c1e39fc741851f0a2e1a5c74f858d0b06368203ec07d0f0a17cc4048e7b07e61e52404c31b062206140c085ef0bea094c074407d8f0a01f474148018782014a03ece77006a38d470585170a4a124c2568e7f242210641ea8d6100fa2a123c2c0450072010c7278e050f0a38d23feccdd0e8e337a3cace7f1c0a0f3470e80f124451e1628f852503e607a47398e5924e647bc2fa81e31d363904158804d1d06137c26092850f2a20249248e7b07d221ba04dc31b061208bc49a8e8b1c16026c73b80391c0a010c71a8e83008a393c109817f0a3e14940fb81f303d21e147438e731cb249cc8f785f51d36137c72081e309822b44616810b05d62fa23c2c0391c0a011472780430a2e14941c784af03ee07a47438fb91cb1026e7058e8b126a171420e94390426393c0208e35006e3814010809b077e0f7c1e394371d0d026e1c387fd10021e143c08075000a026aa1cc5170a520dfc21f8e0b1d161074184831b045e307aa1bc7911cf550d60c08052a867013494254318bea078249ac309063608bc29485171d16382ca18843d1c9e084c49a841b1cfd50c6184831b045e24e60c18185039a06e42d1801e926b060c0c289351272007a429c54d067a214a401c4bd100649ba31dc6310c7616da1bec37d06f21372a17c5d50ba612aaa16c61f0a5550ae8d4803b27cd50a60ab815d003d509e23f84aca84b081412b54238a624e8aa10c6390c5e16daa0fc6c10d8e16daa0ec35f0aee057c0d2541b8b521674369541987f60fcc2f991caa82f0d7c0a581a0a82b15dc0a681a2a827114c3ba883ca82315dc0a681a4a81f0d64330916ea81b0d7c0ad81a0a8171764800839d0172065a10fc5210a36137a10cc21f05e20862506ca0d035a288aa04c3670ec9501e8708f2d078e43eaa02c59d0b4e194c34e535b8dee1d449ad534f86861c6a029cba900a64d3a9d7c555275d4f9e2aa93e6a8070c9c9d951a7a34e0a22a00c5db03a14fae2aa93ea881f141c2078498a7ff1ad424d53fd8aea1cea12cc45f1a21095612c830f04a94fee092928ca7a70cec9e948558a624ccc42a405380a634529bcc3ff26f14fe623e8848a7eb483424453f38eb64d8633593f280a72ea49b0805327e94fde3a09216a7af15249eb53f58a9236249ebc5710b1d4d6e9bc870ca5ef1ba49eb50a98caa42a292ac125095932e6246884880a71524029925b1af5014e5d48a8127e232e492a935b096e4bdc6bb8193024a0d0c1748052a5ef30549f88cb90ada0d3423e92f70dae1b6467893f51aca02cc8d492e11ee2361c18283030e8e14e49c982d9110604cc0b287a5033a032407753f5982a4fc465c856d02f614dc37c93f51ae2361c1ff874726f24e4a97bd3f119724bdc9fa8d86a5ef1d1c29c92f727254fd66b891a926aa02cc6c193e51ac94fa62e881d0912318ac44853e58c56305e230889080a70c949f8854924aa4d6c0bb8191006603ac0e493e500a64fa40e18c16a7e70d942055255975249549b093f18a92460a9f7c8970e514fae09193e6a4ab2ea49ad93eb24a94fb605991a8a7d74dac68a93550b2a1d046c4834d05c2360c60a832706da1fb48b093531ae14dae2a3936aa7cf0d0c8a753598cc2090292acd1505c24d6c92a93e726b2361c9f4d35b182a15245d4834d1972360c54081c3253236243a3836d0fde46e43e693e91ee2041409282890d7635da9f4c0950166087c3168d64a6b34d645d453e7975206ac59293e58a9219f492653e3816606429f0c6bb050d4f7e243810294f7119c53d53dd806a020a9edc56f09be14442c751638ada0d6c36c9162a7b3019c0ee53a1a74222229ebc15305b14f561ad856d0e554f4e091818e9f1b1b647c653d181964bd612092f508ad4f3e19992ff0d761e8c44793b0a5a3174c968864ea79b14f438653cb83fa4b3a9e4c6af0911458e09a872d22c606729e3c7df0f66085a9e2c06b03b94ea6196825f05ca070c14193a9043d4f0e2eb81caa783075411d53bf84f2062a9dec54525314eee2a19300a7731094281858aa76f04140c753b58bb6175c38f53b383fa086a9d8c62d0a7a1c3a9d7c343237d4eb629e8854a757))) (q (q (ReplayFast.packedGroup 6 0x3d41298e9f12fe2672294c29d0d664e6c307409d807a0272165c0231c0a008c23982cb1c9d0df62e58598859717d42e581f31ce600bc165859906f90b2e18d831105964d94939437d8622147c017840b1d3e3a6c8f78e410bea172c28f85250c1e1a447488e8309be13041be44739cb2393c0f48e0486fb1c8c6f6407d82a605c2011c0231ce601f403b8023062e0c44239806105ae01747208e1d0302066c51182e7144102762eb8227039901f6015803311d21e5440481830a3e145c0c2818106fa007c0dd807d013a020c30885c50d2e1a442c98791121e39ec4cf8a13089e3b221bec17f03020de4450808100a639ec1be83a311bd0df60bf851706fa14a492d8583035606bc47545838ef62362294c8e7035626121bec51703020df492d891888e7060c0c2805f005600cc404847300fa06ec2c1801f06f214a41f8860c8a530604040891288e7017c015803311d21e5404e861286fb05fc0c08907119e06c448f409d8a3e145c040898a8047147c292818102d211cc04e81bb24e6160c26f802306fa21cc489437d8376060c0c2808100fe228400f402386360c440c085cb0bea0784307802f0c26008c04080e104ad02760b4851f0a4a14a404e85cb07da0df47ca409d88e614a41bc809d00f918360c0808300a600e4471452988e614a48d585c581d600aa294c4730b8a14a4040807f0f2a172c0bf81851ac200aa294c5cb02d2147c29284dd06360c4418b81810f1e0b7c459807b0f2a2fa4306869104a2229c2948e5f1cca26bc72e48b39ada020a2e2c47302d21714040851f0a4a13740c1818507e2478c00488b31c7e07ac72445c582d2147c29284dd08e6060c0c281811722014c47191e30012171471a83c91c4d11ce0b4818100f2018c02984731c8a391c1e48e4288e705a403c805d00c2018c2398077001605ac28b852511c622cc9bd91f5095d2e460c08e691cbe39941e7805288e7147c29284dd06360c4418b81810b9600bc3c7825b05be229c2948e6f1c36397c735844f08e514a62948e231d823af475c82390576130462745298622147c39f85290a2e14940c08cf51dba38bc15d84c903362e4267ac181189a38a471984bf0576313c67a86611a01313611c844f189a2df2453c51f06360c4412d852509ba391c70b8e3f1c86392c72684bd0472229a404c227101135b6019802a91d3060c0c288e8916735b40c08e271c3222cc2e28e5e9c3338ac0f58e1a9adb147c29485170a4a06047f68d6d1166386271aced103d63992713ce6303d63b126b0c60f2462190c05e407d80fa3a1a63ec5f70ce926be1e180528b8b3aec0f58e5288eb17cc307409d8306061404e40238b8a03cc01584e506120c6c11785c50a52145c21e8e7f0046018c0bf8e0b135e3872011c02b00160c2418d822f0cfa06047028e0b1c3a3a2c0118c7d0836291c51b8a250426032c7278475104e39da63ece1d063605fc188825100de26be73d8449135d1716272831b061200ac117805d00ce1712616c00b01d11716702802b001639640f48e4f1f3624e223ac5c507b211d49318386954f06b45cc4aa180ce03a2533caa512ff2ac43a68a7489cb13944bf8a669527150419b870c94cf0c6c188802b00ce094c02e818101cb03dc0724a4d9d0e0f4c73d4a138896112475e490f921e25f40d789c493ab01bc80749b78f721fc24d7ca1314720264541499f8a52147c28b85251c4e38bc2238e2289cb25fc18d83110056095c4cf806100d601bc16580f10a3e14942728e1d1cfe3a447208e7b1d36112c2648a90933f0c6c4bf831104ae267c0788e1d1cfe3a4472c844b047229224cfc02b0a3e145c03b898a933b28ac5268a9314ce2a8455392bd1f19262e2c7891a92ff25fc07986930a3e145c2c9891b830205fc48d898b140e06bc50b498b836206ac515491b830205fc48d497f8d2200ac033805d1c0a24e672c81f11d0d24d60d58a18916711240cd8a26914f113c63e48a182fe060445088a7035622ca48dca0d14e5244e02988e39226238c1e283db1d71244e7518ead079e3aa2471c8e31d7523a62d185a5003d238e1e18ed091bf237c48981ab12fd202601b89388f0702043094005883200123bdc1ad1315166634b860e8b07060c0c283770072007a04ec1b9006e007a002c3c1005a11d42cc8829000a1e0c04e44f3804601d21bec78f09bd0b360a98172859317d4307409b98162b240d68b7080b31864913402b80563a1c02c8e73013607e4702409b80563a1c02c8e73013606e40fa8e4e813700ac7438e8300b2382c164809b1ce50b260158e871d06246ca1a409b830605fc28b8525030a01fc00f83770b4639dc0fa8e4f039e026c71a84ad0312124c471409b86f239ec1bb8e770a3e0594965812b1c820df474b84bf0922275202cce8300563a1c705818302fe0614279891b00b23a6c1648e410b06026c954816b1cb238d40c482cd003e0de447384bf1cf5026e0158e871d0613cc48d818100a6060c0c2809b06ee0de41fb45839c1600ac7438e8309e6246c02c8e9b0592060c28f818506fa026e00f802b01363a1a166c1b903d6393a164c183030205a41668e0502c6008c25b84d91cf6178c028877b00e9016674381830a3e14940c281810dae0164164816309b60de42c142c982d2381416481f11cb1016636b8e870306147c29281851c82) (ReplayFast.packedGroup 6 0x37e43a38d4ea59b508c96682a4a8470a942ed82a8a827154431f871e85730d643df82b8a817158c40d8837099f115c28384cea79b4e4c6a753b186b2196c120539f8a9610da0afc57702be06a29cdc1f520614a1694282d89df7082c1904ef78ba6173434c4ee99dee3ba40fa8efa8c63198c3184d2f8ad234ba9c9d18d1bf10ace2f782b2a70315549f3829f0e3d4d769c08ff126ba3c229c0d38103e207dc7ec53918c121a7298bc569262d4e260a7939ea00f1bec2cc80c70af217dc80353839e1e40ec0f48ffa84430ce41458220a7033bac0f58ef4a6cb0ce436386470e314d3e28d80a501254cee32c8d2ea6730f14790531b84ca0b5a983c6612299382e02f8e0a8443088419052f7834a01948b452e9867204b405b818ea597220c95ed16110114ab67038e7503f23a22954d21b0c1e0ace2f8873e846f0acc11b52918d9a0ab2942c5ff00ce0782941c5f10de6168430752498cc2370a43ec65d1b8d08de1a882b7046e21f2732c5791cc948fe12b82510bf648c603081e29c7f0d9471f522f9e1e35e481d4fb98aca244a719c3630cd63ee4719522b8a7a106c386522382ba068a15ec23b05fa0af2627cc4f1bed394e2bc83671ca545f62bc80c70b3206948b486570dae04cc064917ca4230cac38551b38dd21cfa8d6c329064e2b4a8d5c3bf0c0d46363a58df0a03b05340b846318c6240728c0c12b0555267619c899d05494556175807c9c7f19bc3368e3ea06b189410d500f8c8608b2803d18f23ed3ee61b2866f04a63e462ff8be89f1b18fc38e4f698cae1b5c5f44f638ad24c6a76ec03f0959044e02e806502dd043e0898003021d3b461ff83a3089d3b2609582671d353b160df8e409d8319ac0634ebd83b646920d3c33906c64f4c8c080a5016e143c28a81a71d06007a75dc41d215d3ae628793809d5b1c0410183209d531fac21142b9857208f2119c14904653a8e02e80829d3f0d9c06491549d37050c9af4e9782ee3d8c0b84e9188fe495a745d1650e193a0e0c18267230d392e06f8e4a9cff1d9c2cc4e7b83aa40d273bd19d22f139ce1738d049cdf45a40448e169cd715e433c4e698aae14aa732c32122d2023c70b4e63823604b400f4d6d8a9635b272fc38b0875397623e850c9cb3101c70b4e5390c2019c8aa4e4f83aa409a726c1d505ce409a068c315060e0c6c0684e4b81ba007a724c117003d391e13486b29c8b0a9c154804103991fc643887f0983b18a460e4e438a7a15045974e4184ce007a71fc339230e465c13485b6935f152c1c589af095538d60488089087129363738a4c9c67094c71482569c5f00fc1fd40c1a29e03040ca40d1a32e03441904e2b869a0d245c94e238696388a714c06703c5030601d80c09c4f06548a7803b247d388e1a48c509c3b09a41904e1b8b4216743794e19933a0ab270bc1a522d201940714e11807e0e7a707c6af0b6d382e02e84309c0b0fec95683f09af301840ee4d6d871610da105c08f041535860e2822c9a030e2c2584cf585160c82627c7511be12fa62bc83670e7d2e4633785b6949b1b842db4a238cae031a510c7b92805284e1018622935f148421b499f8c4e4f324cec3150461262e31490a2930b109449cc7eb0f75247e19d914e8ccb199433485b692370d6499c45b18ef64e4227ec74b0b61103e27e840e9233151c9c1467787b619da3cac5d90f29244e1ac93888b8b156c2e2490f86c24bda483c47f24a923ae22f942291d30f34803480d8ada2032404c3551011239e2be891a91c700c48d648df8a724e4a2e3c3dd0b8d236619a93b088570cfc97441a78302069a1d6c5d708550a4e14983ac8277176409d4827808a209a467c555269d22ce1f78d7890e701bc43948a7808a48ba450c5730b2121fe0ca942b018120361ad8728901315949834795872e154ca054785867e4a423bdc0b127a51c9e05993fa8e471d9c06345059c22383c29542b9a2c21cac393850505721f7a308c30f060608aa306c33b03251716273918c8b630d3c99c45998af20d9c39d450d87fe14dc286458382960d7c16b452984a6095c044933a894b010c252937a8a4b154c0ca44f38c921c72272c3650cd61ce2218c3671ed110ae01e822703a10b0e21584310a550b0616182f7058107960f281a485eb0bd4179884a889f158c23e941309990eb607e86ac8277010c09d431187de21fa017c183030a00ba165c06501d103960d58d2080330064915402f837200f400f40239d1600bc011893905960274015806f005e008c49c82cb013a00ac0338e7b1c3a03942248e7e85973a1c0fb8e4e8047008c70240e5805e03945268e7b1d0e16c40fb85e31c9e0eb404e880d1c161e0427940e59d0e07e4739402f805e3a4401182cb013a3814072802b0b3201bc73d80671c3a113c165809d0056008c70280e50b32019c0788a9681cb03942e582cb013a139494340e581ca008c165809d005601b4032802f1d22387473d802b00ca0c44035831b04a2113c3c280ed14910396165809d0056008c18d8311030214942f985f50bde01c412980e48a4b0b2c04e802b00163e6c2e581cf003206e418b85250a52160a2ccce5903da39ca2c1c311062e0b6428f852509be0b2c04e802b00163e6c2e581cf0032008c0dc831b0a2e0604307802f0c261a5c3198643081616342db86b30d864b0c1f9806f00d2)) (q (ReplayFast.packedGroup 6 0x54e62af85610ab62f3aa9bc5d9073d54d69d68a34aa670da419040bd8026002c05e4e118c0216da21ac4351c2154c616a84da841308243114e199c320e62a97c7ef06d9547ea8e8f172a3e3cd2a96c33d0e3d54ae2aa871eaa534d7414a8e891c0e549e0f88e5a823f120c08f55258906058aa91c3df21bd548632094509cc7398c8a7551daa3a43ac1e39106aa3f0f14791551d87a60f7c86a551b8a6214bc68e5519a54610ea7d4c4871f51545e298852f150954563ea83970ed61764155487f8aaa46a4044887eaa273c140f6902caa2317342e882a6a9f353e4540550f8b9e0e72a86c5330a5e34faa85c6d91a8d5426194832715a9541e4048ce6aa0b14d4298852f165538660228e18aa072f1c2738bccaa0337b42738ddca9ff3fbc81781e91e0d53f62a88436a9f712b425786cb073553e62348a88a9ef169c70d8652815f02bc00f411f84ce047aa70c5d725b53ea61338fa8a62b06b494fc1af163d41465d2903f83622b0259ac5330a6a14c459a5003861a4812535c827095a0a8c25546c38d863912507ca6b0362283a7f1cbe906ce4a7c0d249038d8612ba46ac903035a2352466c1af0362233275dcebb2191392601d8e48957743e488b83d31e552a9e55d8aa716252aee0d781b115753f8619c93149fb717541cb4e118baa38427c7c26705593c46a708ba4808f049c0234ef986520c9c1958ad69de3018c67ac03701050a5614a8cf49ddb1bf41328f8e9dd33bc477c8eed03d607dc7744ef99de207e40f78ee89ddb3bb40f88fda9de33bc477c81e703e63ba277cd03f03d23c42778d0031fc607b47784eefa0a23bbc0f581f71df13bbe77781f11fc1414680f8f3503d2414270cc339007e010c70c54f5862a0c1c1564f099e12409c81881f91de93c26a7a8f0903de3bfaa7ac1f103da416aa6fd4df1a8d53ce133811702054c6e0a684dc941b0194033931a940f28340d881af140d53c62348854a9df0cec0bf8e41a32e390419054ed80c603d23fdc57d0ff553ae11c908ea9d316a42ce86cca9cf182c1cf452581661492a72d16527593d367a682131fdd538e69e84ed1a2953861738b949b3314cc298852f1b31537e2738d3ca9bb144408154db8ab6132aa6cc54f0855535e00a800b026153562b38135033918d61b386348f6b4ecc3da8912a9a70d3c1a68bd6a9a307f411e54cf904e4f0ca66d2530875532e2a691ff0e35466e489919b133d53268cd870ca98f097c6d152e5a4a64b940c754c583261b4aa61c5cb0c995306367859d23bd241e2a78906a97f229c0e885d7086d52f616883208e3b0d9c0bf86fd0686465c38e54bb816e52de090818e85a30b44a5b5437801a50daa5cc1690349463e2ba840a9c1f463c707852a8c6b060437e91970c6952de07f94b58d6209ba27ed1bf0c4a13f297ec32f25f9527e9f38115293e505a97ec53b25f952ce0ee8d7900d605b2a58c0c9282d52862a98121294152be8b98808a95b0cac17188df2957461490b54a9a2d608faa53c135247551ee0a8805d02e909d60bc947b04ea062aa3bc2e91a9d09fe0f8903a827b0d5409e420f865a083c13f827328ed529604a91a8850f0c9414354a3808208a2a50c0b90321527ea158e4aa93b0cac38654839e0e3c241e78f029cb3146c72c52698b3a520a6d1c1fd065a1db2387c3310e1d367e2d4926884f746e43b6827b042d307660e8da3187618ac6f94c1d9b3e189c60e4d9f9b3e30da279c34109e5526e1a08320a933175c325500786ce1bf40c09197200e46faa4bc01b002a038a803c637200d47368e69241095d4c0e1a89302a92b1ba49325459a8b23412a49c5ad0b6619c20adc01b001e02fa0a0c5650ad236e209ec56502b5001e0a0800702795246198899ea907167c33d5249a492520c64c5249a492324ca47c65918fd492632d9248a91b00cc05f548b8b3a19caa44c26b05b1521e1a4834f1a0d46ce1b091b2a90b17cc2db548390fa37d2121c6b504851da623e849882bf0d7c0af427584fa09d43b48214a8f70cb4a3d427984f20852a40c2e31a0d51fe241848104dd51f619092b384964acaa3dc7990f3e1f7c3dc82fd85fa09cc10a5479818e16648a98c7ca4770d5436c923b101151de3f4888f0e114a16a0b814b250a160aa3ac1d904a151ce0ff9195045651c601e946f8ba2073a17cc14526bd090e0e08284847f090c17c823ea8db173430785a90d9d4f8608593e0a63315040859318a8d71674367546986aa4d4a53ec04514f9519e2e686ce85cb0b9465182e919d10b9617282e7195d5196117822b28c700f47ee5461807a00ec152545f8eae3b02a2ecd0528b737e4a2cc6d91bc5515e1a79352972319b45c85455a2c24e5aa29c3270435434637890d0a8a30cf4364854d0e3d4b3619d92cca89f1cb401b82a491c70efc47152cd82464b349e952ef88464bbc9d6544d8b52183a6cfc62d1b3d395610280a71ca9512e2e885cd055551260fd825aa88f1d1c61e45a78b5e169c379544588fe510e1c591cca84706f40dd8252a49f493c384472d854a508c0e6421da49e08720adc6d90e5905560ad8155003d5106a1f806b04a1387637f8e1ca87f095c128943d8bf6078aa1dcc4f1a9d47862a591e0a8730d9c73754378016038a959c08f256550d6a1a8df68e3b15540bf93af200e186406346358aa21c7431a9006a86b) (q (ReplayFast.packedGroup 6 0x96e01680050b86096c7038e8d1d1202742f78e0d11d23a5212dc603000a02a618f8a7c805b096c7038005104e189418e830b045e141473e8005104e189418e830b045e11c401684491c3d00b600285c3005a17dc2fd88270c4a0c74185822f0a0a11c405480b501021f52054c313063a0944185851d0a2a1bf418c85231cde136c2c780a905be298c5248a9b1522075436c8e70815305948a78a16805b00144138625063a0c2c11780a907061a740168471070a2a54ab280811add11c60028a7d008a0ddc18c8523037211c2016c005104e189418e830b045e14140168ebe8a0b001441383eb1de202d43ea402d8c4a0014413831d061608bc01683eb1cf911c602e80eb011203848f182331c92040a016c005104e1f5405a8ef1005902a600288270c4a0c74185822f04b6170cab2851d062617bc2fa82531c0e0fbc05488b2870b11242238e3084b718941c280050b86096c6368fb084b700142e1956504b617bc3048d711d2a111c73e425b800a209c18e830b045e01cc2e195650a3a0c4c1fc869d0faa19a4054c0b50152096a1c2c0730c4a00142e18385290a141429383f908e1149e28e85230bde17c426d8e951d0a39f474e8447097a36ea282c6811d1217bc74a438580e61894301838508e300142ee85270a2a148c3ea92a3087a4ab4a3184379b0a4a721c2c60300e6001453e85dd03720fe47088384870f3614257438580e60c7e18e831f062654a495643838d0a1a0476c425b9c2e014a002c38304b631b4002807307f6475a12dc005070631b4a938e88800b001412d8c6d1cf9096e12d8383800a39f212dc25b1d12381c1c18e8d06f21c0437f81b90bae16dc2fc8e94870739e42f08e810d0655942df860710c646f47b783830a4e147428a85230a090e0eab285e11d021a0c2df860710c646f47b788651056018c01b8379086e06e41c2830b0a2a38543298e2d0896481a12dc3791d0210dc38086ff0a2a148c0dc825b07063abc76c84170bf216dc2ed8edb1da612ac2488ed30a3a14542c785851b250e0e73c81b9070638442ed8e9903720e0c70885db0a4614542558e81082e10dc6cb84911d090e0e740841706f210dcab287010dfe145429181b91d2a17e42db85db070639b41c38e668707179474c8e8508e20e0a12dc25b1c0d194e07580892466007c08a914e84b73a0421b86530bb6096a238d1bd08e1096e34086570c4a14542918e790d3a3a6420b825b1d09194e01b8e810d02195c312843706261bf40dc8e11039a39e434e91a5082e36a463a86611b1911c64319022870f12ac2488d9684b712ac2488d94805b00dc32b9565063a0c4c67a8ea31cc2389412d8239148900167408e79086e1c0437f81b9000a00b42e885ef0b6e0e1c746841713750e1e38086fb0d22192a016ce79070e105c20c802d1dae0274709402d9cf20e1c20c802d070b0274706402d800a39e41c384190ca6178c20b802d0cfa559470f8449070900b621b802d1dae194c23843879d1210dc1c3802d000a0e84ab2831d06161bf42388653012a08bc3388037233e0732338ce8d07ea1a146b144718e020c7418986fd0ce2039c2fd8250870f3a2400283870cfa39e4ab285e30b7e194c2388e1e8ca71e5c7068e5b007a0e840f88e0700ba03acab444719016483a1c3ce790cfa559474485e30f15001674a84371cf2111c002956d1d1a00b638086fb2931001621b8e79139a19f4ab586a11cf2027400284191c19001673c8447013a10dc38086fb0bae194c10680050b7e55940168387237a11c2002c0051c2500b604e802d1c1911c622395650df61bf441484710afa1d82ab5c4371cf21a744e6c4470e021bfc0dc85d1139a174422387010df655ac3258e8d2adb105c3408d8caad755943048d70939b27342db556987e2020a907c0570892483aab3c693045d141676a809d0a09498637e8ed7257e4282000c4bd0002200a758ce5b03de39d2226c44d10910e167168eb100ae16fc1c24d85808249826bacd750cba19846c24d759aea196c6b744378a4e145421c809d086d5596ab28e8107923a12ab2ce7d290a3a041f08e84a90b3a24636c1b90ba231b2708c7010dfe0de47084c718d063a52636c7010dfe0de4a424a7398e219646364a2b926a29d250bca07145629cc0d58a16aac7176c36655618b3a1bb22e1c7010dfe06e41bb85dd0b6d0e0e2e18491082e0e0a67ac06119e92aae3a69396950f5584555862d150d55863158629151538fe37e8e3ea8c70a74a3151878672461c7568674aabf079c81d555da5f619d28b3c54322cd4cf613282eb2679556e1b1857923fa06940a18e4aaab314d450c55578c7e1d5c38b555585c60db2aa9c1c31fd955462f983b48c8b1914362871ea743237c35d93a0a863019ca18554f86b60672aa6c1c90396002c2ce81e2a4ab153c92a518d8e9a4632a6ac35329a905062af81409d37046474d4e438a66390a7b1c3591ec5552e2a188a086370c6c0118625061208ba98ec53926394c9e1a893268a53508c294535b86564d6a91ec35524794d2e19f934aaa930d546255547869e0d2c1a48c549e6b3c5c1eb8f34a9d70a9c80082a49ee73dcca75902eaa8b0cd438548d586060b62466c8cd11a9550e0e280469d170cac74555418026002c062553f964a13ac5ab4fa9822e3ea2a9ecf0503d240b2a9dc1b11749) (ReplayFast.packedGroup 6 0x263c53fc75313f929ee3178a7b0816143c28d91bf060e188a53dc303061e46fc2898622949b29348f64a418dca1cda51ec461268128de335873e8b7b17cc940446f88de29ec53f446f88de118c54a4527950e28dc51e8627148114162de951f0a0a149c78951e384ae508c72551d18d2614a205fc013001602fa82dc0130016416a8dec26505d60aa287dc6f70a721f8a283c4210a0e12622c9c5730b2542461d18458a1030d8c06d81a0a0b715cc11980d70345413e2e691c0a0474dfc42440fb81a603ea80dc6e50dbe16da221c6f90886111c3f188950e4900be0ff8251232a00bc11447378aea1cda805c5710a8e1cec2e4840a9f8715c40734fb580fe01e400f4fb1811200ec07d4f6fa2d23db618181949e7f151c2b98343229e4b84a158f3f034a022407d45c98bee46fc30c8e84800b172424980049ec301a41db4f5f8876229c7f64f5586b61d0c9a94f4988fa156c26645938a8a164a150c145029e02ba112c03d044a0a84a004eed8de63bb4376461b807e10d41cf83778bb21c7a046c61b011a0dea07dc37701f53b6e1bb955a9cc70ddc7314ec586ee3b12720c3771c813b661bb94ee9daf0ddca654e4986ee39220aac37702a908ce1bb82329dab0ddca4f4b9186ee2e42725c3771c9538fe1bb8e3e81a30ddc06841a786ee069a526c377149914a61bb85288f0b0ddc3c24ed386ee4e72332c3770cc93afe1bb94289d630ddc8e84eaf86ee508231dc3770c753a761bb941e825f0ddc0974e9986ee4e1a2d8c3770b613a561bb922c9d1b0ddc8ff4e8586ee47da2dbc3770b6d007e1bb801e9d0311f473ec539274111de01c839885b311dc16c81dc9cf3220c73ad1611ec539c697884dc9cdb195492084ac9cb717d49184e5180a20f447b64d7580023942635ce5103d6396a539d4e50fdd28366ba8a7318d51f9e1bb835d03fe09943f38e83030a0c6ca30801f141a51d239ac7350dd92ad618a83070549026e55a809b15a606ac5bb421983860862057c377014602ba02cc3770156402a017c3770bae0162015c377005e00aa733cdad0e9a3492597cb2f1cce3d6420b8f549ccf106c20e90de965f44647af841921d903965538bb101ca2cba5b8cad30c562d7255acab5035a06bc5644ab5956a06c45b84e6185d63ed271ec325271538de1af814b05d6406a718d3a527cd38be06d94169c5b20c4409444d8aca1be423e852f0b16215c8b088370e521c9426582fb089938963b284f29c3f036c1b191ce9c2b11bc23889128b7f15dc29140f98b7e03e2709c337031538462af89129b531d149d64881910236a40f3939a9c1b139c238425b84b63fb2703c21321010b1612382c49b6754f47f64da9a04e07ac82d4d9588323d826c9d07f20ca0f14837452381b6148a6c6d4c927a9361606d91fc9adf0f4c78a4d638ea648424ddc365137533d604080f498eb18fc9d74c7188c20ffc9754c6d8682190438c4aab86824cd2548c1c31fcd2916137947c939b11849d149bb8cd6095a0cbc343032d26960ea904e91d30d9ca0848c78aa64f8a43bc32b26ed2196198919111bd218e2bb931a905702040bb48298a9a12b2405c45f10a91e2e8b288de8b47157c5554471a3e6162a1bcc7a30a190dde46385a306f20ddc23842c7858e41c2380c56f09b9168e2d189a48cd341d47f582131e91170e18782288b47168c1bc85c30cd20f0c1ed83d521f51af62a485908ce341cc1ed90628cd30de41bb865321ae0f848694653879e0f2487046078a8e4c022ffc363282117be287914e8b5717bc83845a3877e16ac2d183790bfe181c30991068c0f0de42ff837721aa0f5c87c45ff877e16ac2d1861306ee17be2f790df078a445a2f7c3cb078243aa2e1c3bf0b56168c30945bdaa3a0f441f383dd21ad149e1e183cf1e31148e1b1916887bf0f7c99c450587aa0f0c79044e38a824dcc549447181020fca224c521273d06260198e2e821f062408742c7a12213247e140f99ede0f5c07c42c5858e0b1221bc6c926790e1e19a86290a661c321c2c5d30e22490a1c1cbcd09d22f1a18fc4ad26d212ba18cc7d5016a209a189c60517b1096e83f81f520ad02a630c948b0c9500b66f886051afd0016018838880033a0400080050b8602a401685ff1d6100b612d802d000a000405485c32aca147428a85231d62180426d8d7b1b7a0e2c6ce845f0b1e378a12dc4b70626096a054c02d015200142ee85150a4647d41c34313815200141f58ffc805b147400285dd0152138c29185c3005a17fc26d800125861c041bb86ff244e31c441386030f62379c12dce7d1d3a12f4742402d800a4b0c2ee80a909c600043018827005a31c43d88e7d1cb63a5474281ef088e39d46d991f51b0a3a6424a8e36805b3a1400285dd000200b412d8e371b0a3ac2016c0050bba02a427185c30bee000453e82712aca1bfc37d86cd0059096e00285dd0dfe1bec24a86cd1d3100b674c85bd1cfa396c74e805b0d4e49bc43b86bc800302a4002800107de3a22000d485005a00142e18a7d104e55943ea92a304b639f4095848b04e20c2c28e83190a460aa474485f10c2a136c32192611c7a000476a425b800a4a8c3ea80a90bba148c8fa84368153096c05494851cf902a612d8e7d037200142ee8e110c0602a212dc0050bba1c041bb86ff04b6489c0168e8d1d2a027422380f7152d))))) (q (q (q (ReplayFast.packedGroup 6 0x5e00b8011037631ac00285ad037a16d400e90311f8a25c415d81d521321bbc3988757115e3b6446848a3837206ec4c7935d02d216cc17588c3010227dc0dd800518d616b400881bd002e16d400e88a320623a1c7e2897105764264377873124da3b64720887b067a278a451c605134119ce0dc8ff88b67263c00285ad0b4a06ec2da81b90b664d747a2837d05da36cc33989fd0b0a228c3678f0d119a27ac09289e2914700142d285b50eba1d5c9c0887b024a1b4c8f947f99ada1484a214673837206ec2d9935d1e8a36cc2d285b50ce64f9c3678f0d119a153c92b89fd0a3216142c789ea8ce70bb4002867327391bb60c781910606143c0d245b38b66001417686ed0ece1d7c9eb89e28ddb05a40b582e1000a1d0437686fd0eb622bc9368361114624a443d88ff06564ccc90b9185000a1d04463892911f6250448546ed800a16b40dd85b5037e1d844f18549229e0c0c16f925b0dd916ce0b5800527ce0bb42d986738eba1d5c9c0887a8b670bb40b593e702d200140dd81bf0b660b7c33987591f4119ce00285ad0b6a1d94376854724b500160dd81b90ff219cc45f898f130e24940029260924b19cc492872126aa258a492c673124a0d0c5004fa1a4da21ea500ca0111e64dac9c349258ce62804956936b124a06bc4f549fd837606e4a7f49878ce64d5446185ad037206ec9c18963115e005c2da801d01ea03a42bc859906ce45423fcd261270600160b580048ee3152494c46738ff21dc40dd81b902d619cc9c147f98ce649823b8c0050ce7261c4fe898f0ae21af44f140059f4206ec0dc938324c219cc81d8ffb0b5a16943099275077e0fb4836909320f600142f687f924261dc40b48fcaa2df0d648b753e38c5a42829f0c0b301ed4f7e2a4925aa7ab278c9c353b185c2160a9d3c57324a129ce539905ea743141402953818b5a06ec2da81bf06be50440a593a0a67316147f64a738cf20bb24f7c33b0a4926ce0fe93b092c7263c99c89ea929f0ba44b1492993de06bc49448ff91fe06bc4a74941869a06bc1b689b314e627ba47dc8fb035e2502994c335275a18b4994490b92164eb447d533382fe0cfc8cb49fd93fa263a543c5332666237a53fc889111e1f3c3fa93a6930f2a1c53f8986a6ef06ec0dc89daa697209c996c04109614c6e25a9530a5df154438f46198d42186435142d3869e45cc9a942cf85a60b3c19045ef8bde069291ec26b27bd193e2d7864ea45b14ec085849aa41f18b4977442d82fe15d423f842d120d47ce1a1952a8b9717342e587169edb068c0d0850f1ed90be60508e991d620be218dc1831d320c6a813ca7d08753d2e2ba90269c0f381c7a5517d8ef64d2a7a4c4e71e910f7e1eb83dea04f054ca4a4e118e92384253dc75714f51a4634894c29e7f47cc79f4a3786ca28da807c74b28ad10de19e8436a0170f2c90746458aa21912803c5cd248510be2b6954e81a30c3c068408d885e02321c3c74f070d09ee1a8917c84eb0cb413d420f8426083a11cc33304e908de11c823685731be415c4fe38aca48f270ccfdb1c31398e19d8e6285fb0cdc9f042ef85de0bf2110c00104413bfe2bc8fe2852b000414a431d8682401a068c31d01a139ee2ba901b0e751ace13686b290d31d5c7c640fb90d203ec8fe49c59cde4fea4c6c7592015251e1a086492659234646889470362278c4a7497d816a403a4bbc6fb293523de1b2832091db097ca5348d38cba429a2d9c8bf0b5a16942d9860f0ce706ec77f903b03d6426a2d9c303118616cc2d285b5245a19cc2aa93470a4a193c38f9381298919ce9168f4511ee230c0dd81b926ba0204339898d12ee18144be467391860b841a388bf0b6616b40dd931b26ee409c33993a5138a23444768e7b11a5271619481b106da27143f653a58a8e48d298dc35f26ed23de1b3875910f522fe4c789f70eaa27ac3a5936b14010a1e171825f050d22be0dd81bd2635228e45188bf035e22ba476c8d111da196c47b531b86ca4c6a9d1c74510114e8637682dea73b278c9cdc8f3270f06c44f549fd93fa28024f1d38713c615bc2d685b526ee4cac0a686ef09be144491a5377a6ee23ca9c3c8f313c623a49bb49e391e606ac49289e30b5a16d499586f3270e230a442c1fd0cba22143fb53878b6616b42cc8be90eb655729bfc65d25e9278e47989e326564dde0d5892493c7278c99fc2e712e1278e50089fd267e278c4048970a67f4cfc4fec74713f94cfe44e87f5069e23cc194836ca67b150c91a53058a8a48d273ac57127e527ce3688543260927164e2894f1cea27ca99cc74d1401358e2998d62a55b060495653358aa2555a98dc66b04a5409e0dd81bd06c6409a98cc55f0e554bae37c81fd0cb60ae2956c6fd06ce465a53fca7f13d549be5f486950b31065e2aa8196a4c306ec0dc8ffb2abe418290cc1c31fed458e33080cb22c53a260fe92188f431e8497f4c6b837606e46358e88a4670204461522d837206ec81bc8811e8b16b42d2860e9dcf3d1477381e91e8123364fe88cd12c53c367fb903703d23c32813c0db04a13bfe0dc8ffa93b73f9c77f81e9204d233635d89da90f7233443d52279ec6481e8ac9216a3ff151499f51f7826648ea4cac4e9089d25f64ca898d12fa524c32c8465224947d612f82e3263147ce0bf86fb0686465a8f6c765237d2a5618182d6950f) (ReplayFast.packedGroup 6 0x1aec4fd479593ba14dc50186f906de0dd41b9892702f615b4424882d110612640828e490a921e544ff874711be247c4b2479582f6236c1b7837506e61d741a188cf0d6a1e5424b8eab105a280442447058e0a125a410c98f25911fc64ee89e50aca1c8437c88db06de0dd41b883730de225cc36c84cb107220bc3f1849902f23ad408288f5258e3dc2271d19127591156802849885730ae422a874b069a20844e5445593d6115427189fe8d1f25043f8868e89c74dac501445586de0dcc74f42b989c6115415c936b11f20d3c3a5882111b90ae627191a9012a249c79f836306be0d9c1a3867d081a236c15c93511182280a15cc36f057226a44ab894508d618ac19393b31d521eea15cc74b1042252c4b5893b03fa196c315832727660ae43d9482186e20dcc230856910424d4a271c9ff11b60dbc1b986270ea214f4195899f111620544c6841e88ab249c33e840d132a115473188c1117227a4465889f1191115697d93a5132a14fc0bc840d11b61154526834f1722266427189ce88ab265429f817906ea0dc41b989eb23fa27a40648955139e0d2c32e88e908aa279c40e85630fc60bfc97a499591b60dc41b987410ea23a144f591fd24da0324099936b134e273c474954b13ce26544ef4b918df20dd41b9856917213a163a58a0293d7236c4c6c46b131927a61b7837313d5138e31384e2931b11844cc44e386de0dcc23584e291b726344939305246a23142b985231d5e3a1433e80e713d226441ba83730a5a15242a38a4d0aca236c4d588dd139e189c0bc935a949b255c50289bf13a221ae195875108c221aa4f4ceaf1d0a19f44c88a4d0a8a151c76989e891b71be41ba83730ad2196480788950fc605e4763846111b527a64f489b113ce189c60b89c29da7496c2ca8eb18a8e1d7a757c98d124e15c49b588c50a463a144c8927d0b2a4e3c3a089cb11ea27fc4a989b908c20ca4435c65d10d53a164fc936d139623147588e850ae6148c3688991131a0dd41b989ff1406254c4ee87470ad23d8c44a90fb02f23aba758ce85274e27e274fc32b0a7a189c3a88eb0913f0d9c1b7837106e6151c3ac831d018e3cfc4548657113e02643158423101e206c74f8454918322e42b488c09d7f0e3ca134eb1a6e6267a487c26505d6243a757c92724fa23d274ec461262d3a667b1856926153a369d6862d111620542134e87905e126235ec5730d793a164c689269cf718948f9498d931a4dac5018991131a39ec0d588c513724fb447a48e593624fb44724e7b8b2a26343ae8741139627e42b6837106e639ea460c37106e622e445888c11cc620848074e7b88c24e34410c6591041235e4c093ab11ad26364c689909cc722e445b8461118127263a08594931b16544ff832b06de0dcc3a0898d0ab213e42b58a01271e26ac3ad89c9133e189c4458815084e025445c8e4b810203da4c6c74113fe1bdc0bd837506e62634424888324221ad472589dd11be25949f88e489c971b4428c92571c9306ac47a4e41810205ba707c10502ed31ae37484e097234c2c9a94a4da4b62792500c56b0ada27424fec4070b4927de3138a9293d7189c271498d93fe14b42a0853d0a7223d44dc89dd131a4932451c8f9137e1c9c465484d86c2228a27dd3091099127624e84fb0941278ea1a89e30ea61d3470149e3a86a278c6ad41a98b6e06a24f1c7451ab926860ff830504d608ac8ca803d0039263e1b983750fc526361c5854b024a49543fc92950906120415d80a7117e18241fd49878cc24c5a437c06910dd25c62a3871e8d0f0164343809292c7045402c494f99aa375435d8df692830c9c1b6487f868621fa494c6250e824eba492d0811419242e3a5906091ff081404948fb808251ba17cc0b51d71001600282f88637001418d48f3800a39ea07dc00501f523460028fb0919b001482d48c3800a293245fc0051f690a8600282a0915f001480d45c9800a1722451c00513191f9e00287e680b3001402c40af800a02ba43dc0051db5216e0028e628f0b00147074783800a3b5a339c0051c9105560028154846700141194665800a3b5231dc005172116de0028e4a834f00140d345b5800a3b4a2d9c0050cc916b60028ebe8b4b00147584473800a3aba15dc0050c750a960028e9c825f001409741bf800a3a620dec0050f0906ee002885a83730014746419f800a3a1200fc0050b6d0076002801e802f49ec38d40118a8a163c28d872701664df48ff4005837606fc008898f000a007400b833b067a278c0cf858310f5067e00e933f131d007646181bb0372004444085ad0b4a1e0c9bb4017929e263a002c8c3000a263c0dc80110b4a16d40df8017003a0a94153812302561b343ae939a803b263c0dd81b9002222042d685a50c2602044a79376802f06ec0dc90370023230c0dd81b90b5a16942d980170c26020423982bb037a00141be915b1e8a004400e80f501ee031433986fb0eba0cf4a099197053e05bc0cf887a8ce723cc9ea898e857716cc2d285b5037e06e419d81230ce5005e0dd81b926ba48cc45181b903764d740b485b305d6005c45782bb1fde07ac81748af837206ec9ae816b0b6616942da81bf067619ce9f5860d25210aee2d982eb037206ec9ae897102d2228c00b82bb13420f8481642bb800a16b42da81b903d607547d582bb0ce61bbc3ab88af11a1)) (q (ReplayFast.packedGroup 6 0x27fc0ae8a02920b06bc493415d82ba247c49348f98eae4ebc467862f0372235e3338a40825b04b44f2480b8aba202a096ca03126604b40aec1af132104b64998927118a1c0c37b836f24da05740ab91fd00b2034c4e3895313ba272c2ae88d7020a010c096845511df259432a86bb1d65235e299818f13220cec3a988ef12c920e62a7853329b2064404a8998902728dc3b34779a9564eb208dc48702ae046c96044fb8a620dbc1b984fb294a108227dc36f06ea204c4188e30892f119c2c542fb91ea23144c682b905f64eac8e9819327f60c1418180ab013e0dc424b84fb137a14c44f844fb857214cc29e89b4892f025415c836f06ea0dcc24b89f1136a24744a186f702f6159c3168849101e109a24bc09506ea0dcc2ad849702f627fc37b81af1092203c4d444f9828a053c02c4497925a24aa1b8ce9b138e08cc0d042fb931a235c24b93e72856045427c84fb06e2245448f89d913c225b437c89810db21d3417d4371a7ce46a4082809506de0dd41b88499105a20cc41b881529b61de4486885112211de69f3811523520254a15836f123e27643bc86d912d221444b5477986de274442889be89f74f9c08a810528560ae41b7837506e2275c48e8499123e276441689f512de20dc2b286d9099513e615c88f913ae14dc4da44978572125c29684f909fe36648c184fb13e1125e15c836f06ea0dc424b8105024204543bc892b13e2277c4e389d9093247f44ba882d140a20dc36c94da8ef3125c08a8121020a0dbc1ba83730dee20e424c882d106620d441b88150ef224bc04a80b1120a24344ab88fc920b02c404a82b9125a26a448289b4925f048c08a8121020a0ae4497891d12be276435d896f050e2622497c11502420dc47a48133124e20fe4e38f6c90730ae44eb8915138e27648fe896d12c2278436c82fa892f0ae41ba8371092e275c4ef8915135a156c496818f0dda260419f81330ea624f4266883f2759125e15c883913e226d448e8497120a262224bc2b906de0dd49e9818f12be0cfc35d8943092e487c46c490585720dbc1b980950156027c0588233128642043168951084e24e4a01483986de20e449589bd1326241404a80ab013e08cc840926d12aa273c5028973134d24161b883730322063c376850f060604cc8b480c9139e117c22748398ab60dd41b8892d27a6063c19f892f1072133409986ed120a24043a9898e925f0dbc1ba882f22ca125c35d895b12b224bc3a993ac925b1bdc2ad80950156027c058899904664204936892d12f626fc49b894913561d4c17d81fd0cc21b648b794b112d124b61b78997126224b449d89450ea6269e428930d1ec5265e1b783730c5a109c40a888b275a36a43a9899693330dbc1b9890511fa24343a98e8c91af26344f488d711f314bc29889ac91af26344f4899911f220b44d3836f06ea4f9c0828499035e235a47cc9e91332159c0bd837506e20dcc41b8849099a270447c81af12f527068d489a691f323e49f389a691f302540828963138217544f588f913bd27ae22f89ce93830dbc1b889c093d326642b3817b05720dbc1ba837106e627c44eb89b523524f9c2ea853712c6041424c882d106e212426689c19d4a066c0348e209333159c0bd82b906de0dd41b986f71332460c9e9877b0a5a0254424880f135206bc4a18957136926a61b783731262255c4bd49998ace05ec4cc84fb8572275c27d895e931b0ae42a988c50e4e02cc8c191a9118e528408a894d135224744f8898d13ae257c0bd84fa935304144d489ff120a1d4c4e0494d832a0c0c4e381a11ede05244a68232938f035c4e349d9a82e20844e3c0d3003927061ba89151cfa24024d4c55b1332269e0d78992933305ec0d7898109f625624cac3630b6e06824c7c53911dd263615c8563138d13ee37b836f06ea0dcc29c86bb09f511561b7837506e614bc22a4987846649b2410c0d728190bee2ad837506e2536c410877305f64fba4b9c7530e9a28124b0c9df0e8a27824abc62d084d254e097928c929b146c34345d58686155430d8197008604ec1cf85d523e5252e743889492670ae44f6492183aa0b0248fd26d23524f9c46891fc91f30dbc1ba837311f124260fe92f490430dd41b8882091f314dc470c4211c5a1262202c405003d23761b783730a7a4dcc9d648db8ade4e3a15cc2b9132123068fe92d31dfd227e2d2801d072612b215cc8c5057226e42a29235124e236c7248011a94200423f2ce8b11291e561da83b70b3a002c1cd42b9857227e49b682b913f24d5446087951406227c9fd91d3012a27fc46d836f0e8e1f9448488fd241e117448847e58a7a1be446d836f06ea0dcc0bd856d0fca212c4468815275a1084499845d127523062b986d10f291fc626e85fd055d1e563ca857305721fc44ec89e124a2277c3a3853d246a1524470817911764bec4a689c10df20dd41b98e988fe31e5491a85370a221e5446085730cf2103446d8a03118a23743f848ef86de0dd446f86bb244123063ca89dd118a236c50189a3069e4bec15c837313f223044a993a7282a27fc06489cb0e8e11744c348dd919a49640a692ab09b91e563ca89dd11b6227c2a4925b00a6230627489e4913f3924493479594061be415c879513b224842b6889f035623ba44fc36f0a6e0dd41b9817b109220b424c8105092e152448f93e712c2) (ReplayFast.packedGroup 6 0x28f2498c36303fe0cfc48e85ef132a16dc119934f22d117be0a181150bdd24be1c984b0925b3d8c6de492b860639ba210c38108411dbe3b78cce923b0cfca5d49178cb645ba3b7c6bb1ba104b63b7812c922b2b940ea8b08921b16a42d7867517d1241631386291835240637f91e691fb040c00e48f58e8e37b2477cb5b1ec62cea2cdcde91ec636ea096c12d0b351dbe096876e91cb45647b1476b871e12c2387c5390d761c3a392c3f10bfa381227fd2c70ed63dc213ad1650dee527490a84ff04e9197e2ae8dbc8bd3197c39285e908a1232e2db8e549193157459d48c59c3a3bb245ec55d1b8122ee1329284810b021419048b78132500a458c5b5134122b6330845f264522ae2fb86fb18fa461c13285a691530724976934a857b1f5c3df8349057922963ab8aaa857b075415e48a380b252da27dc5fd09f51bb60649414861315d423f854d0df61c5c8df86c506060c24479942d081517262ec8396825b04b449981b1132115fe2a681b90e2d13ee8e583bd08ab01a4218442d8eea116a1bac63f015e3ae21b9c4851c8d0c2e49c93b28573198c53d415d8dd228da096c2b913da23d40ae812d061626421b7c3b307e50c2e45888c505f6241205cc0a70172007217ac05923510bce39785c8834f064c181941082bb05749d589fe82bb1bb429986f7025a0dd41b9857f02ba0bcc441884902f60c2c0d382f509ce245c455891111d2232a185c53306e60dd437b812d0afe1bb41798883109205ec0ae848b03264fec45188b7061610b4393891709d62292179c15d0b0e14cc1798193024a0c8c38586b51d220dbc4bd89831a0213ac4bc436f85e60494299858703260c8c38586b51d22122c0ae81af116e1c9c68088ac85e705742c38991035e069c22082f511be0bcc4b342f5922a244445d42f389ce237c4ae88e91201069e4df890d135a23a427389b082bb16142c3857f0a661bdc1b7837506e6057447781a71092203c210809508a9069e0d3857f0b0e1614477853311ca18940ae840d02f622a417a8a0302f622a49618587123a00fc05282f3130e2452179c5330b0e0bcc38586b511be25940918fe085eb24f44a288fd09ce23a449f41a78afe161c2c288ef0a66057437b836f06ea0dcc45e80950842203c40a884905ea1c2c35a91c514060dbc0bd84fb0246460c71c850f092a24f448a80a50ef60d9c0d38e1689f713ec4ee48bd8afe161c2c288ef0a66057422ad3fb27a622f427d93fb127a0cfc0c78981024206bc22a8915119203ee1b380fa91df14cc472862502ba103437b836f06ea0dcc441888b109220540bd8421012a4fec9e988bd123a23bc495891491df0dbc38188ee923b4fec961891c917b27844b388bd128924769e993fb02f614cc48e892b11fa240445ec33f276e22f2495c367282222c248ed3fb127a245419f823124da063c1008121046522f61b783750d76237c45ad21f093d22b645e84eb11691bb609686ed115922c64f284e713b922b64f288ad09d6139c3a28585116206bc45b815d1152266c464893d0162392a454d1d303264fec454891d11f922de4d6890d116e249e0c993fb123b0c1418180ab013e0dc2458c98112f6474c0ae8930915b279427584e7115a229646488b50716064ca5093fb24aa22c418180a70a32120c0d7801d25ee2292456c0b3122222b40d793fb1301244646380b30aa62442456d3fb1159245e29986f706ea0dcc441884902f6245c48e80b3117924762a992b5117a2446a508115129923961b7837506e6107c40a888b05ea1c32464c8bd09ce22ea456c91709ce2452376c7450abe14cc37b837506e61bb40c991d327f63a441818323012a1ad4a08870b110621240bd899901662292376c7450abe04b44ee84ed0dda0534a08941505f60c0c1a383631192239403480e30112065428888ad24b123963a2855f09c222b636b8729112a459446f88ac91bb02240b7811300660072464d415029a048c9e98fa902de022445f89a28ddb157c29986f706de0dd41b988c90dda11049e98095114a05ec4248585101e108445b48c991721bb645587450abe14cc37b837506e6212437648b982463ea49e9805902a201dc0b748ab82f6249a376c88309f7237c4b24455835e22ec48a82fb89f650540908115138d057631688dc825b0bec47a812d126611544f288c502ba1bb241cc33f26891bb646385330e8a157c37c837506e613ec376817b035e2124441883906460cfc38689310c5a25ea41cc74509f61bb4299837306ea157c37c817b1092215c2c58883118e063c05889b91b52117c49d46ed918e14cc3a286ed031e025405889988ddb231c19d88391202263c48a44fb829a5044a0a86ed061a0c0c06b914f29ba01620aec7450abe1c8437c81051172010c09288ab131e05740bd8123022a13ec48048b9820a22e448388aa91731c0c15c836f02ba1d8475b48ab930206bc0908115122a13ee4e3941488ab264409689330e9a23d417d81af08aa279c45e93ab11ca274c27d845f138511562af86f906de22ac49588a527ce4eac9f68105122a1754753845491570534a089415061a0c0c1b181931192048408a88b9138e22aa464d3e70dda453c46480ab0a22040c4e348b986de0dd40828121022a271c45d88b90a5e252c7b1415d86ea0dcc29c900506de0dd429c8498825b24cc17d88f5025a))) (q (q (ReplayFast.packedGroup 6 0x11c275fc45f0db2113275ec45f08993ade06d944121013ace404893d15b5264e22f8ae0927b3d8c5a0485b88be4cc2097d1a9013e4f9c1a1855502fe0d7c4108059025e216c49e862f13253abe01a80f69d5b215c755d16118ca3574754cf631a653a9e4048b949d4b19845a048bd8ab622f274fcb830cc22f020aed20102ba1d9a74cc467165100be8e781bf0682468401743098a9a50bc1844e8d8c56355a745c8eb1a653a1e2ae855f1a6d1fae14387eb11d51d163a2875316dd3a16621874d181d29dea9a8a769cfb21545ef4e7986ba48a23f5c7eb0fa5175e1ae817f067e07fc05891950bae24042da85b31d79398e06a80d9003900ae000802a9cc333749d68bec8e8b2c843a28b229cbf15f44e9918d0eaa37fa72ac80b178139260e18b7a9c8f03cc07a8033018938e6236855d07fe4dfa383c35103aa5342247d36f091e1c1a718c1fd06ae0ffc32e93d09c4314c441187eb27713876064842e96fb23ac5be4e1989da2a1a702c81511d5380622f846d167d37a61ac86f9298d2eae5d9846717552de65ed93ad16f1370619b8331156d36ee2a68ebe9b531d0c8cd49fd808627f249bce95126d35be60d8d32915b0d6445642bd85ce0af2451c00f11450b4e3a582d28bb71d442ed4a7b88be29ea39bc7570e6d1cd62fb87349a471d3ca1d47498e9247e24eec32513b926f61a689bc84f70d9c13d44438ad2110a107c6f7041d08de37c8236889b139c2264d0186c6478a3f3c3390fcd32e6064916e98fb0d04320871e88e71d5c15c84729163117c5e04473867a22c415285110e3218e423988af1c8d31ae3a98daa98371d4c6e5425984b2346c2318d0e84b311a412c4a83847a112c11d48b1867a0a9438d46e5963a119c58a463788be3492319c6331a46117c698463388ce11b468d46218afa278a2edc627293916b6056822d0faa4cb218ec1fd0f410a46574900f15dd08c62cc86df0dca031c1b38181068216b42ed831d0c6e1c64458854d0c424a9c75682910461176e2d683670eae0ae43198c6d0bb623ca2d6c0ad014216b251cc327242d18ce319822c8ef30cac3bc47a1866605e412f87a088e311c47b1494b8cb634c2204ca830c5a28e2104c94b14d907462048208832f512c307404183a2010401e819697cf3be44ee8be6805707fc0154b9783ee3fea52fca5f1fd92e4601c839e951b372464d86611bfd27fe4ff84e094f715749a04a679d2a08a252fd02d03d641fa458c0e718fa4ff2015c1d9116200ac19048b184da076c4584a4d82a631aa414c47f105129061d885f109c12816287926a94070c540818e94940315d48d946178b42185a4ffc4850ddd27f68bd90010e3d27ee01c803509591ace24286b293f3475c97882da82b3056491e46b38dc61aca4facfef205e07ac84549f1aa26415a4f6d059211607bc81749eba076426c0f58ffa93d300e4a9b49e783ce413209cc59d0271279635086190cf5278621a83fa8baf08bc2eb8228926f007449b809293bf29d43a98aae8e6f0ae4457801f0cce1cda4eec331065e2c824ebc3e707b63c523a7c74f0eaa1d4c6fe47498e921d543a687531c011d3e6aa874f1ab51d264eb87450e92355a4ebcd590e9e357a4e9cd5d0e9235524e8c57526c1273e1738a689397297c2348a60938717f42f883f893830e5c2ec8e18937f22bc39b49bd869e0d245cb45ad8b5a49b24dcc3490696314a4dacb2509da2d32229c55d07fe117c229415d8aea05724d8c52f169925864b08bde935b14d42978b1693571484a7e49a9a54608b23f8c14d0aee1fc492c49a78a6a14c459943f7871e0fda4d1c03922f5268601c804302dd266e1fc83f30b9e0e7a47bc6fd03fe23da4ccc59d073d265e54c845f1515264e95391f28c3f187c048837a82c305840ac801c8c7b32cc6ad86bb1a7918ce1b386330c7a22bc479869317d126467b18a96931f2a1422f8a8e92f725ec483498d8a223eca4c4ca5911be2a724c1ca9d155e1aec52c49818c46007a4bdd3691d21006637586e30031129621c84a5087925e63308c6487bf501c1ef8d6f21a525de1a783592a9106a61b181a892eb29f47ee84aa92e7054c730495b82a2256a49bc0a5126d25be135897692db233c8f986410ec9055e2bb836322d206940ab85b692d714bc2988bac92d31aec5d6496785e208f24b2c3ff1972107a4b0cbc712bf1aec5c6495d88d247ea4adc147003925667db8a8892af2a3422f8a9a92ab39e446f40b7816e254e53a8951835e28b24a6c55d08be2a1a4a5c45f14dd046e7b18a6e816f15dc4a1833f02360d8c0ff9169034a03742d680b72946063a4a4c5011cf9242e0ea8944823750540a689430236242ca0e894311d215f4a08830f034e15dc4a4894b0ec125262be8a6712922534534490ba82a50744a188e90afa05343b2890b02360bb2485d415029a23a4485811b8236048c46e93d2921729d45588aa914b20ba4485494d94ea293c54e8a59295a2aba4a5c0bb067e06043208555235247cc42e822b014a176c1bd9320929306042aa91a9275e233c04686472641251633094a91ec5250e53a893f83622862327c29325ae47cc2d0864e927b006c07e92b892771c5c35a82868ff3397c6b687f9017a27f213cd1b9064a0d2c0fe82791b4524de05b801c8d5f197492541018d5e040424446378c8e18dc00f49338cba) (ReplayFast.packedGroup 6 0x2a42ed8df317a214f42ff8e2f103237846818c1d0fca20222edc7e710322f5429e85db182e220a40cc1ff236502a66f880710e4200bc3b18749103214f431385db110645848078c7f0e42313c05490a290331c847e28c968adb02c44e3883f029224da011c071005e15b46f887210ec61d244db81ff22fa38c429e86270bb6008c44787f515f60ce47508e7916151ed60d58b3c832304840c8456d80e21c8401787490ada37cc64987b5103206ac5ae4819a9b21dec6e98cd311be370c44147b59be6307440c8c368adb15b44db8b7103561ed25b8c0b10b6203da4dbc7210ec61d243f3c651183a428a3dacb6115ce0cac6d4402f9a9e01c40178df0827b1be423e930b027900be3da86fb0e422dc401789b705c209ec7da82e90fce2e224dbc721005e4d1c5af8329035626da5b8c7b5268e2dc4170947716be39cc0d58bd3116e33525b8c7b5268e2d7c19482d31b8922ee1a794ae8f6b1ed46f848b786be22ea3dac7210f6a22dc8f191ad16e12dde6dc8cf70db24e5a5b8cb711ce638bc5e94b718e960d3c1b687ed22c226dc2ff8e2f028251649cb49b78e960d3c6fa836c916f479c5b847b5a41e1ed45e987210eca26dc73988b6936f1d2c3908679282e156406480e7184e523c85347b58e960d3c8d493e727d650ac08a8095136e0bec4ec82e50f6a050483d832506da1fb48b0900f172526de5c08b7717120c9c3158e3d136e4eca907c1ab0e421d948cd8b5ea3f3097c17194a696e306ac5b84fc581ce313a6e1d1611ec6370a45bc74b235a0d3c1b687ed22c2403c63f87ef23722dc461c862b116d309e3a5834f0cb645bc7e281fd184d2e4e4048db88f6b1d2c5fd8c5117260c9c31582fb02821ed28f3c72123c74eac9f59196a0f72fac83d8c46a32f1d948cb4df58fda305e8b0900f17792dc65b88c171679313e32d90a680e301c46a7484ba83647aa038c0711096313c6fa8df0a38b1fb490b4dfb85d221926fac6271bed313e6278df503fe37ec5eb91b39c5e0d8c75b4dfb83fe45f40d58b629beb37ec6fa8c9910d6371a8b8c7670461313e6278d8522e22f4a585c32b069a4dd40d58b0aa2e345c46274afb869a06ac71e8afaa2e307fc8be90a983562d7a7dac2e71725313e3b3823117a6313c1a68df7065614f49ba947703562d7c3bd8cd49c6306ac5b04b53929e42a240cc17b03fa0d2c29e86f7064e1de4a4e93290356220c4458b5d0fbe1ee413994031032334a425c07110952c2e1738b0a95a701dc00e498584ca4b32425cc1d0ca2313c3b390a2903302549e942318af20d9ca3c40719be201c41188df8805f42041b180db0286052401742318462361413d8bd284870d04121427b83561092118c4251032325413d8e23065206ac5e98dc519aa23a48fe82311bc603243a08563126639cc8b8882484f7325413882e5065206ac5e98dc51a0a23a48fe8de30192158c499881f104a1f643fa87c927ee09ea40cce6b101f06ac5e94425a68e2d7a17fc0cb126501c66f88dc505fe01c40d58df9061736145e9407198720bfc6fc8b5f06ca36142aa91a927ce460c9d5810512c62f4c0388cd5012a18ac9d48d0480e315ac06c8077012a18ac23083ff09f2076403883a10616273429b8dd48617203c40c881b0f7a11447da945285ff11841ff82ff193230f4193862b10962d8c29f809906161092425c62b23524eac04a8dd7276614dc4c242ff88c20ffc718857911d2247c8fe86790192034c7118ad318720ca429f817923fa03241b388e90af206041ff86fb013218ac4e6880f1032205440d87bd2766514c64682ff0ac642644258a3d191211ec32b854d0a562fa48a9837a95a72d4c5698ae70ac619744844e31987232547188bd2a343045c093801ca33715548c193ab232f4ebc96888ce861311fc1845191a90233624cec2ab0e22267280dc2b32036183a8c6ccd502163752768c4e91da113168c680f688b7131422d518daa8202240744e2d8ee6134224ece2d0939461e0fe940e944318b451093aca0db07f42b6906ca30b4b2c9d64a219442222a8acc3370aca36a28a8d2170fda1efc3eb827a9d3b0ffc32c8e9ca133158c9fc44218a6e0ffc22e8420a0f718ac19387b4a09b196c1ff8461209941b633080cb22dd416e1d18fc086f305e497f847d06f126fe32b89bea09b032c98b4e3188c215ac718503b8a8612ba81bc1bf045940c6a2a8798a05b0c1c10280c09ff73fec1da419580b2065271fc83b0f8d10b61d0842c91571d5c7b6423186ce031c2cc818126ca38fc11888aaa0370d0432385cd0e3d3cb6870911707ba3cb2802d1db055e53b27fdcf610bf125be0ff835d12dd17e62fc91d704a93f2e2b189329f8b0ffc74e4fb78a7a176a65fccbf0ea6329a635cc6b1a493ed632b9448874f167433388c2874b0e941d3812c9f67081400e4fb181924bd27d0c799106e17127b6c0c70cce198c2cc864118da3cfc2bf86a90da63d262e686a29d5f0814723440f8f321e742078848848708ac121871e9c3f19ac70f4e7b8d6a39ec47540fb9d5e03ea7a2c93316813cfe3ab8c6d0572166406385f70549065e78482b3032d3bfe2fb88c49ddb081473c4edb862a0c1c15442ef85de368a207c831081d26464c88a4e82ab162c42b9161127a2baa097c6fb235250ac097809f02aa420276cd50b19d93b5e2988ed588be)) (q (ReplayFast.packedGroup 6 0x1cde1798757057223a42cc80c71c36199c00f86a9266a088a10accd5042a0e9c112ce2f192908561798235042a08941d3814b0cf20d7ca0e88210a1e0a2431f8f8d0e2e0c14a0d8936874f10dc41f8d4e844b0bcc1128679051218fc75c80950e6e353a144cd4f0447088c6d04225842a10dc6fc8d4f17a61d0483687b4842b08d4179875705720d8490083a715f618fc99a88690d6a06ec04a82250542230c32b8d4f130a0d2c0fe832d038608543d987b70f7e1f3c925828901920414004816e91873bdc46141bb9d7210ec0dd873a886f061c46b8437192a4fb411a8afb9b4200146a748b78c7e02bc18b40eda4a6201c076487d9c1e062a399cde911291a3e199862b013224cc8e193b286170c2c43e8c988c8b32640ea8d068617196ca4742f39a9e37c461c88b7235a008c2a882f30616191406d85bf0a46420428d85591c5e521c0a48143015e1f4c3999393161618943478afb113a1fd4739836c8d1f521c6838dc71b020b9c23286050d1d2c2e19e91ec8e67521c172843f0e661d2c4a087ed22c22bee8078b768e672d8c66c81c30e6510fe45393c3087d1f4e04080ee8e6737946e38d8125be0e8c7ff8f4302ce405a185c2f327260bcc45b8733235a39cc18587ed22c21efc3e98afb1a0e371c32e870695f74584975900f19ed1cce1798645272619e42ac941701925074399478388ca4242399c7330f0637944898c8c8e6722643e28df913663252185c36d242e0d3c64c42f385e60c2c3228e6b23fa388c06482310e8239cc4a08c950fda1efc39947839bf23ee464a47338d5e3712322c2f317a50c5e21d843d0726101c00e42f3916e42a2161c6450aa21bec336866f05e618ec3c181b90902481439992ef09660c5c16149b7877e01d24c2d47719a922de1a18525004501061a18555276a01023e9cc7f201e32623dcccd505062f4a308d1731ec50dc613d822285070bac45b41fb810205d20e0c7f128290016192827104460d040118641000a388c0e08aab18da153435a842502f206ac1218d051bf246346ea825f0df20a1c3e587d30fbe1ddc0fd915f25f9090e7b68bd2838309c400282e51c460c941119347004619043a090a916be05e43dc86f90382153464a8d0504be090c44a8f631b89090e3e682430ed9070629f817904e20b941928c951a0a46346ea8bd304be37141ff86611ec615a409e88951bc61f34a08828303821842121c1fb048500160118223084a0014555850f0cf2203a002c023044610943a08757035637e4a3b8005283a0c945c092170fda45847b18bbc800b1d5c13883410c822f4c41086790296505c1af850f01a631f4a328315126e506c002939906e124de94b81e105bd1ee63ab8df88447088c3dc893711ae26144db49bf81b603d24dbc18717a60d8c06d8eaf1d6d26160d588d6926f24dc61c419f857213949b0850f033d24de13882e505da2a4440392e32a9a3c223dcc2230f7238bc40747b996be10de2aa8343229e46a44b1807701b203d2111c223192908e600e85a51b75088e01184370472088c6fc88d71a0a335473981ab0f723ea45e9814d282a035c06989c7234224a603d816e8f730ca429f81791bc6159445d874110a637546e287a187fe198409e427987fe426211ccc39064a10dc1a58023044607f43dc853f013206ac6fc86f904f208e43f78a390e821be404c817903fa34145e9825f0f424b3c6ea86250a9a46fc18194111bc637143e0c6611fc51ee66fc87b90f821d04192827116be0b9468285550686453c46794a5020a1ad43e4c21b050d1f06192827116be0b946828bd311760bec6f147b99bf21be40fe8325069605ec3dc874116be34148d493af04be025431292ce8f7305ec31cc27105ca341451c8de90fdd086e0fe87d10f9a1ee43f7821b125228e221bc023044618e43e08c3902f20d2c0fe898503561be45e98cd5126e19e4a0e84370f9215646f18dc51cba37524c2ccd904ca0bac0d5898517ad1f0661c853f069607f404c81ab1bf21be413c87c1126d26161af9284926f2f4ca0b80c926b2371213cc32902f21e6c13c818a8c7318e446bcb5f27d6335231ccc3916be0c942aa8343229e46a4082809528ee18e43a093af119e189435a94030f6e1f3c46b463983fa0c9431c473783fa0c943a094770c7328e43f791b903860852111cc95044630e2184c2b90eae0c22111c2230c722d7c0d580990a7e0c9c71182b90eae1bec5e981810af223a48fe83670b32031c064820b0c3e386c32b86672496007c3f387c10d621e6c190818b067a4632184c3090e6e23cc45786bf200518e671182b90eae155448f93eb06864ebc8a788cf2352189431c81050d6a025417294030f661edc3d287bf0f9e24dc5c48ca31986032ca6a924b137e333249bc32711af070c14442238eae0d841118e6b107f42a45e947e785721bec2a68e1b0f091f960c091fd06ce1664063820b1dfd11ce3ab88d708e5088e0bf91a927564fac1a193af119e088c48085db8c721b4a198c1ff22f902a6175898480e30cac17182752a5d00be33c94170ab232e2011cda100e21c840178749004635346a880a9133e220c8b08331174234bc6d48c610bfe38bc6a1880919d10cc60388721005e1d240118d511a9a02a4313853d26763632054c331066e0cd46578b1b0ef6302a011c0710e4200bc3b187490046) (q (ReplayFast.packedGroup 6 0x45320e2c45f0b15011e2af855d168901161a587e5008a0d9c2bc865f123e23a473591fd24da4bdc72980c901a604cc0a191a1046601ec39c82310e82098c0df81c5008e2674170850b03622ccc5b28b41161a38e415e82f12389142e2a88393071a406c0d889b51ddd098e01080c903620986a84820106962b545b288f116ae2d0458681fd0cba119c35792f50f8e1f143df85090a161004201881710da1f8422c868d0d16098413185bb07491ce679f87388cbf197c3a988d703622daa32fc57906ce197c8fe926d25ee1cde0698143037e4e64119465f8af20d9c46b91fd24da4bdc06991a1046601ec2e181b116d62b54599877905c205da2e1d26d23fa034c119807b02860d9c2bc92f7046f02bc07b42018ab6197a022c7e5046e011472f8737268e23f40228737268e15f42af81b10eca2d9427988531c22269c5998b4d113611b4411858b09ce230c5ab40458e6e0cf432080450b861d045558201014219ca2e1c737268e23f4a90934705061d142e181b116662c345a68b571d7e2d0239bd3eb0e6e24ee3a688fc8e6f4fac39b88fd83622db239bc55f067a1cdc9f5950903622b5458681fd11fa1b845ab42378afa278c11b87e50362235c5b688d70afa24ec3b18fc516c924ee2af88d70afa1d142e18b350ec22d045998b571ec6198422f83ff115a226444d80c90eea208ca0b84510b161bc425e91348b870ce43d99411015a07142e14937a4f237323a2c0b50672190c10042378fca06c411b874d11ae1d1211bc1b111ae08dc5b6423d83fa0d2c17381d514721fb43f987bf10462a0c2c5423791ae06c456a81fd0362157c46b8ef9069615f447e876116ae2d047b1866111322274017916f0f8a1fd458686f1047a485c36c8ee5046d23f646b94150192503c5a048d7a3064f4c055809f0ce5230e3d981270f66053449447e58fca293a45bc6c910a6504c3b2489f8ea633723f2c7e514b120fe38e893e8fcb1f949f5893e8c6b1d0431a8f8d1cbd1f9e29a89b08fcb277c49f87e508824f4c8c1891d014a143c11994390346032454b8a89115a2ac23f2c9df08824f4c04a8aaf147e288454447c18ec243423dcc75316d51ede36c880925e61712373c80b14911b8617388ba86af02d4321902712f9085e1968357042d07de0c086fd06ce031c2cc91fd03ee49b210ec5410dee0cb404c821d275a220c44687df0eee4efa0f8c6e70dc20aec0f847b586ae4d3234dc54b113d19361508215015d08763168099043a4eb22fdd3fb032602ac27c8307042a14a22d9c07b02d623f221fd0072486174c34d4425a4a610fa202c8df0d76042c8d343719fda4f0c7af4277a4e216743264273828a522210bc1fd0c521bdc10b8273041e4f2a10bc6f7278e09dc927821683e310ec8f28391080907ae0f58ef3204207c47f2424384f6090a16cc3051ec90b5e182810282c7003c00581628513511c61d41f7a56652f20f5c28903d607dc77e4289a0a607a479e427b84f6275c796427b87aa0f841f18f1884873cd47954203801a30b2076c3fb076a4e82022c0ad1ac1008e16c82d6800b03b41a080230c8200148c9897d265e080c7d680452a420a9414e92a30c121ec42fd80811e11011601180ed000a25f43208fad008a3f748c940059a9e03b400288190b65050603b836e800b353c0768023000a1904121834104f60dc41448e7306522f4c10080a1015a19cc3d98aab28b21d040a0834f074f45cc9cb422f82ea0a7c0b74201845a08bc0e2830f040208cc0d281a10a32035c8d08a0284f703b4002828304f61092002c0ed000a20641d340059a9e33540028da08c8b053c0a281be884b10945d0435b86b64132179d11121ea2004894406b80d605d2011c2430e4203b471280228487353c2d982f301da0d0412180b50c921ed44be88691f5a191453e47b581da0d0432480b5232a388c27987410eca0a24194926d23fa04cc0648e731a0a325415e91748f6750547d489c68ce708cc288850f034a068c18680d7138e19cc081464581da20646838341045a08bc0e2830f04021914119941103421bc4a2d93d920711b064ad821e848737e4011824306e30dc46d0424381da1d5c12142f38b6603b417980b50c923ae433c42f381da16cc0cc8023115638bc1798da48b67203c144442597620bce00287b885131094076cc391a9e1ecc3da80ed05e60cf414494130d821b1c7c68741064e0d3c39b85b31ce60db43f691611b8a3d8c64a45b381b60d8c84085b301ea509403d82328f6b353c407828901da0cf42928b5e8f670bcc076833d051221a46fc47398eae0cf415c8ec111d21f9239bc265282e052c41082eb01a6468430ed44f02d90a4e149861c8c7345ac3834223865a07f43e040ed987233546a780ed05ca0bcc111863f05da18e4548430983021d5c18485790b32031c8fe86670c3e1f9a34cc63f0eae0ae4434857f0606199c39c85f10d3103b607682f3074e052c41082150512153445b4639914e533221bd541018a169476e437581aa5092180c30515290856135811926bd03b666a8d4f074e085421b82f30e6e0c040768dd5192a37e42ff852321021be46e28de3028205240a1837906ea3682076c2e515ce036c17680ed15210c0610a8437074e1cdca43832d05e607f45af81791a0a37e431c918d04be1be43a082230602154431f87cf1275) (ReplayFast.packedGroup 6 0x65ca5c81c729fe16146d941c7940e49b45c48579104e071c95483f90a0a283a0cbcb930af20d9427d819698ff15f43b28c7f27d6110432889590a4e44b263fca0706c6504463f867904ca505c71b82eb2712052c28c80dd00aa160c8d081db048e3236081816d252e340401b82aa98ff29e4503836328222a8c2be87650de224248554a79943606c453c4909921206c445b4c3790122c1a613c9b114592fc65bd89b1835e4c543068199184e29d45f889b1186e34944058d3298fb53dc34f4c37835e303a613cc27035e356a616c09316ba036405793990039309e9f59314982f0d5474e4b7996f22eca5f8c8b929bd1876175861c9797301c2738c08978b2f142738bca8ed723f45ab42a7986a139c6184001854e00043b545f5896a078c2fa83f88ed709949c4876b23412f46a8886128ed7061477646f3a10205240a18e2f01b60d8c03d86f28d8f13ac5e844fb867a037470583631726513c7628269006e1b1c15543f78af2386c27d83f705661e3c8ef876a87ef2a8c1fb8eef17df13ac5404abb89d62aea14ec29d26952f462738d769243037406f8920977b470476d8e32902715e440985989397255c40489ca976314d458f4093840a035420380a3012522f62af88bc975706840d292451d712e8675c803f14092e5e84d8b971e1d09fe787827f21352316a888e4488871b5c22146f39f6650fa125c3630302092c06346c39c361b0c379424b8b32092c33788c484d30c54134863b04a52e4e1278f911c5127fe4ff84dc971301b41994b75978a0e1c5ba4b8197b21d545d24b77808a28b25aec0f501e601dc057463986b218e498c4ad380f62b4a548c8d102e926964d28045152206bc5e64a919a8e26964d281af134a06b458f88b914e926964d28045167a2a443a68afb08e62f82548cb3d15221f1c02281b116ba2b0419d8123031e2ed45bb80b1016d2dde19d8123031e02545108b7a96bb2f7c9f5903e967b01145d24b0b83fa4f02548ca91008a26c498a4afb974a1d4c5ef4a91808a2a42346c0b51c961a32573c33d10d12a465488ba4952b03cc99b80f6952306c44d88ac095070dfc8da49ef9c022cc24ebc8951ec526c64f789b093a711b45d549b18882281a4d2c045134a26c45ec81af1aa926c62be8d230eaa26c24d2c045134a274c0d78bcd13a606c40d788b91581274e6a38ba5035a22e458f49b1a7d6269e5d281ad163d2696022857d154602dc50393eb088219443b3852721451876132833b02464f4c27c861c8f8f01145c181af18c9197e3e3865e8c030bac0a986eb05b61804270499d98ca1d4c64e494b867a3e320efc8970db21dcc2214045808a077c6324915874638b23e1c5a928d5142e7308cbc858301dc06b80f483bf077c0228cb283bf01140ef82c112290cce27d92c517d10b0693691fd01a608cc03d81430a1647f41b380c90506504446b86fd0302082c160833d0e720c8412e8201981e08046998d55163e33b40fe833308ce19740bc83510a110b061418e530afa0b048b8420ba3fa15e41b3820b2566454c5f442c1a4da47f4069823300f604cc06483670302303c67681fd06a2075411d87c30fb2252c17082c10dae16645f48695256654a24a5c36724da47f4069823300f615e497b8921a34205da3e3c75710a518d62bc8367250618d45f446af963a2c545648b010cba119c2ae83510d5e1c1e40b87c68a134bd428492d48c6b0acc94541df808a24540ef8d5c8b03351c2758d1483bf15f40ef876513a60a0c07388c30de23b648a6844d8cc2252a0efc55f0506235c2be88c303be16043a089e31a8e34cc19e863510a62c7c69e8ced0cc234940bc844c83bf0a0c4618ed90de234cc7b188970fb21c1c09581df08be267412c8ce3010220ac0b782e1026624824cec5850afa197c3b0914683bf0a0c46186f11a663b64141866119da44bc0ef89a48e0f3d8c44b87730abe235ca6f89ad133a117c3838d1f1a3a2c4c76c84428e0f157c46b8f6311321f1444b87730cc21d144d38d471db2110c6738707180d269e7b188990f8a19845808707159126762af84711a6524e6708880919d511361ff813c888714d40bc847d09ce110c2264915808a29d2221c4430995242636b8e371db1205e411881722ba162a47ec4e716991a667b1869891e3139c2758d12916f1b64586486d922a53423f2c6d914d11a667088b3e808b1a640228c4881f702cc07d88c68b971d5c2e546998fca011434c91fd01920d2c0d8886d116e1d043a980c70cae23c457e891f0ada331c5f7855d08be0ffc48448f1997e247c57a48b7836249b40a183670af24bdc47488b7198a2bf4667891f0ada016466e8bed27f6202c2738cc8916f32f4436c91115f91f861a281f68d3301143f086989073500c49c88ea8d331a6402287e5036233142ae883910da2bf466f8cbd199e4eac7b1853108be3834664486d998a21b47b1889515fa32f48b2856d1cc121b641c855d15fe33046688ce10ada117c5f888550ef2139c27582e1199632ec092882a90730beca0a8aff15ea0324456456d907210ac48e81150a2615b234cc7e51222011443645cb8b32154499a86990c7e1aa436985cb0d4521b60d88afc8fc31d3466f468d816a190ca8c897c8cbf0cf445b4045808a1f9446b81b115d516ee7008e988a1715e41b392f7057b06fc07b42638cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8446958d410c22275a108c04513ba06c40bc844d04220a744aa8c0484230844022444d9abe33bc60986f711be0d4412f8e88847b074c13f8045047a2c5c5908b1515ba237c44185c322c23d8c591423d83a609fc022823d1cd62bac2268b39159e2d4424bc66103fa00ba226ce6b16da110c14e89551599110e0fe8ea5005d08f60e9827f008a170c11e8aeb08863d8c59c8b43295a2c12221c89d08861fd4567826b160d110e44a889d22ca1fd446f829d161e09ae1718a3884bb2fa4122d293148908ee2738a8683a709fc0228197047606c40e985cb23fa39ac47480c918ca33b412f820083a7011419781d30c7e091433c941d1042052c28c8eb9140a0254057837f04d6040c08294df03161e643ce9161106209747548d410ed2352a12ecc5d0ed2317a122c04518ca357460782119a6605e47b188951bd233b20efc1df1011074e7438179008a084433c9417283a052c1af851b0192319424c86f906b211343958895112e226444d87730f8a208c24b81fd1b4626cc122825d1a8a34c469d81d308860b7a24bcbcb181a125c60244999d0e34dc6a08d591a96119c085865d09ce11f42c5881710b221d43cd882f0d164bf424c8625012a2a0a108ce87008a0cbc0bc82110b365054a0880c9068e1424226872b112a226444d879b0c221f1441192fd012a18e46068c051c96119c8fd8c008a133a1c69b8cef1ab2304c233825f0cba07f4284459b8422039c2dd82111d0e05e42cd889511321e6c3e2861125fa025407980c90c7230346028467179611c231ccde9136633aa308cc071bd2339a2cdce871272244c2cd45bb9d0e0cbc0bc8d371a8233bc6ac8c131a960d4412f84670cba07f4273858b10ae3b2c3ef4211865e05e46348c4b17ca317462d8c630df225dc12f84670cb251a444a88990f361db443892fd04221a2a11dc27f032e08ec2e591fd24da39ac47480c901a608cc3b585bb0d5e2b722ddc02104c3098457544298852162a120c55b119108ee13f8045032e16ec33c9417283a20840a585190a360324120863f1d7253f4057837f114e09ac081876b04762b240e18fee847750743b58105282e0324023804504760d3c192835f250a0b841b68fef0fda1a649b1423b96a22b645778b5b03fa0d2c273847d093220b441a87bf0fea08ec51c81d32761090602382410dca2c5c58a8b2315ba2c64273847084830904148889d0fea0d3c71e4241808e2d445a28ad916d22bbc5ad81fd08ce0d2c32e84e70e0e09022ddc27f0b762b2458a8b0116462b7433086388b7709fc2dd95470c2208f2361c7ed22c224f2308c045064a1b0c56d8b0505d21842361c045064a097c17188bb06da1fb43f791610f9a4c6434c82850d6a504c181941116ad1a6634c866103862b3234cc1c3158908f60228047168a2c445778ad9032e533c11e81c3267116ee02285bb16722b3c58b8b51160e2b8c7b183272a8e0b8c8b945bb808e16ec3728ac9162a2c8c58e8add08e207f432c84e722de1bb458c45bb808a0c94aa385bb052222743fa938a85231a641488ae08b77039c5a28ad916d22c44577865d03fa3a4c7479326832f065c29691832ab2065c29691830a6214d459982710d8601142dd81970a5a460c5d845bb8b76065a361c1970a5a460c29a8b1f032e09fc2ddc52d2306160e0d7905084ff1bcc84080db0292050c13f44fb8b7627ba13fc0af01dd065e138827f008a065c1fbc0db0de603d21c6cb5910122dba14ecad70362304213fc9b104fe18340cb838d05390ef65ed862b21450e3645c9502853b2fc413f844127d626c45ef8bb51362395213fc9b120a109a655f81b11745092e0b1954122da03120e3cba703622b0a0cbc2710afa065c19d93eb0c1a048c8c193d30a1e071c613804506c6504433c916910f6204c70d803d23822e4c13482ac838f065c8c1850f088218349f58271184e01141b194110cf22a8c37887fb0afa1d848a391210fca255a0cbc19704e2281c022836328222a8c0e3866b23fa21ec7358be901ba003c0938b93049613ac50788bf12420a743fd424b84e2281c02291fd1cd60d8ca08887b0cd62fa45c9857922a6386c93683bd024e003c06e945f0dfa239c2be824b297209fc1c6829d853a0fda1c6d3c9049d09fe13f8827071a1e3c777427f87e6283c3c78504849f0dec734424b84e2281c02291fd1cd60d8ca08887b1726049c125866b17d2386c2bc83631c6609a4183944f0d860acc784424b8cd62fa470d945f1779071e1388a07008a0d8ca0881c70cf20994a0b8e3705d64e240a5851901ba160c8d081db048e093c64641c7940e09c4022836328222a8c53c89090de215f40e387612155071e1388a07008a092c175814b038d092e0cb827f14f209c4503804506c650445518909049509fe1388a07008a0d8ca088aa30ff613ac0958ec90d92214ca288a0f09621a4c413838f29ea3402125ca790ab609c4503804506c615f412588091136208c2c584fb0c7e24fc32f813304fd24fe0d28ba1175513ee49f820884ff202444b87730b8a2a72125ca5d0362282a0e3c3630342037406f91a102e1065e4d8827116ee26c42be8c7f06ca065c19d93eb0ece28b4a08824b23f9065e1b2857d140e50448fe887b1cd62e4c0cb87671026031c70d921b04fe00dc4f54197940e47f47358b9310f6049c1b294110af2) (ReplayFast.packedGroup 6 0x1060c8891118ed009e297812f0236064402282fb117a24440c38199032e4f9ca1591a90baa010408a809f12c627644e38233009201dc37881a1068e537c107859b0b76357476c87290366225444d87af1bd2208c3be8e091cae3ad42c583d9004e01d2107cc5f0932312a097c11b0322011417d88bd1222083c645812f1b320cbc20782a7184a3b5460c440f9ba207f424b8db50a1233ea197cddf186636dc6cd9501101504be08d82fb122206441078c8b008a22f40cb857d27ce46a48cb8105012a04bc197840f054e309476b8c18881f086c67d432f9866086c67e420f8236064402282fb117a2444308820f054e0cbc2468c28865f046c17d820f054e18442978191008a22f448881970afa4f9c8d49197020a02540978457065e30d436c8c291d7a307a197cc2b0852308a107c6110236064402282fb117a24440cb81fd0c721954107840f065e36f4330802f19fd0cbea80868a841f15f43b081fd069614bc273832f0d161a3c76a8dcb0d761de451093291dc2083a347ccf30a12363a345cdad1b9a1a1e4a68e028c73184408d8191008a0bec45e8911032e15f49f391a9232e041404a812f043633fc29784e71a1a33e476a8cf28c23046c0c8804505f624443088c8f09ce31dc6408637929a3272308c11b0322011417d88bd1222065c2be93e72352465c0828095025e323c29784e718ee32042148c528b77304c6028ed51805166e6778ce51daa338a24ccc6918b63afc62c4497864a0b8c1358ddf0ef2366a246c52f091a3d8c238889508be459446f8c20891b31144a68c2288af2ffc5fc8ed517ed10a622f858b10b21f344088e7b050d103e17194ad147237bc4728dbe865f139c297832505c609aca568a391b5e373c42d87f2843707f419282e3043628e414387ef0d6a46e481a91f28323148c84080db0a1e146c0a4814300b21a1c0c8801c863b065c52c421d86960d3c57741d396462024580415585c62c3208dc155023608740d88a708237046c936813323fa0324474815503a6541410e81b115460afe2ad8a6d03be29ba140c8ad151d046e0aa8a9d02aa08740e99505023606c40cb8a79146a294c536855f25fe1e6c42c82090b15087650c815583a654140aa8d8523fa23a4069831d081e06c469c8d9724da050c735855b008a0cbc0bc926d026647f406485790dfa06040cb8c0718ba339c695809903fa1a3c12f8351043a34ec69f8757057207dc063859906f6195c36b93c914f614ac40e881f0e2a1e6c6d187d903163b8c14082be881f0c740aa8d85008a39ac0e98b2b159e2b8c5838b39162e0d440fe832d23fa03241718e390ef245445a58757169d0c760aa91fd0192361447481d32a0a0c740d8840f1b3a01146048c5f1a5a4bfc9e7855d0f323524347881b1a8a29ec3ab8a22881f49b48fe81330192156c69281df1a650c760aa8d85008a23a473581d32a0a0c745728b09165a2b4459d8b19065a0d440fe91fd01920b8ca568e3922a22d643ab8b54863b0904936813323fa03245998b4103bf139c22f83ff0b16215c40d883708ae3da42e2415583a605540ef81b1063a350468e8d39282a17fc0648c5d115a34aa18ec1df036205540e995051bba365c0bc81971956301c04c8d2b063a13ac6898081081e317445682230192505c673440f865e4204717813319ce097c404923b112a0b843cd887c863b156c22f84710b16317442b8e2f22c2541a0efc15503a654145958b51063a077c5a3431da82a17fc0648ae3115a2ce20efc1df167109ae17188ba83bf117c47e855f08e2162c57188571c5e458461b415583a654140aa81b103be357437c855f081e09aca0b941d0192347c62f88ad1a5909ae0cb826b02f210a418e8c05181212645f2431d92ee1be497f879922c24c644bc8ce5063a316a214cd1b19c6300c62c87331ec5103e0cb826b02f217fc68f8c091a5a026497f845f07fe1e643cf879b1092205442c8851091a162a135c0450bfe32b20efcd5d04d6065c0ef810b0df211f4273855b02f210a424b86371a36301420792fe892f162c23888591a3630143cd92fe885331645f2837918b509ae0cb81df0df2156c8408e2f02661edc6718ce506f22fca0efc55b008a38bc65481df194108f645b8b6c82ab074ca8283f7047a505ca0e80c902aa2d6c5968ae5115a2cea0aac6790ab2139c5b6849702aa110c4c98ade82ab139c0aa423d83a654141fb8429032e08f45b6897715d616ec1358b030b362c122ddcacd15962b4424cc6ed115909ae3618977093209ac2cdc6611ec622b444c80c90f8a50544364497959a2b2c76a8ac484d709ac58a4429832e08f4273855b08523acc44d889d10461fd42c58497159a117c5654497865a126422f8b1515c2125c5824499865a2b7c5898b03092f0b8c90b4429966e2b645888b23168a2bbc171845f085228e211ecaf5008a2bfc2ff8e2f15f22bdc75f8af083a71f9c0e9411b836205e40cb84e7154650742ff8a5d14f228d45298a431bd2225408d41d3847a074c1c6c1b114e90a761c68b0e847b074c50c42119bd6237c44191611259074e2e1827f03a6011411e81b118ca065c108829d180e34ac6a08d3f1ec622548b2863d2a890a76a0e81b1021612642cd8f63092e22543c5829c8b3734d42268d2c8a13198401744999abe352c226c4e71d0108460d88179008a)) (q (ReplayFast.packedGroup 6 0x21624188be80cf01741b386fd0042009c0c0819700ce0d1410480850252052c15f8431292e50dc18e924503e1052e0cb8027004201740338209010a04a41a2854b06ce15e437e8ec1040a10c406e80df0b4a06a49208385089239b2094c57d08de0e2c3928723200e1a444d740858412065c033834500420174551802706ce15e437e859917d204a413b86670cc61a4c3fc83b517de0b1c2a58181029605240a181a1062e51fc0424277804e008402e812917d20d9c23782771cb235b215fc02100ba0d9c37e8181032e0b0a104c2bf00ba08240cb8067068a0084168926c863b169ca5a8efa85a30d9c37e818105870b4473242bf80ba08240cb8067068a009c1b386fd040a49b20d4c54b095e12c42418393035108160c0814b02920b4470d8321248608142d2892f04650a9e0cb834500ba15f4137c76703ed082603380212ab20174551855b004e152c2bc86fd030215f42cc8be91cfe199c331869314321fe40bc8bef076a3b0c2c590f9223e216426187e307fa14ac9cf84810722007a094c57d1025019e02e926d00ba00840338027032e052c16885a71c3604a42a583670af21bf40c08e591c2e1e142fb832f018d04a60a181490af21bf40c0887b02520e4c0d084b10a42120431d80c70e2253f20dcd1a307bd019e02e80270042065c03341a18a9614ac203869a80cf16643ab8be906ce15e49368e6b0286019c70b929304de0cba033c59917d2152c43d866f0cda04a41c981b9058612cc38989aa80bb0174013806700422a8c0d381a1166a065c5f38577029a499436b838d054e265c10485a3112a4594386840908be06c450842a780ba009c03380211546069c0d08b35032e2f9c2bb814d24ca1b5c23f84dd07420e342af9415019250442ff8347054e1ca444a889922ca1dd4386840908b219842298a468343009c0338021154601740d04239847211fc2bb814d09ba152c3f8806901c60e2c71a423988fe15dc0a684dd06c647c43f8806901ba0afa0d0c577029a499423f84dd03021bec2a684d70342057c10a87f100d2024411c41a18aee0534932818108fe13742a686fb09ae17f437785af06f60244a0a4067871a0174013826103260c1474d8303024a4fec9d58021063a0684099814b00ce29a412f82e32475068646e81a0881f0694053c25f05c647da033ca6d14ee4b2c52e405d804e09840c983051d364fec181854f27560084a50812f014e02e472c823303420174033857d0ec2065c2129382871b0084558426184c200841c6432f880e1bec0c091691cde023c93391e4857f1694a21426180422862100d1df0401046e01f80f68043046c15f8e6b004e00841848d85032e249c8fe80d324da08cc03d820b06ce15e497b85a502861bf40c0834506421ab4100c0f7007e12c2010c027124e046c7358021161a06c4676402182363614013892705ae47f4069926d0466008402280c91cd60cbc12f826104010cbe013892705ae046c6c291fd01a649b41198021019239ac1308c64857f170c08d4261836209820efcb33275a2b5208dc11b004e077c67694171042052c06982150b4a24a400e41df83be046c0d88027124e0afc56a8aeb08862c3215fce2f1619077e15f8d5c8237009c16b892703be046a16bd41501ae034c2d2814d1c8201220efc1df05ae0cbc0bc83f7008a34cc6328223181d0cbe013892703be2c7a16bcd5d03bf009c4938197057e202444b87d903be06c436c90810266213c57e42bf8362009c4938b6c8237046c6a341df8082011208dc1b116ad030657281b118bd012623f81c080830c9413540278236009c47481df1546156c48f857d0082366402482bf1b2e030444688230ff6263c2c542bf923e376a060d3ad186101262be811b004e010473588e90092077c551926d026647f4064891f0181077e08d802703670d9c2bc92f724da050c02c91fd2732271a060c4e70ab6011429782bf018206cc0ef8a99295a298a0d9ca8b295a2982060ca5114621b9c52340498afa046c013804111d2247c6c280c115450106936814306ce15e497b88e9123e1bf40c089110aa604bc72c80b9171214ac95a93c902ca16645f487670d2a0fe425240278082009c54e4041804e010402480450366083a153ca9914a222b454541b38236009c0d9887f282a2a8c024804109ce157c2978a4f15123b5454b40498366009c2ff8aa30092030627380c104372abc544894d152d03060cb8a3314ae29544058a5a8093046c01385ff154611f427381b30082157c297819727ce50ac2ea866500920304416882f026605948b0883710b213342c583a107e6272a0d9c1b3023604bc0228041004e083e54b8a4f12aa2aba0d9c11b004e010453a855f025e01148d4809527ce041454b8a4f147e086c33081fd14d252c48b7412fa94203040a188cb046503061b18995034a04542f7851905ad01261b181810df64f9c2aa942b235219941a18105022a030424d82050d6a0c8446791f323a2193a020cab1004f046c17d8911117a064409780270082537ca8d8c5d1a3a3b5469540419bba009e08d8191008a0bec013804100920844024811b025e009c020852f0322011417d88bd1222139c0d98ed51a6506ce6c78f63112a459446f8daa8093009c08d82fb2a0224446d68dcd03221a1c022404183220bec6478191008a010464084e70c6d) (ReplayFast.packedGroup 6 0x465402282f7a53e2b020a5c0810716052c1f985bd07f50b467038fec857f494c40380f6854f252454342779e9a4232130ca9102ed086604084c519e907c673180f4825f39240974141810233d407b80890156256c0b7896302820ecc1cf860b07f104be2028bc681db2f847538bcc81bb06b45b2402181ba008460740859a7a0e0468a40678ba61b3a010c0dd14ea037404280670042065c2be80ed0e06086431681f104ee02040d386550c7a04bc2c28261225644cc34b89e101ed04be0d3863d0caa0204097913f228a0a9c34b811519ea03dc1fc806900b109de02982770372538a13bd3ad1116205444688230c5a09dc23488551c42158404a93fb173907c610c80ed01ba019c0108197057e0b0ca6f81f08587020416841f1832e008403380dd01da1bdc381853304324eb44418889106207c415f885501022e946a3817b05860b46092928d105605bc27c82ec858718f469e847d20450afe0f880530b0253c2153c08102ee05bc0a982ec81db03740768d5a8373049494680ab12f504be3288767025e4502076c21901da0374042806700424eac9f391a90472041404a81b900a5086606e80851a4903b606e80851a4a08646ad80dd010a019c010857d27564f9c8d494df020a025407687571a7a233c35a93af0c4a351c142c53108fa126c41988151d15086604280dd1a4a356c01080dd00ce4eac8d48095010a537c0f886330a62162c42c88110a62355431589cd1a6506e60dc8d3c83e3156c2b08b9e825f18b474640dd835e037409741a7824a241c142928d071e027c4ad40dd835e03740108a2c81bf12d49ae40dd835e008403380df043203740d381f084c319443b39148834f098414281a684c3051c0a8805927f6069e5e393ad11121f3c0d341f184c207c2142c12508fe064c946817102de0c1404f80770b6509de234853107022574281841e84c306bc03393e72352037c04a810527560864042802104722f1c0dc8ba884734f9c8d4896300ee4eac2ea836e837314c4234838109da06e442c858b0a06140447041b9902220bc28341a78d760c9c0e182e9050a0bdc43240df835e008410c81a700ce037c092928d012a06e45ef4219804202140d78bb4834f019c9d580df835e008404280df176a540c5e681a70432008445842198042156c73e41a7810a00844b58067032e22c48d480950686156c5c682190eae4ebc46786252836067c0d342198ab6162c42c91b917b218ac10c41c5869255520d3c58b1c4221643dd881128062df206fc1a700ce021401081af01be04949d5928d012a2f7c5da81b9a75a18b4445881511d62f0206fc0df035e0084a9c8085032e15f44b581b90ec21954a8182390b162ed45ef81c5110622244188bc70dee257c770902308fa2f3211cc85922ca2f7c0e2d3ad1ac625a45c341b9810a0084033857d01db46a404f93e7022a0d0c2ea85550df605fc2bd80ed0e3e21741bd93f50a5503b69f391a912c601dc08a85550df605fc046852b091216a435588cf0d2e03b206fc1af00ce0084042857d01be4eac3b186510372262c5ec41b9877a2eda06fc1af0042021411c896b0372223441180de837325ac1938b79038a06e44e98bb711222f0a11cc08500ce065c2be919681bf037c4e98239175a2f244488bb881bf25ac5d98bc501be2efa11cd53913a6162c2738baf179e22445dd42158aea085437e817f1d22241c8f083932482101c3604215868621a2104c8090d6a4c3a102d28705bd02160428a75010a069e0108950810b0214607806727da1c9c042950d118e04140cb81a7196608142c2820906fe34f435d88df243e1282104c0b32942231c08a85530872101c00e807701ed081603380b3032e070c1b841a780ce02149f68d5a810b019c2928323118e04149f687270042081404281af034d021604286bb11be0ba453f4085835e0212102c1af03e300845ef41c5832e0e1c3858b750d762e2a0dccbdd070e2f8a0d4d12321c210747ad41a780422f1a0d0c1450429052e040838b288a0fcc1d985a4825f00845bd40df8aba071206ec021010b065c5c6406780ce00844d340678042160a02ec05d170a06b4579405d835e06c455b40278dea2fa2010c05d06ce15e4010802700ce2714130406780ba15e401381970afa019c9d581a70a9e049433c887b27f600fc25884ad09025304409406780ba23a40338021034201740a58579146e04bc06f802701ba16940428197035253e20d0c05d11d201740a58579146e04bc06f802701ba16940428197034206a60d480df01ba16940bb9419071e08cc00e821505d906a6735887b1c3600e492184b083430084551802117de41f20a5c2a7010b0174013808502960e3c43d414b804e04bc0a5847f0fe1052e02e802700ce1534042945f004204bc0a580df0666068401c8ea28343008402e806712b22a8c5f48e6b1c36468c55d8a0e829715e437e81810c3e14ac24184810b6e0e5431d408580ba009c2a6814b23fa037406f85a5105212b404294188297009c010805d00ce517c4ac854d0186065c09780dd01be169441484b1095a0ccc36286bf090618ec2db80c717d20e148d1814b006e3fb433f8e07187d052e02e8be9018e468c0cb802709620e140dc867f1b0504be8fe805c8253187c3c24067804e008402e857906ce04a4033823923f904a69fd812f1cdd))) (q (q (ReplayFast.packedGroup 6 0x35bc064825905ed0cc694d8cf485ef156c17b883d0eea29ec22c83a31a1d0bde478855b09a217141d18d12833f11f41c0870526dd064617b81910e82067c19893ed2335067e1a184e50cd6067c2f886a083230d4c0c8837b835e2bea1a9c74f05ee1d049b0851b0a1e19ac1bd83531add0dee05987272942392c21c937b0d3d0d4e17b874126c2143c8c184e50cd610fc28c8365096e31ac22f8353024a4fec16185fb096602ac70d839a86a710fc31e908485ef188472f8741275e18bc1a18f8d119e0644153c4b70afa15ec128d3ab27d608762e9855502fe1b4c906837b0026006c17a418f82e205d403b85a481e30d740ff80810342063c07841d986fe12b2023c021043a011a078c0f104a207640df418f81b2035404085a50342398c1c7941909620fec0a99427200e2632023c18f035a011a0c7c04700420bdc1a98021031e02041538ba523fa49b407b80d3015a08ca1a9c57d06a60a9c6ae8d33080e1d9407391311aa9101e0c7802119ea0d5c06488ad1a490d4e02381b118c90b2e176882a854b08cc165418f831e0a9217fc353069a33b20c7c021043a063a17bc271065e0a420c7c18f0042011c0d88291065e47f49368e6b04e2034c9ec82331a660bb403d846313e1063e0c782a5808e06c468a418f804208740c742418a9a12bc4fe84aa831f011c0c781b11ab9063e0238291031e011c0d8855f008e14d46328d55048238520c7c021031e0a9440c8052854b0a940c78052854b063c010832f04e20d5c15282a78362011a152c0470a6a3a1c12c8c571a32344423882418b020b5ca71418f8042063c10ec8190439063e0c7821d8522011a0c7c21d008e06c429a8021065e09c41ab824105ae505474382590192063a120c021065e09c41ab8047036222f429a8259048108762be8021054a011c0d681b1043a20645d242a58d1a197c1ab421d808e0874148c1ad2a75087602381b10a6a3a1c12c829129c60872148c047036209647438535009209062c0821d9d5a162a023c02116e2011a0c7c18f043a13b470c87c7195211c465b421d9a82317469588ad1a39063e6af8d3518ce22b469340b18682190415c8757114a1c6434f86a30a1e173433382a5003e5194354830f0e75011e0108047010203dc05a8b330042011c04080f7014202b4058898705ed02c658f818f0042011c67a80c910322d045b688ad15d5011e02380b100422c7c0c78b1f065e387c8fe8e6b04e2055457593d9161a075e1768e4e808f011c17b418f835e2b02023cb25004202c40e38b1f004220641978047064a063c2988469043a01240eb953f0b1508762348531008e26d42c581d790be1fd457581d3864a4e520e3c64312fa0e3434680b5018247943a280f301ee101c9a1418f95be2cdc5898b291ec60ba490340c18c8625f41c680b51f5d02c60eb80c1038e074c1208d550ac205ec010934701621dec19891d3085614b419f818f043a041469282911ab65244441881b05fe34ca148c46d18ce317437b862729220a9c441888b102a259462d42418182074c5d2421d994e2e1465a8cb119561f1c65486270ac205ec23683ff05fe20744089165091e43ea0e9c1c70182075c0d78bd900424d1c19881af176a2e0c5ef886b1781071e58f8583018300842b68b1f004215b45b280210ada030447491fd019239ac40c832f038e09040aa832515d6485c3f6881b1e89071e010856d103215f40e3870322e103060eb80210ada13ec40c832f008e030459f8b6915d22cc41ff82910cc222b429888971132032476a87d90eea505ca0a84511a122d5425f84bd109d030601088190ada087419781d70182074c7db8405911e0d263fa8e3c83a700842b68b328183008440c856d01ce075c27d832f0afa071c3b281d301820d2416b8b56869300842b680470a62162c40c821d0ed62d04a0a80c911a60d220e9c57d0eca14c4010856d008e20640e9858b11fa2dac5b68aeb0682153427e41d3804215b40238819065e215c0e991611036505c14880c9168a24cc577434995de3a7457040c1808e215c1a49161283a23bc06041d783ae008405d8b1e83af075c0d7802101762b020ebc40d004202ec0e387030afa20648b881d687bf1d2c62743bd8f722c7a1dac4b71db10e5653588a8838b0c940e2439386a22c2a1c8cae70b95067e3ab819e871b0d5ca67438b9cbe4f321c3c77b0c390a0e7178282870b060c4b7436f8f8e311a18ec27113490c5e2b485e8847f49b449240178dfe005a0ebcb65038e1c0c2be8763004220640738aeb11a62d020e3c1c7036234940d681b1004215f40eb823f174e20648b88d571a6a008440c857d1abe1d8c0739130847f06b418b41d7804209c41979050838f071c5998021063a0dbc4ee8b2116ce06bc561881916862bb42ae84670cba0e144748e6b23fa49b45ac8b0f019204cc0e287ed0fe61efc40d87d7102e08fc22c8783109e139c0eb8802870b2bb45b3857d0ec63f145b7436fa53e0c5e82880210c9202d42a88341232a13cc8c9857d0eca0dbc8fe926d01ae050c18b436fa54e1d94a04941b11d239ac2bc867523be1cfa1a4c85f0fea215c8b083490522244c56e434986922c8a0e9c85f0fea215c8b081d31d660d2619281c516210c76197805c838f0084138832f154e0c7459081af038d0cbe40c8044863b02d419c82710c92) (ReplayFast.packedGroup 6 0x64402e8a748323064402e8741107e01744a8419180ba277a094ca1d035e290a058c6f90dee380a042c61f0a550176042874d00ba02c46f681b1035e2db417d8be0810b15f402e89e30e820e2c0428f8d060631d458f80b11a8e5044148408580ba02c42be89e3010a32cc9f58b1f063a351c2ff8290810b02c402e8e671a8e15f44f1838b1aba021458f89a702f25044a0a82d70bfe50746998303061e032469e8c6519da198453d881d0f3637a497e8e85012a471a042c5890b0e02c402e8e671a8e15f44f18741119e4ebc9d5823923524f9c35a86251a7a021404a810506a10176094819f0eaa15f402e8d2303624fb45b2412980ba067c3aa80b11bce15f4691874111d204a40c8419f833e01742be8d2327da02c46a388e9134d067e02e80b11a8e23a42be8d230e82269c094d3472335017602e80b10e8204a40cf839118ea160a0cfc2b9036206bc0cf8575037223a4828419f979a1c745ab412980ba1d4c0588deb11d20dea02ec0b10e82067c09482b903962744239857500ba233c9d78c7511f20872094c7410252351c4e8831c833f1d040d681cb033e0ae443493350c7e0c0c7a488f2833f09c43a081ad06ae06ec1a283bd03ee067a0ddc2710e8206b41ab8c0f039615d42c480b30a4a0c0c183918f0e7618c433386df042a0aec0dd863d06e244ac1098f5c835b1d040e588e90aea06b415c89a70373233c12893ae835b072c4748afb035a0ef413482c3037109a613885890b0e18f432a911c839702c46a34191835e09a206ec369052502c62be80b10716072c0c88d8501ba1d544d340dd8162072c6c28b810322037212cc30511a9072e05881910ab61d042c3858903961d543a681b1035e09a45b480450b32031c8fe926d1cd61b5c32b80c902662cfc6848287109d072e0c889a7016215f43a08231071505b694d816c816302c40c8893b0b0e02c43a082590396252c733885304e2064469e8b1f05220a0c022832f054e036c6998e8519ea02641658d14839702c40c8893b03950a9e1da8d5c839702c43a08259054e1534555858919663a143a081c31fda072c9e1859d0b3e15fa153c259032212dc3a089ad054e154431f87170d6a537c69e8b1f08fa32cc91682f7106a1e8c97e80951c950bde23e874104b2154431f87170322156c14883f702f21ad42c4805d021648b441688350f464bf404a843b087a40041fe8e3b10910a9e12c80b10e820a9c742834118da1904953941b0d3e1a8ca39867a854f06440588b1f1a7a399c2ad8d5d0df232cc1bc8d32850b08cc0d1405d808a017212cc57d0162278a094c89f196502c605881af016206b40c88b1e816304a40c887410b0e162405881b106d641447608e6b072222ac1848258816304a40588391174902c63a080b1050a3b045d240b1816204a2142c2851cd62e92142c129050a0c245d24285825206443a08b1f054e2e6c39c8284854f06441538b3c859711f41d184212622536a153c5890b0e1d046078d3d1a4a414497f8599018e47f493687990dae195c0648133281509662ad8599018e01148fe926d0dae195c064813304b22ce45668ae10b8a38fc9254259a4da04cc8fe80c9018e195c2cc86d7050e213c5638b0315b607f41ff8258850f1f6c3ee87751076133a142cd1b173630146958ca90b3249b497f86d702663e82094c191077a04a42e1819e825306441de81b103220ef43a081291d82067a094c191077a067c0948c6b0ab612dc3a080450af20d9c2cc80c71cd609c497b81a522d21b5c32b8d6f026603240698a7b0b4a0b2c40f82f70b022452094c191077a12dc3a0857d0aae04a40cfc1ad15f504a637e81810af20d9c2cc80c71cd645a42d38e1b0cce04a20c8c191033e4d1c9f68741233506460c88199050a067c3a093af0c5e31d415388ce83230a140cf819106a61d345f0874d27ce045408291a9012a50ac3a08c75275e189446786b5008a27641438c5518f21fac64242878e9a1d044678c750aaa2aac9d786250d6a399c68693e7020a46a404a82e3050e0cb43e88e0518550d4e5d2819f27ce0454a1589c72352258c03b80f486a312742114285833e4eac142432d864a46a49f38095020a1f22142c19f0e8231d49d78625119e1ad48d493e7012a041419681af1a4a12dca6f82851a790cb60cf93e7020a06443a093af2352025438e8555155631d431288cf0d6a2ed41968b7b170620e45e0432d896e540c1428b9c84b3031c8fe86571f61067e2be89e304b2067c0598e4a84b3067c07d825915f50bde68a87531b0d096639384410d8e195412c81af0c7909662c4911c833f31ac0c88741033e1d4c12c8d870586376c1bd804524da166473581330dae342c2e291b7109d096660d846909d61d4c1ff83a306f649b449391fd0266376c064844e833f067c1618c6b032235bc12c8afb1ab606444ce80cb02f60ffc298855b0e821bdc69e847d213214343f188830f562074a6a8a7b19da195c1c38361081618f428788d90856303a161c60d05850966635845f133a1d0402280c7124e15b446b8e6b23fa195c607863d0caa33b40648a7b03fa0cb47678ecd06a2097c3f48824833f0bdc57d8c6b0322267412c8d6f0196356c25b85810a6234541d18453103a2044417819f1a7a474c9fd8c0f012a18b447542f78e8249b42cc80c7124e47f409986d70cae)) (q (ReplayFast.packedGroup 6 0x4cac40c86f11a12326c0738dc91faa4c1a138c27100420a1c002854715fa48d415cc1ab17190a1e01080050a8e0a1c9b58b6d246a0a260d58be0850f0a1c1444155961a05544764291979a06ac5ab428985120a44174832503560a4e1698b4085231d2c1a78bc126a60d2444e428997b206ac5b2428780424e94002428583562dea140c02126d6001213dc04117f909c6010800526ae4e9c5bd81ab15a908ae00b8aa3282a08aca08426980420a22131c72f03a222ba128d353113a1fd44a042398ec21d9c50086e90cce08e2121c02117d630ec4328c2e847b090c13d823d1e5a0f64875423d87ca548a11dc0210caa253c867423987721382111c0211816070c657421d8042261210dc0211afd084e509801e841f005c55193df032d07660108b5283230084682417f8e8e202200bc01727e2065a00bc01714b102e67cb929c814b29d4558874b1551005e0cb89c9002d02365578a750e8e2ac2015c02b011a1d443a38dfe811b35543a18d5c805737f4701874b1ab5005e0cb808d041e39d400b8a75005629a45588a2d0ae60d8c207402b811a39d41094017832e083c9958a75145a159c0bd8197011a0d7400b8aaf1cea02c42a4802b024a474c9fd80a5147e02545448a97275a14f431683ff1106222c424881508f60764213402b811a065c1ae8017155e02e41a6856702f639d40588549153a262423e853911064584424872b07fa195c0158a3f02fe2a24a5094bf152e1114aa9417f87fe2a5a05cce75156102960928549017100ae0bf833f0e7a029401540b9a71e02e428c91cc802f15240bf834327564d5c0c8875d205a005c46785db275d084e53491f91561083e5548a75041e2ac419282e905a62a5a107d3d7032d06f635d8539029d06ee0108c38837300845e9408d832e4fc40468a58829f4b2c385409180423352046c0910376065c04681bd024a322a048c14f0376065c046932b096e02440dc88df1106327c95e8c528377083c0dd84b7011a053c0cb80912656086c0de81250425086e3a0954b0435083e0dd84b7011a053c0cb8091041d06ee25b808d029e065c048932b03761c0c13886f1054e08740de81250caa18f46a08ce7180e34ac76f8222843b02340cb84b7029e02440dc821c84570c0c713421d91be07fe7558882837b15242b98f711256453a0ddc4b7011a053c0cb8091265615cc3818271037a474c48e801302920a1403481bb03fd086e3a38ddc842733ec0208ddc841f1c0c5588747041d07fe25b86f10caa18f41538fd7222612fc8a140918ee202420e5c6f1026e42aa048d26d02860d9c8fe86fd0a9215cc0bf8e6f1c2e4fec048852b27922434244414f949e02340cb8573029e4944557414f832e02340a781b98e821af20a7ca75032e023499584b7029e1bc40cf80e70372010453441b995662ab454d81b904c5053e48f8aae811b28b40a78a75011a2ac452787470396474c51f906d152d072e0468a75029e06ee55887470e06083c54e414f832e152494c81970a920234381924c81734fec0c98125034202e40a7816f00c20b620d7c021035d06c60108c94826f0084a2e40dd8a721aec2098415116a1c3a05dc5390d7620bc8b290fb093e1044387408d949e2abc0cb8549017629d4138817f0ee206443ae9357275646a446793af012a02342e986250da648342ac8ab115122a5c54e8a3f0df211f4a0187bd145a05ec28640bb955e293c53a8197145a4eac06e80bb119e4ebc39082712836491c1ef8aa881771be42b3817b06864b8404a834b064a1d045548913112a22743fa9217026e28fc05d8a8906b62a5a06ed3e706864b8437d817f036206e446793af26d603720dcc759156106c61a1884d156106be0e18bfa832f008455241918eba31d209bd1b905dd04a60108d4e816f4b5ca99405d8042371a023c0211bed01166fc8021842606c40c8805d0042011449881ca808b084c02e8047036228640d78129008a01740238021016e2a8c8e980bb026e29245258a4709ce253209bc12900ba008405d91d3026e06bc29980450426011c05b8aa30ab6065c5478a85131e07fc3308f6307fe3b540648899282e1dd4532845104be0b8c25f923a832f04a402e8021067e04dc0d78045008e02dc55188df089a220c0829161229e4e8c7b1850f0cf2298a09bc1af02520114109805d008e008405b8aa30362065c50d91d301762a7c4ab8136835f084c02e8047036228640dc805d008e264402e8047004202dc8e987fb0176545c551855b032e15f444a889b105e208c2c58997131e4f9c4b6847d037504a6109805d008e008405b8aa30ab606bc0cb857d142e04a451791d30176545c5148a2509ce3b5451341ff832e017454f8a4b05022a120edc303034906460c88a18805707fc1ae8901234a076c01585b5045508563c8869c837301740238197156105860b084de832f085402e81970dfa072c1b381b9008a3a0c6c291fd0b6e4ba44a1421580ba011c0dc805d0436085401081b91262011210ac1b90429086e50481b114a5085652981af143d04de2ad805d047504b636d8137025906ee08293fe837306e40dd421380ba011c53a41b98372247c0e5c19112a506e60dc805d008e02dc0dd833f032602ec3fd821b153906ee02e8047128506e602e80208323011c02ec19100ba25fa0d6c23d16ad067e3f28ab08323) (q (ReplayFast.packedGroup 6 0x85e0108c60842300846f8420b8042330a104c0211b8907de0108bd483e300846a941df80422f5a0ebc0211b49074e0108c988393008461e41c5a7f604940d0809f09f22b4c0b740b98a86169405c41bd82561b2425741619126178c7ef4155811203aca46412f8dd20582078d0df258e3d6206ec1d5026a3efa065c5d10c1d02ee0108b5e8163009c09440718a7a1bdc2b3817b07fe01067b188951132226c3f187750f52032a013c021004e0834020800516be0d140108de300e200146fb820d03562f4c6c28e6b03ee170c64a82e50e821de46d04071804237e400289e319aa06ac5e980711b423714058827f192902c6010832703fa1984135802f1a0901c601080051bee02648c28a21044a3412020c00f26d6003c013820d068a01042b8832700e20ae405881ab17be2f643a886d101e102c62b893bd0da206ac5ef8bb5279e2f1a020d32b25f649b41058143008101c69b68afd16d62d940388aeb25f62b041a686290ae20c9c9c78751166614f4174937480e318a43a8834b03fa01c413a8b0d0fde4cac51c8ac102f6085a007c027001e37b45ab8ccf02f206ac5e6932b25f633fc6478de90fde071447a874b1bd64e9c6f3400f801e4e9400792fb2656009c19380b1267a02ec0bc80dd19be380c64f8d0d1bba07f4171825f2606084206ec027001e03742b9938f25f606f206ec57326561ff466e8ca5230a4e3c65e40bb864e2db457e8b6b161a1d1c135400f804e003c05d81ab171a2f841a7935517b21d2c1748251178102ee5b68afd26aa2d945a0874b069e0ba4128400f804e003c05d82b9064e08340d58bdf17c22f043a380dd01e30ba409740dd8a82150c368851901ba2ed461681a102322e5410484ae81bb150404c93ad0c5a0ffc445888d102a1ddc2139313031502ee15c85950e8206ac1658be0801f02c40138b6d15822bf45b5874702aa02ec575835d064e08345a080dd185a003c0d081c90caa1b5490c40dd82f615941068b3303be18b41ff853d110636343d291611092195c4068375098e387472340bb8e8e41b45a04041a3fa0d9c37e818103ee0c843ad94b504b900ae03492c4804f008401580271bda30d45ab8de3035602ec5e64027804200ac0138b5f187237e401081ab17a620647358c9505ca341472981d6804f03c4192802b04e2010433e80dd265615cc97d80271c06342c64e823123fa0b8c6e587410192485c2b187ed103624cc9c78daa804f4bec99581810cfa074c37e836724da47f40a180bb068a082c122802683a71d4499589b90cfa1d7c686954b05c621946ee40dd84e200ac078804103a60b0c138802b01e201040e982890ae21b443a886f703562f042b1938f01b9074e5b68b6b0ae21d440e98ac126564bec5868aeb295a1b445a641d38ae22dac3a8834d16d61b446fd8b4c808303c4015827103a607c4466932b0ae64bec0208e031a1632741b3886105c6075a020c27b24da050c8fe89c700f64bec2b9932b119a1b4402082311a1237643a091f484f7150437b8573265605e46218dff1a1a0d5c171825f1b9a1b446d68ddd07fe4264108c7cb05f907c614481ab26da2f620e9cb6526da2db20a7c0810c29042e6c2917081e300840158afd17da337c66a81ab171a02ee466926d0e6e47f2020c75b057a1f82015c02104e21c84015867d0e961d7c085804116ae378c0d58bcd25f6552c64782111ba1010601082710056042c390867d0ebe1d2c0a780411bee0b0c97d85932a9602ea020c0210e4219f43af81d3008230e440c80f1192901062b283250e964cac97d85930082314c6d48cf283a70084390867d0ebe203c3a5834f03562dec20288df29222a4c5e38bb50c4a0be497c414f864a0ba4149410b804209c4390802b0cfa1d7c57e8cdd19aa06ac5c692fb0b26312465e886b198903c607383de8057008439082710056278c0488b5f187206ac5e98819192a074c6e2402b84e200ac57e8ccf17da337466d81790aca0d5c2a08cbd03562e34995857325f632943688c49198a1e8466440cb8aca1ed433080cb08b500ae138802b186a2b5462082850e8e4cac13d402b80560d5c143829106ae0a1c19286f90aca042c2a186d10b2a14643a0814f15822ccc5b58b4102f614f41ff81d315d605540d080f1164a3fec17483a308ba43e485c81f11106458442484b9101907c60f8870a829f06ac1ab82c305de15040bc8565069e1be45e08bb507fe053c0d080f117523fec17483a308ba43e485c82f71106458442484b90e510bde2a0917903e3527435a8625095e16b40b581f0829f15040bc8565064a1c8437c86f101da2e5444a82e304be1b640a7879b22ca1f8c91d86b5097612bc88f81052456062a177c1ab05972f045c181d39ec622743fa81d282170d5c143810b0e8e2f7c0d58b6a8217159437c810b169a2b045998b6b168214e423e88df02f64de2085c2cb058503762a08179178e2ed4085847d11be220c44688490eee037497e42cb8a8205e42b286f903562f1c5e08bb508fa4de446f42c383562f7a143c721103215cc36881bd1ba237ac64788f5042106f62b986d1139202ee995832501762d3458681bd16d502ee0bc8565265648d429682870082314c6798cfb19f23d8c085847d01762252143c5651b56342c64e8dcb0f42376a015c7210ebe00ac5b28287057706ac5ec42878e42) (ReplayFast.packedGroup 6 0x1433e80db00ea03ec010c021000a026206dc34504dd01d6002805d0cfa19441ad8021033205f404080b1077e3c2c0c381b50f5e1df404c83670af239ac13d926d17124bdc4308f9f20ea40cc012805b00e9026633e87630e920dd407390a680bb008417a805d013215b406d810b004e03ba085c0db0cfa026401080050e921d8c16b837501ce0dc432a914a81b7230c06d40ef842e0a4c0f882c322b2097206dc67d019f00842064099800a19f4085405d816a392c0be4021804220640dd4021800a19f46c2874901b60bd42df908102fa00840f882c3282e05240a182f9230a0b7c14940218a46146c6c2817d05ea18a419a80050cfa1d2406d805d01320944067870d111e1fd4a0b88d706a600841b640cf8a7214f417481d70166480a04cc05d21020bd43148335000a19f46c287490ec6036c11a81990de605240a181b50f5a1e1c04c900f112a4594077870d015e01647214099819e3de202ec5bf000a19f46c2874901b60bd43fb888322c2017480782cb282e2024112405d9b0a05f484080050cfa1d2406d82f500ba02640a4814303ae0b7e05787d28133150404c8422846308c435d820a803301b416f80192649104e2098da6887312bc7ce8970886314447cb4429a6f647fa213c4bd097e3f4a212d0b5219210647a944238c4e31c44fb442193aa50c41fc441f8bb225c220ecc810cb2327a209c41318f219746c844138cb61964639441196ae351c0d58bcc881b001469187670506042c378837501ce04dc8a643d398c634c45d18d451ab2458c6754041974634c42b589c91b4e2c746318d31174635646a281790a7e0ffc37c8040859b0bac1664383a6f60e6416e92ee86ab009c31e40878a26021a1a3cb991a52316468f8d1b22c6338a189c3131e220e0c865430b8c0a355217ac005008d05f617a867d02fa00141aa86f30616039c1a3435585ea19f41aa89bf01cd0d5617a817d06aa26fc185435585ea05f433e8005068f1d8c3a490a685eb361433e817d000a45c213dd1fd01a6261c4748127024202c20bec67d034605f417a827b06520bd497d80e70c2a425a194c65b126d0bd68fe80d324da050c56988c10c2a0a9ea4182a720e20f9c83942a787a20f4c845423f9db20a9c6a541a39a2a068c10d936b0436068c2b9836725ee49b411f8143050201647b8423f84360bd411f81a302fa49b48fe80d30192050c5698d711b0e0d2c592888526e2305217acd710436068c474802723fa034c93692fb054a049c0a18ad3164e05f411f80c902ee0b8490b87ed103610444358d64847f1d446c341a38826086c68a8d890e96068c0a1823f119a0bd45928329068e1b846bd4347829a068a178d1611ec635c211fcd151b121d2c10d867d0ebe164c2068d708347362468a8355043615cc0d180c9034a0d1c6b88e9d1aca086c0be8573034a0d1c1af8d151ae20d540d1830f0cfa08fc90485930ebe03248078569128a22748c389170fea0bc41b68fc7128e0ad45fa44158b2a3ac42c7441384364cac67844119ae635f47e58d66881b05f420685690822345c687862708c2246a208cd6502fa21ac6c3440d9a3235a44358d8a86ab1d2c6c44281919a15cc2a489630242271c7b7427b8c0a345433e92fb141a4cac0be834b1ae23624678874b1ec60b9c0ea889905a61f144b341b79fb626a20bec281082215cc9c7827b25f605f49958c5282fb0a0497d867d01ce320420983ff0ad219642308355081a14dc0cc874b201e3a7444a8899019245943ba94151f6e114402b8415027a05e40be81b5036e033220ad2fb274a3242209c65908c20d5420692fb0ae6104c62f941501923a743a087430b22151c6ad441387fe15a429b8ec70279103697d933d19150a0699592fb0cfa23a48fe926d1712034c0a18ad3050218d41fc4281a5f631bc14092fb260a31da140c28125f63274209846b081a49b497d867d050223a45c4932b0ae6189c20a90fd0da2321c1d18c7a882b0d9c09c927117d2454c70d864a88274bec47491fd019249b4099846b0502104c1c08c650c4e14dc7db888b102a4dbc640441399223b446414411a5f6327a13dd2fb18ed09d613a800504f5000613280012709103e075826080d748c403581e2881706ec0e1809088133dd40cd8fc6880f005c55140a9843a065c71781b9035602ec2eb80a8880b1d840ec407d802e048c03e8aa2868700143b342b98252064472681b083ef07dc15c81ab06850ff6056954287bf53a492f43bd82520ed605d8391835606e21c7c1690b650e2e88b9107100243aa1bdc32b26e9078603b81e086f30fbc01c839c804300848c8437580424922185c02106150016010800486e300844a7436b80423942016c02100590d8601094d286b7008460e43538042521a172c02105c90d460108e2a869b00847394349804219da1a1c02116c10cfe0108da0865f0084278432d804213d2193c02108f10c7601084ee8613008427b42fd8042314217dc02119450be60108ce885ef008468342ef80423222174c0211bad0b2e0108db8858700846a142bd8042378a0dac02103690ae60108d5085270084690429180422faa144c02119990a1e0108cae850b008466b427f8042336213dc021147509d60108c3a84e30084605426b804230ba12ec021163509460108b62848b00845a44231804236c2112c02119ed))))) (q (q (q (ReplayFast.packedGroup 6 0x409209bc0592519024608f82eb0252024401385b1100e09ec0dd413593ea297c0cc830b20d1047e1768197026a16c4002807700f602040b4816b06720754120811f1f523e3c7fe82dd026e49b41de41d582d2065c0408077026a16c41c98339063600141458311023e3ea49518ffd026e23dc0c881b103aa40bc815838f205104de4f187610de204dc88a9147071e43da1c9c1dd07ee0ef2188c19700ee04d456981bf025216c407980d3076909ee0e182099fde3fb40cc83c506163fc47f583111fd104d60cb839305da04a41ee816907ee02040c881b907ce0af409a827b077208221f3c3f703720f9645c83be87bb0fdc07593d307690efe0d580ba872704a40b4819705da35e41708073036206440ea8fbf000a0e4c4f1926d037206ac06e80bb11720af21c9c1d5077e48bc3b0926d008e0cac1b687ed0f7e06ec0dc819b07250efe1a8926d06a50cb61df832c864f0efc1934389877e0e2218ec3bf06390c261df8308875f0efc1d743a9877e0ea21d5c3bf0755014e1ee805287c7181402943db87b6014a1f0c46500a50f6622e805287af0f6402943d587ae014a1e8c3e300a50f3e2748052879b0f4402943cb879e014a1e4c3cd00a50f1e1e58052878b0f2402943c3878e014a1e0c3c500a50e3e1e18052870b0f04029438187ce014a1bcc3e500a506661f0805282fb06640be412f8aea04ba03ec38700f906de96381b680030bac0004281822a0a020b0c60302c106f62a681bc8683002c4514335a6aa0012080c4d502010ca62e78378834f108ca964141834e050209ec56502790c4e7fe955104790c2e1ea8052848b14e42a0824484c328540d58a7084bb01d43b041b5858e12fc25e8fc88333109c7e884c92279060e7e082c7098241e20becfcf220e13048884119830615142958573244903be3ea95152302128c365839b13f645da067c67f019e06d2073c59724b5033e33f86830d0a4272020ce6304a9006e00d8041000a4d5c04086150332496c7fe811906820984077805304ba4dac30280e71b26425c2358412803701040029357010218540cc925b1ffa04641a0826101de014c03b807b04ba05f49b5935105ea006c1c286f1019e08fc0d680271d8a020430a805300ee10c41c781ab06250bd60df8e6301e50976020826102320bd44f4800526ae369c9b593510332496c04080531ffa185412e8b6526560aec69d8d3106160e0422e90e085eb00140cc858f0ade0464020826106821c7c3238b9126ae02040298ffd0c2a0cd212ec6f104ba033a120c1bf14cd04661308041033200141a086d1010201ec03b85190b2a107c12081bd095a1b1438881cf023240da130c9190009089e546832908390106020823d044e09842de80f484c3066492d8004844f0104002935702770fcc21e401580360054074404181ea010413080f6808303dc0cc813b23260d0430d80ad000a03d4218843900820464731404182760d048c980ad0332001421884390e3e496c113861b246a1c6c3ac935126ae0bd40958027008236cc69284611a6504ee0cc834101ee02d430d813b0d9205bc32282ec847b08f41fd8052887b014c30a823c887711ac029442d88363aea20fd17b083e0e6a211c1990a8e065a206c1ab16190fd60cb80051a450ee682d805287470e8c029437786f24f841cf4215a3120852178c2f1076d03660408cf51c9603641bb9419086a00fca73869c86ef1a54962821a833f067c55142f1a58a4e448e542a7826e1f0210dc3f9054e014a0d1c4251e9e105c7a840db87ea1414029c0531b12036c68a40539502014c10d81a326da360a06dc21b00a6036c9828d6481b7086c54080530ae6036c1788b2502f21b446bb8d7104364cac67881a31b064e9c6c3853d25f631bc37c8f630ad219841ff88950fc604f423d81c11af50bc610d8a8100a6068c6c193a71b0e4bec63780db26a230549d682f11105036e10d87210e82036c2a388a100a50cd619a86710b550dd695194ea86b34d44107434b945628b219fc0f5142d0cd61d085ab0786194a17dc33509c50bd607b80f501422a8216fc5410845029e0538aa2830f1d74303417b82f61d042ca837082f7061c16f837112c20bd457e8a590ee205ec05988c705f6024c07b811515a50bee9a88bed19be31248368cc482f70dc49a8850b110632f42a4817b19ba332429c86f724b61dbc13c8cc485bf0dc431e818712c20b7c2a4924c830f0dc40c392fb14b1061e6248371030e49f457e418786e227240c3863d06e215cc17d8cbd1306009c4749415029a331466f8431019219847b1856907fe1374216889885f70dc417a930512c10bd60d5863c85bf06ac57e42cb80d246847f0427186560cd413842c3a4da01948fe41af835e0bea149c30304ad011e03a8046846b08d40ee8e4c81af15dc06b922280fb0bac03e427b8bf20ee2137c077071d09766ff8fd51a11094685090a50d02421a11dc6d516d508962d09560842f12a47f841f19c96020420780f483a714f419f41b5a12a1a0484b41998a8e00120a4c7c324bd042e82e8ff303ea425207dc5f3280903be1cb8fdb06ed036e6c387471b11033e06780db22520f0487a40db87960f1487340cfa206436c1eb91108133026410b835903e102661a7834b03a501d6002819680bb278c3b0823a804319f4010810b019d0086085802100ba) (ReplayFast.packedGroup 6 0xe14798404d807e036a025c04b07a20c2c780404b9e0a014c832402980523c141e6906e80530f141e88f02804b3c3c1e89088802f1ffc422831c8007005c001804b02e9000e00b8eeb1fde013c0258fab00063e4c00b8eeb004a016c7f5804d1fde00a41f48fe909260aea014c01700b63fac0258fab005201cc7b54029802e3bac0018f9300b63fac0258fab1fde0cb4420879300a250ca001c0170052016c7f58073002e3bac7f780291fe20e0402d8feb00963eac7b5832d1082211c3c987810005014615880de8007005c7758fef1fe20e0402689b726ba000c03784b524e60ac47b5813e80533fbc00b8eeb0052013e1e88fec8053016c7f580171dd6012c7d5804d1fde0fa47f48029058e3fdc2e6804f09160aea027c29f002e3bac0258fab009a3fbc36986a91ed60cb44238781136d012e00b8eeb00963fbc0288fe907e6014a025c01700a23fa47f6804b1e82106407b8197010e46c4544404b80a23fa40708ff100da005c77580291fde014c4db804b009e3d9c7ec88d123de05da036cfef002e3bac0288fe900a601b43bf8845065a12dca0c405181c23fc400b8eeb1fde01441e691c91fd501460708ff1002e3bac1f480511fd5038600b8eeb1fde180c9ae81f905aa3f9c7fc92a106d63faa02dc01700a23baa00bc20901c20fac7f583ef1fe2178c00b8fed1fde0cb4420921320160ea41d78f67088e016c14740e18412020407c81191e81022604480e102ae038a08cc017032e2a8c46d925b0a920554a0a834a81f33fa400b8fed083203e40cb8aa311b62a2207cc0810411005e1048081096e00247f682091fde005c7f583ed07d600ac7f88fe91fea085c1a485e101f23e4c7a088d11f561c947b540179fde12fc7d584b7001208246ba81651f26005c0ac8087086204649578f40823305540448119117d05660ac820880e746ec9ae40519fde0f340398fef00a20a6414a84b7097e3eac16a8fd926ba07b42f88fe705a647a47c98ff7004a125415dc9b705761dfa169cfef02ce3eac25f829580a23fbc1968fed1082484c1d783ab052a4762168c07523810a6614c8fee858f12442e387ff05772114184429986d63fe214ac5e70bda0a3e7fa87971fb103be0f880ee85173ff47b080f4810b552c042426f87b22a22130c8271f7602748d84229951228fc3168aae837f0c2c79b40c7869a04a2042d26d018e16648fe8101010904d683f83c520e5047e9808511131a4bc438041038ade0fac21884dc81e30984514408d801e09ba020c03902fa0e62007c00f011a040c08f816902d6020403d80410516009c09a80f108623ff40be835508ee19540d6c1ad037e43941c7911c837f0f141c290ee835b443486c830b220105f62a1831e81e30cd400d861501e2201c7fe841102fa089402a839b030a06b40e18cb2835b30346098c050cb20e8c8874185a03e404c1c7900c826b047c9b6857126d60a2c0208081001e023408186d106aa11dc32a861501e2449c879830b2275010608f8169008202040e340418102047c020936d0c2a15c4007808d02063ff43688477048203c61f18b6505760b1a020c081051605a408f8ffd01e20bac03b807b001e0234081816b0b2a10c43a094f3051e2b4c23b8185026a06fc72d86150d2e0cd414c8f9b00823ff43788229044203ac14a81ab035a102481c8fc920f231347bb42958de208fc6ad93e3068d08a656a81ab1ab630245f28d33068e01c4609422185a209dc1e28668837f1d041698295037e280c17a83390d3a08a41b48220852b0b4c19a829485a71bc416981ab035a2d941f182f285a71bc411f82f3058f0f8c6aa413588620a3c23b85951ffa50f490582c705a60b7419a919f039a04d216ec5950e820a52169c4310b2a006c0df8a030672559c92642c78b2a1d04218850f0a8e10543498295053306fc501917e852b1bc414a81ab035a0bcc84383d520d50a566ad8d5d0822303c692918519d90a2e0b48081038e047a078c081023e05a407881c78ade10c473893da81e302345d2811f08620bac03d8081001e0234081811f02d205aca798ad30b2a0b84078875f00362f045ec8be12a120b4a078c28f012611dc7fe86f1010e03c472d920b0d2e071c5978bb4838f03ac12a8f73058e2dfa078c09308ee0e2c0e3809501e243541ea90f881e30f041e380f0838f0a2c0e3428f8a8653ea145ce6311fd071e23b81851af20da4079808f052a04d2049c411079e2f1a007c08d04de047c2ca8741271e15bc2b8851f0a3a146403b807b01021514081816902d60a2c19a81c7256e2b4c0578093254a043431284af01e61ad4047828f05d6003c5f38d5b03fe1c22147c2ed06d20a3c14c83208517047c03b807b010205a40b5828a821b10a4086428ba71e14642a2924d04f64adc057427b8b2a4e3c28c8545021a47fc38884af26f509be0468103069509068349073071e422a0ead0670796418a081c11f041e05ac2a4914f060a3dc404f843104dd02360b58169023e040c2b981a506c6293c0b4811f02d6040c995926d03aa4e9404641d5a316032493681d48473108c2c741d595622a5c4858a68820715cc0d2830d231601ec4e384310205047e08f81598102065a08fc1970123001408f8169012208e408f80052402278ca0e816b02b201dc1758129037206ac05d85b1026e201c205865506e2)) (q (ReplayFast.packedGroup 6 0xc0c19c80231cc630b4079809503ee026c0728245275a038e8ce8e1280030994000811e80bb023410e805c809f02348de82ab02b20ce496e94e10d4500960129092805b054c016804f02ea29340aa925b04b903361e883c506163c4a04bd0cb078e42ea033d0bd065242b2027c04f005a293412e404f82a6071a016c153005a02344fc402d82a6475c01682d9131a50749ed816f009e08f42f98066809f001402180971e96013c1c18766812f1d843b2941313f900b6269815f0dd6476c0168067855e4014107833e805b054c9ef925b24ba05bc0ea94d680330f441858f1c800b00142b786d1000a15bc00c82390ca9006604b80058032065c002802d0caa243c3b0402d800a3d2c3b04019819a065c071808d05d60334900800502921f0c01686a100ce279430c821b23121684136835d23ae0062016c00513c600b2071c0cd02b2038c0668197000a1954132920113c653a40a9814112e60b6c12c81e123ae0dd414c80f882830b4482785d30d45038e066814123ae065c0a993490a1e138437586e308fe480400289e301c604ac3658159059a12b400f92bb0c31038e002924128ce08740714141819a0564066815306020b6c37186eb00ea480403382652472047e5e889e480cf519c03386a2819b4eec06682eb0c0e1952066d27f02a6047a04bc1d524b5015e5448a97066e1d0c4cf888b10e22054441881b22c2189c37b853f02f20ffc7aa84610cb215a416f9199062e3d8c51e936f10921a2422880970782130c02b80cd0f120eba042c7590a8e1bf42b981810109048e1168a3e81f70bf412f836e81c7433485b83c12185037606e830b07b641fa06ed065033241a204fc35f2822037406b809e81bb0a0c0cb409f8162065a048c0fb01220cec0d7409181f602440d980e3009e050c0d793d302460d0404f872d062a099c7628ad326ce05b407a4091835e06cc07d833b01ba024409191830682050407a8511256e398a06ec1b3012203d49ec80fb0282013c0a181b90362064406e82bc836703ec0cac387027d03ee0ca80fb008e1c0c32a8371043a417a0d7c1430779065602780b081f7024407b82ed09f20244023870306e2038c027865501ee02cc07d815d81ee02ac07a816f05e6258a048c081012105068c1850f27a6027c19d8167118e05a4027814302c603d40328ec500b2050470d8a370029050607180470e06013c0e6839f055a08f4a7494190c25038e0a18b710779013e0238197009e038c45c80ba81c704a40a18390809f1c0c32a83710286065409f815d2402280435986670cc61a54349801f009e065c2a980e2809f083c0a081ed200a177c02785b1100d065617682e50e0619541b8905e8287065c080c0050af20d9c0c086fd1cd6504493691fd0586050c0698ad3009a04042d3823701ae093a026d1fd01a649b40a18ad3058600741b39411023249bc02680f6830706d40c140d781ae244410740d781ae0d642b9854904560a047b8914f0156027c11981da823b47748d540d7832e035c19d811d000a249c4f18404823b06cc0cb40d782520c240cb80d7023a065446b8579000a08741b8865514e506561848129035e065a08ec54f023a06520d7c92711ae4b94001802f861a0fdc04c8005005e0a44135827504d237ea017c3f7000a070c105836f050a19840fe82bb0e8e00bc17240d787ee0014161882101ae02640238271124e235c97282e5000606bc18687471176090c0e18288861b07240e1827e86130d642b68196860b43c46ca912285bb1a740678210858f0b1c87240f981f243a2169c2d321be3c541e690d285a70b4c02983c321f10b4e790838f1e550b1e7988053223904566a381150cfa152416393ed24990b1e6ce81150a9210ac1638c3527ca36f2163c2c71bd904566f38115066a37aa090c5bd07e504569f8854908561c0c16e8115024204943b7865505a602cc04f896315a603d407d82f380d20fcc10d85cf06ed0b764638f7101560b7421881c519ea05f216ec8c70e064fc43b7865505ba02040f682f285eb0c1c181923f04ae475413942f3862606b216ecf71013e231c2a4842b01ea03ec91a85950226036407440fb81ea07b40278069005603ec1dd42d3824a03dc7258ffd002207b40d642c7858e4dac6f58571271e4fc42a4842b0ee24dac32885710da2152421589050ede195484f40e38166038a0e2c60d038a4fec176840e858f1dc46f342bb86561d1c91342b19e6e0f24884429f83562a4c6ad429985320e141e48f1e85333ca41eb90dc809f013c8808f31078643920c5c18b035614ec5e342098412356a14ac71125cd0a3e2b784b526361c02120c3d707a243b210bd44b055653a4309421388ee1694020404f809e43641e48f1c809f0f5c02742099a4a18b460741a3884a10b40d141f987c210ec68d415f8fe2057a0f6d2c708ee03da025c04b20ce41f41eb8f0683ab054c17581d513f205d20eac1530a1e144426e41558a1e14440aa415987ea1854016c02d2135055691b84da827f39ac1de41199712115419940f99e660f0c88240e3a54a2a52070c24103aa0f041ed907081bf102c00140738b6a084a037c6170c2501b6036806f1f120f147c2406f83320f2c7c0406d9f0e3e0c1e38f8a80b7016c7be8f8307823e2a02dc05b1ef60f6c7c2405b871e0f2c7bf4051a2ce549481d404f9e4e) (ReplayFast.packedGroup 6 0x8c07c83b701be04fc0a7822700a30144048911b079643fa048c199078e442a028d139221e0f14892402580460094040807b021a07b403b80f9076e037430a809e804b020403d810d03da01dc01180f9076e037404f8335018e020403d810d03da03cc017808f00ee008c07c83b701ba1a5c1ef81ad06aa45fc7cd8093004900be07980c700ee020401180f9076e037428c808d00f603a40488335005e1a5c75c81b103260f7c0d6835523423ebc10b944b25b500be0488335018e008c03b80dd01e603a456980c90e82020407c83b701be156428f851d0a361464046807b005e1a74312816d021a03040d0818f0b4a06bc09980ff00a21ad409a89f504b60934123809706423c4419182ff033a1e9c3d4916511360a7c384829c826b096c0cc813482db06c40c9809f813e024e0498411079e34f40d58b4c805f0244063802300ee03cc0408519011a1e5c3498eb9036200ba048c02300ee0204287807b02da02420e4c3e3026a422a0c9c5a502f9024603b80230a1e023403d80911d8a4684094801b067a1cb2048c02301f2023404080270122064c00d88070c2a096a0c9c0230a1e04a20b6c10d0b4a064c09440238102008c8eb81c902b205b40f6808d005d07264028022838f44dc878830b2245008e0118159010205b40dd41c3a17643141c290b0837707b40dcd07120fa0e14833409f813e437c86a83c721d5027e04f90f90782445a04fc38507aa441a011c1590102027c1e2838f02da07b4832400f8046003a042c085001d06d6147800e8367219c00741b18426003a08ac115001d040e081800e835f098400741978e02003a0bec17d001d0106020800e80a30144007419591b6003a0c9c27b001d06467dd800e821b04340074187a7be003a0c0c187001d05ee9ed800e81cf039c00741738862003a043c087001d05c620a800e82db1b4400740b98172003a0b4c4ff001d057e769800e82b34e3c0074155a67a003a008c011001d050e8ff800e828327cc007413f9f86003a09cd3f1001d04de92d800e825b4db40074129a49a003a08fd32b001d046e8c5800e823349740074101a46a003a07dd1b1001d03e62b7800e81d7150c00740e58eba003a071c75b001d037e2b8800e81bb15cc00740c78b2a003a05dc58f001d02c62c6800e8157152400740a98a8a003a04fc00f271e0204368809f061641ba04fc1ed20c502460fc8da707b234c203ac30b215901760b8808d02dd01661e2907680af003c2a18974809f4dac007404d955228645578057156100ae11d817a801f01340cb802b08821c9c00783f5032e01d41a181d8805701340cb8b7100ea003c328835b07ea00ac0cb404d80b204a2022c003008a276a023c1391f7901160f381f31de900ae1a190a2801f04a40cb800f16e20162007c04700ea0114026802b0cd60244007804f0e82027a007c04d008e003c02e81bb0c5a039202ec0450056024402e404f818e003c1a881d306f500ae02680450056011c03a80b113c6013c0e481d701520bea04fc9d118fa1392048c197012204fc0d08193024a04dc183936680bb01143358365032e024402693fb032604942a780ab060e4d9c4dd82530a5203ac24185f5095a45ec6b582dc809b01340cb80910e4e0162026c02b001e01d4058876113c6077c02e83be808b00ac026804480bb065c03a8387013d013602680598176003c1c8404d832e024402681250c1a0bb4a5982b8809b065c09f819527f6494c06f402b80ea1c843b08197009a1a8c4f180b100b203dc015800102a607ec17583ad172d01660078059077900ae35080f50056086a026c721009a06ac05d8075032e02c41c3876113c6016406e837116e203dc05593e90caa102c8124059832e02c41c3807500ee01740d0805927f503760cb80f709f204940b740db81c645e206bc3c520a902c6026807513c602c2069c23d104e4d72058c19700ea1d84063906105da072c1f28128813f1c9c0ec409b94fa23ec11e40998102256c03ed2d919e9013600781b8805f03744f64021a05207a4780400f832e0084108809f07ee003c08085791ca60d9c8fe926d11d2013408c80d3054a031c03d80d101ee036c01e82b30136276a007c0d7032e026400782bf0162000c16b802f0445003e04f819707ee0b040ee80f9001e01f207cc19701ee03d407c89c7007a01d412e89e3270503e604f80751f5203ea04cc197013e01d404c80f90f6603ee12e89e3039503e603d80d107f902660cb83f70132027c02380d70176150417280b105ae5044181830f01f2047c08d80fb06de4c74177411f813e011c17b827f263e0ba208dc747057608c443b40f9813e011c17c8d3d263e0a1a03ec09f018e065c03a88c300f9034601c811a813747f4069926d11d208cc0b48167040101f64f182a6809f0d8404f8352805b158c1d284cd025a132a011c56f0002054c3058a410d2e1a5401184e1043e0b6c26f89d5090a03444c040238d2a1a5c00081531482182c9ef875d0dc6413c00f81d1005a1c0429084870c46284c45f8315061e0c1c1038173118a535c011402d900a05d200cc019058d009613b8b2f183d00163308b6c800300b42ca802d2402000403a89e30049000603a809f000a000474883bc8003065c016920100ba01f405d8fa904ca278c0a9808d013e001403b807b009e056408286010002))) (q (q (ReplayFast.packedGroup 6 0xdc0048805038e00f47f689e7218d0026063817301f212dc26d800900421854018c5f100ad004e00b808d01f2017ca3d806300f201840cb94150002144405880310026016c8258fcf033642f415a8b94806300c402083db03de4102020c1ef209100c685683db2175008686b9107030a3e947ab827d0926043c3c68843065d005e08c8039002e17740734017865203e401180170072023401890131ffe00840418061110d008607c8023002e0ca40189013202200e425b8159020600bc0b980e71fda27a40b28153202a4c6c2dc868520323e640b08020806303e4011801706fe023425b80312176019c2e0804102b2040c0178173217227a40b28153217e4c6c34290c11f4640f42f2802080830dfc07c8023002e023403390bb033242e2018c32901f2008c00b803903ea01040418061006101060fa832901f2008c00b810302e6054c98d803183ce412a010c495023a0c7200bc03900c60fac04140138c2a13842f880f901c627fa006c00d0026020a007d0c707b64312001c0410be6003c06580f9001e05c4487804b00820ecc2f981e3001e012c02083ed07d217cc30791eb0b7212dca7f8f0d000600840188491002e0e2201ec4171511003e025804107da0fa41d98fa9005e061c00791a1003a45540b784b5029a007c01e867d1b66000c0108051082e40cc0f48f0a80a30c9c93188e2803f03dc1a5400f818e012c02083ed030e01f4007801102de05341a5400f808217cc025860b005e031c34a81d1003e0fb408c817702ea003c26c84b506e60a8c022404b808217cc309804101f2012c04680632896008c9ee404b8b9e012a020c18701f205cc26e814d00820144068834a808303e40b984db018e01ac020806d2896185c04680e3027501b607c817309b6031c7d4802f00da038c1318615117e0fca036c11901f205cc26d81370846413c2f8806b00821bbc358861307e6023415582a906724b6a035c04101f2049c0b980c709ba136c0b285f100a20fcc30a805781c601ba028c5cf01cd01060a98173032d00d632a863d00330b1c00c8f3907ae43ba017c0c7026e108c0548041026e0464028802f02e603e411e8035004605ac0b284dd00c6015c33c815714ea29a411a8a4e80af03e402b823c80a30144046901d00b303e402bc02300a901460b7814d00a2046409b811101a201560c3834a80a3031c09b80a9084608f4020c697008d00be02181108023059c07c817309ba0ecc09b84230a2e14540bd8159024e045c14d802f025a1cc4008828d1d2a1942017c2eb02e606d40b380f909ba0ecc8d0829b024e05ac0bd89c3030e056430b80e7047a0df403e8db3004a2a240018ee708320082012c0c30116456a008c16701f205cc26e83b323420bac0da8117024e04dc21185170a2a05ec0ac816b025a1cc41468e95011e03d42938f0b206607a4001400580ee0204011851901f20edc0028011004a03840b481250081009603b80050102004401180f9076e146403d8d6b004a49540dd4025810201dc01180f9076e0014008807b1ad60142004c0550385001603b8081004603e41db80df004a00bc32b8005001201ac1134009801202040468025081e01dc01180f9076e0014036802f0cae015c02c806b8d3a10cc07040598392096c2258d3080af00bc32b808d004a103c12a805700f6073c403859d239e0d740354057801202040128077004603e41db8005005e195c06e80df0a1e1464070808d081e020403d8077086603bc18c869d019e02d405180af1d8a4684a79944f156a0a84181825707a50026002802f0cae0234012840f00ee020401180f9076e143c28c807b004e038418c800901de02d405180af1d8a4684a79944f156a0a8414993c48013023401180f9004e001403b8081076e143c00480ef01c1002604680250046001428d80b5035e2202002c02f0cae0234012840f004603e406f808100f601dc02b88b32a1e0c64051864d0172002472d92bf04aa01647b98c65000a416202cc0f901be0164002823f03ce40e2002c0dd1e2206ac002405981f20edc06b905680af020403b802301f20edc02881b880ab01541e2807480ab42bc1c790b880a301441e2830b20c50146837838f20c900be01180f9018e00bc040920b00ee0edc8478059210500be03b8081004603e41db8051011a009420780c700ee020401180f9076e037c03d802f01ca006c09f919f00aa4b6c02b835d04e62d741cd80e080af50f4440402f818e008c06f875f00ee020401180f9076e037406f807b005e027c1ce92690046037c07c8081005e01ec06e8077076e031c04f839d044a02342d08025081e0c6423b80af0a3e147417a8411110250f412482cf030500be0638693011a009401180f90a1e1464040807b005e028c050817d072a04ac0138209021500be0408077004603e41db80c70d26023401280dd0a36146403d8ad302da06840c8943d06322202012c0c700ee020401180f9076e01ec079802f011e03540128091066a015c04b809300a1025e06385190d2e3ae46b5817d028204ac0a4405781f2037406f851f0a3a14640468d9f0f2e1a4c39a8eb902fa059409582db00ae02dc11683448127008c0488335018e03cc01780d50e82195c34e862501ba037c00280931d3e2f82049c29f035607fa002c0df16820014575409181e600bc06a80770102) (ReplayFast.packedGroup 6 0x33b200cccef03562c42009c0070012001467a81f10016003c09c80c702e6392c03e8001015203640088219015a266c034801d2342004c95b401597be06ac14e40138012002c0078007015207c417580c70002036419880119c96001403e82c10ce60344a0c400f800e392c19a8cf5018e00140008655001e02ac054835501b210847869471258608f2007c00703e20bb408f83350caa392c67a80c7000a000405d851d0a3e003c06c80b306ae0e341aa8345058a3c32007c00500fa080c07482a5002a044c0ae81308017001c0638741010e05cc725800500fa07c4096833519ea000407581550296071421b80ad0016182c304869500e6003c17680270342356c7318d5d1a4a34cc5d2807118c9003e075812b1205002e003800519ea392c00083f9094e01a4178809d26b900260048aaf0002101c53a8935001629d4000800f023e28b2007c747069e1594390832b033e007c1d3400b825a2ac2004c0e5018d001e0048007018e0044046800f04361a5c0a187d50015004600095511ffa00044398007047a1e540a1864301a5002e00b8221024500260008009062600240008017000e021c07d803d152d00260008017080e002c0218013001200440ba4013810e031c00380131ad61a5c8f24011a5be086a004c043002e0594004400b802e05dc01c8e9680130d2c751811a800f000400b8407000e00240708019006d002600580330012543c00880a90046281405d4011801600cc0008017080e02fc041400982aa000400b80088017001c000821b002e003c01f950f02aa00262038008800f000400b8407000e005c05e83b6800f000400b8407000e4ac4aa887b0800f005c028400181f205640088017041e001c0088001002e002c024834a80171f5423b91570b920e641cb8fdb0042002c2ce802b036608a44e0898303c607aa015cfdb08ee008407281b70451002600b834a800f00440038009001e47240088001018e00c40bd40098022001c4028008800f08f400380e0803f273c53a401181f204640b981950022007c0ba8153005608f4961931b1dd100ae00f801102ee05d40a9817301f2000c04d931b0089007e0b9801100b246bc43180078742001a008c195025a0464046801f02f6004408f80410c2e08f44d0839e802301540c381810232031c00f808d02de0044015802f01ed00ae015863c805f031c046801f02de0044082817301f205ec36b81370a5a14543a08195010e04b408c8181030e02540c6802502b608340178bc700a6012c5f040539ab62ae45c28e7725f9012e5e3834f009637049088883111a45843bb8729031615a402b404b95862f0c5c792fd0ad240c2017c6d70a5a00bc5b6880d112a459458f921116d500be0d580db1ab50096061803b00fa031200fc195023202340a98041047a4b0c0a88147005e061c176801f0312007404c8024803f02340a68187003d010600182ec806b26649404029822a2a8a010c02900420f241e69118804300a401090fd07a20ac2014c0211e4a3cbc1e282b0804300840148f2f00a64462014c37f048206fa010c021005200d489b83d1224500d601a95510f22002c08c950e806b00a412090e28053008478d92771e7500860108f3703323cba010c3790702446200bc005002e03dc00c805f00423c1c83883c920f9008607b80170032017c014401981d602a496340178032005c30a4019800a08f200bc041010e031c34b8191066a05cc002800f01ea008400b805b030e012c3f88019006a00ae4b081ab00550106070804100bf02ec07c828a8083031c11e80e100c602a4020821480b7060400b904f0b9a03e436686ab2392137a02bcabd16e22dca028c0bf076d0106020861500a2038401783128083014434b804101c20e84003831280a3268c0208fdb01d604a40b9829480831a5c10d823d002e3f6a01ecaa3080e00f413783a321f20f3c54e403d81d600de080834a8013002400740238d2e031a007c2d3019a0b4c0078f17070a3c8a010cf9510de03d200bc1190f2a0c4a009d50f0652010c0bb400f85a60f241eb90d4801b083c1a5400781f2008c0468013000e180c006801701060f5401b800f03ea3fb200bc07f01f202ec211818700462a5c557834b14ea19e40ab88e914d2293c55882e7057500360038013002e002407c818700460d2c30183f1076201fc043802f0322023407c8023029a0794a0a8089001a008454481a3083607bc8234021a15e07bc821400d9e9e07bc7a3400982e6061c07c80230041001e009801702e6061c07c80230012003486b8007004307041a540078042403407c80bb02e60ec401e84d9000d00f604690b301f226340a9931b03ce4112010d0eb011a42cc07c80bb084605cc08c8023096e3bc41d8800702a64c6c26c904521ea17ac15b832d108221e436e86a50d4e558c8794007a1d6023485980f9030e008c25b832d10821e4c7e680f9096e0d2c51581e5000e0ad4822400d801a00dc010400d900a03e40b98017011a136c26e90ad20120b540f39040801303e400980bb0846005c0b9818702320234011800900fe00341f684db10c61374827816500420aac07889831f4e124c8864021800651ba006c07f010e00bc0c880f900460164a0a8089151206a420b83048013004c0438017005e06440b980f9030e02340118001001a020c9ee81b5291a)) (q (ReplayFast.packedGroup 5 0x2ac4a0880a70349002608f800c800f001c0018009069500460278010801300040018009151214dc0088aa9000e021408f8a1914d22ac490e8a97014a05e460b83ff019204f4a0a8aa28023000c5578003001a0044075801500262a7200ac0010006002400388e90099004e0018aa30002000c554800915123edc441853d0dee001c54b800300122a2413c81791431004600280ba801b000c10780031432000c006400fa2c2403c54b400d835628b2004c00502b1001e001820e800b0034001c00501ea005c7258003043608f40c4800f000e01f40b980c700020044094875f01524b0ca9b8013001204bc253835503d500260008011025202a400982ed0011004e00b8e4b000a03d4001821b047a0624007800700fa0314a9b92c3086a0b2a008c003000a086c11e8423003604dc41384a726b9003e00b8e4b00060624002807d01ea086c034801d0012002c0d082ec8007001400b807d02e603d47258001000603ac0a581292756006c21b4003800a005c03e80f50012392c000800f00ba00ec001822f23420a5c03483f3133610d405492ef0251000e00b8e4b001e017401d80130006001407a80150021004e002801700fa000406e898702e10046007805d000a005c0ae8e4b007604c407e94d7001203d403e8087002200940c880e90b9e0bb4000835d05920812008c003000a005c007805d1c9600ec07a80b50b7a266a001c00f001200040bd815f00061ba4176400f8012003c0a98040801f005c725800501ea234409980c70e82032400482e100020044007871125124a3c4258423009e4f9c00d82eb020202ec2ac8013137a54241b689bd0fda1e948b0819d01d9004e0008d55047e0942008c00501ea005c72580130022069c00ac43502410046004801305d604e400b8e4b000a03d44688001025202a4008804702c6092c7f0899b0ba211d2009c00501ea0194004801700fa0bb40a2801d01a20482006c0dd0019003e000800f28da173400586cc801f1684a26400b801605cc0de400b81d60004094400983e2005a003c0ab016604dc01a40018012001c0008aa303e2002c08f810100220bb2005c00100521042004c007000200240638cf5066a04b40f88e4b0e82032404a800b001e04e41758013020202ec2ac801f0f32220c00a8895112e1dcc00c8bc708fa2f045608923172a2f7c0bc854122f2384c87d86b90d6e125408481070802100c01640198002001c19a812d018e1d040f8800b001e04e41758cf50192005444d87a90de2001403e94d5003210bc099816f234201a40c1401581da005411f880d1ab9005600a81ab16da05fc586401f8f4a458407694d5081a) (q (ReplayFast.packedGroup 1 0x1c54e800100162962000c0010006002453482e3064a003400880a515622aa40028363149e485c00787ec800b00040028003001a00245348011014a) (ReplayFast.packedGroup 0 0x18a750006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31480 : (runProg 6 (evenMask 217) (s31480,get4 s31480 0) p31480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h24 h60 h76 h80 h88 h96 h103 h104 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R Z7515 u108 108),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),(R (R Z4726 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1885 45),(R Z5454 u96 96),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2617 113),Z5871,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3868,(R (R (R Z7662 u24 24) u88 88) u104 104),(R u76 Z185 76)⟩,⟨Z1323,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1323,Z1323⟩,⟨(R u109 Z2115 109),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2843,(R (R (R Z6464 u24 24) u88 88) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z447 65),Z4203,(R Z7773 u104 104),(R u65 Z447 65)⟩,⟨(R u29 Z1483 29),(R Z5127 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),Z5697,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6819 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4527 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1723,Z5230,Z1723,Z1723⟩,⟨(R u16 Z2451 16),Z5782,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3359,(R Z7137 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z7554,Z35⟩,⟨Z1128,(R Z4772 u8 8),Z1128,Z1128⟩,⟨Z1946,Z5479,Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z6131,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z276,(R Z3980 u8 8),(R (R Z7680 u24 24) u88 88),Z276⟩,⟨Z1351,(R Z4889 u8 8),Z1351,Z1351⟩,⟨Z2162,(R Z5587 u96 96),Z2162,Z2162⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6492 u24 24) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z496 76),Z4239,(R (R Z7802 u104 104) u108 108),(R u76 Z496 76)⟩,⟨(R u93 Z1499 93),(R Z5146 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),(R Z5720 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,(R Z6848 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4578 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1765,(R Z5263 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,(R (R Z7237 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,Z7588,(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),(R Z4811 u8 8),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1976 u104 104),(R (R Z5506 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2775,(R (R Z6246 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z296,(R Z4035 u8 8),Z7702,Z296⟩,⟨Z1384,(R (R Z5070 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2199,Z5624,Z2199,Z2199⟩,⟨Z2979,Z6594,Z2979,Z2979⟩⟩,⟨⟨(R Z537 u12 12),Z4350,(R Z7826 u108 108),(R Z537 u12 12)⟩,⟨(R u93 Z1535 93),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),(R Z5737 u96 96),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3264,(R (R Z6947 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z883,(R Z4623 u103 103),Z883,Z883⟩,⟨Z1819,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2526 49),(R Z5827 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3538,(R (R Z7334 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R (R Z7642 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u29 Z1266 29),(R Z4840 u8 8),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2033,(R Z5537 u96 96),Z2033,Z2033⟩,⟨Z2807,Z6416,Z2807,Z2807⟩⟩,⟨⟨(R Z348 u103 103),Z4163,(R Z7742 u104 104),(R Z348 u103 103)⟩,⟨Z1413,(R Z5107 u103 103),Z1413,Z1413⟩,⟨(R Z2239 u108 108),Z5652,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3038,Z6705,Z3038,Z3038⟩⟩,⟨⟨Z558,Z4455,Z558,Z558⟩,⟨(R u93 Z1592 93),Z5185,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2386 45),Z5754,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7022,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R Z985 u84 84),Z4671,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1835,(R (R Z5311 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u49 Z2576 49),Z5853,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,(R Z7494 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,Z7522,(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),(R Z4755 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1917 109),(R Z5458 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2660,Z6021,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R (R (R Z7666 u24 24) u88 88) u104 104),(R u65 Z221 65)⟩,⟨Z1333,(R (R (R Z4873 u8 8) u60 60) u124 124),Z1333,Z1333⟩,⟨Z2133,Z5567,Z2133,Z2133⟩,⟨Z2861,(R (R Z6472 u24 24) u88 88),Z2861,Z2861⟩⟩,⟨⟨Z477,Z4215,(R Z7777 u108 108),Z477⟩,⟨(R u93 Z1487 93),Z5132,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2309 45),(R (R Z5702 u60 60) u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3180,(R (R Z6823 u24 24) u88 88),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z682 16),(R Z4535 u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1736,Z5242,Z1736,Z1736⟩,⟨(R u16 Z2455 16),(R (R Z5787 u60 60) u124 124),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3385,(R Z7146 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R (R Z7568 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),(R Z4777 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1950,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1950,Z1950⟩,⟨Z2749,(R Z6142 u108 108),Z2749,Z2749⟩⟩,⟨⟨Z283,(R Z3991 u8 8),(R (R Z7686 u24 24) u88 88),Z283⟩,⟨Z1356,(R (R (R Z4898 u8 8) u60 60) u124 124),Z1356,Z1356⟩,⟨Z2182,(R (R Z5600 u96 96) u103 103),Z2182,Z2182⟩,⟨(R u113 Z2921 113),(R Z6542 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4246,(R Z7806 u104 104),(R u76 Z500 76)⟩,⟨(R u29 Z1503 29),(R Z5157 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),(R Z5724 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3234,Z6855,Z3234,Z3234⟩⟩,⟨⟨Z776,Z4587,Z776,Z776⟩,⟨Z1786,(R (R Z5274 u60 60) u124 124),Z1786,Z1786⟩,⟨(R u113 Z2512 113),Z5813,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,Z7307,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7598 u108 108),Z88⟩,⟨Z1187,(R (R Z4818 u8 8) u103 103),Z1187,Z1187⟩,⟨Z1984,(R (R Z5518 u60 60) u124 124),Z1984,Z1984⟩,⟨Z2780,Z6270,Z2780,Z2780⟩⟩,⟨⟨Z300,(R Z4043 u8 8),(R Z7707 u104 104),Z300⟩,⟨Z1394,(R Z5091 u96 96),Z1394,Z1394⟩,⟨Z2209,(R (R Z5635 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2991,(R Z6614 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z543 76),Z4387,Z7847,(R u76 Z543 76)⟩,⟨(R u29 Z1554 29),Z5173,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),(R Z5741 u96 96),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3272,(R (R Z6973 u24 24) u88 88),Z3272,Z3272⟩⟩,⟨⟨(R Z930 u84 84),(R Z4635 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1823,Z5297,Z1823,Z1823⟩,⟨(R u49 Z2532 49),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3543,(R (R Z7341 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R (R Z7646 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z4846 u8 8) u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,(R Z5541 u96 96),Z2041,Z2041⟩,⟨Z2820,Z6426,Z2820,Z2820⟩⟩,⟨⟨(R Z352 u103 103),Z4170,(R Z7747 u104 104),(R Z352 u103 103)⟩,⟨(R u20 Z1424 20),Z5111,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2244,(R Z5658 u96 96),Z2244,Z2244⟩,⟨Z3044,Z6793,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z599 76),Z4479,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1604 u96 96),Z5189,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u45 Z2396 45),Z5760,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3319,Z7084,Z3319,Z3319⟩⟩,⟨⟨(R u20 Z992 20),Z4691,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1847,Z5437,Z1847,Z1847⟩,⟨(R u49 Z2589 49),Z5859,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3596,(R (R Z7502 u24 24) u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R Z7532 u108 108),(R u65 Z22 65)⟩,⟨Z1105,(R Z4759 u8 8),Z1105,Z1105⟩,⟨Z1930,(R Z5462 u96 96),Z1930,Z1930⟩,⟨(R Z2677 u84 84),(R Z6076 u108 108),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R (R (R Z7671 u24 24) u88 88) u108 108),(R u65 Z233 65)⟩,⟨Z1342,(R (R Z4877 u8 8) u103 103),Z1342,Z1342⟩,⟨Z2150,Z5575,Z2150,Z2150⟩,⟨Z2867,(R (R Z6478 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z483 u12 12),(R Z4223 u103 103),Z7785,(R Z483 u12 12)⟩,⟨(R u93 Z1491 93),Z5137,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),(R (R Z5709 u96 96) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3195,Z6833,Z3195,Z3195⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4543 u60 60) u96 96) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1755,Z5252,Z1755,Z1755⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z5795 u103 103),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3420,Z7202,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R (R Z7572 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1146,(R Z4799 u8 8),Z1146,Z1146⟩,⟨Z1967,(R (R Z5491 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2763,Z6156,Z2763,Z2763⟩⟩,⟨⟨Z287,(R (R Z4007 u8 8) u96 96),(R Z7690 u108 108),Z287⟩,⟨Z1360,(R (R (R Z4902 u8 8) u60 60) u124 124),Z1360,Z1360⟩,⟨(R Z2186 u108 108),(R Z5604 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2934 113),Z6552,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z510,(R Z4327 u96 96),(R Z7814 u104 104),Z510⟩,⟨(R u29 Z1507 29),Z5161,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),(R (R Z5728 u96 96) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3244,(R Z6860 u104 104),Z3244,Z3244⟩⟩,⟨⟨(R u16 Z793 16),Z4599,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1799,Z5280,Z1799,Z1799⟩,⟨(R u113 Z2516 113),(R Z5818 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3472,(R Z7313 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R Z7612 u108 108),(R u1 Z92 1)⟩,⟨(R Z1195 u88 88),(R Z4824 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1998,Z5527,Z1998,Z1998⟩,⟨Z2784,(R (R Z6356 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R Z325 u8 8),Z4134,Z7732,(R Z325 u8 8)⟩,⟨Z1402,Z5096,Z1402,Z1402⟩,⟨Z2214,Z5642,Z2214,Z2214⟩,⟨(R Z2995 u124 124),(R Z6630 u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4403,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1564 29),Z5177,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),(R Z5745 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3279,(R Z6984 u104 104),Z3279,Z3279⟩⟩,⟨⟨Z934,(R Z4647 u103 103),Z934,Z934⟩,⟨Z1827,Z5303,Z1827,Z1827⟩,⟨(R u113 Z2552 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3568,(R Z7377 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z139,Z3829,(R (R (R Z7653 u24 24) u88 88) u108 108),Z139⟩,⟨Z1307,(R (R Z4852 u8 8) u96 96),Z1307,Z1307⟩,⟨Z2051,Z5550,Z2051,Z2051⟩,⟨(R Z2834 u103 103),Z6444,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4177 u60 60) u124 124),Z7754,(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1470 29),Z5115,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z5669 u60 60) u124 124),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R Z3048 u124 124),Z6800,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R (R Z4502 u60 60) u124 124),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5211 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2411 109),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3328,Z7091,Z3328,Z3328⟩⟩,⟨⟨(R u20 Z999 20),Z4703,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5442,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2603 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3617,(R (R Z7506 u24 24) u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3679,Z7536,(R u65 Z27 65)⟩,⟨(R Z1118 u24 24),(R (R (R Z4765 u8 8) u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1937,Z5474,Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6114,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,Z3884,(R (R Z7676 u24 24) u88 88),Z267⟩,⟨Z1346,(R (R Z4881 u8 8) u103 103),Z1346,Z1346⟩,⟨Z2158,Z5580,Z2158,Z2158⟩,⟨(R Z2887 u104 104),(R (R Z6484 u24 24) u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u76 Z489 76),Z4232,(R (R Z7798 u104 104) u108 108),(R u76 Z489 76)⟩,⟨(R u93 Z1495 93),(R Z5142 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),(R Z5716 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3206,Z6842,Z3206,Z3206⟩⟩,⟨⟨Z724,(R Z4559 u103 103),Z724,Z724⟩,⟨Z1760,(R Z5259 u96 96),Z1760,Z1760⟩,⟨(R u49 Z2490 49),Z5800,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3451,Z7206,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R (R Z7576 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z1167,(R (R Z4805 u8 8) u103 103),Z1167,Z1167⟩,⟨(R Z1972 u104 104),(R (R Z5500 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2771,Z6193,Z2771,Z2771⟩⟩,⟨⟨Z291,(R (R Z4019 u8 8) u103 103),(R Z7697 u104 104),Z291⟩,⟨Z1375,(R Z5062 u96 96),Z1375,Z1375⟩,⟨Z2192,(R (R Z5614 u60 60) u124 124),Z2192,Z2192⟩,⟨Z2963,(R Z6574 u108 108),Z2963,Z2963⟩⟩,⟨⟨(R Z533 u12 12),Z4336,(R Z7819 u108 108),(R Z533 u12 12)⟩,⟨(R u93 Z1531 93),(R Z5165 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),(R Z5732 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3259,(R Z6866 u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4611 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1814 u103 103),(R Z5285 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2522,(R Z5823 u103 103),Z2522,Z2522⟩,⟨Z3531,Z7317,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R (R (R Z7636 u24 24) u88 88) u108 108),(R u1 Z103 1)⟩,⟨(R Z1199 u88 88),(R (R (R Z4835 u8 8) u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2002,(R Z5533 u96 96),Z2002,Z2002⟩,⟨Z2795,(R (R Z6402 u24 24) u88 88),Z2795,Z2795⟩⟩,⟨⟨Z332,(R Z4148 u96 96),Z7738,Z332⟩,⟨Z1409,Z5101,Z1409,Z1409⟩,⟨Z2235,Z5646,Z2235,Z2235⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨Z554,(R Z4427 u96 96),Z554,Z554⟩,⟨(R u29 Z1568 29),Z5181,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,(R Z5749 u96 96),Z2382,Z2382⟩,⟨Z3293,(R (R Z7009 u104 104) u108 108),Z3293,Z3293⟩⟩,⟨⟨Z979,Z4659,Z979,Z979⟩,⟨Z1831,(R (R Z5307 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u113 Z2556 113),(R (R Z5847 u60 60) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3575,(R (R Z7489 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3850,(R (R Z7658 u24 24) u88 88),(R u76 Z176 76)⟩,⟨Z1315,(R (R Z4858 u8 8) u96 96),Z1315,Z1315⟩,⟨(R Z2056 u8 8),Z5558,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2838 u103 103),(R (R Z6456 u24 24) u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4187,(R (R Z7769 u104 104) u108 108),(R u1 Z408 1)⟩,⟨(R u29 Z1474 29),Z5121,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6811 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4515 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5218,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2424 109),Z5774,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3339,(R (R Z7117 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u20 Z1009 20),(R (R Z4711 u60 60) u124 124),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5446 u103 103),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2613 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3632,(R (R Z7510 u24 24) u88 88),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7516,(R u1 Z5 1)⟩,⟨(R u93 Z1077 93),(R (R Z4727 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1886 45),(R Z5455 u96 96),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2628,(R (R Z5872 u60 60) u124 124),Z2628,Z2628⟩⟩,⟨⟨(R Z190 u84 84),Z3873,(R (R (R Z7663 u24 24) u88 88) u104 104),(R Z190 u84 84)⟩,⟨Z1328,(R (R Z4868 u8 8) u103 103),Z1328,Z1328⟩,⟨(R u109 Z2116 109),(R Z5564 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2846,(R (R (R Z6466 u24 24) u88 88) u108 108),Z2846,Z2846⟩⟩,⟨⟨Z455,(R Z4210 u96 96),(R Z7774 u104 104),Z455⟩,⟨(R u93 Z1484 93),Z5129,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z5698,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,(R (R Z6820 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4531 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1733,(R (R Z5232 u60 60) u124 124),Z1733,Z1733⟩,⟨Z2452,(R (R Z5783 u60 60) u124 124),Z2452,Z2452⟩,⟨Z3373,(R Z7138 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,Z7562,(R u1 Z36 1)⟩,⟨Z1131,(R (R Z4773 u8 8) u96 96),Z1131,Z1131⟩,⟨Z1947,Z5480,Z1947,Z1947⟩,⟨Z2731,Z6134,Z2731,Z2731⟩⟩,⟨⟨Z277,(R Z3982 u8 8),(R (R Z7681 u24 24) u88 88),Z277⟩,⟨Z1353,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1353,Z1353⟩,⟨Z2170,Z5593,Z2170,Z2170⟩,⟨(R (R Z2892 u88 88) u104 104),Z6534,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4241 u60 60) u124 124),(R Z7803 u104 104),(R u76 Z497 76)⟩,⟨Z1500,(R Z5147 u96 96),Z1500,Z1500⟩,⟨(R u109 Z2323 109),(R Z5721 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3216,(R Z6849 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4579 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1770,(R Z5264 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z5809,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3458,Z7239,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R Z7589 u104 104),(R u65 Z70 65)⟩,⟨(R Z1173 u24 24),(R (R Z4815 u8 8) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1978,(R (R Z5507 u60 60) u124 124),Z1978,Z1978⟩,⟨Z2776,Z6258,Z2776,Z2776⟩⟩,⟨⟨Z297,(R (R (R Z4038 u8 8) u60 60) u124 124),Z7704,Z297⟩,⟨Z1385,Z5071,Z1385,Z1385⟩,⟨Z2203,(R Z5627 u103 103),Z2203,Z2203⟩,⟨Z2982,(R (R Z6603 u104 104) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z539 76),Z4351,(R Z7830 u108 108),(R u76 Z539 76)⟩,⟨(R u93 Z1536 93),(R Z5170 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2356 109),(R Z5738 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3266,Z6950,Z3266,Z3266⟩⟩,⟨⟨(R u20 Z894 20),(R Z4627 u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1820,(R Z5290 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2527 49),(R Z5828 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3539,(R (R (R Z7336 u24 24) u88 88) u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R (R Z7643 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u29 Z1267 29),(R (R Z4841 u8 8) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2035,(R Z5538 u96 96),Z2035,Z2035⟩,⟨Z2815,(R Z6418 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R Z349 u103 103),Z4164,(R Z7743 u104 104),(R Z349 u103 103)⟩,⟨Z1414,Z5108,Z1414,Z1414⟩,⟨(R Z2240 u108 108),(R Z5654 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3041,Z6707,Z3041,Z3041⟩⟩,⟨⟨Z564,(R (R Z4458 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1593 93),Z5186,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2393 45),Z5757,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3314 u96 96),Z7039,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4682 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1836,Z5312,Z1836,Z1836⟩,⟨(R u49 Z2578 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3593,Z7495,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z7524 u108 108),(R u65 Z19 65)⟩,⟨Z1091,(R Z4756 u8 8),Z1091,Z1091⟩,⟨(R Z1920 u103 103),(R Z5459 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2666,(R (R Z6054 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z226 65),Z3877,(R (R (R Z7667 u24 24) u88 88) u108 108),(R u65 Z226 65)⟩,⟨Z1335,(R Z4874 u8 8),Z1335,Z1335⟩,⟨Z2136,(R (R Z5569 u60 60) u124 124),Z2136,Z2136⟩,⟨(R Z2864 u24 24),(R (R Z6474 u24 24) u88 88),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z478,Z4218,(R Z7778 u108 108),Z478⟩,⟨(R u93 Z1488 93),Z5133,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2310 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3181,(R (R Z6824 u24 24) u88 88),Z3181,Z3181⟩⟩,⟨⟨Z696,(R Z4536 u96 96),Z696,Z696⟩,⟨Z1749,Z5243,Z1749,Z1749⟩,⟨Z2456,Z5788,Z2456,Z2456⟩,⟨Z3386,(R Z7152 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R (R Z7569 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),(R Z4779 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1956,(R Z5487 u103 103),Z1956,Z1956⟩,⟨Z2750,Z6146,Z2750,Z2750⟩⟩,⟨⟨Z284,(R Z3995 u8 8),(R (R Z7687 u24 24) u88 88),Z284⟩,⟨Z1357,(R Z4899 u8 8),Z1357,Z1357⟩,⟨(R Z2183 u108 108),(R Z5601 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2927 113),(R Z6543 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z501 76),Z4247,(R Z7809 u104 104),(R u76 Z501 76)⟩,⟨(R u29 Z1504 29),Z5158,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),(R (R Z5725 u96 96) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3235,(R (R Z6856 u104 104) u108 108),Z3235,Z3235⟩⟩,⟨⟨(R u16 Z780 16),(R Z4591 u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1787,(R Z5277 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2513 113),(R (R Z5814 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,(R (R Z7308 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,Z7599,(R u1 Z89 1)⟩,⟨Z1190,(R Z4819 u8 8),Z1190,Z1190⟩,⟨Z1987,(R Z5521 u96 96),Z1987,Z1987⟩,⟨Z2781,Z6278,Z2781,Z2781⟩⟩,⟨⟨Z320,(R Z4047 u8 8),(R Z7712 u108 108),Z320⟩,⟨Z1395,Z5093,Z1395,Z1395⟩,⟨Z2210,Z5637,Z2210,Z2210⟩,⟨Z2992,(R Z6615 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z544 76),(R Z4391 u103 103),Z7850,(R u76 Z544 76)⟩,⟨(R u29 Z1555 29),Z5174,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),(R Z5742 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3273,(R (R (R Z6974 u24 24) u88 88) u104 104),Z3273,Z3273⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1824,Z5299,Z1824,Z1824⟩,⟨(R u113 Z2549 113),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3563,(R (R Z7342 u24 24) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R (R Z7650 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),(R (R Z4849 u8 8) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2042,(R Z5543 u103 103),Z2042,Z2042⟩,⟨Z2822,Z6434,Z2822,Z2822⟩⟩,⟨⟨Z380,Z4172,(R Z7748 u108 108),Z380⟩,⟨(R u76 Z1442 76),(R (R Z5112 u60 60) u124 124),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2247,(R Z5659 u96 96),Z2247,Z2247⟩,⟨Z3045,(R (R Z6794 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z605 76),(R Z4483 u103 103),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u16 Z1616 16),(R (R Z5190 u60 60) u124 124),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u45 Z2397 45),(R Z5762 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3320,Z7086,Z3320,Z3320⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4698 u60 60) u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1848,Z5438,Z1848,Z1848⟩,⟨(R u49 Z2590 49),(R (R Z5860 u60 60) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3613,(R (R Z7503 u24 24) u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3674,Z7533,(R u65 Z24 65)⟩,⟨Z1114,(R (R Z4760 u8 8) u103 103),Z1114,Z1114⟩,⟨Z1931,(R Z5463 u96 96),Z1931,Z1931⟩,⟨(R (R Z2678 u84 84) u124 124),Z6080,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z244,Z3881,(R (R (R Z7672 u24 24) u88 88) u108 108),Z244⟩,⟨Z1343,(R (R Z4878 u8 8) u103 103),Z1343,Z1343⟩,⟨Z2151,Z5577,Z2151,Z2151⟩,⟨Z2868,(R (R Z6479 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z485 u12 12),(R Z4224 u103 103),Z7794,(R Z485 u12 12)⟩,⟨(R u93 Z1492 93),(R Z5139 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),(R Z5710 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3199,Z6839,Z3199,Z3199⟩⟩,⟨⟨(R Z720 u80 80),(R Z4547 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1756,Z5253,Z1756,Z1756⟩,⟨(R (R Z2485 u80 80) u104 104),Z5797,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3422,(R (R Z7203 u24 24) u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R (R Z7573 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),(R Z4800 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1968,Z5493,Z1968,Z1968⟩,⟨Z2764,Z6162,Z2764,Z2764⟩⟩,⟨⟨Z288,(R (R Z4008 u8 8) u96 96),Z7691,Z288⟩,⟨Z1362,(R Z4903 u8 8),Z1362,Z1362⟩,⟨Z2187,(R (R (R Z5605 u60 60) u96 96) u124 124),Z2187,Z2187⟩,⟨Z2942,Z6557,Z2942,Z2942⟩⟩,⟨⟨Z512,Z4331,(R Z7816 u104 104),Z512⟩,⟨(R u29 Z1508 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3245,(R Z6862 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z4602,(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨Z1800,Z5281,Z1800,Z1800⟩,⟨(R u113 Z2517 113),(R Z5819 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3527,Z7314,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,Z7620,(R u1 Z99 1)⟩,⟨(R Z1196 u88 88),(R (R Z4827 u8 8) u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1999,(R (R Z5529 u60 60) u124 124),Z1999,Z1999⟩,⟨Z2785,Z6366,Z2785,Z2785⟩⟩,⟨⟨Z328,Z4142,(R Z7733 u104 104),Z328⟩,⟨Z1403,Z5097,Z1403,Z1403⟩,⟨Z2229,Z5643,Z2229,Z2229⟩,⟨(R Z2996 u124 124),(R Z6632 u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4411 u60 60) u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1565 29),Z5178,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),(R Z5746 u96 96),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3280,Z6987,Z3280,Z3280⟩⟩,⟨⟨Z936,Z4651,Z936,Z936⟩,⟨Z1828,(R (R Z5304 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2553 113),Z5843,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3569,Z7386,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z141,Z3830,(R (R Z7654 u24 24) u88 88),Z141⟩,⟨Z1309,(R (R Z4854 u8 8) u96 96),Z1309,Z1309⟩,⟨(R Z2052 u8 8),(R Z5551 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2835,(R (R Z6450 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4178 u60 60) u124 124),Z7756,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1471 29),(R Z5116 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5677 u60 60) u124 124),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3049 u124 124),Z6803,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4503 u60 60) u124 124),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5214 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),(R Z5766 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3333,(R (R (R Z7111 u24 24) u88 88) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u20 Z1003 20),Z4706,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5443 u96 96),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2604 113),Z5864,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3618,(R (R Z7507 u24 24) u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,Z7537,(R u65 Z28 65)⟩,⟨(R Z1119 u24 24),(R Z4767 u8 8),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1940,Z5475,Z1940,Z1940⟩,⟨(R u113 Z2713 113),Z6118,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3885,(R (R Z7677 u24 24) u88 88),(R Z269 u8 8)⟩,⟨Z1347,(R (R Z4882 u8 8) u103 103),Z1347,Z1347⟩,⟨Z2159,(R (R Z5581 u60 60) u124 124),Z2159,Z2159⟩,⟨(R Z2888 u88 88),(R (R Z6486 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z491,Z4234,(R (R Z7799 u104 104) u108 108),Z491⟩,⟨(R u93 Z1496 93),(R Z5143 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),(R (R Z5717 u96 96) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3207,Z6843,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z729 16),Z4563,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1761,(R (R Z5260 u96 96) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2505 49),Z5801,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,Z7209,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R (R Z7577 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R Z1169 u24 24),(R Z4808 u8 8),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1973 u104 104),Z5501,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2772,(R Z6203 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z293,(R Z4023 u8 8),(R Z7698 u108 108),Z293⟩,⟨Z1380,Z5064,Z1380,Z1380⟩,⟨Z2193,Z5616,Z2193,Z2193⟩,⟨Z2965,Z6578,Z2965,Z2965⟩⟩,⟨⟨(R Z534 u12 12),(R Z4339 u103 103),(R Z7820 u108 108),(R Z534 u12 12)⟩,⟨(R u93 Z1532 93),(R Z5166 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),(R Z5734 u96 96),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3260,Z6869,Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4612 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,(R Z5286 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2523 49),(R Z5824 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3533,Z7318,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R (R Z7637 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1200,(R Z4836 u8 8),Z1200,Z1200⟩,⟨Z2003,(R (R Z5534 u96 96) u103 103),Z2003,Z2003⟩,⟨Z2796,(R (R Z6404 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨Z334,Z4155,Z7739,Z334⟩,⟨Z1410,Z5103,Z1410,Z1410⟩,⟨(R Z2236 u108 108),(R (R Z5647 u60 60) u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3019,Z6664,Z3019,Z3019⟩⟩,⟨⟨Z555,Z4435,Z555,Z555⟩,⟨(R u29 Z1569 29),Z5182,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3298,(R Z7010 u104 104),Z3298,Z3298⟩⟩,⟨⟨Z980,(R (R Z4662 u60 60) u124 124),Z980,Z980⟩,⟨Z1832,Z5308,Z1832,Z1832⟩,⟨(R u113 Z2557 113),(R (R Z5850 u60 60) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3577,Z7490,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3854,(R (R Z7659 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z1316,(R (R Z4860 u8 8) u103 103),Z1316,Z1316⟩,⟨Z2083,(R Z5559 u103 103),Z2083,Z2083⟩,⟨(R Z2839 u103 103),(R (R Z6458 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4194,(R Z7770 u104 104),(R u65 Z434 65)⟩,⟨(R u29 Z1475 29),Z5122,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2298 45),(R (R Z5690 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6812,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4519 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5219 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2433 u103 103),(R (R Z5776 u60 60) u124 124),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3351,Z7128,Z3351,Z3351⟩⟩,⟨⟨Z1042,Z4715,Z1042,Z1042⟩,⟨(R (R Z1870 u104 104) u108 108),Z5449,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2614 113),Z5868,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3633,(R (R Z7511 u24 24) u88 88),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,Z7517,(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),Z4731,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),(R (R Z5456 u96 96) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u20 Z2647 20),(R (R Z5982 u24 24) u88 88),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z194,Z3874,(R (R (R Z7664 u24 24) u88 88) u104 104),Z194⟩,⟨Z1329,(R Z4869 u8 8),Z1329,Z1329⟩,⟨(R u109 Z2121 109),(R Z5565 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,(R (R (R Z6468 u24 24) u88 88) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z459,(R Z4211 u96 96),(R Z7775 u104 104),Z459⟩,⟨(R u93 Z1485 93),(R Z5130 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3169,(R (R (R Z6821 u24 24) u88 88) u104 104),Z3169,Z3169⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4532 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1734,(R Z5236 u96 96),Z1734,Z1734⟩,⟨(R u16 Z2453 16),Z5785,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3375,Z7139,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,Z7565,(R u1 Z37 1)⟩,⟨Z1138,(R Z4775 u8 8),Z1138,Z1138⟩,⟨Z1948,(R Z5481 u103 103),Z1948,Z1948⟩,⟨Z2734,Z6136,Z2734,Z2734⟩⟩,⟨⟨Z281,(R Z3983 u8 8),(R (R Z7683 u24 24) u88 88),Z281⟩,⟨Z1354,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1354,Z1354⟩,⟨Z2171,(R (R Z5595 u60 60) u124 124),Z2171,Z2171⟩,⟨Z2893,Z6535,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4242 u60 60) u124 124),(R Z7804 u104 104),(R u76 Z498 76)⟩,⟨(R u29 Z1501 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3232,Z6851,Z3232,Z3232⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4580 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1782,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2510 113),Z5810,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,Z7259,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,Z7591,(R u65 Z71 65)⟩,⟨Z1174,(R Z4816 u8 8),Z1174,Z1174⟩,⟨Z1980,Z5508,Z1980,Z1980⟩,⟨Z2777,(R Z6262 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z298,(R (R (R Z4039 u8 8) u60 60) u124 124),(R (R Z7705 u104 104) u108 108),Z298⟩,⟨Z1388,Z5088,Z1388,Z1388⟩,⟨Z2204,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2204,Z2204⟩,⟨Z2989,(R Z6606 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z541 76),Z4367,(R Z7831 u108 108),(R u76 Z541 76)⟩,⟨(R Z1552 u96 96),(R Z5171 u103 103),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2357 109),(R Z5739 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3267,(R (R Z6959 u24 24) u88 88),Z3267,Z3267⟩⟩,⟨⟨Z926,(R Z4630 u103 103),Z926,Z926⟩,⟨Z1821,Z5294,Z1821,Z1821⟩,⟨(R u49 Z2528 49),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3540,(R (R Z7337 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R (R (R Z7644 u24 24) u88 88) u104 104),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),(R Z4842 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2036,(R (R (R Z5539 u60 60) u96 96) u124 124),Z2036,Z2036⟩,⟨Z2817,(R Z6422 u108 108),Z2817,Z2817⟩⟩,⟨⟨(R Z350 u103 103),Z4167,(R Z7745 u104 104),(R Z350 u103 103)⟩,⟨(R u20 Z1415 20),Z5109,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2241,(R (R Z5655 u96 96) u103 103),Z2241,Z2241⟩,⟨Z3042,Z6709,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4459 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1594 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),(R (R Z5758 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7054,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z988,(R (R Z4683 u60 60) u124 124),Z988,Z988⟩,⟨Z1837,(R Z5420 u96 96),Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z5856,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3594,Z7498,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7525,(R u65 Z20 65)⟩,⟨Z1095,(R (R Z4757 u8 8) u96 96),Z1095,Z1095⟩,⟨Z1924,(R Z5460 u96 96),Z1924,Z1924⟩,⟨(R Z2675 u124 124),(R (R Z6056 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R (R (R Z7668 u24 24) u88 88) u108 108),(R u65 Z227 65)⟩,⟨Z1336,(R Z4875 u8 8),Z1336,Z1336⟩,⟨Z2138,Z5572,Z2138,Z2138⟩,⟨(R Z2865 u24 24),(R (R Z6476 u24 24) u88 88),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R Z481 u12 12),Z4219,(R Z7779 u108 108),(R Z481 u12 12)⟩,⟨(R u93 Z1489 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),(R (R Z5706 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3182,(R (R Z6826 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨Z715,(R Z4538 u96 96),Z715,Z715⟩,⟨Z1751,(R (R Z5244 u60 60) u124 124),Z1751,Z1751⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z5792 u103 103),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3413,Z7168,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R (R (R Z7570 u24 24) u88 88) u104 104),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z4781 u8 8) u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1957,Z5488,Z1957,Z1957⟩,⟨Z2754,Z6152,Z2754,Z2754⟩⟩,⟨⟨Z285,(R Z3999 u8 8),Z7688,Z285⟩,⟨Z1358,(R Z4900 u8 8),Z1358,Z1358⟩,⟨(R Z2184 u108 108),(R Z5602 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2928 113),Z6546,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z502,Z4315,(R Z7811 u104 104),Z502⟩,⟨(R u29 Z1505 29),Z5159,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,(R (R Z5726 u96 96) u103 103),Z2329,Z2329⟩,⟨Z3237,(R Z6857 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z781 16),Z4595,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1788,Z5278,Z1788,Z1788⟩,⟨(R u113 Z2514 113),(R (R Z5815 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3469,Z7310,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R Z7606 u104 104),(R u1 Z90 1)⟩,⟨Z1191,(R Z4821 u8 8),Z1191,Z1191⟩,⟨Z1989,(R Z5524 u103 103),Z1989,Z1989⟩,⟨Z2782,Z6286,Z2782,Z2782⟩⟩,⟨⟨(R Z321 u8 8),Z4122,Z7722,(R Z321 u8 8)⟩,⟨Z1396,(R Z5094 u103 103),Z1396,Z1396⟩,⟨Z2211,Z5638,Z2211,Z2211⟩,⟨(R Z2993 u124 124),(R Z6617 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z545 76),Z4395,Z7851,(R u76 Z545 76)⟩,⟨(R u29 Z1556 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),(R Z5743 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3274,(R (R (R Z6975 u24 24) u88 88) u108 108),Z3274,Z3274⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1825,(R (R Z5300 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2550 113),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3564,Z7356,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R (R Z7651 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),(R (R Z4850 u8 8) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2044,Z5547,Z2044,Z2044⟩,⟨Z2828,Z6440,Z2828,Z2828⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4174,(R Z7749 u108 108),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z5113,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2253,(R (R (R Z5660 u60 60) u96 96) u124 124),Z2253,Z2253⟩,⟨(R Z3046 u124 124),Z6795,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4487,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1628 u24 24),(R (R Z5191 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2398 45),(R Z5763 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3323,(R Z7088 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4699 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1854,(R (R Z5440 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u49 Z2591 49),(R (R Z5861 u60 60) u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3614,(R (R (R Z7504 u24 24) u88 88) u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,Z7534,(R u65 Z25 65)⟩,⟨(R Z1116 u24 24),(R Z4761 u8 8),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1934,(R (R Z5470 u60 60) u124 124),Z1934,Z1934⟩,⟨(R (R Z2679 u84 84) u124 124),Z6084,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z247,Z3882,(R (R Z7673 u24 24) u88 88),Z247⟩,⟨Z1344,(R (R Z4879 u8 8) u103 103),Z1344,Z1344⟩,⟨Z2152,(R (R Z5578 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2871,(R (R Z6480 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z486 76),Z4227,Z7796,(R u76 Z486 76)⟩,⟨(R u93 Z1493 93),(R (R Z5140 u96 96) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3203,(R Z6840 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R Z721 u80 80),(R Z4550 u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1758,(R (R Z5255 u60 60) u124 124),Z1758,Z1758⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z5798,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3427,Z7204,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R (R Z7574 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z1148,(R (R Z4802 u8 8) u96 96),Z1148,Z1148⟩,⟨Z1969,(R (R Z5496 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2768,(R (R Z6186 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z289,(R Z4011 u8 8),Z7692,Z289⟩,⟨Z1368,Z5058,Z1368,Z1368⟩,⟨(R Z2188 u108 108),(R Z5606 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2946,Z6561,Z2946,Z2946⟩⟩,⟨⟨Z531,Z4334,(R Z7817 u104 104),Z531⟩,⟨(R u29 Z1509 29),Z5163,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),(R (R Z5730 u96 96) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3254,(R Z6863 u108 108),Z3254,Z3254⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z4603,(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R Z1812 u103 103),(R (R Z5282 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3528,Z7315,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R (R Z7634 u24 24) u88 88),(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),(R Z4829 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2000,Z5531,Z2000,Z2000⟩,⟨Z2786,Z6368,Z2786,Z2786⟩⟩,⟨⟨Z329,(R Z4146 u96 96),(R Z7734 u108 108),Z329⟩,⟨Z1406,(R (R Z5099 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2231,(R (R Z5644 u60 60) u124 124),Z2231,Z2231⟩,⟨(R Z2998 u124 124),(R Z6636 u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z550,Z4415,Z550,Z550⟩,⟨(R u29 Z1566 29),Z5179,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2365 109),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3284,(R Z6994 u108 108),Z3284,Z3284⟩⟩,⟨⟨(R u20 Z941 20),Z4652,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1829,Z5305,Z1829,Z1829⟩,⟨(R u113 Z2554 113),(R (R Z5844 u60 60) u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3570,Z7393,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3831,(R (R Z7655 u24 24) u88 88),(R (R Z163 u8 8) u12 12)⟩,⟨Z1310,(R (R (R (R Z4856 u8 8) u60 60) u96 96) u124 124),Z1310,Z1310⟩,⟨(R Z2053 u8 8),Z5555,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2836 u103 103),(R (R Z6452 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4179 u60 60) u124 124),Z7757,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1472 29),Z5118,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z5681 u103 103),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3050 u124 124),(R (R Z6806 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z4507,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5215,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2420 109),(R Z5767 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3335,(R (R Z7114 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u20 Z1004 20),Z4707,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1867 u104 104),Z5444,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2605 113),Z5865,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3619,(R (R Z7508 u24 24) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,Z7538,(R u65 Z29 65)⟩,⟨Z1120,(R Z4770 u8 8),Z1120,Z1120⟩,⟨Z1943,Z5476,Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R (R Z6122 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3886,(R (R Z7678 u24 24) u88 88),(R Z270 u8 8)⟩,⟨Z1348,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1348,Z1348⟩,⟨Z2160,(R (R Z5584 u60 60) u124 124),Z2160,Z2160⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6488 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z492,Z4235,(R (R Z7800 u104 104) u108 108),Z492⟩,⟨(R u93 Z1497 93),(R Z5144 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R Z5718 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3208,Z6845,Z3208,Z3208⟩⟩,⟨⟨Z750,Z4566,Z750,Z750⟩,⟨Z1762,(R Z5261 u96 96),Z1762,Z1762⟩,⟨(R u113 Z2506 113),(R (R Z5804 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,Z7211,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,Z7579,(R u65 Z67 65)⟩,⟨(R Z1170 u24 24),(R Z4809 u8 8),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1974 u104 104),Z5502,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2773,Z6216,Z2773,Z2773⟩⟩,⟨⟨Z294,(R Z4027 u8 8),Z7699,Z294⟩,⟨Z1381,(R Z5065 u103 103),Z1381,Z1381⟩,⟨Z2197,(R (R Z5622 u60 60) u124 124),Z2197,Z2197⟩,⟨(R Z2970 u60 60),Z6586,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z535 u12 12),Z4343,(R Z7821 u108 108),(R Z535 u12 12)⟩,⟨(R u93 Z1533 93),(R Z5167 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3261,Z6871,Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4615,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),(R Z5287 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2524 49),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3534,Z7319,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R (R Z7638 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1254,(R (R Z4838 u8 8) u96 96),Z1254,Z1254⟩,⟨Z2031,(R Z5535 u96 96),Z2031,Z2031⟩,⟨Z2797,Z6410,Z2797,Z2797⟩⟩,⟨⟨Z340,(R Z4159 u103 103),Z7740,Z340⟩,⟨Z1411,(R Z5104 u96 96),Z1411,Z1411⟩,⟨(R Z2237 u108 108),(R (R Z5650 u60 60) u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3023 u60 60),Z6694,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z556,Z4447,Z556,Z556⟩,⟨(R u93 Z1590 93),Z5183,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2384 45),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3304,(R Z7013 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4663 u60 60) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1833,Z5309,Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R Z5851 u60 60) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3578,Z7491,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z180,Z3861,(R (R (R (R Z7660 u24 24) u88 88) u104 104) u108 108),Z180⟩,⟨Z1321,(R Z4863 u8 8),Z1321,Z1321⟩,⟨(R u45 Z2084 45),(R Z5560 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,(R (R Z6460 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),Z4195,(R Z7771 u104 104),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z5692,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6815,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4522 u96 96) u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5227 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2435,Z5777,Z2435,Z2435⟩,⟨Z3353,(R Z7130 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4722 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R (R Z5451 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R (R Z5869 u60 60) u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3635,Z7512,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3645,Z7518,(R u1 Z9 1)⟩,⟨(R u93 Z1083 93),(R Z4751 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),(R Z5457 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2649 u60 60),(R (R Z5984 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R (R (R Z7665 u24 24) u88 88) u104 104),(R u1 Z195 1)⟩,⟨Z1330,(R Z4872 u8 8),Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z5566,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2857,(R (R Z6470 u24 24) u88 88),Z2857,Z2857⟩⟩,⟨⟨Z466,(R Z4212 u96 96),(R Z7776 u108 108),Z466⟩,⟨(R u93 Z1486 93),Z5131,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z5701,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3179,(R (R (R Z6822 u24 24) u88 88) u108 108),Z3179,Z3179⟩⟩,⟨⟨Z671,(R Z4534 u96 96),Z671,Z671⟩,⟨Z1735,Z5238,Z1735,Z1735⟩,⟨(R u16 Z2454 16),(R (R Z5786 u60 60) u124 124),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3382,(R (R Z7145 u104 104) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R (R Z7567 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z1140,(R (R Z4776 u8 8) u103 103),Z1140,Z1140⟩,⟨Z1949,(R Z5483 u103 103),Z1949,Z1949⟩,⟨Z2748,(R Z6138 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z282,(R Z3984 u8 8),(R (R Z7684 u24 24) u88 88),Z282⟩,⟨Z1355,(R Z4897 u8 8),Z1355,Z1355⟩,⟨Z2180,(R Z5599 u96 96),Z2180,Z2180⟩,⟨(R u49 Z2895 49),(R Z6541 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4243 u60 60) u124 124),(R Z7805 u104 104),(R u76 Z499 76)⟩,⟨(R u29 Z1502 29),Z5155,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),(R Z5723 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3233,Z6853,Z3233,Z3233⟩⟩,⟨⟨(R Z774 u80 80),Z4583,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1783,(R Z5266 u96 96),Z1783,Z1783⟩,⟨(R u113 Z2511 113),(R (R Z5811 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,Z7262,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z87,Z3732,Z7592,Z87⟩,⟨Z1186,(R Z4817 u8 8),Z1186,Z1186⟩,⟨Z1983,Z5516,Z1983,Z1983⟩,⟨Z2778,(R Z6266 u108 108),Z2778,Z2778⟩⟩,⟨⟨Z299,(R (R (R Z4040 u8 8) u60 60) u124 124),(R Z7706 u104 104),Z299⟩,⟨Z1391,Z5090,Z1391,Z1391⟩,⟨Z2205,(R Z5630 u103 103),Z2205,Z2205⟩,⟨Z2990,(R Z6613 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z542 76),(R Z4378 u96 96),(R Z7832 u108 108),(R u76 Z542 76)⟩,⟨Z1553,Z5172,Z1553,Z1553⟩,⟨(R u109 Z2358 109),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3268,Z6961,Z3268,Z3268⟩⟩,⟨⟨Z929,(R Z4631 u103 103),Z929,Z929⟩,⟨Z1822,(R (R Z5295 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2530 49),(R Z5831 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3542,(R (R Z7339 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3797,(R (R (R Z7645 u24 24) u88 88) u108 108),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),(R Z4844 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2038,(R Z5540 u96 96),Z2038,Z2038⟩,⟨Z2818,(R Z6424 u108 108),Z2818,Z2818⟩⟩,⟨⟨(R Z351 u103 103),Z4168,(R Z7746 u104 104),(R Z351 u103 103)⟩,⟨(R u20 Z1418 20),Z5110,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2243,(R Z5656 u96 96),Z2243,Z2243⟩,⟨Z3043,(R (R Z6719 u24 24) u88 88),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z594 76),Z4467,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1595 93),Z5188,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2395 45),Z5759,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7083 u24 24) u88 88),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u20 Z991 20),Z4687,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1838,(R Z5432 u96 96),Z1838,Z1838⟩,⟨(R u49 Z2587 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3595,(R (R Z7501 u24 24) u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,Z7527,(R u65 Z21 65)⟩,⟨Z1101,(R Z4758 u8 8),Z1101,Z1101⟩,⟨Z1925,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1925,Z1925⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6074 u108 108),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R (R (R Z7669 u24 24) u88 88) u108 108),(R u65 Z232 65)⟩,⟨Z1337,(R (R Z4876 u8 8) u103 103),Z1337,Z1337⟩,⟨Z2144,(R (R Z5574 u60 60) u124 124),Z2144,Z2144⟩,⟨(R Z2866 u24 24),(R (R Z6477 u24 24) u88 88),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4222 u103 103),Z7783,(R Z482 u12 12)⟩,⟨(R u93 Z1490 93),Z5136,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R Z5708 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,(R (R Z6828 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4542 u60 60) u96 96) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1753,Z5245,Z1753,Z1753⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z5793 u60 60) u103 103) u124 124),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3417,Z7174,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R (R (R Z7571 u24 24) u88 88) u108 108),(R u1 Z44 1)⟩,⟨(R Z1145 u88 88),(R Z4783 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1960,Z5489,Z1960,Z1960⟩,⟨Z2762,Z6154,Z2762,Z2762⟩⟩,⟨⟨Z286,(R (R Z4006 u8 8) u96 96),(R Z7689 u104 104),Z286⟩,⟨Z1359,(R (R (R Z4901 u8 8) u60 60) u124 124),Z1359,Z1359⟩,⟨(R Z2185 u108 108),(R Z5603 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2933 113),Z6548,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z503,Z4319,(R Z7813 u104 104),Z503⟩,⟨(R u29 Z1506 29),Z5160,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),(R (R Z5727 u96 96) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3242,(R Z6858 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u16 Z787 16),Z4596,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1789,Z5279,Z1789,Z1789⟩,⟨(R u113 Z2515 113),Z5816,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3471,Z7311,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R Z7610 u104 104),(R u1 Z91 1)⟩,⟨Z1193,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1193,Z1193⟩,⟨Z1996,Z5526,Z1996,Z1996⟩,⟨Z2783,(R (R Z6354 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R Z324 u8 8),Z4124,Z7731,(R Z324 u8 8)⟩,⟨Z1400,Z5095,Z1400,Z1400⟩,⟨Z2212,(R (R Z5640 u60 60) u124 124),Z2212,Z2212⟩,⟨(R Z2994 u124 124),(R Z6619 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4402,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1557 29),Z5176,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3278,Z6982,Z3278,Z3278⟩⟩,⟨⟨(R Z933 u84 84),(R Z4643 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1826,Z5302,Z1826,Z1826⟩,⟨(R u113 Z2551 113),(R Z5837 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3566,Z7364,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R (R (R Z7652 u24 24) u88 88) u104 104),(R u65 Z130 65)⟩,⟨Z1304,(R (R (R Z4851 u8 8) u96 96) u103 103),Z1304,Z1304⟩,⟨Z2047,(R (R Z5548 u60 60) u124 124),Z2047,Z2047⟩,⟨Z2831,Z6442,Z2831,Z2831⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4175,(R Z7751 u108 108),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 Z1469 29),Z5114,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2263 u60 60),(R Z5662 u96 96),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3047 u124 124),(R Z6799 u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4495,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5192,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),(R Z5764 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3325,Z7089,Z3325,Z3325⟩⟩,⟨⟨(R u20 Z998 20),Z4702,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1860,Z5441,Z1860,Z1860⟩,⟨(R u113 Z2602 113),Z5862,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3615,(R (R (R Z7505 u24 24) u88 88) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,Z7535,(R u65 Z26 65)⟩,⟨(R Z1117 u24 24),(R Z4763 u8 8),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1936,Z5471,Z1936,Z1936⟩,⟨(R (R Z2680 u84 84) u124 124),Z6106,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z256,Z3883,(R (R Z7674 u24 24) u88 88),Z256⟩,⟨Z1345,(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),Z1345,Z1345⟩,⟨Z2157,Z5579,Z2157,Z2157⟩,⟨Z2877,(R (R Z6482 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z488 76),Z4231,(R (R Z7797 u104 104) u108 108),(R u76 Z488 76)⟩,⟨(R u93 Z1494 93),(R Z5141 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),(R Z5715 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,(R Z6841 u108 108),Z3205,Z3205⟩⟩,⟨⟨Z722,(R Z4551 u96 96),Z722,Z722⟩,⟨Z1759,Z5257,Z1759,Z1759⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R Z5799 u60 60) u124 124),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3430,Z7205,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R (R Z7575 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1160,(R Z4804 u8 8),Z1160,Z1160⟩,⟨(R Z1971 u104 104),Z5499,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2769,(R (R Z6188 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z290,(R Z4015 u8 8),Z7696,Z290⟩,⟨Z1369,Z5060,Z1369,Z1369⟩,⟨Z2189,(R Z5607 u96 96),Z2189,Z2189⟩,⟨Z2952,Z6565,Z2952,Z2952⟩⟩,⟨⟨Z532,Z4335,(R Z7818 u108 108),Z532⟩,⟨(R u29 Z1510 29),Z5164,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2334 45),(R (R Z5731 u96 96) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3258,(R Z6864 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4604,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1813 u103 103),Z5283,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2521 113),(R Z5822 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3530,Z7316,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R (R (R Z7635 u24 24) u88 88) u104 104),(R u1 Z101 1)⟩,⟨(R Z1198 u88 88),(R (R Z4830 u8 8) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2001,(R Z5532 u96 96),Z2001,Z2001⟩,⟨Z2787,Z6393,Z2787,Z2787⟩⟩,⟨⟨Z331,(R Z4147 u96 96),Z7735,Z331⟩,⟨Z1407,Z5100,Z1407,Z1407⟩,⟨Z2232,Z5645,Z2232,Z2232⟩,⟨Z2999,Z6656,Z2999,Z2999⟩⟩,⟨⟨Z551,Z4419,Z551,Z551⟩,⟨(R u29 Z1567 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2381,(R Z5748 u96 96),Z2381,Z2381⟩,⟨Z3292,Z7003,Z3292,Z3292⟩⟩,⟨⟨Z953,Z4655,Z953,Z953⟩,⟨Z1830,Z5306,Z1830,Z1830⟩,⟨(R u113 Z2555 113),Z5846,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3572,Z7395,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3843,(R (R Z7656 u24 24) u88 88),(R u76 Z172 76)⟩,⟨Z1311,(R (R Z4857 u8 8) u96 96),Z1311,Z1311⟩,⟨(R Z2055 u8 8),(R (R Z5556 u60 60) u124 124),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2837 u103 103),(R (R Z6454 u24 24) u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4186,Z7768,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1473 29),(R Z5119 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5682 u103 103),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6807,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R Z4514 u96 96),(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5217,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2421 109),(R (R Z5771 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3337,(R (R Z7116 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z4710 u60 60) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1868 u108 108),Z5445,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2612 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3620,(R (R Z7509 u24 24) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3683,(R Z7546 u108 108),(R u65 Z34 65)⟩,⟨(R Z1121 u24 24),(R Z4771 u8 8),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1945,(R (R Z5478 u60 60) u124 124),Z1945,Z1945⟩,⟨(R u113 Z2719 113),(R (R Z6124 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z275,(R Z3979 u8 8),(R (R Z7679 u24 24) u88 88),Z275⟩,⟨Z1349,(R Z4888 u8 8),Z1349,Z1349⟩,⟨Z2161,(R (R Z5585 u60 60) u124 124),Z2161,Z2161⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6490 u24 24) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z495,Z4236,(R (R Z7801 u104 104) u108 108),Z495⟩,⟨(R u93 Z1498 93),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),(R Z5719 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,Z6847,Z3209,Z3209⟩⟩,⟨⟨Z767,Z4568,Z767,Z767⟩,⟨Z1763,(R Z5262 u96 96),Z1763,Z1763⟩,⟨(R u113 Z2507 113),Z5807,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,(R (R Z7233 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,Z7582,(R u65 Z68 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z4810 u8 8) u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1975,(R (R Z5503 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2774,Z6242,Z2774,Z2774⟩⟩,⟨⟨Z295,(R Z4030 u8 8),Z7700,Z295⟩,⟨Z1383,Z5069,Z1383,Z1383⟩,⟨Z2198,Z5623,Z2198,Z2198⟩,⟨Z2978,Z6588,Z2978,Z2978⟩⟩,⟨⟨(R Z536 u12 12),Z4347,(R Z7824 u108 108),(R Z536 u12 12)⟩,⟨(R u93 Z1534 93),(R Z5168 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),(R Z5736 u96 96),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3263,Z6887,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4619,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R Z5288 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2525 49),(R Z5826 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,(R (R Z7320 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R (R Z7640 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),(R Z4839 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2032,(R Z5536 u96 96),Z2032,Z2032⟩,⟨Z2804,Z6414,Z2804,Z2804⟩⟩,⟨⟨Z343,(R Z4160 u103 103),(R (R Z7741 u104 104) u108 108),Z343⟩,⟨Z1412,Z5106,Z1412,Z1412⟩,⟨(R Z2238 u108 108),(R (R Z5651 u60 60) u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3037,Z6701,Z3037,Z3037⟩⟩,⟨⟨Z557,Z4451,Z557,Z557⟩,⟨(R u93 Z1591 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2385 45),(R Z5752 u96 96),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7017 u108 108),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R Z984 u84 84),Z4667,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1834,(R (R Z5310 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2574,Z5852,Z2574,Z2574⟩,⟨Z3589,Z7492,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3866,(R (R (R Z7661 u24 24) u88 88) u104 104),(R u76 Z182 76)⟩,⟨Z1322,(R Z4864 u8 8),Z1322,Z1322⟩,⟨(R u109 Z2110 109),(R Z5561 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,(R (R (R Z6462 u24 24) u88 88) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),Z4198,(R Z7772 u104 104),(R u65 Z446 65)⟩,⟨(R u29 Z1481 29),Z5126,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2301 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6818 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4524 u96 96) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1712,Z5229,Z1712,Z1712⟩,⟨(R u16 Z2442 16),(R (R Z5780 u60 60) u124 124),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3355,Z7131,Z3355,Z3355⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4723 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1873 45),Z5453,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),(R (R Z5870 u60 60) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3637,Z7513,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31480 ok31480)
