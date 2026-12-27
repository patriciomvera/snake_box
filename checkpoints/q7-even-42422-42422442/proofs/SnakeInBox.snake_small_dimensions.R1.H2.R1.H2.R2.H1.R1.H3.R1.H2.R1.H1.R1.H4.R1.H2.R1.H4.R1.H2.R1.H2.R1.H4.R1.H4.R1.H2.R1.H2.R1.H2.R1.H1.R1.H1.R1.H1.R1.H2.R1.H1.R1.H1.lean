import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s21353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9002758780282980319240) (lf 57349) (lf 57349)) (lf 126455112851590) (lf 134704738771093) (lf 17249059056)) (node (node (lf 92919001325701) (lf 127553416003606) (lf 92919001325701) (lf 92919001325701)) (lf 1062952877763625100) (lf 1827037) (lf 3211609)) (node (node (lf 79724123619464) (lf 6789149506826970382372) (lf 79724123619464) (lf 79724123619464)) (lf 101716973658265) (lf 9003074085041038983332) (lf 94568200896536)) (node (node (lf 31337759285257) (lf 140753998184566) (lf 31337759285257) (lf 31337759285257)) (lf 57729259986953) (lf 17114718383) (lf 8855392013067104190508))) (node (node (node (lf 4630683653) (lf 90169349013516) (lf 4630683653) (lf 4630683653)) (lf 31338833158153) (lf 103366625961301253300994070) (lf 3277077)) (node (node (lf 11476787339) (lf 127554355527716) (lf 11476787339) (lf 11476787339)) (lf 3154485265) (lf 8523603999) (lf 3342697)) (node (node (lf 83418980840614172431630340) (lf 108862791794726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 4094074925) (lf 16577781927) (lf 131951865233436)) (node (lf 972861642219094152) (lf 972888033719779464) (lf 140753663541484) (lf 117659421818926))) (node (node (node (lf 2617319431) (lf 130851414065166) (lf 2617319431) (lf 2617319431)) (lf 128105521160329) (lf 9076798001593970114710) (lf 3227941)) (node (node (lf 702640716170477700) (lf 134152767569976) (lf 702640716170477700) (lf 702640716170477700)) (lf 64324987412517) (lf 193522637217880) (lf 3539325)) (node (node (lf 117110136283269) (lf 129754720993336) (lf 117110136283269) (lf 117110136283269)) (lf 8523341855) (lf 1080992019110232232) (lf 117658348077086)) (node (lf 1288081172555022350) (lf 16040681615) (lf 134706416484532) (lf 1966192))) (node (node (node (lf 40133852274697) (lf 129752305074196) (lf 40133852274697) (lf 40133852274697)) (lf 3020201997) (lf 119311441764505) (lf 3506491)) (node (node (lf 96217938911371) (lf 1933420) (lf 96217938911371) (lf 96217938911371)) (lf 9002839869819446395028) (lf 1876069) (lf 95667175669776)) (node (node (lf 118207768879239) (lf 130855172161606) (lf 118207768879239) (lf 118207768879239)) (lf 1630279) (lf 1957999) (lf 131952670539816)) (node (lf 99517145063557) (lf 1089988771796639890) (lf 2089087) (lf 82472499068936)))) (node (node (node (node (lf 1204357) (lf 107761266884616) (lf 1204357) (lf 1204357)) (lf 31338833174565) (lf 8117540287063797563540) (lf 3187075)) (node (node (lf 110511187435657) (lf 101165136543766) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 1827019) (lf 3391835)) (node (node (lf 1204243) (lf 9002758795676143108132) (lf 1204243) (lf 1204243)) (lf 12416516248) (lf 7449927751) (lf 109961363914776)) (node (lf 10330573028832560988180) (lf 57730333745161) (lf 7584211049) (lf 131952938975276))) (node (node (node (lf 11074084997) (lf 129751768203276) (lf 11074084997) (lf 11074084997)) (lf 7046897705) (lf 122610110881991) (lf 3391773)) (node (node (lf 24740957921293) (lf 108862791794726) (lf 24740957921293) (lf 24740957921293)) (lf 7583686673) (lf 15101321375) (lf 3482023)) (node (node (lf 99516339626131) (lf 130853024677926) (lf 99516339626131) (lf 99516339626131)) (lf 499757) (lf 108807456308923179341512744) (lf 116558702215196)) (node (lf 972878684850651272) (lf 1663051) (lf 16577896691) (lf 131953475846196))) (node (node (node (lf 9597689991) (lf 107761669537806) (lf 9597689991) (lf 9597689991)) (lf 8560118005452542083208) (lf 48934106603545) (lf 3211559)) (node (node (lf 774704907479523460) (lf 118760409858116) (lf 774704907479523460) (lf 774704907479523460)) (lf 93091568025198314593337364) (lf 123709958095064) (lf 3441023)) (node (node (lf 7822230218758660702340) (lf 9003056044246666379320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 139650795946142) (lf 15906726059) (lf 109961766567966)) (node (lf 105014031999119) (lf 122059348295822) (lf 140204310421719) (lf 139651399532616))) (node (node (node (lf 79791760605864921497911300) (lf 7305658332095684329492) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 90673421238057828838834188) (lf 123709622493385) (lf 3293509)) (node (node (lf 10671480967) (lf 2097280) (lf 10671480967) (lf 10671480967)) (lf 7986421783) (lf 7852564517) (lf 116557896908816)) (node (node (lf 7895918115861830975622) (lf 129756868477016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 15503794375) (lf 16175194347) (lf 117659019165736)) (node (lf 125906229436549) (lf 64327403610133) (lf 141304358953199) (lf 101164197019656)))) (node (node (node (node (lf 80273610948740) (lf 129751499767816) (lf 80273610948740) (lf 80273610948740)) (lf 2751782921) (lf 9003002018649834291348) (lf 3449251)) (node (node (lf 7379382255801213173892) (lf 127553416003606) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 131403384938639) (lf 15101304989) (lf 3408225)) (node (node (lf 12013723795) (lf 8560262117887677497380) (lf 12013723795) (lf 12013723795)) (lf 1414164371881738282) (lf 16040927463) (lf 86871887822876)) (node (lf 101715094462601) (lf 128107668906183) (lf 8657969257) (lf 116559910174766))) (node (node (node (lf 13221601413) (lf 118756651761676) (lf 13221601413) (lf 13221601413)) (lf 92919941079177) (lf 135804116164807) (lf 3359007)) (node (node (lf 86321394720907) (lf 130853024677926) (lf 86321394720907) (lf 86321394720907)) (lf 11216124825265393434640) (lf 2089183) (lf 3187075)) (node (node (lf 99516339658901) (lf 8781623047872106397734) (lf 99516339658901) (lf 99516339658901)) (lf 12684992669) (lf 132506789388489) (lf 92369580261406)) (node (lf 1279055281468375052) (lf 15772246155) (lf 1108019665060905138) (lf 123159530176596))) (node (node (node (lf 10134610055) (lf 130851414065166) (lf 10134610055) (lf 10134610055)) (lf 11745468587) (lf 53332287332425) (lf 3211569)) (node (node (lf 96216999387275) (lf 1622086) (lf 96216999387275) (lf 96216999387275)) (lf 101716973625493) (lf 140752589652184) (lf 85771570872336)) (node (node (lf 2080579607) (lf 129755526299716) (lf 2080579607) (lf 2080579607)) (lf 125908377215173) (lf 7584194605) (lf 139648580960286)) (node (lf 122058542669966) (lf 1071978770662473870) (lf 139654554599638) (lf 131955757547606))) (node (node (node (lf 84122371432583) (lf 118757188632596) (lf 84122371432583) (lf 84122371432583)) (lf 130304812884133) (lf 1008925627905638600) (lf 3457357)) (node (node (lf 1187857) (lf 134154915053656) (lf 1187857) (lf 1187857)) (lf 11437512781245633052694) (lf 15638241477) (lf 109960827043856)) (node (node (lf 963857191810515078) (lf 130857453863016) (lf 963857191810515078) (lf 963857191810515078)) (lf 14430036103) (lf 17114734831) (lf 7822203208151649861676)) (node (lf 1026919682631049348) (lf 134704738771155) (lf 1153061708313116862) (lf 129751499767816)))) (node (node (node (node (lf 2483101701) (lf 140746616209416) (lf 2483101701) (lf 2483101701)) (lf 57727112241161) (lf 65426915254295) (lf 3211529)) (node (node (lf 7379454317793767399556) (lf 101166076067876) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1071952929991475342) (lf 8523620447) (lf 3514795)) (node (node (lf 29139004497941) (lf 8560118003799113007142) (lf 29139004497941) (lf 29139004497941)) (lf 1564851) (lf 16577847527) (lf 92369446043676)) (node (lf 119307280490633) (lf 119310502109321) (lf 141303419347177) (lf 139649654702126))) (node (node (node (lf 7231862348606289805445) (lf 140746884644876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447402121) (lf 8191327264458147414166) (lf 3490079)) (node (node (lf 95117487743109) (lf 118759604551736) (lf 95117487743109) (lf 95117487743109)) (lf 16308936883) (lf 1585337444088922200) (lf 3416479)) (node (node (lf 117110136316053) (lf 108863999754296) (lf 117110136316053) (lf 117110136316053)) (lf 516127) (lf 1080992019110461640) (lf 95668115193886)) (node (lf 120958896808076) (lf 1495254454881517580) (lf 134706483601589) (lf 123159664394326))) (node (node (node (lf 13355901063) (lf 107762072190996) (lf 13355901063) (lf 13355901063)) (lf 15772016811) (lf 12691792317210438565912) (lf 3424567)) (node (node (lf 9731956871) (lf 134153707094086) (lf 9731956871) (lf 9731956871)) (lf 134702322458773) (lf 1925351) (lf 92368640737296)) (node (node (lf 87421443301523) (lf 9003074065242245660740) (lf 87421443301523) (lf 87421443301523)) (lf 116561655931012) (lf 131957302051044) (lf 95668786282536)) (node (lf 10773348923201055662084) (lf 14295916691) (lf 208915800162412) (lf 76974940848136))) (node (node (node (lf 110511187370119) (lf 101165136543766) (lf 110511187370119) (lf 110511187370119)) (lf 1062952877763674276) (lf 1008925627771322520) (lf 3408215)) (node (node (lf 1140957193) (lf 134156257230956) (lf 1140957193) (lf 1140957193)) (lf 3825639449) (lf 15906676901) (lf 131951059927056)) (node (node (lf 48929945346069) (lf 134156257230956) (lf 48929945346069) (lf 48929945346069)) (lf 57729259987013) (lf 16040943791) (lf 131952938975276)) (node (lf 127005338443943) (lf 134705007239381) (lf 8658083937) (lf 7969732104954111623176))))) (node (node (node (node (node (lf 1161938600137375748) (lf 9445480638052814864392) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 126455515504774) (lf 134705007206597) (lf 17249059040)) (node (node (lf 110511187370117) (lf 129752439291926) (lf 110511187370117) (lf 110511187370117)) (lf 1433647) (lf 1810643) (lf 3277145)) (node (node (lf 9731948684) (lf 7305658340891777351716) (lf 9731948684) (lf 9731948684)) (lf 12416614568) (lf 7449944167) (lf 95667712540696)) (node (node (lf 48929945329673) (lf 9003074076237361938520) (lf 48929945329673) (lf 48929945329673)) (lf 57730333745221) (lf 9372026984762366017710) (lf 116559775957036))) (node (node (node (lf 4630814725) (lf 101164465455116) (lf 4630814725) (lf 4630814725)) (lf 57728185999397) (lf 103367511432038939215151126) (lf 3408153)) (node (node (lf 13624270987) (lf 129753378816036) (lf 13624270987) (lf 13624270987)) (lf 7583686701) (lf 15101321431) (lf 3162479)) (node (node (lf 86321931657363) (lf 8560181054193896308774) (lf 86321931657363) (lf 86321931657363)) (lf 4094074909) (lf 15503777959) (lf 1277980)) (node (lf 972878684850667668) (lf 1044945627757707400) (lf 140753663541480) (lf 139649654702126))) (node (node (node (lf 4764803079) (lf 91268994875406) (lf 4764803079) (lf 4764803079)) (lf 828755251310133384) (lf 1777753) (lf 3260709)) (node (node (lf 774698310208405636) (lf 140749837434936) (lf 774698310208405636) (lf 774698310208405636)) (lf 31339638464533) (lf 141302345490649) (lf 3359103)) (node (node (lf 6641530511650192507012) (lf 130854232637496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226783) (lf 1080992018976014504) (lf 131951999451166)) (node (lf 1288081174635470870) (lf 14966907023) (lf 134705476960436) (lf 2080894))) (node (node (node (lf 40134926016521) (lf 130851816718356) (lf 40134926016521) (lf 40134926016521)) (lf 7315234853) (lf 123709622509769) (lf 3350935)) (node (node (lf 10671480971) (lf 1949806) (lf 10671480971) (lf 10671480971)) (lf 9002857884217955877012) (lf 7047258181) (lf 98965710602256)) (node (node (lf 118208171532435) (lf 134153707094086) (lf 118208171532435) (lf 118208171532435)) (lf 1468229558448218118) (lf 13503584177088541573222) (lf 1376296)) (node (lf 125906229469349) (lf 1744981) (lf 70927023792239) (lf 82472499068936)))) (node (node (node (node (lf 1138823) (lf 108860778528776) (lf 1138823) (lf 1138823)) (lf 22542605918217) (lf 9003002018649834406036) (lf 3195139)) (node (node (lf 110512261177481) (lf 107762206408726) (lf 110512261177481) (lf 110512261177481)) (lf 7449468943) (lf 1728715) (lf 3473755)) (node (node (lf 1543675923) (lf 8560118002699601379364) (lf 1543675923) (lf 1543675923)) (lf 101716906541208) (lf 7449927719) (lf 116558433779736)) (node (lf 10330573028832560971784) (lf 119310502125765) (lf 8657969263) (lf 98967723868206))) (node (node (node (lf 13221568645) (lf 91268860657676) (lf 13221568645) (lf 13221568645)) (lf 7046766601) (lf 135804250415303) (lf 3473693)) (node (node (lf 1946296333) (lf 1359910) (lf 1946296333) (lf 1946296333)) (lf 3020234769) (lf 1827031) (lf 3277173)) (node (node (lf 117108525670547) (lf 134151559610406) (lf 117108525670547) (lf 117108525670547)) (lf 499741) (lf 13282128667113555558440) (lf 117658213859356)) (node (lf 156132597465100) (lf 614411) (lf 16443662547) (lf 117661166649416))) (node (node (node (lf 10134560903) (lf 108861181181966) (lf 10134560903) (lf 10134560903)) (lf 1044936279962468488) (lf 53332287348809) (lf 3326247)) (node (node (lf 1171471) (lf 127556503011396) (lf 1171471) (lf 1171471)) (lf 101716973740197) (lf 1153045214564942040) (lf 3506559)) (node (node (lf 7822230220957683957892) (lf 108864805060676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 5704851525) (lf 1071986469458493610) (lf 116558836432926)) (node (lf 104464276177038) (lf 130855441318030) (lf 140204310323415) (lf 117661971955796))) (node (node (node (lf 79791760605869319544422404) (lf 101165002326036) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 95119232770189) (lf 123709622493337) (lf 3162439)) (node (node (lf 11745222791) (lf 127557845188696) (lf 11745222791) (lf 11745222791)) (lf 7986274327) (lf 6778560549) (lf 131951059927056)) (node (node (lf 963857191877664914) (lf 130856380121176) (lf 963857191877664914) (lf 963857191877664914)) (lf 13490512007) (lf 132507192090799) (lf 131952670539816)) (node (lf 810742502202318980) (lf 64327135043605) (lf 141304358953151) (lf 1114120)))) (node (node (node (node (lf 1089541) (lf 130851011411976) (lf 1089541) (lf 1089541)) (lf 7046766631) (lf 1761367) (lf 3514795)) (node (node (lf 7379454313395251101828) (lf 129752439291926) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 131404458745999) (lf 14832803997) (lf 3440993)) (node (node (lf 14161207443) (lf 9003056033251550101540) (lf 14161207443) (lf 14161207443)) (lf 1564861) (lf 16577798375) (lf 86871887822876)) (node (lf 119307280507017) (lf 119310502125705) (lf 132507192107241) (lf 117659421818926))) (node (node (node (lf 11074183301) (lf 127552744914956) (lf 11074183301) (lf 11074183301)) (lf 128104447402149) (lf 118211661586583) (lf 3408159)) (node (node (lf 95117487743115) (lf 107764488110136) (lf 95117487743115) (lf 95117487743115)) (lf 1369155862324903952) (lf 1826975) (lf 3219847)) (node (node (lf 117108525703317) (lf 9003056034351061729318) (lf 117108525703317) (lf 117108525703317)) (lf 103915929829532) (lf 132506789388457) (lf 94568603549726)) (node (lf 103364630315148) (lf 7315431437) (lf 2007157) (lf 131955623329876))) (node (node (node (lf 11208351879) (lf 140747018862606) (lf 11208351879) (lf 11208351879)) (lf 11611234443) (lf 53332287332377) (lf 3244337)) (node (node (lf 9731956875) (lf 118760544075846) (lf 9731956875) (lf 9731956875)) (lf 134702591025317) (lf 1892581) (lf 85771570872336)) (node (node (lf 47830836387863) (lf 130855037943876) (lf 47830836387863) (lf 47830836387863)) (lf 117111478853765) (lf 892973) (lf 6420241649148895789096)) (node (lf 999903581552427150) (lf 5839167571) (lf 135805928259798) (lf 131956428636256))) (node (node (node (lf 92918464454791) (lf 134150351650836) (lf 92918464454791) (lf 92918464454791)) (lf 130303739076749) (lf 1008925627905638552) (lf 3490125)) (node (node (lf 9346855575561) (lf 140751984918616) (lf 9346855575561) (lf 9346855575561)) (lf 11437512784544570589206) (lf 15638241445) (lf 116557896908816)) (node (node (lf 1253401) (lf 134155988795496) (lf 1253401) (lf 1253401)) (lf 1035945575462789254) (lf 140203907735727) (lf 95669054717996)) (node (lf 3154452519) (lf 119311307530389) (lf 1148553160883421374) (lf 130851011411976)))) (node (node (node (node (lf 4630585349) (lf 8560262102494514708488) (lf 4630585349) (lf 4630585349)) (lf 3825541157) (lf 47834326425623) (lf 3293449)) (node (node (lf 9597722763) (lf 108862657576996) (lf 9597722763) (lf 9597722763)) (lf 1071961176664260750) (lf 6510338079) (lf 3539297)) (node (node (lf 46731190542357) (lf 9002839861568947552294) (lf 46731190542357) (lf 46731190542357)) (lf 1564843) (lf 16040911047) (lf 94568469331996)) (node (lf 119309428007061) (lf 128106595131529) (lf 1153054011731837160) (lf 109962840309806))) (node (node (node (lf 1105927) (lf 91268994875406) (lf 1105927) (lf 1105927)) (lf 101716168319113) (lf 9076798002144061571222) (lf 3522847)) (node (node (lf 95118293082253) (lf 127555697705016) (lf 95118293082253) (lf 95118293082253)) (lf 16308920467) (lf 193520556818520) (lf 3441021)) (node (node (lf 99516339626117) (lf 9002902921859335503928) (lf 99516339626117) (lf 99516339626117)) (lf 1040447) (lf 1080992019110461608) (lf 98966650126366)) (node (lf 990895282651824268) (lf 182526178525196) (lf 134705544077493) (lf 1753174))) (node (node (node (lf 13356032135) (lf 108861583835156) (lf 13356032135) (lf 13356032135)) (lf 15771984011) (lf 12691792317210438467608) (lf 3277113)) (node (node (lf 96217938927759) (lf 135253218738246) (lf 96217938927759) (lf 96217938927759)) (lf 6936804533563976614036) (lf 1990887) (lf 92368640737296)) (node (node (lf 118207768879251) (lf 118760544075846) (lf 118207768879251) (lf 118207768879251)) (lf 125357748953220) (lf 131957302050988) (lf 98967321215016)) (node (lf 10773348927599102173188) (lf 16309215443) (lf 208915800162364) (lf 6124958618387998687240))) (node (node (node (lf 84122371432581) (lf 108861718052886) (lf 84122371432581) (lf 84122371432581)) (lf 1062944631225090188) (lf 778323) (lf 3424599)) (node (node (lf 1224988445433233416) (lf 135255768875116) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 3825541145) (lf 16443547845) (lf 139647641436176)) (node (node (lf 31337759301641) (lf 140753327095916) (lf 31337759301641) (lf 31337759301641)) (lf 40136939708425) (lf 17114718439) (lf 1409068)) (node (lf 95668787273862) (lf 121510599237781) (lf 70927023743073) (lf 9002749773083725561864))))) (node (node (node (node (node (lf 1106053) (lf 101164197019656) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 121510330671253) (lf 141304291786976)) (node (node (lf 110512261111941) (lf 130851950936086) (lf 110512261111941) (lf 110512261111941)) (lf 7449468971) (lf 1810635) (lf 3293529)) (node (node (lf 9731948680) (lf 7969741127546529169444) (lf 9731948680) (lf 9731948680)) (lf 12416614552) (lf 7047274567) (lf 123155503644696)) (node (lf 48932092846101) (lf 48933166948361) (lf 1974385) (lf 9371900847131911159852))) (node (node (node (lf 9463472261) (lf 1146892) (lf 9463472261) (lf 9463472261)) (lf 57727112224777) (lf 119311441748167) (lf 3424537)) (node (node (lf 909820592747806859) (lf 140748495257636) (lf 909820592747806859) (lf 909820592747806859)) (lf 3154452497) (lf 1843423) (lf 3244399)) (node (node (lf 99516071190675) (lf 118758396592166) (lf 99516071190675) (lf 99516071190675)) (lf 499765) (lf 9076870068535266164902) (lf 139648446742556)) (node (lf 7969822186296669536392) (lf 1044953874296258696) (lf 140753663525096) (lf 117659824472116))) (node (node (node (lf 2617368583) (lf 8560036925811680657422) (lf 2617368583) (lf 2617368583)) (lf 1044936279962468516) (lf 53332287348821) (lf 3309861)) (node (node (lf 774704907479523466) (lf 108864805060676) (lf 774704907479523466) (lf 774704907479523466)) (lf 64325255864357) (lf 141302345474265) (lf 3383707)) (node (node (lf 7822122132367603810436) (lf 134152767569976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 17114325167) (lf 7449976939) (lf 1294366)) (node (lf 1288081174635470862) (lf 16040648847) (lf 2023543) (lf 117661166649416))) (node (node (node (lf 40134926082057) (lf 134150351650836) (lf 40134926082057) (lf 40134926082057)) (lf 7315234829) (lf 123709622509721) (lf 3547567)) (node (node (lf 11745222795) (lf 1998964) (lf 11745222795) (lf 11745222795)) (lf 9002857885867424645268) (lf 7047258149) (lf 98965710602256)) (node (node (lf 118208171532423) (lf 135253218738246) (lf 118208171532423) (lf 118208171532423)) (lf 1468229559387742214) (lf 13503521126143666995246) (lf 109962437656616)) (node (lf 99517413499013) (lf 64327403610181) (lf 14093889002893308837950) (lf 90169080578056)))) (node (node (node (node (lf 1204359) (lf 118756383326216) (lf 1204359) (lf 1204359)) (lf 57727112241189) (lf 9002984002601856041108) (lf 3219847)) (node (node (lf 110512261243017) (lf 108861718052886) (lf 110512261243017) (lf 110512261243017)) (lf 61026049777679) (lf 122060556353738) (lf 3318163)) (node (node (lf 10134659219) (lf 8707691955289546227748) (lf 10134659219) (lf 10134659219)) (lf 516157) (lf 7986798631) (lf 117657945423896)) (node (lf 84122774184073) (lf 128106595147973) (lf 7584194665) (lf 7822230230848925761582))) (node (node (node (lf 10000375941) (lf 107761535320076) (lf 10000375941) (lf 10000375941)) (lf 57728185999369) (lf 119311441649815) (lf 3490077)) (node (node (lf 3020038157) (lf 118758396592166) (lf 3020038157) (lf 3020038157)) (lf 7583670289) (lf 17114587351) (lf 3252619)) (node (node (lf 117110136283283) (lf 140748629475366) (lf 117110136283283) (lf 117110136283283)) (lf 12685058221) (lf 132506789404873) (lf 139648446742556)) (node (lf 156134677913620) (lf 1925323) (lf 16577880275) (lf 1638472))) (node (node (node (lf 11208302727) (lf 118756785979406) (lf 11208302727) (lf 11208302727)) (lf 1044936279962452104) (lf 53332287348761) (lf 3457325)) (node (node (lf 25840603766799) (lf 129755526299716) (lf 25840603766799) (lf 25840603766799)) (lf 134702322573461) (lf 140752589668572) (lf 83572547584016)) (node (node (lf 7822230220957885309060) (lf 118760409858116) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4899512325) (lf 1941613) (lf 8855401012569777553438)) (node (lf 122056462221454) (lf 130856783528078) (lf 1144050111280365782) (lf 131955623329876))) (node (node (node (lf 79791760605869320014209030) (lf 107762072190996) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 130303739125925) (lf 119311307448473) (lf 3227975)) (node (node (lf 11745353871) (lf 129756868477016) (lf 11745353871) (lf 11745353871)) (lf 11437512784544570687526) (lf 15906709733) (lf 1179664)) (node (node (lf 963853893275631750) (lf 134154915053656) (lf 963853893275631750) (lf 963853893275631750)) (lf 118210990497927) (lf 16175194343) (lf 139649252048936)) (node (lf 1026915284316102788) (lf 12544308436063486623764) (lf 1153061708850118878) (lf 118756383326216)))) (node (node (node (node (lf 872488965) (lf 134149546344456) (lf 872488965) (lf 872488965)) (lf 31338833174537) (lf 65426915254343) (lf 3547567)) (node (node (lf 7379454317793297612932) (lf 134150485868566) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 855780147877691534) (lf 123160135106716) (lf 3473761)) (node (node (lf 945853788350218387) (lf 9003074047650059616292) (lf 945853788350218387) (lf 945853788350218387)) (lf 1548467) (lf 15638257863) (lf 6346436651858344083484)) (node (lf 119309428007063) (lf 128106595147913) (lf 141303419363565) (lf 131953073193006))) (node (node (node (lf 13221666949) (lf 129751768203276) (lf 13221666949) (lf 13221666949)) (lf 101716168335497) (lf 135804116066455) (lf 3440927)) (node (node (lf 95118293049483) (lf 108863999754296) (lf 95118293049483) (lf 95118293049483)) (lf 434227) (lf 17114587295) (lf 3375485)) (node (node (lf 99516071190661) (lf 9003074048749571244070) (lf 99516071190661) (lf 99516071190661)) (lf 1564735) (lf 128108474212521) (lf 94568603549726)) (node (lf 120956816359564) (lf 182526178574404) (lf 7852433461) (lf 1736788))) (node (node (node (lf 13355835527) (lf 82473304375316) (lf 13355835527) (lf 13355835527)) (lf 15772000427) (lf 48933972287513) (lf 3424565)) (node (node (lf 87420906365063) (lf 127556637229126) (lf 87420906365063) (lf 87420906365063)) (lf 134702591025301) (lf 1925349) (lf 86871082516496)) (node (node (lf 5838675991) (lf 134153572876356) (lf 5838675991) (lf 5838675991)) (lf 125908377182341) (lf 132507057873069) (lf 94569274638376)) (node (lf 29140078370853) (lf 14430150867) (lf 139654554501334) (lf 139653010145376))) (node (node (node (lf 110510650499207) (lf 9003074038853966594068) (lf 110510650499207) (lf 110510650499207)) (lf 130304812884109) (lf 977398781112287384) (lf 3424597)) (node (node (lf 1140973581) (lf 134155988795496) (lf 1140973581) (lf 1140973581)) (lf 1515577) (lf 16443613413) (lf 117657408552976)) (node (node (lf 13745439023113) (lf 135255500439656) (lf 13745439023113) (lf 13745439023113)) (lf 1646665) (lf 16175194287) (lf 116559775957036)) (node (lf 10847144907794660253702) (lf 134704470319301) (lf 2105473) (lf 134149546344456)))) (node (node (node (node (lf 2483134469) (lf 9003056017858387312648) (lf 2483134469) (lf 2483134469)) (lf 2751766537) (lf 52232641372183) (lf 3326217)) (node (node (lf 11476770955) (lf 1343524) (lf 11476770955) (lf 11476770955)) (lf 1071961176664227982) (lf 8523604055) (lf 3211625)) (node (node (lf 46732801155093) (lf 9445561719338782097446) (lf 46732801155093) (lf 46732801155093)) (lf 1466539) (lf 16040911015) (lf 94568469331996)) (node (lf 119309428007049) (lf 128107668906121) (lf 1153054011731837160) (lf 116559910174766))) (node (node (node (lf 1006706695) (lf 101164599672846) (lf 1006706695) (lf 1006706695)) (lf 128105521160357) (lf 9076770979996205891734) (lf 3178789)) (node (node (lf 95118293049477) (lf 129754720993336) (lf 95118293049477) (lf 95118293049477)) (lf 133052988022930) (lf 1585337444088922200) (lf 3473789)) (node (node (lf 117108525670533) (lf 118759604551736) (lf 117108525670533) (lf 117108525670533)) (lf 4228243487) (lf 8855486620552901755048) (lf 109961766567966)) (node (lf 1302559) (lf 16040681671) (lf 134706416615636) (lf 139652339056726))) (node (node (node (lf 1122313) (lf 1212436) (lf 1122313) (lf 1122313)) (lf 1053937981860438154) (lf 123709622509781) (lf 3359035)) (node (node (lf 10671497359) (lf 1769560) (lf 10671497359) (lf 10671497359)) (lf 9002857885867424759972) (lf 1990891) (lf 94567664025616)) (node (node (lf 87421443301511) (lf 127556637229126) (lf 87421443301511) (lf 87421443301511)) (lf 1026937276696404100) (lf 130307833233580) (lf 109962437656616)) (node (lf 99517413531813) (lf 14430134419) (lf 208915800096828) (lf 8559928836122088685576))) (node (node (node (lf 92918464454789) (lf 1228822) (lf 92918464454789) (lf 92918464454789)) (lf 1062952877763674252) (lf 778315) (lf 3490135)) (node (node (lf 79724190736521) (lf 140753327095916) (lf 79724190736521) (lf 79724190736521)) (lf 31339638497305) (lf 16443547813) (lf 92369177608216)) (node (node (lf 48929945346057) (lf 134156391448686) (lf 48929945346057) (lf 48929945346057)) (lf 57730333745223) (lf 140203773452463) (lf 139649520484396)) (node (lf 126455515512999) (lf 134704738771141) (lf 8657969249) (lf 91268592222216))))) (node (node (node (node (node (lf 1138821) (lf 9445561702846107680776) (lf 1138821) (lf 1138821)) (lf 2751782949) (lf 9003002018649834406084) (lf 17248944352)) (node (node (lf 92919001391241) (lf 135249997512726) (lf 92919001391241) (lf 92919001391241)) (lf 3154436111) (lf 1827027) (lf 3359067)) (node (node (lf 9731932296) (lf 8560036937906308562980) (lf 9731932296) (lf 9731932296)) (lf 101716906541208) (lf 7047274535) (lf 1245208)) (node (lf 48932092846089) (lf 57729259970569) (lf 7584211053) (lf 117659287601196))) (node (node (node (lf 10000343173) (lf 118756651761676) (lf 10000343173) (lf 10000343173)) (lf 3825541129) (lf 119311441748119) (lf 3375389)) (node (node (lf 1155085) (lf 101166210285606) (lf 1155085) (lf 1155085)) (lf 7583686697) (lf 17114603743) (lf 3285391)) (node (node (lf 117108257235091) (lf 129753513033766) (lf 117108257235091) (lf 117108257235091)) (lf 4094009373) (lf 13282160193960349040680) (lf 8855392004271011168284)) (node (lf 972878684850667656) (lf 1044953874296242312) (lf 7986913395) (lf 1474612))) (node (node (node (lf 4765048839) (lf 101164599672846) (lf 4765048839) (lf 4765048839)) (lf 1044928033423917192) (lf 48934106603593) (lf 3162407)) (node (node (lf 774704907278172292) (lf 1605700) (lf 774704907278172292) (lf 774704907278172292)) (lf 64324987297813) (lf 1153045214564942040) (lf 3408255)) (node (node (lf 7822230220957885309074) (lf 140749837434936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 17114325151) (lf 16040960235) (lf 139648580960286)) (node (lf 10551960982613777367054) (lf 130856783528134) (lf 8523800663) (lf 131954818023496))) (node (node (node (lf 79790579942186610048679940) (lf 140747421515796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 59926403915789) (lf 119311441666201) (lf 3195205)) (node (node (lf 96217938911367) (lf 2015350) (lf 96217938911367) (lf 96217938911367)) (lf 7986421799) (lf 7315693605) (lf 109960827043856)) (node (node (lf 711652314142883974) (lf 127557845188696) (lf 711652314142883974) (lf 711652314142883974)) (lf 14430052551) (lf 140203907735787) (lf 116559507521576)) (node (lf 125906229502117) (lf 48933972254741) (lf 14093889002892771967038) (lf 91268592222216)))) (node (node (node (node (lf 1204363) (lf 127552476479496) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 9003002017000365523092) (lf 3416479)) (node (node (lf 6198790635083801870468) (lf 118757322850326) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 96218744414351) (lf 15101305045) (lf 3375457)) (node (node (lf 14161191059) (lf 9002839860469435924516) (lf 14161191059) (lf 14161191059)) (lf 516147) (lf 6912794663) (lf 139648178307096)) (node (lf 101715094462613) (lf 110514274869385) (lf 8657969261) (lf 109962840309806))) (node (node (node (lf 11074117765) (lf 108861046964236) (lf 11074117765) (lf 11074117765)) (lf 101716168335525) (lf 135804250415255) (lf 3522845)) (node (node (lf 3020136461) (lf 127554489745446) (lf 3020136461) (lf 3020136461)) (lf 7583637521) (lf 14967038111) (lf 3449251)) (node (node (lf 86321931657349) (lf 8560262118987189125158) (lf 86321931657349) (lf 86321931657349)) (lf 12685058205) (lf 132506789404841) (lf 92369580261406)) (node (lf 156134677913612) (lf 1663115) (lf 16577880243) (lf 117661971955796))) (node (node (node (lf 13355786375) (lf 127552879132686) (lf 13355786375) (lf 13355786375)) (lf 3154485291) (lf 48934106505241) (lf 3178801)) (node (node (lf 87420906365067) (lf 134153572876356) (lf 87420906365067) (lf 87420906365067)) (lf 103916265447589) (lf 140752589668568) (lf 83572547584016)) (node (node (lf 1237015) (lf 127556503011396) (lf 1237015) (lf 1237015)) (lf 11953940565910847266820) (lf 925805) (lf 117658348077086)) (node (lf 122058542669974) (lf 130856783495310) (lf 139654554599654) (lf 123159664394326))) (node (node (node (lf 79791760605869320014209028) (lf 108861583835156) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 130303739125901) (lf 123709622395033) (lf 3342663)) (node (node (lf 6420178585566483398790) (lf 130856380121176) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11437512784544570687510) (lf 16443580645) (lf 139647641436176)) (node (node (lf 963857191877664902) (lf 129757942218856) (lf 963857191877664902) (lf 963857191877664902)) (lf 15503909063) (lf 132507192058031) (lf 95669054717996)) (node (lf 1026919682362613892) (lf 119311307530437) (lf 1153061708849987774) (lf 127552476479496)))) (node (node (node (node (lf 1409359877) (lf 135249057988616) (lf 1409359877) (lf 1409359877)) (lf 57728185999399) (lf 48934106488855) (lf 3178761)) (node (node (lf 7379454317793767399558) (lf 91270471270436) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1071961176664260774) (lf 6510338135) (lf 3490145)) (node (node (lf 1220629) (lf 101166210285606) (lf 1220629) (lf 1220629)) (lf 1548459) (lf 15638257831) (lf 92369446043676)) (node (lf 101715094446217) (lf 128107668906181) (lf 141303419363561) (lf 1425454))) (node (node (node (lf 13221798021) (lf 134149814779916) (lf 13221798021) (lf 13221798021)) (lf 128105521160359) (lf 9076798002144061571270) (lf 3473695)) (node (node (lf 86321394720901) (lf 1507384) (lf 86321394720901) (lf 86321394720901)) (lf 12148170899) (lf 1843297) (lf 3391869)) (node (node (lf 117108257235077) (lf 107764488110136) (lf 117108257235077) (lf 117108257235077)) (lf 516143) (lf 132506789159081) (lf 95668115193886)) (node (lf 120958896808084) (lf 182526178574348) (lf 13724904574675183108148) (lf 139652204838996))) (node (node (node (lf 11208417415) (lf 101165002326036) (lf 11208417415) (lf 11208417415)) (lf 11745452171) (lf 53332287234073) (lf 3359031)) (node (node (lf 96216999387271) (lf 129755660517446) (lf 96216999387271) (lf 96216999387271)) (lf 134702859460757) (lf 1990885) (lf 6420223621556246741008)) (node (node (lf 5838725143) (lf 135253084520516) (lf 5838725143) (lf 5838725143)) (lf 125358554284229) (lf 132507057823917) (lf 8855211866882985787432)) (node (lf 10773348927599370633253) (lf 16309199059) (lf 8658002029) (lf 139654083887216))) (node (node (node (lf 92919001325703) (lf 91269531746326) (lf 92919001325703) (lf 92919001325703)) (lf 846771849111306380) (lf 1008925627905540248) (lf 3359063)) (node (node (lf 1140973577) (lf 140753058660456) (lf 1140973577) (lf 1140973577)) (lf 3825639465) (lf 15906676933) (lf 123154966773776)) (node (node (lf 31337759301653) (lf 130857722298476) (lf 31337759301653) (lf 31337759301653)) (lf 48933166964805) (lf 17114718443) (lf 117659287601196)) (node (lf 96218610196615) (lf 117112149942421) (lf 8658083953) (lf 140746616209416)))) (node (node (node (node (lf 2483200005) (lf 9003074032256896827400) (lf 2483200005) (lf 2483200005)) (lf 7046766629) (lf 65426780905495) (lf 3457297)) (node (node (lf 13624254603) (lf 118758262374436) (lf 13624254603) (lf 13624254603)) (lf 3154485289) (lf 6376054815) (lf 3309929)) (node (node (lf 46732801187861) (lf 107763280150566) (lf 46732801187861) (lf 46732801187861)) (lf 104466222563498) (lf 16577781959) (lf 95667980976156)) (node (lf 828746454143238280) (lf 1044953874296258756) (lf 132507124990184) (lf 9371900848231422787630))) (node (node (node (lf 1543577607) (lf 1163278) (lf 1543577607) (lf 1543577607)) (lf 128104447385737) (lf 9076798002144061472918) (lf 3195173)) (node (node (lf 6346382602072256233604) (lf 130854232637496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1482805) (lf 193522637217886) (lf 3506557)) (node (node (lf 117110136348821) (lf 127555697705016) (lf 117110136348821) (lf 117110136348821)) (lf 8523341871) (lf 1049465172316979368) (lf 116558836432926)) (node (lf 1288063580368977934) (lf 13624729743) (lf 134706416615604) (lf 1835104))) (node (node (node (lf 40133852209159) (lf 118757188632596) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 119311441764553) (lf 3391803)) (node (node (lf 11745239183) (lf 1900648) (lf 11745239183) (lf 11745239183)) (lf 9002857885867424759956) (lf 133056612319460) (lf 94567664025616)) (node (node (lf 118208171548823) (lf 129755660517446) (lf 118208171548823) (lf 118208171548823)) (lf 125358554259588) (lf 131957302001836) (lf 117659019165736)) (node (lf 125905692598437) (lf 16309182611) (lf 208914994790460) (lf 81372987424776))) (node (node (node (lf 110510650499205) (lf 118757322850326) (lf 110510650499205) (lf 110510650499205)) (lf 8707709974640019669132) (lf 190221820510282) (lf 3539287)) (node (node (lf 79724123619464) (lf 140753863966836) (lf 79724123619464) (lf 79724123619464)) (lf 1405154423310975000) (lf 15369543845) (lf 92369177608216)) (node (node (lf 48932092846103) (lf 135256305746036) (lf 48932092846103) (lf 48932092846103)) (lf 48933166964745) (lf 16040911023) (lf 109962706092076)) (node (lf 1035923583082487942) (lf 119311307415701) (lf 141304358904033) (lf 7969741112153366380552))))))
set_option maxRecDepth 524288 in
private def p21353 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11fa32fc68908fd0c4632f8310949f11745274a5980b22962355c0470d5528561118a14851f014c1474abf8656176a55ec05713cd2a6e2588a9a941b147c5064a0380ae280a4e4c05b13912aee0ac8010819f033c00849bd870626f24fec23513850b3621a89fc85030b3418f427b84f60c5c1404ab9890a0f3255bc02b156b13ec1ad4ab38aea167a558c3930856298a557c481155712141e4466189ee2a1a316c62d06221a643304663809a1474100464b8cc6192a552c5e90ba1284e28c8aa4937b008450989bd15552ab624584409557138c5354aa98a421a6a553c10f091929162028a44954b17a42e64aa380ae28d2550c4f5138d01ae00b818300d52a7e0728010953b027c24646a18a8e156230ec61d0d4214a254dc581140d2a560cb8a94944f289c0334a5780b2295a54cc3f309190f0e1e1848c941b016421a83728d5b00d41ad43cf893228321e5c3cb09120f3a352c6ad0d49191e32382b0952f066454ac02701292a4e2ff84a709991976362865d062127de28a89f695230cb41714a8f842229e2546c3e308e910460cc802701211036206848308211ade27785970d6d193e24981b48c8f193c3234a8b8a2e08e4036c39b00d92a262458436950f00c41ad4a8585aa0262541c5af0b9d295e28a839114ad27de27889f69403144c1c88a0080df14541c6806d89e214fa000c06d000201ba4fbc38d0a71063e0c789f6950329cc2ac4a7f81be041253ec6290c651ac61e281048ccf1ac43334a7b8b0e158a501c517140529e614381f494ef0d1c25a81ce946314642f48a3109ba160a53ac28903e929ce26e85bc887f0e3c510443d887a121c21f4a7188c229be1ea843a94db16a427d84de94d70f9c1a74a6988f20d9c2394a6789f60ff4511461b8d1a186a532c19300960252531c51f14c3013c1b94a5f89de14fa52ec5bd0572157a52dc16d02d6002406e809094b3136c52bc42d06e50b96004800502cd05a6002816885c30b9418a82e094ab12641a085e514a718e40e14a5189560d9c21b4a4f891e128c26449c380b6270a526c1330926102a525c4a50999292625885710bd9272e1a289ca914b05bc42b8183117105be0c0818710bd05ae0b7800d02d522864528a491142088445d4a49844a08b444c48a58fde1fa411187e490cf23fc45282c710cd170e01781ea82ef170c42f88b902ee21fa2e1c5c310ae05fc42a45c3830a05e443c45c1891e11a4264455f8b86135c2e0455b8abe13542ad464d8d521932051c3cf078e028c0774a4789fe07c2522c3f70919290e04d80be8b7f16a42df4a418952074251fc0e30021044608882e3060928f608681688d43198c3504a3b821a052251cc5470ab928de04d80ee8bab12ac24645d18ba2136c2ea49b193621232517c12b145d28d629082028d9312043644a33894a1324364c485078d1346247835e899f134424084ce8d5f0bbc36486598d5e1962518c5190bd2173a517c493036d28b613c828104a603024e6c343139928ae25484c89453026c06043d787ae16c2335c2530021182606c810486c7182433583628d57143c1b146a78c861a9c3554a27933a185a213c113084e0f82512c4a507911ace0248a108c7f18fc358c6b30c31194e35686528c9f1ac432746758d5e19d2511c399144300ac1ae4a1f89be16b424646b78a2214ea307c6b70c1e1a4425e4a1d8d6219aa50dca1b115e081c4504a1b843e084c44b4a198096024250bc4a5099116ae2d5848c942b0b0c272801f03b5284e27183830a55284612880a101dd283e41280f5107d032625a83470be1031606280070191183619c81510385053619485530bb9051e22884b88133051c004814c812f026400280968c1700d41ac4003800618343054a0d897e282e2f38a098d861a3a312c6af0c49281e1a285f2940b13c41ab4a03846e0802500c42b06e50a3e050828f01dd27fe277853a93fb147c34d49fb806a05224fcc98d015a1c724fbc10d02d9196e353865a93eb010c46849f3806e00424f8c4f706ad27be27b835e8d471ac435149ed89fe00dc1ad46818d0227ae359863e8d3716a42e946838d4e1a0a30ac63b097e185434d49db801e05c2318c9db0c6127a6101851d0a4217ca4f3c52104012796086816693c712444c749e18b02277e076829a93bb0cc44c549db8d8a1a3a4ecc13d0256004209bc127026e00424ebc0ed13ab094414d498b8926262a4e9c5cb09bd27461e288d0939f19f425f49cd896603b40e849cb896216042f849c98a46080a310c6a70c41271e2d485bc938b1acc33349c38a46080233bc6c50ced270631486908cfb265c348467b8d3219f2308c6110cf519a6334868d0c8926fe0af81a6937b199c359869c8cab195435786ba9377094414b49b98a2614e24dbc4ef0b7e136c29c454389a6173a2a0c54109a6150a309c6130d7d26d6053854d04a209f2314c6b90c5126ce0ee832d04ed26c608981ce935f0f4c21149ad8aa217724d5c251065a0c7a4d4c1170311269e19789a5826206da4d1c1b9036a0cbc0a449a1827206a24cfc63d133b1ac4323499b821a00424ccc3d50815265e35c86b6932b1b1431846398d961a6431c46c38d8a1b0a4c9c0a704f926461968278931f0cc40dc46138c2618b24c6c0af01561b7a4c5c133036d262626e84d9039e057c2e94987811a06a24c2c3ad078d) (ReplayFast.packedGroup 6 0x2fae25e8be9941217925f3c445135d2f9625a83470bdd2f8e2b880c897c30c7418a81dd04f12d361968b4d05b92b3e0298a34908b02ac0d7430f83ba0932179c347159d07c6017827303e10bc6179830f05e109c627c827103d91f76025810d031a05b23edc7db0456084442247db8fb6084c3ee4a8189ea2a025efc2c703b52f76028817097b7008c27581d88ccb143c33249cf8bfa273c2ee4667805e199a5b2cb6513cd199e27c827303d901b6289806c80d7199c035412189d20b1c0904bd9805a031a5ebc5150a752f5625081c497a70cac2ee4b2380b62c8a4c6c98d0da52f4632882b08c8f0a243238a74979f0c041214a278082289c53a4bcb8a2e2f2a5e6c6e10dba0a8c3754bcb846e14ea5e4c4d90a712f1e26e855c8a53010c2944bc589b21572328c9eb0ca12f0e24d8bb28d3b145c0ff436386ea0d8a1c6c38f071a091a293c9eb0d3a149a0e0c15303812f0605781ae8de311443784bbf89ee13d42034bbd82c605940084bbb887a11041ea847897730f5422f840884af095c14d4bb7895e057c0e64bb5895e057c0e740a98152270425f4bb3838a2ec631884bc972311845c84baf8d8626541a08b81038a158406583d0955b12ac55683d0975b0f54255836708be294421c8a558b8a053c52a40a9864e02a40d74bab929e203c1bd895c975303641b883ca974f134c26c855d0b3d2e9603981049747297416d4ba1896217ba5cfc481090a19d25cec087020d2e6e0fb8242853b160414cc29d06360a625ccc1330c9d2dfe1978b7e972f037c2ba829a972b183c0a64b938bfe2e362b98b8c972304cc2044b8f89e607c25c6c3450be12e2e24889a685230a440824b8987ba04525c3c02701252e16241843a9707014c0fd46bb93860f2a1f6c3ed0d752e061a084a10bcd2dfe09881b296a7045c5a94b7d8922285a5bdc4911495132e24784ca876f0edc23e84b896f328341e54b778b6a0b2233ac57501be0f321f6c67507d92db61d78b6c96eb155c2aa84de8bb70c942da85da884719ec2114b7383ba0adc16d4b5f866202ec0d98123025e01c4043866b16bd2dbe05c8b6e96e3094406f8581068a0a6a5b7c0b300212db606980a496d7133c26484a70c012da62ff84ce85930c9416485da96cf07f44e4857b07952d96029829a96c30cc45b04b6387b204525b0c491168d2d7e05d81b304fa09dc0978b5d89f207ba5adc32b0a9a17725acc1dd05b92d5e1ea843896ab0dbc26f4b538b660b7a176c1f305d92d462328a168d970d0c36546398682179431c81c48fa3171c3e84655823206b2164c65505912d3e1718b4d863a09e25a5c13f036d1f1e3e384550f990fc61f8848c890f171c2f242c1890e101a134c2c104d1132e25184ca94830c84057811f03611b2e06d8a4089971174265453d8a2214f233dc67b0d952d2635e8671076d2d1e05d81b88c4718a431144018802157a0f5c03303d518de24881b88c3f187c31b4b4589e62d0e01481ec95a70e545694b41807a03dc033499b80a2266a0fac50f03e90a460298290967f129c2f74b3d805e041a582c05316092cee02c836702d929ae00b838514d52cce27f8b329673087427482c700ce18fc0ed4b2b80662caa59bc03106b1187627f803706bd14a628283810032139430e401d89ca140c2c4852900392cd611789c2966700dc1ae461d8c3a01a2598c429084a1232090c12103b500060c38000965f09ac18f4b2d87fe182a23fc3b70ce211fa1e1c3bf078529d62858a74965708f427982d103dd18861628620965313bc29c462189d2076a090c62102412c9e28b84f30a7d2c961c8853e9647148c0ff4a198326286200ec01d04c20762532c39d005208fc5324b21890210ea58fc4f3072a145429f4b1d82b6045258dc04b0322025258cc4f303d914a64f5869d0a5117561ea85d4962f121c2644b1584820252483c511120d19a6014827a869f13ac0ec8669069d2c4e27f81ee962313fc0f64b0f805207aa586c4ab086d1886310864296172c0c4e4464b8a1e011c144864a96131bd437b84450de50a461488b078a3a080a51ec10d019e28f2582c29114b52c0e076816a96030f7c2d7811495330fec54c4aff889a1bd257ec25909bd2bee243848b07992be608a801095ef13642ac4af5891e285a579c4ed0a752bc616a840695df123c2044aed896a0742575c09515d300940814ae7825a0452572c23901292b8e24484cc95c3144c29f4adf879a2b7604f80c092170adc08a49078b2e14e2480c9071216084c4804adb8912132256cc4a903992b5e015804f06e62b56269835a95a7013c34c4ad180562b2a567c4b503a52b3625981cc958f13b42c9853c938b012c0b644e3801205b2010cac709c6008434e89c5069d2b2e278835a9593129423b4ac789c614a2355c51b06e5192e32586aa958b13dc1ad4ac3890e122c1e44ac1875e004255bc0b1002119be24881b48c9719bc32581f49557165c2a049078452083c4834a8f942e129455c4a5b8a3a07fa362c48f14951ae6259834703a11aa629183728d3314541b94697942e12945554111821a0442346c38f156d1a2e0288a5a8ccb0104547463b8cca18ea317c6650c5d1a2634c86968ce71a6433946858d1a1a12338c6a90ce1187e354861e8cbf1ae432f43118d720c42343c6c50d0d195e362865688ff1a2c23f46878d0e)) (q (ReplayFast.packedGroup 6 0x346e1b383a49a330c9460e4d17823e184c2ed4d15804a0302357c1550d5d344e31e899d03e9344629b85a48d5f0cec2e386af090d343627c8d0c9a1f00bc27981ee9a1b00a40f74c4789e609ea0d6c517188d047e191811f035926d61958629132e26d2685ccd70c263072610c339184126d60d789b50bb92c4e01b8b129a130024006808e98db0cac63681ae9a0f00bc01682da8f9f171c3e743d18b020f424f0c34313c1030e68184e30185341629b824c9a07002c00280c2990b07846424d0189420d040e14bd586822f5267fc4f309de0b82353c4ab0d4d33f60948b8899f7158406582988d771aec14c44d989ba13642e945d5875a175267cc4ad0be515fe0fc82988af315e42bf84de9987330c627c05705290f4662783d099ef00b401782e09987330c14d4b3b85e60f2c0888b3a985f30bc0484cf58a6e168a679c5a90a8616f264bc4b3192d2d561b380a2893b0f341e583ad16a9108e24e85c7090e11241e98155084513f616d84fd05bd33c62e28440993312cc64c4cef875e030a676c995038133ae122824d009a080a674c0270289339e2fa8be2991304d46444ce580a2059a671c12d147d338609682de99a700c45214cc5941a0f1a636c62f198930a6614831e8b3713d4277859a845b08b445d8c6d04321fa265ec22d19a61fa2637c0b518de0042311c5111979062e311818a99bf28dc0028a2899bb05745664cdb823606b2661c57f04020a52165c32d0596330a656c32d03ca32b2244c48919b302d40524cd78656211266ac22719a708ac108891899a328fc5664ccf865606b2666c3690795332e5ba8cc998b2137a529c3410942294c5c04cc7878a10f2617c04b185d331636085de998709b418f4cc1839e01440e8413b865a04ec05e81b2965f2cbc0d94cbf8a5e137a65ec5130be532ee5088a3704f932e61b384ab078d32de18e8276996b00940484c5589563152659c52100a607fa658c6c7090d32be02480931583001c077489787c21232110c49f0682121c0ab8a52842b2b041108215112d2b063f382090fc908b61168217042a1fba116c8af045a1f9a0e9c4b3147e074c1e6815d1581324e25981cf19260742656c02504ed32ae0f38b4c8cc70a6c331829499530134100452b86ea14aa653c24d048a013451a4b07809a2c1a652c02705c12f262768bc90ab1277e12889de9827155c60949df8686277a4d7c449135d328e2b885a2827f124c09f46a7958610e22dbc6a70b6d328625a834715d9327e15b810d05b5327618e82e2993715c42f949df8aea277a64cc319056e325e51f81d0992b077413d4c9382b228fa648c25918b1315662a8438991f0c6c2f94c8d86ce0e82645ca9b18a6148414b4c8983c20b822bec3450afa0a5c2908c24990f171452445f18ae217c2642c13505b5320e01884089903012402881a098ff06540e74c7d82720adc63a4c7b8ae60322601c15f180531e630981ae93af16044eb4abb82ba2aea63bc049012531d60ac8b62947f03a451f45f1896217c2639c1a90346012c049468d8d1a1022526c46107aa293254fc33d038926ae0758a9e81cf0adc4d540e181ce0382638c1e5026a0b82580c32f056e04a408a82df16020f642de4c6f848a01341264b8383c200425b3cb8316cd31b641e8b83114d31965ba8c6509bd31ae2de82de98d304a409d801098cf14dc60b4c658a62167a576c9e900a62bb2631c3930791318605381ae98970c7418b8c4a98bf0c7418b82dc81c303840084c5d824a00424d8c1cf136205b262dc2b90b6100ce16e82df006607b24ebc34513ad31661d6854a98af0adc0084c5589160f1a629c297188e0a6a628c51f0ba5313e503848d0a3e16b421885d2989b00c41d34c45836e31140dc4c4b95fa0c7a624c02f1485311e0298200988b00b40614c43861207741234c4180a6091a61fca11146e26ca61ec34513a930ee15c831e837f055c0df4c3982720b8a61bc4d709a6174a13fc27f05c530d6018835e9867003c0b64c31896217b2617c04905e530b62a788fc985701340fd4c2981420972613c2cb063d309625a83470be504fe09f81ba980f124c6034c23865e2d2a610c157093e070a60fc32d03ba2f841714c1d8a9e177260dc251132115b658881ed00520e9a13fc31d04fd15a62b4856d09bd306619781b6982f02341874c1589560f32609c32d03ce304612882788ad715ac2b784de96bf2ff45af4b39803e2ce2513c211144d2f9e27d835697bf125c5f34b9189d22f7a5acc3d51721035e06b8ba48383127c0e04639894218e253cc32d16b1007610f801c8a530894294434f80460d3a022c04514f12f061938bc08bcb12842f244878676121a0d7c32b035d07d602381f4968f0cc45a34b4b89262d2a554c42f155115962c38509051615142b24c038966300a0f8c4f903e12c4601b8b10968b08fc5a24c0f87362b42354c05b0d51291e01b8a46981b0d044ca86c3094217940e185c5029e10ea605c3450afa07e44dd4c0993da198413b4c07836e06e404d89d8827b04f40dd4c0585162e022f2c3410bc92d4e1958629132e06b45a98abe890f12742434c03868603b40e94c018a3e10c41b94bff97f6137c15c89aa97fb02ec5bf4bfb83f215bc4dd4bf98c0e272a5fbc49709792fd618d8bf3862609e25f8c32f13152fbe24f815303852fb625980dd03a1) (q (ReplayFast.packedGroup 6 0x286c36d8a0f018209bc68a803115720e9c19a84430e5e2f0c4588758925f0cb42cc8531145a09ec13c802d063a23b618d84df05c616a42f945b18ae21aea119c1110ae2097425b84b1079a0eb424583cb11da07740f180c50aba283c2cf8d450a2a14dc1198b4511ba137c23c84711aba0ae421582d90b6123b62b8825d0d7612c42b8825d0c3a044425b86b9079a0ebc24583cb0e02079c0f280c1141e351446e8a6911da11c41b8849d085a004415c8c6491db15c408884b107961c040f383cd075e079406088ed0b3e09b424585f506d62ae40088319066a049408a814f0e5e244624d8bb1038523b62cc85150a7e0e44413c8ed104e0ecc4644905805231da167c2cf184d22860c881149037025c18488a10fff1bfc46e47f983420b440d347cb826a049451f47658eca1f2c10682250ffd1f2e3fc821912091d96488881b041624ba37fc6ff08ae1d92386c42f039d09fe1968031006a09fa385c7cb0e1a111438540f9904a03e43f54cfd80aa147c26f85c906e526f618e831705c5142e47188df11562374463885d0a1626f25d9cbb30f752bb62b885cb0b922dd426f8c1303ce337c13d425d84ba032c67e4ab986ce0cb42b884b1157126c65988b0087c30dcc26d83e0803b238c46f8825003a22722d6c125026a26aa12ec4b7022212542588571184a16b4196825d0b9617242188b75130a167c26f84f30d1713bc516827b04f200b464e425d868e16b44d884b101da2bb42b88c250222097464981e51a5e30dc57084b708e21a2a6a4c2b718c91a2e6ab8d4884bb0cb407480e301da15c461283470962073c345816d00120adc08680c104ba359418445ad936212c41a380ed0ae203a407185ad176a359a218c4310785359e25b8c7188f22c066ab88dc8b5b0d1c5768c2509b230dc2ae859f0c4614fc2e982b90b5a2c046978011157631960928114960312dc2388b00936315c461284b1022212dc6b389b106ce172c2e4898518c926c61a3832d0ae2309424a84b109b230dc4d88d6d1ae231fc64989c718e135c61a38c9303ca020c1d283a10b3200c413d4d6d877e34aa4d8cc3701d2125423981cf136205b41df8009056e04341af825d073e0e8412083089acf03b42b88c25068e12c46b68367130a359a6b7c15f08ce10e26b3c1cf085e359c5a54d6d81da15c461284d9186e15742cf8d678a6e1c02609c2511826332a580cb0111b92d2e2cf839f09ee1572088c32f16960442628c9ed05a6103255cc5f3187631424d2cc57063d0446258857102220cbc6b38ab9134935866af88b10f2d353e14c8d4f0602270a458c28b050e22c26a7c3451536358414d4d4596120d9c378c6f10de52c2625b8b088e6f1ccc6a787368e0335b43808d450ea935b63b7875905561b82498c28b050e24c26b5c3190be530be6838cf714ba13d46174d679a9a359a6b4c4db09a616f26b3c571022212dc1e58a6911b90446065811119fb17d467e41a580a201240d24d6583ba32544d985990636358e4f482469ac30c7412e4d5f9aa61cba5e7c1dd179d1cbe36a8737054a1cba508c51f00aa284465d8c3b16e90a7e3978737053e1cca6aec3010352092c52b819e9a972f0c6a54d5b8a6e091c30e83a69a97352c39b4d519aa21cba6acc42b11b9355e3da84510f59355624d8b949aa70ce45e14d518e660aac36a4d4f85421b526a6c70708a61ed26a5c33717861b5415087329a8f32e462883c685db0cdc1764d45853e0a8436c4cfd8e8a126c19c8c9f8c2a0712635c68f097d2ece22287b48ebf1d7c397849f06722eca617c4ef0b3d2de60248010965f120c08a4b018f961c22088c1110d711c26386844b0e11097616f85a909f9044612e8d4b02220d1c2b88c25160228fc19782b702522cbc64f4b0199fa30dc5808a3e82230d1c1978c931696044259dc2b716c50446258834713ae2bb42b88c251a4a0cbc18481dd02220bcc5bc8247185e2cec550859e96f314dc5bc411183ba0cbc1a38571184a12c463582470c4616646a28be10b5a28fc09485a902220452635c32f0ae23094120859f147e2a8415b8d4689fb13f46354d4b827609726a4c763113a259c10689248f97113422987ca9a8f04a41714cfd947e0adc67e4d45865e28fc09485710a66166426f85bd075a32742a54d41889a1eea69fc77b0dda311615087969867002c619425d84ba0d1c2b88c251a4a12c435c81cf1982038c1978c451a7e10d4364425d9a4a0cbc1a386b901c6311425881cf0ae230944e6815f1312097461d8d410ba5350e0ee8c9e9a83147c3644701854a0a7c36e46cd8e021c0c15086cc9a7f0cbc0b680c3025206ca5a3c493168d34f606e8bb69a77021c0824d2581ba1ae22eec32b0c52265c0d785dd014e3492190c2b506412d662498b589a67124c0dc4ac180922b040484bdd9a662f72672cd3319c934e605e8d37825e06ca461c305118534d668489c49a67003c00680ee9a630f141cf4d2f860207840408242857b16bc15e41fb83f630ac02b819e827b124c19880bd027934b62558c0c9a07340c65a4cdd947e33740084d2b8a3e287a190c24f06420c42675c4d309f233aa694c1df04f5349e0c981ce85df0be41774d258a9a09ea685c32b1a15348e2408ab890730f7c2d84819907203e440c4d2185760c7a68fc00f0012030268ec00f01810b262da811d0591) (ReplayFast.packedGroup 6 0x237454acaff0d9d1a6e02a8701065a32ea1fcc27b0e010fc61fc83f083a70d1c25881d1096215c41a381f703a62a5463b809700561a6c1e38d270f1d1a6e0e9869a952b12dc2b881f703a62d3c0768b67019630941a384b10bea1a6c0e78a9513da2e8c1ff83fd085e0b8463f847697472e8c5da876497470c2411687fe952b073c1e38485091612dc3c78443085e11dc09c840f0b662e8a3c7c48509162a5420447658eca2ec43aec78f0eb92ec622587ba8f1f1b9c152878e8ecb1d9464e875c9747167c2a684c117621a4234dc571096230941a3869a969f12c461283470c4614fc2dd84f10d360f1c2458485081e2a560a08ce28d3728340e741d38ae203a4258834703ee1a6c5a786c903a6023c0a0835317722a525a7c367152a074e63e808303a52a5669a81ce925f04e4204469b868e12c40fb81cf01d21a6c54a83a3074a0ff41a8835308da117c1ff830902da0b8415b892e952b1a6c0fb8347152a11b41d3835319252a561b383bf068e12c40fb81cf01d215c46128d47186e0c240b682b90b72002409682e1125f0b7c19681ec8d370d1c25881f70ae203b4612852d152a0f1c4c286c9091624bc5da813908da1a6c205492f896215c4088852d0a620d1c0fb83090e020cb449781e509be326464b85b919c12a561a384b1039e03a42b88c25077e0d9c03783911a8e16e42068139025a05b2476c5b908150a7e1b3806f0d3610320fbc1f7022212dc14f88ed152a31c42b884b1079a0ebc1e58087020211c402d849513920d145cb83171a9d2c0618985f2952b15c40fb88ed09620a7c1e683af09160f2c0888b01009e305c2cf8aeb00f62e8c19681030cce2d3c18c8a950c960b6a54ac191152a2be260bc04f0b32145429f84f309de192c1708a8906122e8e03d80c702052c0614f810503ed27a6045810491db07dc4768089053e0412476c4b70ae20a7c1e58a6906ce357224ac02d18b911c66978bcf018d0a7e60b829f03ee034c06c84b702221254258857113d217cc18c8313160211e42388ba3060232141e3848b11da00424f4cc1703ee0a7c06c80df096215c425b85eb160211e42388087060210ac2e585c913d226141258d458a66137a580cc17160134862e484de982f07dc14f80d301be04442b884b7011614dc2cf8d211a8a0c041268c1703c2356606381069a8b29a4083889f0745348629b8d5b13920e9264ec95b12ce0e044064ba3877e2e8a5a7c32d169e041c05c826f13492d3e03d8c9c954313e4456855c95130cb45a7475f95120f1a398c02f018e0044196826b1a410a7e2588571022212dc14f859f0ebe35141e3898509161cc46ac847908e206740c9819908822a842e485cb05c213e426f4c9d8be62694550864b19391cc60fb8571053e167c06f80dd019617d408386671ab2110c5b38d5314361cc26acc75f1601351625b8495077e2c045d1cb3108e11bfe37f8d6091df17242e58b74915b0cb413681e513491d7e0fb8571053e167c06e80cb0bea1d7c044807f115a27bc6b3839e915b0d9c1c98d5c8ebf07dc14f85710b3e037c0838667113e0e8c1d38b2314361d7a44fc4f718691d7e1b381f701ba032c2fa84430ebd11ce1968ba2853f07dc06980d9096215c408885f50b3211cc45683c7091623bc14f889f09b6134c31185bd0c960c6418982e2913f12dc29f864b19fe355c46e819d08f1192e0138c5d01290a7e258857101ba036406988ad078e122c47780df01960a7c311831306362c0413c889e853f15c408384b101ba036406988ad078e122c47780df019612dc29f84ef0c962c04221847903360a7c1968b6f13630adc17148ef89e614fc311851306260c6c47780fd04fa2d12477c4b7020e00bc0088b0108f211c4476c15b088122b606c84b7092a0efc4d886988c9733dc5a680c688e716640fb80d901be037406584b10ae217d425b852d0a6207fc6a283c7130a122c6ac864b113e0cb413c831b0be6137c2e489c708e623b45a6489f88860a7a325c3750c96227c0448d4c913f041c61a83a08c9723bc456889f11a6081c3254d5981ba032c2fa861d09be35646b3c4431ac3354c3a2401b914e1fa445f88b30036289a6acc3a11ab202246aec70b11b90a7e6a9829e9ab317245284d4586ce0e445d988dc98cb0cb464a81dd1822337a2d8c83f0b62209255cc1a1103523b618b831d03361a6c17145b181e61faa12ec04f0052024a119c631038507de2b884b104ba0f341d68111079616c41198a9b187a0a640fb80c5141e3514476859f0aba356461b48ed94022372119c5b1046604442b8825d09620f341d783cb11da2ae468a8c2f9392091a55cc571079612dc5078d451392091446e830114d123b62d88233022215c412e84b709620f341d683cb0b32145429b8533157230bc1968c9517c228b413c802d11d930be0628a0f1a8a237255cc571096229a4238830106e210ac4e485f304860c64189841105b516c611981110ae2097425886b907960f341d785f50b622c8c380832d15721a2c2cf8a1b0a9a155c36d8a0f01823454617802d00120014184872f093631940d084431ac1319639784b1079a122c1e5814f141a05c42f9849d066a316c0e185b3184f18cc5d8c9970bb11a2e19685990a2a1a2c29f4ab98ae2044412e84b107961ae411985b10e022c8c1e683af075a17d4666892f0b3e)))) (q (q (ReplayFast.packedGroup 6 0xcc06e801b0886032c2fa8d60803715c401984b108060f1c0fb801b0916121407581ed01be2d9c06e80cb0bea167c32583f5027201ec56284088c97167c07580cb0bea041c1fa8661125d100e01981ed0ae2037c5b3859f0806199c296ca1b0ec5100e019857103da167c00d80d901be2d9c06980dd019607dc2fa8403065a14b432583f504ee04e403d831d00220b6c1ec88a08c9700cc29685f50ae207dc00d81ed01b2167c069854d0806037406588ad13da192c19a840d0b661d1424d8c27038914b608380328807037c5b380d301b20374065821506e60f5408382d907ea01ec008864b05a50fd650d86fe85b313e45a142d3856e2c7210ac4d3178907b600d85710066034c06c84b103ee04442cc81ed078e122c24282cb01d614fc3118313063609e410a8107018e05046414215981e192c20441ed8a2a01bc29f85bb081a0504508401b8ae200cc06f8b6701a6036406e84b103ee006c1e3898509160b4c1d2808901fa01fc2cf8b4b03da149400885cb056e0852169c571006612c400d83c7090a122c06980d903ee0b4c03f8c0f14221022169c52d03ee15c401984b100360f1c1658599090a122c4c280d301b204441d08353020e031c19682d304f20c6c33585f3025a29b420542d3890a122c4f9826b199604b4476401b8066034c06c80dd03ee0d9c00d808900fe0b4a0f6c32d061207b413b831d0cd604b416d41ed83da0b62169c011056e0f6410ac12d02d6045200dc3bf0066034c06c84b103ee044400d83a706a60b4c5228215020e199c063832d07af09bc171831913490b664568b75063217ac1eb42d38ae2167a10ac40307ea0f0a00dc1f70b3201bc298836906ce15c400d8139081a16e4169401b8ae200cc07880df16ce1664037811103ee041c298836906ce0efc06980d901ba0c240b5801b042a0c6418d85eb0f8a332a10ac571096217cc6a385b90e622d3200dc0c7028200bc0bb801b042a1bf2169c4b10ba617cc18d8cc881d727b455c408f85a23142019c03303ee15c425883cd0796122c24280eb009e023c0e98ab1072617cc04b825d045b0c64189819d05b5074e346840a81d700cc08881f701d6074c16c85710796270c25883cd090a122c41f822d02720fe436d8a1b13da103c1698cbc87f303dc3f5422d8ae20f2c25b847706e20dbc11642d9822200cc07581d30ae20f2c0fb8ccd08da0dac116c2010ae2167c25883cd075e0a64380832d061232f436d8a0f01822dd415c8d0683a715c41e58515072214fc4e184f305321a2c38040eb806604440fb80eb0ae212c41e683ad090a122c1e5859f177e157461e8b2303a608b41848cbd0ffd08b61968139034210245068c8f1811074e1e58b230b3e0ebc66683a706ce0d4c0608a0f03a608b41848a95197a24c436b422d890a122c09c840b03db16e45ba41d38fb61b6a075c57109620f34242848b0796166428a806f05961024203853f02820b6416b836b145a08b4380403383da074c0fb8571096200cc024808f01d60d1454d80e507f22ac44c28aa113ce26ec14b855d063a0c5c57640eb80921a6c051839318ed00ce2b881ed022207dc3848345153603ac019859f13ce039407589bb052e152455080c5143603e436c40338ae20d140758a9b096216643118a01078e122c2428201068a12c43118571052e00cc29f8a5f09e213cc2078c5f103704e4184403388da00ca3fccbab0fd60e1c46347c58b720f5a384c1ed03a617d422180cb1abd0a7e384844d08ae1f120f6c1f703da03ac3fc808f153615c41fc859913ce0d1454d84b113760a5c18e83170a92206c14f8aed0ab9023e09c8141011d0fe62b8834501d612c42cf862304020d1425885710b3e188c64880e501d626ec14b8b45063a0c5c58c853107f12c6629f864b15db16ec1714ab988120b642034a11825a00423fcc1d303da2a6c1a285710ff20a3c5b247f98ae207dc0f680eb045a167c1a284b113760a5c2a487f910370f1c2458485177e15723fcc1f703da03ac11685710b3e0d144dd82970a921d9454d829f141a206c09c8ab88ecb0e9c2b6c3510ab90a7e27c856d19f908b61a284b10b32188c100857119220d14258862313760a5c18e8317045a0a7c1e382cb0a7e0fe626f80330b7230e2165c485091616ec2788406853f12c42b883450c4632444dd822d052e0c5c18e8a9b053e04e40d082cd05c50a7e2b88345052e12c431180330a7e0c242dd8c5e806715c41a28297062e0c744dd8c910962188c29884df061216e4019422d89e62c6458884df028216e420641ed83a61a6c258857103ee07b40248c77011e028c077836902720e3c050840d0b7616e4665870083db15c425882cb0be62d9c18d83130632074c0888cdf053e07dc0f682770e0107b62cf869b09f207b4116813913421fe46408c5116aa2f72116c0cb061208b43ff83a5077e0e9c1b48a45199616e416f42cb996615c414f859f0bd6074c08881f705961c04196855514222bb41d28764859715c42cf869b019613e413881ed0596284411689a1074a1ffa14fc1d30ae212c414f869b009231dc1ca80a2853f074c0888cdf0b321a6c2b884b1053e17cc189831b04fa2c641fc469b800e0014077429f8b32074c0fb81110a26337c2b884b107f213cc29f869b0ff204e4028829f01451a6e66f84b119ca1a6c5ab80f915ff) (q (ReplayFast.packedGroup 6 0x37c04585370b3e041c01983a3045a0ff41ff8353065a07741eb40338066031c047c1dd185d00ce0f08c2e804312c42b8801d01a6036406f80dd003607dc0888033011e021c07e8021065a077464a8277063623742f988ef053d0086088801d01ba006c06f80d901a6023c043807d03ee00cc258857100420f1c4c2848b090a03ac2cf8ac503d903ae2b884b1078e12142458c0f11ba102414f812d02ce2d5a010c111003a037400d80df01b2034c047807d03ee00cc2b8820507c61614075859f158a2374008812d11c6237c463885d0a060e0c01040eb803a037c06c801b01ba034c4e4808f01fa15c42cc823f11c62094455889d11c20a241338772811f04440fb801b006612c42b880eb02ee041c05c808f078e122c24281a50b3e2b14204812d16dd06960ee832d0b3214cc13c835b0cd604b4204408f83ba0cb425885711392023c2cc869904f22fd41ea866b0be610d41fa40eb896215c41808139034a0f1c4c2848b090a03ac2058259849a16ec2dc8cbe834b04e44e48d2f011e004434c83d905a505de08881f7003600cc07885710962041c0638141006210342dd85b902ee16642ae808f139226120bbc013096215c42cf852f09be26144e488dd05ca238c3f588ab10fa05f45134033811614dc1d383a506a635640ee89c90719007600e8177003607dc2b884b1096e069402484110066096418084610326020414783c70146122c1fa89aa851f01242588a6316021a2a12cc049082212c423b809115820f540158a9b156217242e583c7130a137c242868c80670d1c6128d270065069600e8177003607dc0888571096e096426e8477060204e40cf81a50136030466f847119122aa454d41a582ee12dc00e84dd08ee15c40fb801b04b204e4180819f00a2069419681dd187e094413b41a583ee006c0bb84b7003a137423b81a50ae2096409c8301033e12c422180cb0bea0a3c54d89ab141a0f641e38985186e12142ae835b081e167c2dc82ca89bb12dc2b8811103ee006c0bb801d04b213740628cdf18ca155c1288c0b1536172466544dd896e15c40fb801b02ee007412c8443019617d426e828f03ba325461f8599188113761ea84b10ae22a6c215842f0b920b2c2e5898507ea167c26f89ab09ee00e2165c5990a5e14cc64884de851f354c39b425989620d1c61280ed006631f451f8ca11a5d0696180803907fa3222019c70d08ed00760bb801b03ee04442b884b10bea14dc2cf801d00660124042839907260f1c4c280a3091612141d783451356039c0f640338ae214dc2cf803303ba15542ab824700a630fc1a28bfe806712c422f846d0886032c0628033045a2c0c0d2422d930a15b41d141a5877e0e2c54c8039167626aa019c69b0e6d00762b8801b0a6e167c088817709620dd41a38c2501da038c07481cf154600cc1c989851a2a2a8400e40339ac6092c0198aa0811f023c1234177845a12c42b8801b03ee04440bb832d03ba096464a82770b320c6c12881a50be60c0465341a5803605dc0ee832d022207dc116857104b209dc14786b3034909662b8809b01820504018840d0b72096466f834517f6304a12cc4b1068e30940e7878f1989069600d817703ba0cb413b8251059505de2b881f7003608b42588177060204e44d081a50346020412c84dd046208e4170859f0b7615744c289c9141a2a6a26ec4b10ae213741a28a9b13560a5c50682b707b20c5c1e382db090a03aa26ec2050ae212c40518a0d0be60c6418982db047e27b42854259868e324a0bbc57103ee006c11684b1051e13740248091158205040158345081a16ec2dc8259052e08d417281770e0d09661a2825918961574311859e89bb08b408880c511ba03e437384570d9d00e60a081e100710b2e2b881f7045a0a3c25882cb00a6272405142cb8ae207dc116801b051e12c446e829f07aa339421d8b570bd6015407780a10596358c047c08f04950b2e2b885990a66316467e428f89620d1c61280e301d2073c50683c7130a23743c7829f02c617242e584df06aa0042116c01b03ee08b41808139130d08b608881f7003615c429b859f059608b414780850d661372147c1dd074e091c1a9828f09bb28a44d9422d8ae204440fb801b0a6e167c16584b1045a012404284dd13560adc1ec812d022a15244c28b4a8a930d9c0b544dd81460d9c46e8d410d9908b608880c50ae207dc00d85370b3e0b2c2588765074a13741d68367045a351c54d422d874a015406589c90bea08b419a8d4b01f22a52165c37509620d1c61280ed01c603a40e78aa3059607741238d1500390b2e5518347045a02145de84d9186e1572116c7651ac6092c019c549059d006e2b884b10066006c1e683af090a122c1e581f7096e0b2c36b86ff0b3e0414081804f1562199c5758a97045a17ca37fc51500de297c2078139028204b423b8ba900211b5e1c98104859715c4258803300360f34242848b079607dc36b89c301d60b2c2cf86ff0272286c3ff46ff83a61024330810085971454165853e8daf07dc019801b0ae212c41e683ad090a122c1e58ccd06ce1b5c2cf8bbf020a0e3c20386fd8b72137a36bcad302091a6e24d8bc3067a12f43c9870319da1a3a346c5bb081d1a2e25883bf06e60fc428f8d6b05bd192e18e81150cd5100e00883f5856e2b9a0f6c55d002216ec096840e8037) (ReplayFast.packedGroup 6 0x3092498cb85098d20a62ff8be29043129c5c942c188c6133a132c7ff091e0b02130c26110520994131882085930ad416448a397aa33ec5c045e788a612f2142c6c30cba0a142f3462d8c5a2902103c931043a081c400426184ca098445143f787ee0f0a177c2b505dd2ae62e58a3c956f15cc2f940c1801600140604aa982a611344884aa381ba2b32550c34301b6072a353c6a70796053c2b08a52938f13bc4e34a9f83a233046034a9587ba058c21d4a7d8b96348253cc44d17ed27164e28009143129ce24d840294db12642fc860f8c1e176a535c36707e929162c08c3c947b12b42f64079810601e40084a2d842229d2508c09b005a266a000c385000127ee0e883130371019e1288bf3137500f62888ac6802b00f400a80668467126c11984ba8aef12c41d685770799236e015838f06b522be01488da80d701ac535487987fe27ea42bc02b06b1012e013804b031a02422e6c4d30b99101e1ea845d080d06ae08d81aa8f730c7418b82da8f6302dc55b470590f21fa40ba885688931c2c2244169801205a2224c7b10f721124382421384261fbc10888ae842708ac10987e69417107c4694605803a1812504c15107ad27ce2fc814c92330d045f749019202086c10f82071231279e06f829893a70224083426784ce22720f7c1ef04f1273e30388e8851f231c14788e0935b022408249a181b61ae2384c709023d062e66d811b03151a563388694933f006c2f846318c6212ea4ccc3e710bd264e1a38bb49263242410887fa925f12bc6b748ef97c229e2476c691132e176a46dc23f03dd22b61f4887e9143128c21c46ff89ce1bfa443c26317b51f1613187c490f712040db486b8506344a432c4ad09190f5e24d833907ad21662a788e08c27184c6674773867a1dca309c61317a520e663c8bd281e70094626406781e6019a20bc1911389105619489ac87d30fa443d841911b50fa620b8415110d0f9e1f3885907ca21921f3c3e907ce233a3ffc48f0991191e02082110c8d1f6e3b485c70ed9191e2c386468f8b143c1038045133e2f6a37fc26303b108c602680290462024a27dc4fb0dfd1e3e2a789ce8f03144428e82468ee703343b94551865215444e74773893617f464f476598ee0f2a3afc04901211d1e16289548e6f22744a28731858e21aa2fdc49b0bf612fc50485e48e37154c3c0470d92d225e41f28950853f126414f4709938212ea381c1510672244237fc48f08ba266237ecccf14fa070a357c2b50d5d1b9e297859e8dbb15ec25883c68daf176c2da83ec8d3b014c34e41bf867206fa366c3011911049e0938c748d83007c5c846b389de2f2a32ac3230ca91a6e15d88388d1b006444e468b89422eba167c051147909ae13582ce8ccf0374082462f89de32aa2f5c499141612f22dcc42d07e115b6255875e8abb031c00781448a97121c3a34549801600140634177824a05da0e9c4f103a5142e113820f0fcd140e27d835e89bb2d4c0d7831d132511c61aa86da881b053436e44098d520f2a201c0cd153d0fe62cb83ca87eb12ac21c43f180b20dca05fc00b000a02fa1ebc233097d0dae55e843686ab0fe441f425b84b6152a169c03906b1095626f825519950b2e2698372853f2fa425f428f8766209213fc10f0289099e103821d0ff9096623683a4827f0cbc09f422d87b20fd20fbc2b90f8907b663481b683a700c41ae41a5893212fa0bbc3dd05a5059e38d82a10e3d04b65e0862f0d820532088c3df09f903ae27a8a730ab9023e278835c810b171c3dd405b8e4a02ac3774039806e09fa019c49917d5008626b8bc6803b006c25b8602803712dc2588571022207dc00d801d00420f341e5848b090a0ebc082808700e6022c03e8103018e2dc40ee89c90066167c1228661007211dc216840280732bc40e940338b3206941168698804315c400e83cb003600840198077010207dc2588571003a0f3409c848b090a0ebc0e98193080500ce2b8801d079612c42b881f7003600740108111006612dc0278091028200ac1e6848b090a074c20784770b7616e424e4033811a02141e683cb075e0e4c1b380c1141e2bfa010c11103ee006c00e857109620f341d6848509160f2c010832d187a07740198a2d0b3230ba019c1dd096200140a089c91aca091c018852f0a661bf42074021822207dc00d801d004215c425883cd075e122c1e580c51a7e2a6c14c8a0d00b61aa41fa80110b9200e41aa849c804315c41e5836b0a6e12c41e683af075a1214245859f004230f40474021818a1d94010838b03d900861a98038803b12c42b8801d01a6036400d81f7022212dc010803302ce021c07e807d08ee0f5407583c7130a1214096859f158a07b419681dd04ee0c6c0bb412d803601f406981f70a5e14cc60786fd081e04b45bc4167822207dc00d801d004200cc258857101a6036406f81670602118413383c7130a122c12c801107ea041c063832d1a85096618081e104b23222133c9c90d32092a0b3c4b7022207dc00d801d004200cc258857101a6036406e80f10b0a11dc08380eb078e26142428167018e077411685990fd6237c4688529113908b60ee832d07aa09e45fa81778cd617cc21783f482cf0f540a0803105ca103c22085bb0b72274a075c3d509620efc216842b07ea17cc18c831315320fc45c182e2806712c42b880d301b2))) (q (ReplayFast.packedGroup 6 0x2b12352c3bd1661114e599827a857700ac01a81a084ef0c4c13b40b589560aea019c33108a600cc1ea8493027a11840998489037602d40b18a6a8ae70c04633403b874a0e84278835e806700cc2298993007612b419889d50ae615c435285eb0262275a2f5c6d5093617ac25e46a58886028c37845eb8d22265c2f5445388a6308c09d466d860a2e8c45c4563866206da1b6c49b193d0aee561844082870aec5c4413b97460c1445b403b806612b4198878b092604f401d846116b204cc526848906a206ec05a816314de2d5c2df836d027500ee01984ad0f160f54249848d027a178419884b70826308c51781b7131e050c01d83ad06e2230c30385850ae215cc1828ba3117e22d428483650cda1a942b18545117a155c2cc827314fa2bfc21b845f10f222ec3ae48c39746230a3c5c033095a0cc43c5844315d62ab44c985730ae2355c051c3670145275e4cf801b13ad2bae01984b7155a264c5fc8ab58e8a126c25f868f132a29cc3cb4aad9a9a1e2e01983310f1627542b98797098229b6347899514e61d12229c03313aa114c00d88e88b3b15c45248ab90b922dd412a85330b3929a62af8a5591e623924ebca4915720c642e4825503ce166c17149d5896e273a3c5c03313261e2c229c7070f4e114c3da48f38f4e16d43da478b80660d1c4eb899f0dcb1e5c353c2a90f8119f61a385550aae29f45758595184912262448b5882770cc40988177027518162418b208bd71b942ed86f2895f1bcc2da86e489132ad4526403380661bb2169cbe705a5114e08e8452814b121405242c9878611020d2c30103ba01dc5cd416382c212ba09dc1bb017b02d424440338f86058c09d8341096e02f46118d4d006617ac4888bc30b8a15840a780cb155a29a430286a6817b0d0419884b7017a0f542498a2f027a06dc0a18bad09560dc40d28443006624442e2814f1775069625583f514aa10da05ec341096e353405e81a5006617ac4888bc30d1e17142b0814f019612ac5568a691819058e09d816306820b220b1c13b0662262c6178341096e180c0b18a7317aa340433e80cb029e094460886a7088600cc2f585c50ac22ab41b884250022048c08a831913a91a9e47986a71aad02f6198848307ba263c0db80bd029119f63c5867d0f21058e4ca868f034904ee3a287c302760cc4517813d147e058a09dca6d02761e9a536cbbd1a9a29b43da4bbd98821d1233ec5db0cfa06925a5c371087915ce12884ad068a15cc55b85c90b96314c5ba8b4b04a912be0ad80108147028c0b08c54859312ac24c8c2f134e05dc5bf8483016a00440b0837108822fac1fa416585f20b220b1c13d095d04ee0b1813b19a228fc0b28bbd0cd63042620cc2f187f2ed418c8bb702be038c66e8bd1171130f65da831902be049c66849c1878a167a30ac49b0c2a29ca0fcc1f9048d21ee006800502911a5641880f510990eee228834b09761a541dd4489817a00420c4c11d031111ee2ff85711496168c69186c90a6e2e4a0e5ccd7138211ea070c34304a20cc4617887b0396038455d848903a121ee0ac812310f530e601581a8986711ac3ff4c2f866234e25f5c5c508862faa613c0b50906337455d811489bb0d144cf416d897e19f40a6410d8c521372061c16d018604343374c178722168a609c33902a2187e08d86fc81f72f5430f80fa8c172cdc305866e8afb09441a184b5156e15f418f85af0ba50bbe19b82ee98230ebc66c40e781ce05b2176c2b505d92e0609d89a716fe04c424180b515762e0418c811519b930264cb8bae980f1ec469b4c05810e04025d0c5c517412ffe1ea8d2c8bdf0f6c62d44b1896217ba520ca4105e52fee1b883f497e7262c1898bb4959b2b344c54a9d8136068464080250021242e098817716fe1ec40b08071034112be25783d5092607344fd8a9d177917be2f785f30ae2181a0b1c3dd02c604a448540cf81aa033a0e5c34301c2072a21fc9d90c9d0b2e02782cb087d0bc60f982f097d3188c29c4bbf8bc22efa5f0c5d111cd2f761ac8357000a0b2a5e8c12319b92f2e2318bc78c02133a5e2c3670d2d278e248833113c628440db4bbf8ba2171c4734bb98c52335a5d8ccb90bd229425d7c54f17a51a9e1b386a6975712c464d48458f7e17e62fc87c29083124c4ec840e8daf265436188408bcf2704422447b8bf20692229c4530bb61b5c35f847b0d12179a45dc8b311760de445a4ba38e0e0be43d34b9380aa1a620a2c02d1a3a051258dcb0316352e461708b450351050e0088143029202d46994b77856a2dda163c2c70b6f16dc0ed4b85843e076a0fec34503f92e0e0d981b506262e0624081ce96f312445494b65953211d25aac48f08e92d4e00d8be2969f053c6784b4d88de285a5a5c1df18212cee0bf817b0fd90dae4e1836a963b168c2a385a483cb079462b487b90f6073a4e2c19313892c6637f826317a12c0e004800502d91abe17c86ae945b01045164a95895e2a5255bc345156d101e2478406915f13cc45744158bfa105257fc0bd18dd030e61980c2893b12ac24e42d393e20b4a0f6c32f03d909562b4825495e313b4675462f89da18ba576c30119092bae2568a7d0bdd2b9e1ea845f14d52b361898bec958f02ac41c48b189222d42420cc0517a920ee4588841051220ea560c46f099d21161918844957b118c50b4a41998e) (q (ReplayFast.packedGroup 6 0xb3c0d940e7830a02ec09f870b0376125c25e83b70e89032603a81cb030a03243dd86d1089a1c0c53c86d50d220d1c4cb899f175e1baa064c1cb03120d1c0c280c904a2036c07382f2819306240e58ca1030a350419c84b70c0e2f9406484d9186e146426f855901ba16a42d782f3029e1eec24b84bd0d221a4c312810d03ba23bc54482f5135104361968309021a0b7c3ee81e68673072c5a98188821b043438b4189839606145b881bb092e11342bf84bd021a1a4203ac1cb030a19541988075092e113425e86930c4a0ce437181550e06062436a86e9068e12d454f433988922dc44c740758caa1bd42248741067201d2224c0bb066229dc5a38b03125901d625b87410e0605442fe844900ea1eaa32ac6550f7515fe38f857f0e21263e3a2857f0f2d195624b844d097a1a4431487a70caa1c8a18ec31d062e0b7a03ac49301760cc403a4977972a1dea339c1850f7506ee504874081cf313c073413d81b6330c5504075827a06ec095807513b219ac5b6407581b201d4080462b81b218aa2bfc33d1551062617c8188830b06144e6857e8cbb022c083462b80ea04122bfc62b0e0d15be2b7857e8c9b15d467a462b830a12dc31585f50c9a117c2ee464d8bf218ae5048744876f126c1db460d804a025217ec76305fa1e9a019c0df00650ede34789950c1909a63448673076d02be1948553178202bc313862b18da1974326826892e301f41234321867e0c82497c0ad01561c721e7c0ad079d24b651d81b2923b0cf447ec36d111f0a2c2b080cb050e223a345c8e3051222aa2f2c6c3132a12ac3458d010bca122c5a748c38012301a45fc12f17a1229e0c88b1a914b0cb45b94865888a2fda429c4e517091bf62098bbe8bbb147c3df45d589222d3222bc01d0f750b2e1c782ca86a308d4615428d847e2c7a090c01f024101ae1c2806a830b1e5c14685dd0e0e17d425b8745108a147c19e818502a208cc22b8d4d0f5a0f5424988650ae229241b38ae70baa0ebc55c83cb0b92137c67280d90b360d444204185851a1d1419e849b0e0e214c22b87ad0e4618340a886330dfa18a40c28cd7035e1bb40538107116e022c1844853867a054411948518dae1f0a145c0cb051621422eec8a5051a1d12086c32d0bba214c08648a5893612fc34789950c1a1c1a447c10511c62c1c455428d896e0a3442285f517c6147a429c1dd0611214642883cb050e2724494428d851a1e5a1e7c16d029a154c23e8b488763154c47e428d876212dc06e8d250c061f0c19f83cf0ac2214c1e589c9051a24b2193c24f064d0ec61d886ec90f3040c08380d9012918b65b789b2864f0c9c15a862c8edf34943a243b1803a31143bd41d183a21e54156876e83a30aa41508778814b074418d80a513f5096e1d8825a8a0308ec280483d86aa32d45074807848a092c0148090821b265c086478f8a2a10da113c029004e1ee4656421186561e3a0f3c1e7123a084440341e7844e079a21ec02b06bd04365ad810c807f00fc0ba8b3887b70f6c21e41fd82c607f2411c50f06c91cc61628730903705ec447480389da311a2a1c4d70a8516262c488e281ef211c07b880487b70f6c2e740ef939203ba3c5c3a1074a00c429a835e81df03bc28a824a8d432bc435040ef849603bc1214781848e1e04101434f870a0d3a384c8a50fbe1fa40c287ec8de3134c57b43eb933223c41f588c88c6318c44b7858912ed18c62c3858d12e1172e4e48a350879167624d863114e514c62168aae83cf083c40140a3946e01445a5401d8dda007429880a30bea12dc4228a490be217242e5831b16ea09540f3899083fb119c53540a3803a17d425b8845095a14c45c687970f4e2f8c52485710be216742e5830303fa028c37882f70ec51bc645f88a7051a20f466f85eb1045028e00e85f5096e2114298859d060615c45f184ad171a1e5c3a2849b14e6265434786f1027a22ec05184888de3157c47986f10146355c25d46f19746230233ec4510e1119b61c48383101117f622b82328af715ec55c4531803a147e2fe87c089830e7c01583a488bf12b45c640338aea1aea00ec8e9006600744ea42dd8a3e144c1d241df865a15c400d899f1572167451e83190b9209540f385bb05c6206c16e413b896e2fe2077c4f30a7100ce4ea803303be117c09d80ef039712dc298413b83be00cc1ea8367125e04ea019c6ed006619b40ef40338066072c0ef89d50e8a126c22184bf156a1a3c3488bff0c52130443c466d91ba118409d45318c0623a2260c5710956094455b83450b92172c629825516ea13020e5c53100661bb43e181cb0e4517ae05587228a6327542b88c250b96172412a80330d72038c07481df0cfa17ac3368461026e130418185308cdb19b42178a768bd727542b88c250b96172412a80330d72038c07481df0cfa130418188bb088604dc298c1a9120a345413d44c18a66167a0efc1df11d1028e23380a283bf275425b86031186077c2f5844301de1bc20efc4b70066230c4ea860303be03bc233813a81df15c465c83af091612ac1b389850796294462a85c90b9629f40288b750a622acc07741df8abe077c4798d5709821a445368997157e1c7a0efc5710956094455b83450b92172c629825516ea077c299878a918712dc3018993027522ee5d188b690f3335c392478b84f62cdc280475d8056) (ReplayFast.packedGroup 6 0x2144c0424f8bce12fa0b6c2631281059e6928d3d0f761f0c19d84870d8e059c4e680a9056a0c8c1888797049e1dea0b3c15d159a1c8a0aec16713260c840ae87bb092e27341f686bf0d1205b41ed84b887db05343c1432182ce264c190416782ba059c37983ed05421e0a1f6c167139a057437983ed093205b60b6877087db1e14150879e82cf059c09884b707da2734054840d0f76057c2af8603187e04bc5c1802f10cd1056004812f153a2e0a206c0a9088a126430743ed82ba0c8460186ef0efa0a843cc43218f76125c22289cd0c1e02a20aec15d02cf1ed40b389cd1a2e02a20b3c321139a059c369432791da2192190cd25139a0c9c69e80a90f5e0c843db4327864e34f4206872a864327343c8832119610c9e09883ed082a27345f68d3d066a1ddc1938792882b02a460187a487db1f0c551814f07d91036551814f07da1cb2190c3210ee904f60b8854913b6031a098c40d08a2105415f8131015212b415f8415027911465f8862c882b0afc09883d70035103615f813101521d1415f81310036104c5d982bf02621e5c19e801b02ae24421edc40d05422c2209ec13101521cd2098c62d02622fc43534131883e18b4353813d02622e7c4d3413d8ef604c41ed84dd027a12dc30181310c9a355a09ec49b097a1a444cb89f30f8504c620a8131093615443e04131888618b43538131081a1144485813d07b510563bd849b097a1a444cb84150f8112b60968712881b12b43c343db8ef60f6c20644ad888a1e0a20fc9cd0e8910364e68d5085af12dc26e8bf885030b5c140440b91ce21f420f88d087b7126c0b643bb870e23220f0c1e119490b8e2e3870e84230f6c21c41e98a6e0e920efc07b0819070e50881a68037006c3dd41398dae31aa00dc66d030a08443cb84b70cf6006c5f888450e4604e431986291782077c3bd4139896e2114256813908c20f5419e849b038a070c065814f14e215c42e48d23093a16ec205401b896e0eec0f4801b108907a633b85f5067a126c0c28177096e2114391877b1782189c4ca81c5019615c44cf8a490aee2ea460a8319062629f41d7859b024a00440f482e28cef007434943bb8936061433b869312162dfc233877b014e154c1dd87b48d271dec15086ec8cf7061433d84610cda126c10886930d4e077c6358bff0f851a9e391812d0ef51a4e5f881848cf71e5c336849b042219ec391812d18d61dec00d88508cf7126c0c286150cee1ed4376877b12162dfc2a98467014e0eee1dd87ac8cef2ff422b401b803615c4524857b0b4217245ba42118a3e0842334cd69165108ae6048690842319b4334822b0f82126c10887228793034c1e4466d81521d12115c7bb096e181c0c2817702622dfc48580b701621ec4233816300e2067c3fb83010ec6150411588f68cd31eec00e810c87af055c1eb40a981521e5a32bc7a10ba2239c2e387a2815302a43d3429f92022c3c65e40a981520d1c5f6829f0d4e1bb214fcb53015318b4054829f0f8519563dd844b0f590a7e69e8656815318b437687c3096e0cfc054801d010a211414f40a9896e211432a849901521dea32ac7230f862e0432a86578ba202144734655865e2ed461f831915da1c02316c0750e0d04fe09f84be82bb03742598bed15460c4c0ac815d0f62230c0528cdc8bbf34ac36e44518f0611443bf444780ea1b3a1f6c5c7090e19ec5ef432580f6065c57c4219864a16d410c83d3088e0fb210cc5b50bbd082e10587fb1226086448446258bfa2032112c053079505c6004800502e1082e105820d044a2002105c933041620722fec66d04d915fe42f885502fa1f7a28cc80f193a0df440544df8a32137a2bcc0df0af20a622b4c515079515760d382d50341125629b89c10745120612a85690dcd07360438d0c81ab2aec2418481039e073418c80d5019e125408a42578aea279a068c0d104ad15662308bfe8963022423681a888931f542e887cf11cd0c6e18d807b0891036e12880da81ff03fc12980d90021113606f89ac86372fb4551831b02b2057455d8b6f16d9112655180dd02b205745b780fe834b05dc0d2413d8602261a06dcaa10686036c0ac815d027a2dbc602440d80e200420d2c251034904960928135002106960d2862c84a7094c5b643b786ce1b2455e433996de19a408342f388c60e7a177c0d9174902be12780ae837327c450285a482530cbc60c81290f6206e2167c46319190b1e0458a7e84db253c4b38385101d079e1d385150741074613687b8839713a416341c18382189a0c4c02d0ab901d60c4851f00e9070633b89ae831301d42fa818917c606140e087ba8377054c0dd41c182aa06ee0b5887c831317e403a410d83a22f32064c83b0f4101d608680750192072c0c284b7139e03c422b844d092e12ec3478657068e12dc0c483310afa2d4c25885c50f2e03c422b87a702aa0bba0c4c0f108ae113424b84bb0d2218a466b8722827f2ee434840c981920436339844d092e25da064c1cb0ce6113424b84bb0d1e26543a281c1019629144c7407580ea072c0c2810d0191039e4ca8c20819301d40c280c9089a125c25e8691132e039a064c7410eee126c064814c821b043424b844d097a1a444cb8d250819043669286f481cf0534381873281931afc3448d41097901d603a80c90dda0cb40e581850176039c53b86b91606))))) (q (q (q (ReplayFast.packedGroup 6 0x34a2189c4a7099e2d5426642f7813603f468a42f189462a8c06e853109990bb62fa86c4853715ac57e829a85af278c53b42c986b22cdc01587d8854f0a9c37540ad815602b438a42b5868a2cfa150c0f1027d0a163548283877e2cc2136c4911831096650b80df155e2a3c4d6810500e21aaa127c3e91416239a119c0890a8108965b78106844317a412d8a7c826304c43d34219916200720dac62504b20eec13641b393920894101400f801e03fa09fc01d027712440528b510f7504c65bb87b4814b0294097cb8b003902963d380a50bea03b65bd801c81771f042fb87c2814b007405d80a510420386115841317c102ee05d87c10f86121c36389971a3102ee00e8491017600742538491014a1ed41e985db0d6a107c4ca849f037e1a1c06583a907a1036e00d8448814b00740528b8b0f4d02f62a7871a817711ac5b540a5814a00742098b790175029605289dd021902a62a98778814b007408687b50f82124419881b7022e153c10c85d50f5901d600d86f6803b1efc00dc0a5139a06cc31680a9003604c4052832d003a01d44da8cb080eb01d400d862d003a088405440bb84562f8203ac71300ea1c1c05d86fd015102ee05d80a5003603b407080bc817702a400d83d68153006c07680bb08ad029603a80a501b603c409f812f0151036e09d801b01b6111a09dc01b01761bb2052c13f014a1c1a00ec01d0f8502f63a8801d827602f400d81b3026218b419680bb003a06d42be80a8836b06cc09d84dd027f1e5c00d862d0176006c09f86ec830b16041a28c8a827704ec0c241b3817a1e9a0c2c01b01b602f405481850e8a1e5c3b986ec814b006c05280ec830b006c37587430c2a1e52097c12f0f76125c00d8723049e1bb2097c01b030a007407640bd80ea1c1c00d80bb017a00743dd83270f6a04bc4ee8722827f18543a2412f803602ec05e801d0f761bb424b813e817b006c07687068037147c2fc80bd0e8a147c2fc85f5139604bc3cb801b0dda29cc4ca868f08ae06d43d3862d04661eb42b9801b0dda0a943b1412f836a1e9c16b879700361a4a05ec1b50bea31ec05440a5825e048c45f80a5001602f2097cc2f19260c6419881b3184e06da052c4b3025e048c45f8a3f014906d60da85f884af2edc61f815f082908ce24b844b097507ae2e386fa836b06d428f41c593961e5a0dac5f517c6006c37685f50e8a272c3cb81b5038a0074150877a838b19542ce41b580361bb43a285f513961e5c24d84030c6a196452485c5036a1d8c29b8ca2836b0bdc17640af8b8607ac0da401b896e211425b85dd038a006c2fa81c50f76117c3cb8337057e08cc3918571149215ec2e480af0ef62dd42d04233838a19cc2fa85f10626262c534401b8bea1e9c3dd845f003507160e2851e84570b243e141c5896e071442241fd8aea095c06f8408838b18b42fa89cb082617d43cb8ce70e8a0cf42b88a490b8a055c61086350cb208cc32a808919ea2d9c3b1850b05e1039e0738626834b095c06f8575079626b435440db8c5a02ee06d844d017504e629b8d0e823f003c19940bb82721e5c19e80bb01b602244d680cb023d04e6076831b0e89047e24d81c50c6618a4630810681b7036c0768b710272126c05d811f0f8208ac25f41398ede036a08fc0db0f2e047c3a2833d0ae20a0c1b6411f9a4a036e3d687c309320a1409c87c1097e1a3c348862901b617ec36180bb01da265445180850bca15644e187b5034a047a06dc0ed01b61d1209cc1fd056a1f2415a832309321d2409c879a86470c6c07642b583fa0a16076831b050a1e5c15a891d0ea10ad63cb833f11fa1cec37e801a850b03b418d82850ea224743d14285817603b418d82850682126405d867d06da12fc447868f0f3a156432b428589320c8c39c8c6b056a0a12199c301024a2292142c33f05090c5e2d5869a83fb15d406f8d3b0d7503fe1ee81fc81771c8c07680bb066206cc0918c2f16be03fa188c16308750a7e102829e8593104c042401b857e006a129c0b304a501d60b98074851712ac164428385060a2a15ec4e90b6d072e00f81ca84d30a243a94259888617f20e1c1c30351053604489ad020e026c063802d00620684646817081db1dec07683cf0dd9051e3da813386961eb2076c6a7026212dc076814d0266193c05b8269028e096432a42698ab6181c1d8414d81da110c09884b71766355c044855f11e623fc2a9860711f2166468d40ed8d4e03b4099864f016e05340a3c2bd091103b635380ed0262157c47988f1029a119c6aa81470e79053607683111729051e0a686bd0ce21afc3448553028e2e54134849b014e2e6439f4259811204cc4c5846d09620c4c18b83030a6e09641d38a47071a2e5c4e44311892e126c3a042bd82662d6415e864f06a602c40b142bd826611841ea898b0c9e068c0d08315016201c419241478696051c23e83b482cf0d0419e879882c305845fd411f823e1e9a0aecaa7029503b61888347096a05740988167175603b45f984930d7233045cc8c93131230dc07180310b7e210424585df143d03b6188834702ce2eac09883330d7203b41a38bb5068e29dc0ac82bc82cf059c4e6810c8677091c181432193f2263215ec4d9057a30a2188c15d06221eec23083d502be2fec0988bb701c604dc0d081a3187a020418143118f86104c2e884b70c06) (ReplayFast.packedGroup 6 0x67407d8a6311ce1eec058841881f703ec46a88eb06ee232a07fc0cd00b6150446f8197003a03340ce80ab0163231c1c188dc815700ac14d405b819a02c400e8191033a017450b8483090a03fc02d816101561c8a0b0c07103be0a9c19240ab899e17fc055405b803a06740c88a17090603fc06680b10c0a05842e281af0126009437684cf0bfe17d450780cb0c72016c41241af899e17fc2fa84a5142e120c0ef80d30206029c39181af0c4e30343e140fb81f60df41c188c481f7234c1bc88c8819b02c400e819d00ba022423083c90e4602ae37687c3015603ec06580cd151e15d43cb441991d61064440446181121bb40ce801d01621c8c26785f508ab342c3e043c98bfe2b021a1c4a3071e105421c4325894a0f22153c6ab01a62a3a13ec32d04f903fe6a483028163007409d8197092206dc18a866f033a02c420a8324819f00740c8819d032e033c09d8197033a064400e80ff08a9073e0e783430db20a9c370434388da0aa43ac41cf8ec211b437c40ff832e06740c8801d019e12a40e783431856009407f40cf8952073c18c8ad900f6033c20a811488ab12a40e78319142e2cbc668444f84ae2b821bac7b10c9d01a61ba806886670dd41994385870a1eb21c3c3870f590e0e1c187ac80c7018c3d6434d869a1eb202fc05f0f5910ee22787ac87030e043d6437f86fe1eb21bec37d0f590dee1bd87ac86f30de43d6437786ee1eb21c4c3890f590f4623283d0845f0e5c11743b5966e0ed21d8c08b07610a9e15282a6823f03c409d400d801a047a19fc4f1067d009e248866f004e268a206c4550f5910163d488ef0ef10fde2c787c0849f093c456422f8e0e11ac502406180c21eb20b7cc43060903de0b780f709fe236c117810500e908be27f803713da1294268838b0991061e268840c82df18740b783f7138608bc27f88db13da0e2c230416f93da0e2c4e1822f09fe236c202846081ef13fc46d80f901ee00dc0b780f10e0e0a84514416f89fe236c1aa40f793da0e2c4e1822f09fe236c24c816f0876061c07b443b82de27b41c589c3045e13fc46d843a830f2844384416f893227b41c584ff11b6061c1aa8497142205ba24bc497093313fc46d80f8892f27b41c589c3045e13fc46d8709167628443f04493859a0f142d144898a2a121e141837288fb0bf418588b688db0abc152879488cf01f4039801088c306a4384870687db0fb43f9445f8012003404a441f8b12237a08dc11b0e49079e0f381b4869f05f410e834f1115061e20f818710350e9e0cf870717461c120dac1b5074e1eb20c1c1830f59116e2c8893e8237046c3db4459863a269222bc58d11bd114e48385690a7111460388608883f20340bf87e2874b13dc51141eb83d61bd217dc76305f61c1a032c0650f590d461d2841f0f590b962d381ca859b0e8c3fc87ac858f103c4208bd88383070466d4235894624c20bcc1790e0d063e5b0813e81b7036c0c7801d094630cc20a836b060229a20c7c18f01b6280c68d801d031e280c3d680db036a015c11a82e513ca0a6e1ad84fb06b108d602b823504072734101423581b6148c290851d0ad9063e0c882350611036e501835113862cd44fe89c90d520e9c06d8a9b059a30dc0c789cd058e11440b887bb014a01d41aa8a2901f1063e02b818f02d627844de830481b7036c267835113fa280c35483a701b60a6c3004451894a1704228429b894a27245018ab309ee0a6c6198451939a05c41af429b9392270c0b58b0b13be008414d435194060d441d284510f59105e2a68a8886a3064411a841706a205ac68486cb003911465018375083e08d4453429b868615bc14d418584a20612226c7a90b6a1f32225c055024a2a22224c4650341111e53b80510d710f3e4d08ca085c70554171432580e20c921aec7d10fad0aee03e8b3c84af135c2e641c388de274c04481c3020907ce3b385b50eb5057e2a785530ead051e28a8ba682331ea408c83ce826f2b3c12341318a5e3512093c6c91495038e07180e988ca0072071cc0302be2edc07485cb176a0c6412b8d3d01c606845c482f7147e020407fc6ed0ec617ac3cb81f31055038e00e8bb70f96057c07f81a705ea038c0748137022e133c2fa813081ff2edc07180e9026e095c0938d3d05ee009c51f80ff0dda17ac0a3882c824f264c0af82bb02be2edc0718a3f07ba03fc1fa836f152a2a0c54a81270a860d72222c01d16c21c8a0f3c53b03ce150221dc889100a05f449e441f8a3232741c4837f12b910562418b16881b293c55e835c841b246c10682088807220c20187f088130ff4281440382ea21821f6c88502ea218a1b6c4f706d90c8e19189ec87c32cc41f041838a8206d20bcc57f02f205d40c1887e82f31fb40bc87e087d31c8c19b87ba87b72c8c34e83a4838f033c56c416782ce071a1ebc48515c50f562428ada87a318145a843cf8f52047439343bb80622b2a042c08504561ef21dac9f108a5070e07e81c2876314dc125439b89e213dc2d2431f865a0c7c4d281e501720d1a1b6c03506bd0d4e6b48a5e86970f745c482798c960c5413c4347862a32da192c191064904460888d48867f0e6c510433d8c861a0c00d4337893e054c30f401b80361162199c01b08b50cc600d87d2842f088c10b8908841324cc489820912910c9e1d283a3064711a430e431b8aae)) (q (ReplayFast.packedGroup 6 0x295c12080c501821a640a0840708ca23cc0a2870710e620540ba8894853b14d409682bd094a08dc12084f309e213b42778533098e180414e810d1006030434c8141080e23cc11ac815070a25b2051c4a5078a2e4c1e1843100ce10cc11a8601140e290408680a310050aae2528491055613240338354855713b442c86f88283347c1808a89132205140a0866a825b0c3c29a84f305de13b415582410a6604b45fa854f055a204416e80bb070a2cfc4b4842b186d04b6177830f16f60aac299812c861f0bbc27682ab0a6a17d42a782ac85df14cc27682ab0c0e177461642ed8b0e238a156c24110220b741c282ac85bb257c1bd8810857b14d412082af8fd60dec46842ab855e14cc19885350266090427884ef057a150c03182ab06b90af615784ef09e214d4120834d026608c4279889d0a660cc426984d7040a129c16e84071866174c1828063057e0af216ec5330f650a261448b18857b169c15e42cf889a08c2157c5330a6a04cc15787cd0a660bb419842af8a6a0d342798205055e227407882630dfe190432982b2855f14d412084ed055e0e1440842af89da14d42998331055b09044bd8969098a041417784888557101c3e642a586ca143c3fe837b123d0a5e5238b8f07860b32149c08b1a0904b6096877a84a304cc46341d586f625820e2c491025102be3d3877b02e602bc3b182fd06160754486412d8e4604b415185f5038a02ea114c8f3045108c64b1881506f62552114c20b0ec5084625189c306d62282107c7f1119a0dec46b415d80aa034c1df81250022048c0ae41e7913a1a340118808839f0e043f540a98a9e02a20c2c38b165a0a6c1b9405380a61faa08fc2610dbd039659b8857020d02161a880f7036901be46888c706f2237a033c055091100f617d80ac801f019c00e800f030a11ea007c08500de0074006803d0ba20394007811f01f106b61618872801f020c0078078823f17441b384a305ba0b3c108803102c5021600e803d00de00345608bc5154a2a3a037c01d001a00f4037841514a20212037ca9b07a2073a01ec06f007a02b618488b680df00f417d40678ec60a943cb403d835a016c0568067003a047c078803d00de013c5698515170e14fc10784ef100633fc479892f106d00f60d6803d00ce007400680e101e2283c6578575146506b603380f8815b019c05680f881eb20c43ec8389106502b60d68067003a047c00680e101e2016c07a804f04ba024c480802b046202b442486950706213a056c0f1009e024c0158caf078a079c056819681eb019c00680f101ea08a463b802b04a103d607a8277906220bc1be883284a3003407d423181ea065a0d6c00d01e2270c1a8805b009a0d0c049403d80ce003401e85b10462270c0d683508463003403382ab007a16c411881cf04a20a5c1a2860101762062118c3c506a2200c29e403d839e0aac03380f10462079c01e8293141d00f607882ab039e08c41288663120a00f42964231846232a4378827a83cf094414c8297120a09da033c2ad01e2007408f80e119be03145148031005e0abc00681b5035a133c00681b500ce13b42cc81e680cf0034033857503050abe0128c76855b007408f80f106aa00942364229909a213c1be884a841f297c20341f9805a28a20cbc82d10660e0c41841578162237a006c00d017f11bc00e40a5814a1eea031c95712ca0dec40b400d801a007423282ad00c5014e46f8387118d003600e80bf00c6055c180811f08d60d8c07880f906aa19a467b809b148600345e78053002102fe03181570602007408f846506c603c418780bf0219055e00e8465023e018c1b186e502ae083c05fc0f101f20d5405f8c4903f102fe07880f906aa02fc6698196841f0074235820f003a11943728085094e0d1431141578f821b9400e846508d6018c0ab80851816083e5948a5482af0d8c1aa87eb11be107c1c089d080c71d8c1b1801d01e211943dd8063041e0abc07087e9032a02143f0815710421f020abc1570e5d083e114820f04361fbc3f38b270fc911ee07882ab10421c021e8c5ff14910d8e078819d06c60074232811f08c20f44113809318ee030450743d181e20aac1e8870088db03040494461803a11ac5344419919e23641bc88f486c700741b180f108ca047c0408077141e0fae25283e70d562b7a1f3cadd14490d8e232846b03260d8c04084a5135602142c08a9b14c60f1c2458d4914d10f46410808486c71b94156c47b01090566180805a81c711944df40e1803a038441480e30109038600e89cd039e038c3dd80e114ee056465086b9095228fc6978c3314d1073e07881ce85570ab415782ab0ef10ab63b082ad0ea900f64dd803d04f50d0e07d8035187102162e8808511cd0ca6046805a864b01a41b18616822306740c9811085e70ecc40842a78942304a0d7c5530dbd065e1b982cc83230d9c17940ff86560ca438e40cf8b52137a066c40d0f69016e0d780ff033a00740668af516d2065c0ce805b019e06bc00e81910e9605841a98cf31ad203ec1e88a60835f033c066805b003a06440ce8197079210540d78aef0e96058467988e707a202120d7c19d003a03341e48191071e0d0c3dd85d1049d05861f383ea819b016c00e8191033a2f1c53b874480b7033402d80ff803a1294619885680b703fc02d80cd0a8103fe07f80cd0322) (q (ReplayFast.packedGroup 6 0xb7617e870685af150400085388467021c11942c58de22bca15ec9011a1a32f2159c699000a2b2a047c235011d0ab63338193154508d60158234855701f411a42a996461a741e542a5800e0014012843e85470c14126421789ee10f2104c2d70d710436086821704110a764b98955070625b2132c59902ad096e077859904b604c211bc541000226e211ac031020d087e13d86de841b2fa40008540831f17440f588e682ff215c280416d80ca1f9410f87ee82770d0419b412d88de1c1a090c05500750436106890e81df2aac0008906817b2f1469883b680eb07cc460405f8a522522022c19d162900fe07e828e8047006410e8068802b25444b7837912bd0006000803f09da13bc00a89471282175c4a24015800223a429984ef09da13cc01f800109e20054383889d0176272c0118979058a1f043d387970c5e0a8c3bd402384c6163c17c8404802b05cc44e8205002a25ec4bc812d058a190c32d82fe802b0fdc4744001807e13cc27884ed09de138400088e1113a081407782630c82194c07882050a9e0aca000c4f3046a178429a803f09e213b42778533040a23840008361002a02f431e86a30046017c0ea40238a8a142453d4015802a00041b0853509de13b4278803f09e6227447082350a661384102823901de18f450e86a300ea008c20985e9008a05b437640ef84c6048203acc3700470054000836109da08dc11a803f09de14cc54d810d11de200c0128ba302760bdc1f3401580020d8429a84ed09e200fc279889d11c214cc1028937014608e44438075122d000601f88b709e208dc00084f3113a131429a803f09de081446388e511a2008c52b80670c4221f441f86450c360054383817b01de1faa00ac17308ca04ec56986990fd6030400a882481df2b4c027846508220b845d1407590d6050202fc5810281000611b84ef09da00fc27984f10a6614d4102889d031e03bc03a805f03ce018c31086450c360004131854f0f1100064a889690002204203ac2390dda021c383807502fe250203ac89d04c601d446e417f92a225a4493837702fe257c1738893141a23ea077c5350a6613bc27684f1007e08d411b818f04ca03bc11c862f053a1be4257894512f224ac2c3897d0bd20b9c4bf429d807e03bc3178087117503be11a803f09e214cc29a8145053a2dc4077429d8a6a13bc278825f09e62274270820503ce0764322861b007e017c132853309da08dc0c788c70df2081415280010a9e2042132c4ef09e2099411b418f853a063c13282a592da23bc479418f853a1f04132818f019a1c1a0c7c5f5031e0a942a7870c854b342c394429d81e2099414e82a50f8e1c1c09d80c5125e20d441b882d07ca1c6a152c969129a04cc38d429d81e20a9409d870700c2033414e42a581e20314497854f10690a764b4894d101a0ecc6818830846f14cc30342358a6618020fac955076620da0f0c2af118d07560ea881283970a743fe416d81e2247c495892112520ddc16285650b0e249442187a9001a07843af41218242075c3a38936825b0814090893712a225542c78263058a1012090c02317b605b4310810b84c625e205ec89d03ce08c431080a3926e24e41bd880480eb103421d80bd080e1e1a031c235119d017e45c87e9070a22ca023c19302d22862022c047104500fe102853509e2090411b84f3113a011402f803f09de08c40f384ed041e1bfc31e8a1d057a202448f894b10da01041528413186e018c2d382eb1116072c0ca8a8c807f011402f84f3113a08dc12084f109de14d41028a5700ea202448f895510da222c08582eb007e05d40908957001a0f8c215847480eb028c00e404589e6090427881e7113a08dc27685330a6a08140a2804503ea204409680a3066201d42c38813078a0d520fac045070a2372022c145129a2544404891f0dfe098c31e8645133a186c5168953078a21240228b410a1a10344ab8a0d069d05160a2894d10120dfc4a54145828a0e141bd895a828b202c1bb880c80bf13cc12084f103ce227411b84ed0a6614d4102819b028a1c1c10786ff0c7a2674155833108ee104c02f812d00ea018415481f480bf083c37f863d143a20244a5805f05490aae0cd8145055613cc44e8205048213c40f3853509da083c37f863d133a08dc15e8809123e252c516866503aa212425283c115310aae279889d040a090427881e70a6a13b410786ff0c7a28743838475082608dc12084f10a6a0aac40587fd008e0a92155c4130a6a0904278823700be0a94468429d923e0dec49041d583aa254a0fac80b03ea1ff20a2c4ed09de14d414e8535033605142148ac8853b23940cd83fb08f2238426285d711d105160cd824109e213b4299853500ce051408288e106aa0a7437c858712a50a76120810506aa028c03a4145877a1a945b241418dca1bb2051c12d0a6a0d3427984ed09c2081444e80a30c9227ac5ed81db04be098415f80c5027e0c12051c2bd025a14d412084f309da13bc29982ab014605040a288dd070a1faa0a0c48f094a08dc12083c500aa05042628a010bda02ec47441418266081414e88f306021c1c0a0838500be25ac53a89248283204417987d9028202f214ec92b102a28b44be40a38a6a04b415e8533014614d42998241025a0af4155829d028b090427984f109da13bc29a8145100609842d886de828b) (ReplayFast.packedGroup 6 0x7ea019c07b010e06640ce838906f613d452e855f01d616f40e8832d1876044401981c70691052e0c681590bea047c1a7859902c2063c03783b30a9a10ac59883a9075e0dc4141836f020604140a580a708ce06b42188b750d3616cc41c85d90d7a19c41dc81330e5106b60828103004a03ac06381ed14a9063e08f834f02b216641bd859502c205cc0c6847500de1aa40fe818f14c2013c558821504a606b41e1883b0cad06b647383d90022119c0148a1b0fb5063e08280d90786060c1ec8225042906360b081590b2a0dec2cc806f031a063c354883b0532195a0c7c06f02e60dc441e86ec831b047c1a781590b320584037828302b216640b0811f00de01541a7837b02e61eec1e18c0111ce0b8c43e416182b20dec08f89f10cc21d7407183b301f2063a0acc11f02b206343ae816110f906360ac81878de20b5c037416191a20abc3f588c707022cb446f885d02ea08ba0acc6f10ab6056408f834f0c0205840c1c055090d056616b811f069e18040ac8b71020a298435281b3083e20ec3ca4177889a0464439415981b2121a0a5c361009e2984003809505062ba208fc11f0296056416b851500f10586522814082b3047c0ab414b84ca047e3ae811f13e204d61be8432823f16640da809d13e1038e11a8ac4818b16645e440b18b320d92050cad31726041204ec37d061d01e618888dc80370f441aa8415073e0fec2a18436800f001c202801a800f01e40038161072a2342044c597076d001e03c821901d2003c1e88089000e345414740818e6206b203cc405005601e427f818680f30f4407480890016226c03c83d101d20224005805b116901e619f83d101d2022400588d501020cfc1e880e90112002c015805b082605cc2728223013a31cc0d18333082a1a141b5869f00f2141c295409d87a203a4044800b031a085a040c3d101d20224005895a80f3248c4348903142a1a04199400b8056013c1c78092800f001c00580928037023442b808701020814007821901d205cc03c823f048208e444e88c70266028412f8bf504f62f6c68f8d1505ee02742448643052a052c34188b700362134492887105860a1c3c6401b8826006a050c08d0432003c102808710ae01e411f88c702662274074841302e603144138261067a2f6a03cc08d10ae237c074808d016100e603b8367007101de01c851501d20b5c03c853f060201dc07183650352069c1bd8597026a10d40b1842904b602842d685ef06920a0203bc0390a2a01e429f8177080a003c10c833f051a020403b8087002212241474079807203a41e8800100f2016c0278cff01122e1a03cc0390002270c27982670ec500e6202800f01d20f4420a8437138e01e419f861d049a08d4018803901f2047a03cc3d101d2105421b836506da01e467f8543000205641bd83a1030501e61e880e9082a10dc1b28177001e0fd41bd8221042201e41d043f5880a0f440748415086e271c289836d001e173c2d783f50a7e0e8402d82e105be0cb45a143f58602307c5c8436d81d20f4409a84150872063412683a1028909362788186842f10541fa421187a20b5c11b878e81ef092c07b824c817b157c4798062801f03a41b280bd09321014007836d091d02f6202800f06da03a405e815682c303a405e400f82c213d41088491092e1014007847301d5003e0b080e9080a084424883d1011203ac0ee800f0dd9058624880e9080a085c1e880890a9a08641b285f5080a05843948ac70de5084624880e906ca084424cc5990de22bcc04682d6842310142af8491092e03a410b841502ae020c046821116ba24040b08766892f101410b80e900b60ca412081568923124420289ef046a227c07c86ec892303a41b281b5091f166427686f1191a14e2244c0c5013a2642242c9d301360412104c38301110076104801c830b061400e421184220072061c0c3003907160e2801c8323064400e444988920072096c12d003902ae055801c87930f2400e447d95de00721f5c3eb00390f9e1f3801c88f72f1400e40e381c60072117c22f0039009e013801c85370a6c00e4479944a00720e1c1c30039049e093801c86470c8c00e41c7838e00720c3c18700390b06160801c87af0f5c00e4415882a00721eac3d5003909b6136801c85e30bc400e431386260072193c3270039096612c801c856b0ad400e43b7876e007223bc60b003911be5e5801c88db2af400e446b8d8a0072234c821003911963ff801c88c72d4400e445d9526007222dc637003910fe265801c887b2da400e443396d60072218cb61003910a6547801c881b19bc00e44078d2e0072202ca4f00390fee268801c87ef28ac00e43e58b8200721e8c4a300390ef6261801c8767117400e438988d600721c3c46900390e16231801c8707129400e437d891e00721bdc5ff00390de6253801c86cb133c00e4363899a00721aac4c900390d3e262801c8467124400e408991ba08cc044801d18660394188c8d106ee231a119c01d011201ec043834f15a61454267841504662da42cb853f151e150c0698310846708cc1a7c01d011230cc07281568343068c0d0808700b50d361be88de868b0bec184834388b6251a1a0c6b105990c5e6958316866f255c40b838712e90cc623e8706861f285c00e40bd817a007217fca4b00390bce445888d06f22242177cb7d0039)))) (q (q (ReplayFast.packedGroup 6 0x7540e582670511061e04f8c23018e097c23580ef006603c4279853f0a2e0fe407e88e103aa072c32387ea830b060c1c3806e83070e1c2358033071208d443c83fd07fe27b41be812307de123404f833118462a240634181878a05fe2cf801481470c2c17e80a282ef0b7c170832d168905b604a8025051d057e355816d02bd05be1bd8ca282db00cc2cf416981fa11e20afcad30d56168a0aec593024d04761198362823316444b7410f809e1a9435540238032022c01140198032008e05f833080331fac05f8707070e006415d805f004608f40b04023817e0e1c00c82bb00be041401188e102320c9c05f8707070e0f14318811c80bf041404c8149021e08cc2188296803305741028023003202fc1c38099086202a44704019817e008c38388e1070e006402f80bf0e0e04641c3811d8abe05da08cc4310151006600c87a902320474218871a80330414078858d02be227447282ed11be006435983c50082010c454415d840a041401188e1070e03c4226889d05da00641e289f480bf0414078889d05da00641e2804310dd008e1c380bf01e216140ae810502d20e2c1cb859f00be0c9c18282928033006437f863f0045017e2af8b13160a0c2c16e8cd503e624ec02f890e82d302fc19884950209058642e815f830222da0aec3870abe23cc3fa41578e0e04de1c480e917b904ae1cc8856818b013c01580c482470ef423541158f8624643a240cd8706033423280e48223134c356410d8a2a0b5a026c04d15c903764178377105903360ab807906c2028404e80cd0e0e001c03b80bc819b027406688dc81a3144416b40af87360d6a00ac015015e15040008452818b2b540c240af802a0f2c082804f077a0f34081809f004a004457d8033015e031c062870701d20664043819306e604546a4864b09a60c540f740c5820a040c01283cb009e05cc04a8631077a2ac40628bf50be61802062c23b03ba1ea417c88b6815f00cc31880150796041402783bd079a040c04f802500222ac40e2811108021ea40cc8a9702561a6c3838475089a12740bf82f9128900561de80d301be031408680dd078e122c00a812300de00cc383834f064608d406880fd018e09b40888137015202ba091c12302b308d45654123818a02a406e8033007e083a068c0330c6201bc19182610f110056019838901ca03440ef819d010e064c2a08d49002a07ec14f815e81a30e24072834f0066041c1668159046e1504068866902221b3406340dd869e0f0c08680c501a603641a780331802060c26980dd00120d6c08880c7007e041a088c3bd069e180458081b681bb0d3c142806701b210941df80dd01a600cc00883e107120dd4383816902220bdc017840312e205b40af4111846a00cc147410d81b20ef41a7810d0916043c1f983e1078d043659680c5069e00cc01f8b2d01a603640838a11005a0044063812b02460f0c23a82cd046e0a2a062c0df01a603641a7803301920044062810d02222cb408783c3059a0b5c0ac815d071204946b482ce82bb00cc59683bd021e0b3411b844108ea08b445d8b2b17ea08340ae415982b207520aec2cd05ae145c345865682b3161c10741118066036408680c9018a034c008834f0222044c191814b059a15040ee823d074d052e0c1836f0786047e1ec847482270d2c23a83d904f22d8a088c033021a03241de834f01d20e240cf835902222fd40898631059a0f0c60083370be60d72089c3bd041a1802088c111047a1502088c0330c6209443e6410d81fa09ec191828e8193002419c40c581b20374069834f0066266c00881130786031406482d7046e150428b8acb041e0434068858703a904365e781dd02d618045fa8cf881a326dc118840f0899032616683b505360e240b540c581fa09ec532832300dd00ce01980b9018a0324562811f0de216e403740c9817200cc08f80c90de216e2064c11f006602e4064875d030d032606482af118e27c41d98b0281930e240c989f100a6231c52b82ae8173047c2cc80b900f60ecc4f8806e80f7166405c806f00f600cc5818ac4817301ec019811f085a016405c84e3158902e608f834f006601642dc821500f610b42918a0d0b2a0dec05c81fd04a62c0c00881130786032411588e68173047c01980590b72085403d842d0a4628341bd8599138a05bc19b8807197a1f6a03dc5990066047c1a7800f0712064c0ca89f1059a1aa452c824b197a109c1e1810508e100ce08f81590b3216540b0814b0e0e00cc03d806f001e0e240ce8199017203443548a61048a08540ee8a5481a3067403786a904ba240400686da817313d452e855f01d635a4113832d14c20b6c0ee876480f7056408f814b0e0e003c01981610b320b3403d86a9014a066c1258cbd0db603e4060802d14520faa03dc00f0b320b34354837b033e01ec18085d1066e084c3ed407b801e166416686a906f6174419d833703e203e40f54033823e052c383838902b2003c1bd8599077a0d3c01986a9055a07f42288373042a35a4129807b020e041411280b904ea09cc0ae8247136208a203dc389033a0664043807b069203440e688f3021a1d8a068c32d08b100ce08f814b0e0e0e240ac800f02c216541bd8599059a06740cc808700f600cc20c88f305c209c416f85d1057201ec043807105c20b641388b7509fa149418c81e501a2) (q (ReplayFast.packedGroup 6 0x5c409e8a89007613cc5eb40a5811a02041818076811b020403b80db019a274c104810501e2001c0b98301047a1e2c2af88f313ee0f14046409d81e202360f3892b12fa289c40a4081817e0e240468007140a020403d408d817e02041c480e903062f74029408183260202044c2e905ce21da040c389011204ac0404089817e03a40038ad3046e063a040c0bf00de02fc074808110f9021e11b80d11861020e11b806e81031aa453188ab05d6239a03dc1e1021a014a03cc37d07120c3a03bc1c3019901c61ee811e80db11d406640638b2e11aa02dc0d908f100c60188059913e0e1c33040318062041404d80511422071406384091511015e0b9816a8097012c1c28023186a134c0f1824700ae080c0b5404b88ea10b459b82cc806f041c15181f1004600da01ac387061d00be2498100801b10f41bd8571182e049a005c15502a21d3a003c00700160a843918cd7001a1d140738006801b001c070800a800f001c3dd400b801602fc187800b0dda02fc01a800d025e0d9400381a5009205344d680cb0bea10f4104802f0b6615740a7804b0d6a2afc222404b932a1b0c2a5849f02cd012605f82090ccd00be00586ed038600d40068007017e10f4104848513a60d940d2802f135a04bc05380cb0bea053439180490d8e18cc0df854a80930cac314899703622f4c08b8416805f04bc01780c701aa0d24135400d801a002c4e980bf135a0824003855f11e606943b183db040e04e401bc61d036900d600580bf0139003600589d3017e08244d68537001a06d41e2859f113e0e0c1f2400d801602fc04681e88017002c006806306ca00d401b814506a2166407c89ed00b100de02d824100ed00d600683650016001c01b803500b6298426d84d30a36051c0198480806f0d945c980ef085100d6003800d036a02745ee400b800e002c01a80370d5227b41598ad7049100de01a800d006e0d4401580490016001c06680a500c60d6c18d8320806f00d402580371595012e025800d00c601b407c805880db00340584059819a098410f404b95a200d2024c03500160034031804b04ee08fc5458048809720c4417837f0fb1012601a800b04862b4412240358016001c00680cd014a018c01a80fb028a08fc02480dd10610126006806301f6001c06680a5064202c413d4035819a00d40da8a6109b6134c28d80490642065a024c48100f6168a01ac0cd15a62e4c2d886ec8017001c00680cd082a002c01a8049034611f4639802900960fc45698d69053a0b84479404b801a01e2024c0cd170e013c0248406806b05140da81a700b21a62005c007001a1eec03880351596002c0d3835102220fc2005c0cd0016012c127806d00ed01c606681a9005631ca006c063071200345ce810700b606640388b3314ce227417080810f4d01c6038806f00c600345ce8389020e016c0cc80830a7e14440388353010e16640934087820e066423082e1063a09f45a2408389de13b467f88f303ea25e2006c00d0dd901c6003806300e2013c08380a502e6055a038c00700e2018c041807b051d020e00386ab0d32168a038c0070712018c0b982cb020e02940ab406380c60e2404180bd011206740cc8071010e0d4c0bb88af113a0204479875b04362512044c0630712020c0e9808903c102f600380a50112020c0318173045e02f401281e0817b28a41f340898106001c0508699014a0302041c08300c6001c09b8053009e057a041c06f00c60e2459b407791a20d3446e406380c6009400380cd014a030417b83ea80c7018c0a283bb06a1018e00380cd014a033406083730d32134c54381b505ee00941f5400781d2020c066813f000e020c07480cd00c610144f68857140a2f9c59b835906ae27c4470800509a606bc169831b095e080410586da80c7018c04180b9000e101442b8a05166e03a41a8859f078a16c2031c43f000e020c07480cd00c60ed419040638106001c59b8a0510ae03a407a4007810603a400381b5033e03ea003c0e908c608640448083019a01dc2af80bd06ca01e40778361086a348c003844900c607e407c84ae817b0224074808308c6120c1e8843706c2001c05e408981d20272041c0bf0336020c0d4836706a20e8401a824c810702fc1b283c90106001c1b080890035067e1b0800683370ca405f8d1b0a6e00e4181419586f629220aec03302b9055e0ab80530d322e4c029838301820a3c019859307ae0f320c7c0e90f76064c205418d8ae2049a0bbc2e102ee2d1415b8b6e830f0e9403741858656062a0c1c8d1039e237a0c0c87b082105a60aa81510e99020604087368233163c08c40a387060f1a032c475009b0e1c02683890e0e019405140c986fa193c2b1848d006233ba051c389070e013404b87ea80cb019403086da809b0e241d9838708d600cc02680a10302027e0828103009e1832026c387009a15040c1806e809b060c1c3846b00660a3c0c1804d013e05a4166409f870e11ac091804d01de0f1a026c46b03060e1c01983890e0e061404f80a31a1e0c2c17e80fd004a013444e89371282245c42387c51271027e1d9838706fa11740c2844f08d603bc04f848b030600cc0fb8187000a0324012802f058e23840ea889d09de297c13185170af2072c1338268830f308c23580ef013e161401980f1018e061c44e8c1b07f20aa407e88e103ce) (ReplayFast.packedGroup 6 0x40148073069e043c00280a102be0052002c0010052007c0668033069e009c0878ab1085a00542cf8239000a02244734005801e03341d9802f000200a400f800508ce00cc0398027085a01f41a7814b0206031c08780150b3e0a340898099057e090411c8585040a03c441d88bd00562262017c0010052007c0028467001e03340388033069e011424683ad004e043c55880730252157c00a869b0262167a002c001005203341a78027008a034c1d7810f0799000601380cd001e00041198107020a026c05b805502960042000c001004e04141e280cd000a0bfc019817e800b04140008027078a0014066800f06fa0d3c23a88e9092610ac51e80ba8003009c08280cd00ce0d3c00780270142041402a80cd021a0f1450083b30a2a295c00f8001020e23a401788b70082089412a8143150a1a6a015c4e704c60ac432881d6804f00ac01382d70de2034400283cb007e00e2015c00500de00e40158051008e00ae0148038803f007c2a0802b007600a4026805181fa0fe2026c01f0a8200ec01480478b320014147403b805600e600281e08057033400f8541001e145404f8b25078a13b42d0834f00cd009e002806e803f033400f8039069e0144002800f00de0a0c04f401f80a60016066805b000a007c02380cd165a08d414d835b04ae239a002c005008e03345968159046a038c14d835b0c62134c26a8583139a035c1b9803a803f001402380cd165a08d414d835c800b011c4f680cd004e2cb4002802b0156215c062835b00a2007c1f18257040a239c44e885b05ca2362002c159008a0334002834f01720394082859f07de0f042464005819a05640dc80050099011e0ac816f019a011c02dc04d01c9011e02380cd01ca0ecc0ac80c51a4a00ea023c0cd01ca0ecc4f68159048e1aa41e7803a808b033400783d1024601b2020c3d70146003c066846b08ea0f4408e81890e0e00a4216842b11d230c442e83ed11ce178c08d4029807200a40318041001e11ac04783d702da013c02d4041801e23a401c802f008100a601c800f11d200bc0148041848222da014c0290072018c276853f0a2a057201cc00f0e0e010402380290b4a168c01c806306ca013c3558575078a10fc17881950abe03ac081834904de02cc18f404191ca00a42d2806306ca011402683a500de003c03180290082168a022c045008f018c014846b06ca061c2d2404586ca2ac401480630b4601cc07686ab084a10fc28d85a50886003c474802f00ba23cc62d8b7501fe1c8c0c587b480830f1404f4029801e018c014820500d60f4408e83650a82013438388e9005e01741a28040805311ac014800f0e0e018c1b288e9005e017423a83d1023a01062218721030a1f32014c8e906ca018c0148045008223a2022c07300fa003c017804501a2162c4a1402980c6003c474802f0a821dac08c834306ca01341d2800f00c6117c03583d1023a33a42a0806f1502156c023804f00522dbc1a38a9080c7022c007830911d200bc45b4047801e0c1a013c3fd17cd00960048025004d00be2fa846b00c6011c03682f50bea0bec6888293011614dc27c85a300ee00bc1398a3880ef022c29b807906460a4a031c0470e0e17d405d87b506f2047439187bb1a4a1d140a9849f07d20cac19a8ba10381011e02380630175011e17a82fb008e0e1403b4079836a03dc1a840478bea033417880cd008e018c2fa83d1023a1f0c39187b5054e1d12031c5f500c60b0407240638bea0d942fa83d100c617b415a81950bea0e1404382f505f61f04350811880c70e142fa82f505f60f442e4842b085e018c03c81310ace261203cc469163a16945788a7c80c729dc2fa8707010e0bcc0a88744808f0204383403b810211d401d804700de014415580810e0e2b14470845702d605a443e4047810201bc3dd8183008e00ac3af835b11d2102c26b8a13079500e62a38038800b27b42d180af0aea00143c0401f80c6303c003806d019a0134031807d158a001c03680cd009a018c46f850507fe0ff403e82050b0a0d6c4f684e1113a2174293801f03b21b04085406386c2001c036807900c601ba03cc3610796001c036836101fa11ac03c806f0b320a3a03cc00700da11ac066812306fa0fbc24680b9181e0f042cf4077811614dc1d88085052501ae02880cd012d0196102830b057901263da87230356189c3dd8995022900a602780290091014604080648093025400780928083164446f403b8bea11aa01cc4f5019d003e00380810072003c10481b5019a274c03c889f00ee0c0c1a8861d071a0a4431887a90076068408b83650bea0bd45bb87b28077020401c8209001e06d403c861d00ee036c19d4039810203344e98209020a003c1a881b501e601e41778485018e140c30e889f0895003e0408007026a020410480cd090a04144e9800f034200b401c8121024900e601c808104120334007807703422cac4e9802d020a001c2af88f3007627dc28a83c50102096410481730366027201cc081019a0f5420a8365000e2ec4237400f810208240668485020a01dc4e980071422036c0288049001e056c01c816316de0c0c11a82bb0abe081447980a9103e24544c18959126a21d402084eb00d50126040836507aa001c046804913fe1adc28a80a280930204052812f011a03344e98209020a28440038049058a))) (q (ReplayFast.packedGroup 5 0xe0c00580050466005c000800d001e1c1c1f28013069e1d140088049014e040c0658d310b3e153400c8bd50c66265c5e987228033046c309872480230004005800d0706001400980090466003c38383e50b2e1b241ca8107014e0122004c0170016000416083b70b2e0642002c00b07060d540008005001a004c1f2800f0e0e11b41b1839d020e029c315859900460714024400587060d5400f800b000211b400b83e50c560044004807f044a0d0400c8005112d007e1c1800101a60ebc6318104802300041c18355002200641c980028033005c0008105077e0e8a008c0010c560044005838306aa003c38383e50cea0064051859f07260da4083801f018e03ac094802103fe0bf4185806500e900861c183550002028c1c983e5001e00da00fcb750aae155418b40198706002c000862b00220d8c1aa801707ca165401181c518ae0d040458019018e0a3a00cc383001e0cb4246827f07be0c2427e4017801600041c183e50c5608d430e850306be13c427b859f002e0d541cc8023020a041c0e280d3078200440638aa71511005e005823500020e0c1f2835f073613c4006834f002e0d9c00d4017801608d4000838307ca0d7c1cd834f09e213dc2cf8017011619744f483c50f15005e000800b001a08d41c183e506be004c3a2823309e213dc559861d001e1c1c315801714361db43b4876702761c62005c00b00020e141608367076e11ec20a8b0d01be28c200bcb2314b61b22005c00f002605ac00787070026002c43e4015805200041c583910925004e00780010026199a001c003002a1faa009c08b002602b200ac0130002022c00780ac80270004045800f05f5000e4688001001e01740098015003e0e1c082810700060084166801700b2072400c804b006209ac5884021801e280c010823d0611008602e88ab0a1e010c00080f10d1a099c1924003800621f200fc00310fa0174000801f00420df43c58106804300040078020803f007c009402187ee11b40b5401f801e0c2200bc001070a015a009c00f0e0e000c43e805d020a041c50881608007000c00a817b116d000e02e8003043a227459e800100260e1c001821d113a017400f81750041004e001821d113a053c02e800f0055000e0a7805d001e000c009868d002e009c015c351165605e2013c05d00020e1c010c00f10ba0b4402f401f825a0002001c003002b003c383400382fa237402e810702ea234442e80a700020e1c1c2804301e201a430c89eb001e00b400a8023029215343dd8109083a106c00183ab08fd005600082bf05aa0b4444e885303b613ac2748973072e2552002c0210b3d0006066801f004e) (q (ReplayFast.packedGroup 4 0x17d400489cb001e000c372400180061f0400082330e46342c007400180021c8c0018455001d000600380350016000400780030542001c1528091009e1d7c187800500de03441e5400b801e0a843838007080a1eec21d80610fda0014006400787060d540078001002211b423b82a1000e116c206832f03020032003c00f0002000c23b82a1001a002c3af8a19000e020c05a4011801e00443dd82a10e0e0bfc00981bb0e95004e0de801280230c3c17f80110027000c30087450002003c1508a77088e0074061401188861eec00887bb0026054c24f8015135e171400180010f862a6c0a04015800619e433f89970c762fbc3e0830d1839004e00782a10e0d004600782a10e0e127c1e981531232294c31986350ac21844210836101460ea432f400f80021bb2006c00300f5002e15280248013000c05d40078002013c65a4005870600041f783ff0191000e00086ed000e1c1c00287c300121bf43dd84050f6a17ac0018061001500261c180050f86001c383823306c617d400487a718461ed421187bb08da1ed423b825080131abc0b287bb080a1ed2001c38500060d9c004400b82660b2446340098982006a002c37b190e001c1bd800d06ca0c4c473842b0319000e29b80070079000600580010bea00a41b28105002a000a000c8e90012) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21353 : (runProg 6 (evenMask 217) (s21353,get4 s21353 0) p21353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h16 h32 h40 h60 h62 h80 h88 h91 h96 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4541 u32 32) u60 60) u96 96) u124 124)
  have u81 := (R (R (R (R Z4542 u32 32) u60 60) u96 96) u124 124)
  have u33 := (R (R (R (R Z4543 u32 32) u60 60) u96 96) u124 124)
  have u97 := (R (R (R (R Z4544 u32 32) u60 60) u96 96) u124 124)
  have u27 := (R (R (R (R (R Z5660 u32 32) u60 60) u91 91) u96 96) u124 124)
  have u38 := (R (R (R (R (R Z5722 u32 32) u60 60) u96 96) u102 102) u124 124)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have good : Claims4 f s21353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6815,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z986 u81 81) u91 91),Z2178,(R (R (R Z3312 u96 96) u124 124) u126 126)⟩,⟨⟨Z181,(R (R Z7301 u16 16) u80 80),Z181,Z181⟩,(R Z1147 u88 88),(R u109 Z2313 109),Z3726⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z7490,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1453,Z2574,(R (R Z4955 u32 32) u96 96)⟩,⟨⟨Z579,(R (R Z7817 u40 40) u104 104),Z579,Z579⟩,Z1828,(R u103 Z2833 103),Z5490⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6932 u16 16) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1003,Z2211,Z3417⟩,⟨⟨(R u65 Z232 65),(R (R Z7405 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u24 Z1204 24),(R u45 Z2398 45),Z3800⟩,⟨⟨Z483,(R (R Z7597 u40 40) u104 104),Z483,Z483⟩,(R u29 Z1505 29),(R u113 Z2616 113),(R (R Z5144 u32 32) u96 96)⟩,⟨(R Z613 u80 80),(R Z1866 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z5574 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7078 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1035,Z2241,Z3491⟩,⟨⟨(R Z295 u102 102),(R (R Z7441 u16 16) u80 80),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1316,(R (R (R Z2461 u16 16) u40 40) u46 46),Z3879⟩,⟨⟨Z505,(R (R Z7707 u40 40) u104 104),Z505,Z505⟩,(R u29 Z1569 29),(R Z2679 u124 124),(R (R Z5262 u32 32) u96 96)⟩,⟨(R (R Z746 u13 13) u16 16),(R u103 Z2019 103),(R (R Z2995 u124 124) u126 126),(R (R (R (R Z5747 u32 32) u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨Z159,(R (R Z7197 u16 16) u80 80),Z159,Z159⟩,(R u24 Z1107 24),Z2272,Z3595⟩,⟨⟨Z340,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z340,Z340⟩,Z1357,Z2522,(R (R Z4815 u32 32) u96 96)⟩,⟨⟨Z547,(R (R Z7772 u40 40) u104 104),Z547,Z547⟩,Z1765,Z2787,(R (R Z5369 u32 32) u96 96)⟩,⟨Z923,(R Z2133 u97 97),Z3211,(R (R Z6764 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6840 u40 40) u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,Z991,Z2184,Z3318⟩,⟨⟨Z185,(R (R Z7345 u40 40) u104 104),Z185,Z185⟩,(R u24 Z1155 24),(R u109 Z2319 109),Z3735⟩,⟨⟨Z406,Z7498,Z406,Z406⟩,(R (R (R Z1464 u91 91) u96 96) u124 124),(R u49 Z2587 49),(R (R Z5018 u60 60) u124 124)⟩,⟨(R Z588 u16 16),Z1838,(R u24 Z2847 24),(R (R Z5503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6941 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u24 Z1007 24),Z2220,Z3452⟩,⟨⟨Z261,(R (R Z7414 u16 16) u80 80),Z261,Z261⟩,(R u24 Z1211 24),(R u109 Z2412 109),Z3830⟩,⟨⟨Z491,(R (R Z7608 u40 40) u104 104),Z491,Z491⟩,(R u62 (R u29 Z1509 29) 62),Z2651,(R (R Z5175 u60 60) u124 124)⟩,⟨(R Z617 u80 80),Z1871,(R u113 Z2921 113),(R (R Z5647 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7129 u40 40) u104 104),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1039,Z2246,Z3500⟩,⟨⟨(R Z299 u102 102),(R (R Z7446 u16 16) u80 80),(R Z299 u102 102),(R Z299 u102 102)⟩,Z1330,(R (R Z2483 u80 80) u104 104),Z3883⟩,⟨⟨Z509,Z7720,Z509,Z509⟩,(R (R Z1604 u91 91) u96 96),(R u113 Z2714 113),(R (R Z5274 u60 60) u124 124)⟩,⟨Z767,(R (R u103 Z2025 103) u104 104),Z3037,(R (R Z5787 u60 60) u124 124)⟩⟩,⟨⟨⟨Z164,Z7218,Z164,Z164⟩,Z1120,Z2279,Z3639⟩,⟨⟨(R u103 Z344 103),(R (R (R (R Z7467 u16 16) u40 40) u80 80) u104 104),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u27 Z1370 27),(R u49 Z2531 49),(R (R Z4852 u32 32) u96 96)⟩,⟨⟨Z560,(R (R Z7798 u40 40) u104 104),Z560,Z560⟩,(R u103 Z1797 103),(R u103 Z2816 103),(R (R Z5405 u60 60) u124 124)⟩,⟨Z929,Z2152,Z3242,(R (R Z6782 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z6858 u40 40) u104 104),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u24 Z995 24),Z2188,Z3333⟩,⟨⟨Z189,(R (R Z7371 u40 40) u104 104),Z189,Z189⟩,Z1193,(R u109 Z2359 109),Z3759⟩,⟨⟨(R u65 Z446 65),Z7546,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2602 113),(R (R Z5062 u32 32) u96 96)⟩,⟨Z599,Z1852,(R u24 Z2858 24),(R (R Z5535 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7009 u40 40) u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1018,Z2229,Z3460⟩,⟨⟨Z275,(R (R Z7419 u16 16) u80 80),Z275,Z275⟩,(R u24 Z1224 24),(R u109 (R u103 Z2422 103) 109),Z3866⟩,⟨⟨Z497,Z7614,Z497,Z497⟩,(R u93 Z1534 93),Z2666,(R (R Z5205 u60 60) u124 124)⟩,⟨(R (R Z696 u13 13) u46 46),(R u109 Z1917 109),(R Z2942 u125 125),(R (R Z5733 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7148 u40 40) u104 104),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1070 93),Z2253,Z3546⟩,⟨⟨Z329,(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),Z329,Z329⟩,Z1347,(R (R Z2487 u80 80) u104 104),(R (R Z4757 u32 32) u96 96)⟩,⟨⟨(R u27 Z518 27),(R (R Z7743 u40 40) u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1752,(R u62 Z2749 62),(R (R Z5311 u60 60) u124 124)⟩,⟨(R (R Z774 u77 77) u80 80),(R u103 Z2029 103),(R (R Z3048 u91 91) u124 124),(R (R Z5857 u60 60) u124 124)⟩⟩,⟨⟨⟨Z172,(R (R Z7265 u40 40) u104 104),Z172,Z172⟩,Z1139,(R Z2289 u124 124),Z3675⟩,⟨⟨Z353,(R (R Z7471 u16 16) u80 80),Z353,Z353⟩,(R u27 Z1384 27),(R u113 Z2551 113),(R (R Z4865 u60 60) u124 124)⟩,⟨⟨(R Z564 u91 91),(R (R Z7804 u40 40) u104 104),(R Z564 u91 91),(R Z564 u91 91)⟩,(R u103 Z1809 103),(R u103 Z2821 103),Z5424⟩,⟨(R Z934 u81 81),Z2165,(R Z3261 u125 125),(R (R Z6788 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6862 u40 40) u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,Z999,Z2199,Z3352⟩,⟨⟨Z193,(R (R Z7400 u16 16) u80 80),Z193,Z193⟩,(R Z1197 u88 88),(R u45 Z2385 45),Z3763⟩,⟨⟨Z471,Z7582,Z471,Z471⟩,(R u93 Z1489 93),(R u113 Z2612 113),(R (R Z5085 u60 60) u124 124)⟩,⟨Z606,Z1859,Z2877,(R (R Z5541 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,(R (R Z7015 u40 40) u104 104),Z87,Z87⟩,Z1025,Z2237,Z3465⟩,⟨⟨Z285,(R (R Z7437 u16 16) u80 80),Z285,Z285⟩,(R u93 Z1287 93),(R (R Z2456 u40 40) u46 46),Z3875⟩,⟨⟨Z501,(R (R Z7697 u40 40) u104 104),Z501,Z501⟩,(R u29 (R u27 Z1565 27) 29),(R Z2675 u124 124),(R (R Z5232 u60 60) u124 124)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R u38 Z1949 38) u46 46),Z2982,(R (R Z5738 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7192 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1083 93),(R Z2265 u60 60),Z3575⟩,⟨⟨(R u103 Z333 103),(R (R Z7458 u16 16) u80 80),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1353,(R u113 Z2511 113),(R (R Z4788 u32 32) u96 96)⟩,⟨⟨Z539,Z7760,Z539,Z539⟩,(R (R Z1760 u97 97) u102 102),(R (R Z2781 u102 102) u126 126),(R (R Z5329 u32 32) u96 96)⟩,⟨(R Z906 u17 17),(R u109 Z2116 109),(R u62 (R (R Z3179 u46 46) u61 61) 62),(R (R Z6723 u40 40) u104 104)⟩⟩,⟨⟨⟨Z176,(R (R Z7296 u16 16) u80 80),Z176,Z176⟩,(R Z1143 u88 88),(R Z2294 u124 124),Z3718⟩,⟨⟨(R u24 Z365 24),(R (R Z7480 u16 16) u80 80),(R u24 Z365 24),(R u24 Z365 24)⟩,(R u27 Z1416 27),(R u113 Z2555 113),(R (R Z4898 u60 60) u124 124)⟩,⟨⟨Z569,(R (R Z7809 u40 40) u104 104),Z569,Z569⟩,Z1821,(R u103 Z2829 103),(R (R Z5460 u32 32) u96 96)⟩,⟨Z969,Z2174,(R u62 Z3267 62),Z6799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6817,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R (R Z988 u81 81) u91 91),Z2179,(R (R (R Z3313 u96 96) u124 124) u126 126)⟩,⟨⟨Z182,(R (R Z7302 u16 16) u80 80),Z182,Z182⟩,Z1148,(R u109 Z2314 109),Z3729⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z7492,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,(R (R (R Z1461 u91 91) u96 96) u124 124),(R u49 Z2576 49),(R (R Z4968 u32 32) u96 96)⟩,⟨⟨Z580,Z7824,Z580,Z580⟩,Z1832,Z2835,(R (R Z5491 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6935 u16 16) u80 80),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1004,Z2212,Z3433⟩,⟨⟨(R u65 Z233 65),(R (R Z7406 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u24 Z1205 24),(R u109 Z2409 109),Z3818⟩,⟨⟨Z486,Z7599,Z486,Z486⟩,(R u29 Z1506 29),(R u113 Z2617 113),(R (R (R (R Z5145 u32 32) u60 60) u96 96) u124 124)⟩,⟨(R Z614 u80 80),(R Z1867 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z5585 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7099 u40 40) u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1036 u88 88),Z2242,Z3493⟩,⟨⟨(R Z296 u102 102),(R (R Z7443 u16 16) u80 80),(R Z296 u102 102),(R Z296 u102 102)⟩,Z1321,Z2467,Z3880⟩,⟨⟨Z506,(R (R Z7708 u40 40) u104 104),Z506,Z506⟩,(R u93 Z1593 93),(R Z2680 u124 124),(R (R Z5264 u32 32) u96 96)⟩,⟨(R (R Z747 u13 13) u16 16),(R u103 Z2021 103),(R (R Z2998 u124 124) u126 126),(R (R (R (R Z5751 u32 32) u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨Z160,(R (R Z7198 u16 16) u80 80),Z160,Z160⟩,(R u24 Z1108 24),Z2273,Z3613⟩,⟨⟨(R u103 Z341 103),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1358,(R u49 Z2525 49),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨Z551,(R (R Z7773 u40 40) u104 104),Z551,Z551⟩,(R (R Z1788 u33 33) u39 39),(R Z2808 u39 39),(R (R (R (R Z5370 u32 32) u60 60) u96 96) u124 124)⟩,⟨Z924,Z2136,Z3216,(R (R Z6771 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6848 u40 40) u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,Z992,Z2185,Z3319⟩,⟨⟨Z186,(R (R Z7354 u40 40) u104 104),Z186,Z186⟩,(R u24 Z1158 24),(R u109 Z2322 109),Z3738⟩,⟨⟨(R u1 Z408 1),Z7516,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1465 u96 96) u124 124),(R u49 Z2588 49),(R (R Z5039 u60 60) u124 124)⟩,⟨(R Z591 u16 16),Z1846,(R u24 Z2849 24),(R (R Z5510 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6963 u40 40) u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u24 Z1008 24),Z2223,Z3455⟩,⟨⟨(R u38 Z262 38),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R u38 Z262 38),(R u38 Z262 38)⟩,(R u24 Z1213 24),(R u109 (R u103 Z2419 103) 109),Z3847⟩,⟨⟨Z492,(R (R Z7609 u40 40) u104 104),Z492,Z492⟩,(R u62 (R u29 Z1510 29) 62),(R Z2652 u60 60),(R (R Z5180 u60 60) u124 124)⟩,⟨(R (R (R Z693 u13 13) u16 16) u46 46),(R u45 (R u38 Z1880 38) 45),(R u113 Z2927 113),(R (R Z5711 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7137 u40 40) u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1040 u88 88),Z2247,Z3506⟩,⟨⟨Z300,(R (R Z7447 u16 16) u80 80),Z300,Z300⟩,Z1335,(R Z2484 u80 80),Z3885⟩,⟨⟨Z510,(R (R Z7733 u40 40) u104 104),Z510,Z510⟩,(R u38 Z1723 38),(R Z2731 u125 125),(R (R Z5295 u60 60) u124 124)⟩,⟨(R (R Z771 u77 77) u80 80),(R (R u103 Z2026 103) u104 104),Z3042,(R (R Z5840 u60 60) u124 124)⟩⟩,⟨⟨⟨Z165,(R (R Z7240 u40 40) u104 104),Z165,Z165⟩,Z1127,Z2281,Z3642⟩,⟨⟨(R u103 Z345 103),(R (R Z7468 u16 16) u80 80),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u27 Z1380 27),(R u49 Z2532 49),(R (R Z4855 u32 32) u96 96)⟩,⟨⟨(R Z561 u91 91),(R (R Z7799 u40 40) u104 104),(R Z561 u91 91),(R Z561 u91 91)⟩,(R u103 Z1798 103),Z2817,(R (R Z5412 u60 60) u124 124)⟩,⟨(R Z930 u81 81),Z2156,Z3244,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6859 u40 40) u104 104),Z35,Z35⟩,(R u24 Z996 24),Z2189,Z3337⟩,⟨⟨Z190,(R (R Z7372 u40 40) u104 104),Z190,Z190⟩,Z1194,(R u109 Z2362 109),Z3760⟩,⟨⟨(R u65 Z447 65),Z7554,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1484 93),(R u113 Z2603 113),(R (R Z5070 u60 60) u124 124)⟩,⟨Z600,Z1853,Z2867,(R (R Z5536 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7010 u40 40) u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1019,Z2230,Z3462⟩,⟨⟨Z276,(R (R Z7434 u16 16) u80 80),Z276,Z276⟩,(R (R u24 Z1227 24) u32 32),(R u109 (R u103 Z2423 103) 109),Z3868⟩,⟨⟨Z498,Z7620,Z498,Z498⟩,(R (R Z1552 u96 96) u126 126),Z2667,(R (R Z5211 u32 32) u96 96)⟩,⟨(R (R Z718 u77 77) u80 80),(R u38 Z1943 38),Z2946,(R (R Z5734 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7151 u40 40) u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1076 93),Z2255,Z3547⟩,⟨⟨(R u103 Z330 103),(R (R Z7454 u16 16) u80 80),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1348,(R u113 Z2506 113),(R (R Z4765 u60 60) u124 124)⟩,⟨⟨Z519,(R (R Z7744 u40 40) u104 104),Z519,Z519⟩,Z1753,(R u62 (R u38 Z2754 38) 62),Z5313⟩,⟨(R Z776 u77 77),(R u45 Z2084 45),(R (R Z3049 u91 91) u124 124),(R (R Z5863 u60 60) u124 124)⟩⟩,⟨⟨⟨Z173,(R (R Z7269 u40 40) u104 104),Z173,Z173⟩,Z1140,(R Z2291 u124 124),Z3677⟩,⟨⟨Z354,(R (R Z7473 u16 16) u80 80),Z354,Z354⟩,(R u27 Z1385 27),(R u113 Z2552 113),(R (R Z4886 u60 60) u124 124)⟩,⟨⟨Z565,(R (R Z7805 u40 40) u104 104),Z565,Z565⟩,(R Z1815 u97 97),Z2822,(R (R Z5428 u60 60) u124 124)⟩,⟨(R u27 Z941 27),Z2166,(R Z3263 u125 125),(R (R Z6789 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6863,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u24 Z1000 24),Z2204,Z3357⟩,⟨⟨(R u65 Z221 65),(R (R Z7402 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1198 u88 88),(R u45 Z2386 45),Z3764⟩,⟨⟨Z472,Z7585,Z472,Z472⟩,(R u93 Z1490 93),(R u113 Z2613 113),(R (R Z5091 u32 32) u96 96)⟩,⟨Z607,Z1860,(R Z2887 u104 104),(R (R Z5548 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z7069 u16 16) u80 80),Z88,Z88⟩,Z1029,Z2238,Z3467⟩,⟨⟨Z287,(R (R Z7438 u16 16) u80 80),Z287,Z287⟩,(R u93 Z1299 93),(R (R (R Z2457 u16 16) u40 40) u46 46),Z3876⟩,⟨⟨Z502,Z7702,Z502,Z502⟩,(R u29 (R u27 Z1566 27) 29),(R Z2676 u124 124),(R (R Z5244 u60 60) u124 124)⟩,⟨(R Z722 u77 77),(R (R (R u38 Z1950 38) u40 40) u46 46),Z2992,(R (R (R (R Z5740 u32 32) u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7193 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1088 93),(R Z2267 u60 60),Z3585⟩,⟨⟨Z334,(R (R Z7459 u16 16) u80 80),Z334,Z334⟩,Z1354,(R u113 Z2512 113),(R (R Z4796 u60 60) u124 124)⟩,⟨⟨Z542,(R (R Z7769 u40 40) u104 104),Z542,Z542⟩,(R (R Z1761 u97 97) u102 102),(R (R Z2784 u102 102) u126 126),(R (R Z5349 u60 60) u124 124)⟩,⟨(R Z907 u17 17),(R u109 Z2121 109),(R u62 (R (R Z3181 u46 46) u61 61) 62),Z6735⟩⟩,⟨⟨⟨Z178,(R (R Z7298 u16 16) u80 80),Z178,Z178⟩,(R Z1144 u88 88),(R u45 Z2302 45),Z3719⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z7481 u16 16) u80 80),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R u27 Z1421 27),(R u113 Z2556 113),(R (R Z4902 u60 60) u124 124)⟩,⟨⟨Z573,(R (R Z7811 u40 40) u104 104),Z573,Z573⟩,Z1822,(R u103 Z2830 103),(R (R (R (R Z5461 u32 32) u60 60) u96 96) u124 124)⟩,⟨(R (R Z983 u81 81) u91 91),Z2175,Z3272,Z6803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6831 u40 40) u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,Z989,Z2180,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z183,(R (R Z7303 u16 16) u80 80),Z183,Z183⟩,(R u24 Z1152 24),(R u109 Z2315 109),Z3730⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z7494,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,(R (R (R Z1462 u91 91) u96 96) u124 124),(R u49 Z2578 49),(R (R Z5007 u32 32) u96 96)⟩,⟨Z581,Z1833,Z2840,Z5493⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1005,Z2217,Z3434⟩,⟨⟨(R Z244 u77 77),(R (R Z7410 u16 16) u80 80),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u24 Z1207 24),(R u109 (R u103 Z2410 103) 109),Z3821⟩,⟨⟨Z488,(R (R Z7605 u40 40) u104 104),Z488,Z488⟩,(R u62 (R u29 Z1507 29) 62),Z2626,(R (R Z5147 u32 32) u96 96)⟩,⟨Z615,(R Z1869 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z5602 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7101,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1037 u88 88),Z2243,Z3495⟩,⟨⟨(R Z297 u102 102),(R (R Z7444 u16 16) u80 80),(R Z297 u102 102),(R Z297 u102 102)⟩,Z1322,Z2473,Z3881⟩,⟨⟨Z507,(R (R Z7709 u40 40) u104 104),Z507,Z507⟩,(R u93 Z1594 93),(R u49 Z2682 49),(R (R (R (R Z5265 u32 32) u60 60) u96 96) u124 124)⟩,⟨(R (R Z748 u13 13) u16 16),(R u103 Z2022 103),Z2999,(R (R Z5776 u60 60) u124 124)⟩⟩,⟨⟨⟨Z161,(R (R Z7199 u16 16) u80 80),Z161,Z161⟩,(R u24 Z1111 24),Z2275,Z3620⟩,⟨⟨(R u103 Z342 103),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1359,(R u49 Z2526 49),(R (R Z4835 u60 60) u124 124)⟩,⟨⟨Z556,(R (R Z7774 u40 40) u104 104),Z556,Z556⟩,(R (R Z1791 u33 33) u39 39),(R Z2810 u39 39),(R (R Z5379 u60 60) u124 124)⟩,⟨Z926,Z2150,(R Z3234 u61 61),(R (R Z6779 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6856 u40 40) u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,Z993,Z2186,Z3320⟩,⟨⟨Z187,(R (R Z7362 u40 40) u104 104),Z187,Z187⟩,Z1167,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3756⟩,⟨⟨(R u65 Z434 65),Z7517,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1468 29),(R u49 Z2590 49),(R (R Z5044 u60 60) u124 124)⟩,⟨Z593,Z1847,(R u24 Z2853 24),Z5514⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6993 u40 40) u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1009,Z2224,Z3456⟩,⟨⟨(R u38 Z263 38),(R (R Z7416 u16 16) u80 80),(R u38 Z263 38),(R u38 Z263 38)⟩,(R u24 Z1217 24),(R u109 Z2420 109),Z3854⟩,⟨⟨Z495,(R (R Z7611 u40 40) u104 104),Z495,Z495⟩,(R u93 Z1531 93),Z2660,(R (R Z5191 u60 60) u124 124)⟩,⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R u109 (R u103 Z1911 103) 109),(R u113 Z2933 113),(R (R (R (R Z5714 u32 32) u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7145 u40 40) u104 104),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1041 u88 88),Z2249,Z3531⟩,⟨⟨Z308,(R (R Z7448 u16 16) u80 80),Z308,Z308⟩,Z1343,(R (R Z2485 u80 80) u104 104),(R (R Z4740 u32 32) u96 96)⟩,⟨⟨Z511,(R (R Z7741 u40 40) u104 104),Z511,Z511⟩,(R u38 Z1725 38),Z2734,Z5299⟩,⟨(R (R Z772 u77 77) u80 80),(R (R u103 Z2027 103) u104 104),(R Z3046 u124 124),(R (R Z5847 u60 60) u124 124)⟩⟩,⟨⟨⟨Z166,(R (R Z7249 u40 40) u104 104),Z166,Z166⟩,Z1128,Z2283,Z3645⟩,⟨⟨(R u103 Z346 103),(R (R Z7469 u16 16) u80 80),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u27 Z1382 27),(R u113 Z2549 113),(R (R (R (R Z4856 u32 32) u60 60) u96 96) u124 124)⟩,⟨⟨(R Z562 u91 91),(R (R Z7800 u40 40) u104 104),(R Z562 u91 91),(R Z562 u91 91)⟩,Z1800,(R u103 Z2819 103),(R (R Z5416 u60 60) u124 124)⟩,⟨(R Z932 u81 81),(R Z2159 u46 46),(R Z3258 u125 125),(R (R Z6786 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6860 u40 40) u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,Z997,Z2197,Z3339⟩,⟨⟨Z191,(R (R Z7374 u40 40) u104 104),Z191,Z191⟩,(R Z1195 u88 88),(R (R Z2381 u102 102) u126 126),Z3761⟩,⟨⟨(R Z455 u77 77),Z7558,(R Z455 u77 77),(R Z455 u77 77)⟩,(R u93 Z1485 93),(R u113 Z2604 113),Z5073⟩,⟨Z601,Z1854,Z2868,(R (R Z5538 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7011 u40 40) u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,Z2235,Z3463⟩,⟨⟨Z281,(R (R Z7435 u16 16) u80 80),Z281,Z281⟩,(R u29 (R u27 Z1255 27) 29),(R u109 Z2424 109),Z3873⟩,⟨⟨Z499,Z7624,Z499,Z499⟩,Z1553,Z2670,(R (R Z5219 u60 60) u124 124)⟩,⟨(R (R Z719 u77 77) u80 80),(R (R (R u38 Z1945 38) u40 40) u46 46),(R u62 Z2965 62),(R (R (R (R Z5735 u32 32) u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7173 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1077 93),Z2257,Z3566⟩,⟨⟨Z331,(R (R Z7455 u16 16) u80 80),Z331,Z331⟩,Z1349,(R u113 Z2507 113),(R (R Z4773 u32 32) u96 96)⟩,⟨⟨(R u27 Z522 27),(R (R Z7745 u40 40) u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1758,Z2764,(R (R Z5316 u32 32) u96 96)⟩,⟨Z894,(R u109 Z2110 109),(R (R Z3050 u91 91) u124 124),(R (R Z5867 u60 60) u124 124)⟩⟩,⟨⟨⟨Z174,Z7284,Z174,Z174⟩,Z1141,(R Z2292 u124 124),Z3710⟩,⟨⟨(R u24 Z356 24),(R (R Z7476 u16 16) u80 80),(R u24 Z356 24),(R u24 Z356 24)⟩,Z1413,(R u113 Z2553 113),(R (R Z4891 u60 60) u124 124)⟩,⟨⟨Z567,(R (R Z7806 u40 40) u104 104),Z567,Z567⟩,Z1818,(R u103 Z2823 103),(R (R Z5457 u32 32) u96 96)⟩,⟨(R Z959 u17 17),Z2170,Z3264,(R (R Z6790 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6871,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u24 Z1001 24),Z2207,Z3359⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1199 u88 88),(R u45 Z2394 45),Z3794⟩,⟨⟨Z475,Z7587,Z475,Z475⟩,(R u93 Z1493 93),(R u113 Z2614 113),(R (R Z5099 u60 60) u124 124)⟩,⟨Z611,Z1864,(R Z2888 u88 88),(R (R Z5569 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7071 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1030,Z2239,Z3488⟩,⟨⟨Z290,(R (R Z7439 u16 16) u80 80),Z290,Z290⟩,(R (R Z1304 u81 81) u91 91),(R (R Z2458 u16 16) u46 46),Z3877⟩,⟨⟨Z503,(R (R Z7705 u40 40) u104 104),Z503,Z503⟩,(R u29 Z1567 29),Z2677,(R (R Z5258 u32 32) u96 96)⟩,⟨Z724,(R u103 Z2015 103),(R (R Z2993 u124 124) u126 126),(R (R Z5742 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),Z141,Z141⟩,(R Z1091 u81 81),Z2269,Z3589⟩,⟨⟨(R u103 Z335 103),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1355,(R u113 Z2515 113),(R (R Z4802 u32 32) u96 96)⟩,⟨⟨Z543,(R (R Z7770 u40 40) u104 104),Z543,Z543⟩,(R Z1762 u97 97),(R (R Z2785 u102 102) u126 126),(R (R Z5363 u32 32) u96 96)⟩,⟨Z920,(R u109 Z2122 109),(R u62 (R (R Z3182 u46 46) u61 61) 62),Z6742⟩⟩,⟨⟨⟨Z179,(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),Z179,Z179⟩,(R Z1145 u88 88),(R u45 Z2303 45),Z3722⟩,⟨⟨Z380,(R (R Z7482 u16 16) u80 80),Z380,Z380⟩,Z1427,(R u113 Z2557 113),(R (R Z4941 u32 32) u96 96)⟩,⟨⟨Z574,(R (R Z7812 u40 40) u104 104),Z574,Z574⟩,Z1826,Z2831,(R (R Z5463 u32 32) u96 96)⟩,⟨(R (R Z984 u81 81) u91 91),Z2176,(R u62 Z3278 62),(R (R Z6810 u40 40) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6838,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u24 Z990 24),Z2183,(R (R (R Z3316 u96 96) u124 124) u126 126)⟩,⟨⟨Z184,(R (R Z7305 u16 16) u80 80),Z184,Z184⟩,(R u24 Z1154 24),(R u109 Z2318 109),Z3733⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z7495,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,(R (R Z1463 u91 91) u124 124),(R u49 Z2579 49),(R (R (R (R Z5009 u32 32) u60 60) u96 96) u124 124)⟩,⟨Z585,Z1834,(R u24 Z2844 24),(R (R Z5496 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6939 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u24 Z1006 24),Z2219,Z3451⟩,⟨⟨Z247,(R (R Z7412 u16 16) u80 80),Z247,Z247⟩,(R u24 Z1208 24),(R u109 Z2411 109),Z3823⟩,⟨⟨Z489,(R (R Z7607 u40 40) u104 104),Z489,Z489⟩,(R u29 Z1508 29),(R Z2650 u60 60),Z5174⟩,⟨(R Z616 u80 80),(R Z1870 u104 104),(R u49 Z2895 49),(R (R (R (R Z5605 u32 32) u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7120 u40 40) u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1038 u88 88),Z2244,Z3498⟩,⟨⟨(R Z298 u102 102),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R Z298 u102 102),(R Z298 u102 102)⟩,Z1327,(R Z2482 u104 104),Z3882⟩,⟨⟨Z508,(R (R Z7711 u40 40) u104 104),Z508,Z508⟩,(R u93 Z1595 93),(R u113 Z2708 113),(R (R Z5267 u32 32) u96 96)⟩,⟨(R Z750 u13 13),(R (R u103 Z2024 103) u104 104),(R u27 Z3018 27),(R (R Z5783 u60 60) u124 124)⟩⟩,⟨⟨⟨Z162,(R (R Z7201 u16 16) u80 80),Z162,Z162⟩,Z1114,Z2277,Z3633⟩,⟨⟨Z343,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),Z343,Z343⟩,(R u27 Z1369 27),(R u49 Z2529 49),(R (R Z4849 u32 32) u96 96)⟩,⟨⟨(R Z559 u91 91),(R (R Z7797 u40 40) u104 104),(R Z559 u91 91),(R Z559 u91 91)⟩,(R u103 Z1796 103),Z2815,(R (R Z5400 u60 60) u124 124)⟩,⟨Z927,Z2151,(R Z3235 u61 61),(R (R Z6780 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6857 u40 40) u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u24 Z994 24),Z2187,Z3331⟩,⟨⟨Z188,(R (R Z7370 u40 40) u104 104),Z188,Z188⟩,Z1186,(R u109 Z2356 109),Z3758⟩,⟨⟨(R u65 Z441 65),Z7519,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u29 Z1473 29),(R u49 Z2591 49),(R (R Z5055 u60 60) u124 124)⟩,⟨Z594,Z1848,(R u24 Z2855 24),(R (R Z5532 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7001 u40 40) u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1017,Z2225,Z3458⟩,⟨⟨(R u38 Z267 38),(R (R Z7417 u16 16) u80 80),(R u38 Z267 38),(R u38 Z267 38)⟩,(R u24 Z1220 24),(R u109 Z2421 109),Z3861⟩,⟨⟨Z496,Z7612,Z496,Z496⟩,(R u93 Z1532 93),Z2661,(R (R Z5197 u32 32) u96 96)⟩,⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R u109 (R u103 Z1912 103) 109),(R u113 Z2934 113),(R (R Z5732 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7146 u40 40) u104 104),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1044 29),Z2251,Z3545⟩,⟨⟨Z328,(R (R Z7450 u16 16) u80 80),Z328,Z328⟩,Z1344,(R (R Z2486 u80 80) u104 104),(R (R Z4748 u60 60) u124 124)⟩,⟨⟨Z512,(R (R Z7742 u40 40) u104 104),Z512,Z512⟩,(R Z1736 u33 33),(R u62 (R u38 Z2748 38) 62),(R (R Z5300 u60 60) u124 124)⟩,⟨(R (R Z773 u77 77) u80 80),(R (R u103 Z2028 103) u104 104),(R (R Z3047 u91 91) u124 124),(R (R Z5854 u60 60) u124 124)⟩⟩,⟨⟨⟨Z167,(R (R Z7257 u40 40) u104 104),Z167,Z167⟩,Z1131,Z2286,Z3651⟩,⟨⟨Z347,(R (R Z7470 u16 16) u80 80),Z347,Z347⟩,(R u27 Z1383 27),(R u113 Z2550 113),(R (R Z4858 u32 32) u96 96)⟩,⟨⟨(R Z563 u91 91),(R (R Z7803 u40 40) u104 104),(R Z563 u91 91),(R Z563 u91 91)⟩,(R u103 Z1808 103),Z2820,(R (R Z5420 u32 32) u96 96)⟩,⟨(R Z933 u81 81),Z2164,(R Z3260 u125 125),(R (R Z6787 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6861 u40 40) u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,Z998,Z2198,Z3351⟩,⟨⟨Z192,(R (R Z7398 u16 16) u80 80),Z192,Z192⟩,(R Z1196 u88 88),(R u45 Z2383 45),Z3762⟩,⟨⟨Z459,(R (R Z7580 u40 40) u104 104),Z459,Z459⟩,(R u93 Z1486 93),(R u113 Z2605 113),(R (R Z5077 u32 32) u96 96)⟩,⟨Z605,Z1858,Z2871,(R (R (R (R Z5539 u32 32) u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7013 u40 40) u104 104),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1024,Z2236,Z3464⟩,⟨⟨Z284,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z284,Z284⟩,(R u93 Z1286 93),Z2435,Z3874⟩,⟨⟨Z500,(R (R Z7689 u40 40) u104 104),Z500,Z500⟩,(R u29 (R u27 Z1564 27) 29),Z2673,(R (R Z5224 u32 32) u96 96)⟩,⟨(R (R Z720 u77 77) u80 80),(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z2970 u60 60),(R (R Z5737 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7191 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1082 93),Z2260,Z3572⟩,⟨⟨Z332,(R (R Z7456 u16 16) u80 80),Z332,Z332⟩,Z1352,(R u113 Z2508 113),Z4785⟩,⟨⟨(R u27 Z531 27),(R (R Z7746 u40 40) u104 104),(R u27 Z531 27),(R u27 Z531 27)⟩,(R (R Z1759 u97 97) u102 102),Z2773,Z5323⟩,⟨(R Z905 u17 17),(R u109 Z2115 109),(R u62 Z3169 62),(R (R Z5870 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R Z7294 u16 16) u80 80),Z175,Z175⟩,(R Z1142 u88 88),(R Z2293 u124 124),Z3716⟩,⟨⟨(R u24 Z359 24),(R (R Z7478 u16 16) u80 80),(R u24 Z359 24),(R u24 Z359 24)⟩,(R u27 Z1415 27),(R u113 Z2554 113),(R (R Z4895 u60 60) u124 124)⟩,⟨⟨Z568,(R (R Z7808 u40 40) u104 104),Z568,Z568⟩,Z1820,(R u103 Z2827 103),(R (R Z5458 u32 32) u96 96)⟩,⟨Z968,Z2171,(R u62 Z3266 62),(R (R Z6792 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6875,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u24 Z1002 24),Z2209,Z3395⟩,⟨⟨(R u65 Z227 65),(R (R Z7404 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u24 Z1202 24),(R u45 Z2395 45),Z3799⟩,⟨⟨Z478,(R (R Z7589 u40 40) u104 104),Z478,Z478⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2615 113),(R (R Z5104 u32 32) u96 96)⟩,⟨(R Z612 u80 80),(R Z1865 u104 104),(R (R Z2889 u88 88) u104 104),Z5571⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1031,Z2240,Z3489⟩,⟨⟨Z294,(R (R Z7440 u16 16) u80 80),Z294,Z294⟩,Z1307,(R (R (R Z2459 u16 16) u40 40) u46 46),Z3878⟩,⟨⟨Z504,(R (R Z7706 u40 40) u104 104),Z504,Z504⟩,(R u29 Z1568 29),(R Z2678 u124 124),(R (R Z5261 u32 32) u96 96)⟩,⟨(R (R Z745 u13 13) u16 16),(R u103 Z2016 103),(R (R Z2994 u124 124) u126 126),(R (R (R (R Z5744 u32 32) u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨Z150,(R (R Z7195 u16 16) u80 80),Z150,Z150⟩,Z1095,Z2270,Z3591⟩,⟨⟨(R u103 Z336 103),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1356,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4810 u60 60) u124 124)⟩,⟨⟨Z545,(R (R Z7771 u40 40) u104 104),Z545,Z545⟩,(R (R Z1763 u97 97) u102 102),(R (R Z2786 u102 102) u126 126),(R (R Z5367 u32 32) u96 96)⟩,⟨Z922,(R u109 Z2128 109),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z6749 u16 16) u80 80)⟩⟩,⟨⟨⟨Z180,(R (R Z7300 u16 16) u80 80),Z180,Z180⟩,Z1146,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z3724⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z7487 u16 16) u80 80),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R (R Z1439 u32 32) u60 60),(R u113 Z2558 113),(R (R Z4949 u60 60) u124 124)⟩,⟨⟨Z575,(R (R Z7815 u40 40) u104 104),Z575,Z575⟩,Z1827,(R u103 Z2832 103),(R (R Z5470 u60 60) u124 124)⟩,⟨(R Z985 u81 81),Z2177,Z3298,Z6811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21353 ok21353)
