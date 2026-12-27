import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38351 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408145) (lf 8707908145663846449220) (lf 57349)) (node (lf 104464276209806) (lf 13422362691) (lf 104464276209806) (lf 104464276209806)) (node (lf 1548467) (lf 8265042157312772997160) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 7969885227341442498568) (lf 6241820749) (lf 6241820749))) (node (node (lf 9740061023700435124228) (lf 3408193) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11342766217) (lf 7084333429808762830864) (lf 11342766217) (lf 11342766217)) (node (lf 97926090784102505085681668) (lf 11677630510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 129751902421006) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603750411) (lf 3244397) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745468561) (lf 7379481341585722294300) (lf 11745468561) (lf 11745468561)) (node (lf 1663051) (lf 112163608428616) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 107764488110136) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256632915856606773254) (lf 783718705078321192) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857885867424645268) (lf 7527055295275178770462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 1044925283906158628) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 8707745998485074772004) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597587) (lf 3490077) (lf 1153049061244076102) (lf 1597587)) (node (lf 99517413531813) (lf 1008923975214694486) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559221) (lf 7527082324569524437036) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 1153049057083326472) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13490266249) (lf 3342663) (lf 13490266249) (lf 13490266249)) (node (lf 3154485291) (lf 7896071233846752313360) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 105565196386356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 129752305074196) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745353871) (lf 3408249) (lf 11745353871) (lf 11745353871)) (node (lf 16174620817) (lf 819740899725983772) (lf 16174620817) (lf 16174620817)) (node (lf 100344237589254090412032012) (lf 1080981565829988436) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194343) (lf 135253084520516) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782210711) (lf 783720897659125804) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 100066161770526) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 78074452492296) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852466233) (lf 882796791798988838) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 9003074076237361938520) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 7084252365015470014480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575583) (lf 7896125292435443646508) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 135249326424076) (lf 1876163) (lf 1876163))) (node (node (lf 42334217707533) (lf 3473749) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234469) (lf 117657408552976) (lf 11611234469) (lf 11611234469)) (node (lf 44535120453641) (lf 7379562420672666271798) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474212521) (lf 127553416003606) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1543675923) (lf 10939924496) (lf 1543675923) (lf 1543675923)) (node (lf 16308953267) (lf 963856087936303132) (lf 16308953267) (lf 16308953267)) (node (lf 15973564614) (lf 85221547048972) (lf 15973564614) (lf 15973564614)) (node (lf 1657386792527921232) (lf 129756868477016) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118759605059720) (lf 963865983540641827) (lf 118759605059720) (lf 118759605059720)) (node (lf 3825655861) (lf 963857187447930910) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 129751499767816) (lf 53332287348809) (lf 53332287348809)) (node (lf 17181819070) (lf 891813886658396216) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 2617434119) (lf 2617434119)) (node (lf 22542605918217) (lf 8264852992934283558928) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559295) (lf 7379517380278345973806) (lf 17248559295) (lf 17248559295)) (node (lf 7047258149) (lf 1044912086343876620) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479126669) (lf 3473761) (lf 112710479126669) (lf 112710479126669)) (node (lf 11142328842320922066958) (lf 6641584557038233780252) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119310502125765) (lf 8855337980866691924032) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722712141) (lf 127554355527716) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10182981059645083369476) (lf 10940022812) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702322573461) (lf 7895963155152276619294) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396644407632368042000) (lf 15570526312) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443662515) (lf 17181818990) (lf 16443662515) (lf 16443662515))) (node (node (lf 103914386137229) (lf 864791194952532022) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526453) (lf 810740297540993064) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 8707610875103090622472) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 891820483728162884) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3490067) (lf 9003074065242245660740) (lf 1138821)) (node (lf 1368227) (lf 112155823800387) (lf 1368227) (lf 1368227)) (node (lf 1564843) (lf 112161460944936) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 1153030365385375752) (lf 15101304989) (lf 15101304989))) (node (node (lf 9740205152083120300038) (lf 3522881) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 128104447402121) (lf 95667175669776) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713432342661) (lf 7379517383576880857140) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 828740402130911246) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365067) (lf 3211631) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174669993) (lf 95667980976156) (lf 16174669993) (lf 16174669993)) (node (lf 15772262603) (lf 8855401035659521736776) (lf 15772262603) (lf 15772262603)) (node (lf 8855504637150434525356) (lf 127555697705016) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12282159251) (lf 900812295390167080) (lf 12282159251) (lf 12282159251)) (node (lf 31339772698647) (lf 6715425577628246376478) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 972885279906660420) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 9002983975657512042532) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 1098997064119550032) (lf 1409359877)) (node (lf 125906229502117) (lf 14362894422) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058205) (lf 8855247897879028072492) (lf 12685058205) (lf 12685058205)) (node (lf 140752589652184) (lf 8559955859918876213260) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9597722763) (lf 3391821) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 7527172381168909221904) (lf 11611234443) (lf 11611234443)) (node (lf 13490512007) (lf 109963242962996) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 828743700665794580) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898509) (lf 3539321) (lf 44531361898509) (lf 44531361898509)) (node (lf 1080959579624636560) (lf 8265006121918684200988) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 121509793800333) (lf 16107044948) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958123) (lf 127556637229126) (lf 1958123) (lf 1958123))) (node (node (lf 14563860629) (lf 864785697394393132) (lf 14563860629) (lf 14563860629)) (node (lf 135801968418967) (lf 7896071241543333707806) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 8559955857719852957704) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862694456) (lf 1044926379995037734) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 11074183301) (lf 3457321) (lf 9003074085033454960744) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 8264843985735028801552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564855) (lf 963864884029325356) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 8560027917512914272268) (lf 1892547) (lf 1892547))) (node (node (lf 81000833945388945089052676) (lf 3424599) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611185293) (lf 6346391615862070296604) (lf 11611185293) (lf 11611185293)) (node (lf 48933703852101) (lf 8265006136212335362102) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855486620552901755048) (lf 135249997512726) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161191059) (lf 756694358065217564) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 117658213859356) (lf 29140480991253) (lf 29140480991253)) (node (lf 130855441318030) (lf 11007123492) (lf 130855441318030) (lf 130855441318030)) (node (lf 141303419363561) (lf 17181638744) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 221203) (lf 11678277678) (lf 221203) (lf 221203)) (node (lf 35737953542185) (lf 8855401012569777553438) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288981) (lf 6125057697579801018376) (lf 6510288981) (lf 6510288981)) (node (lf 17248821441) (lf 140749837041720) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 7084306408210998558736) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 7527136368864564609070) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 8560262104693537964044) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3162467) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452175) (lf 8264898035527627112476) (lf 11745452175) (lf 11745452175)) (node (lf 119310502125705) (lf 8855355995265201438784) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722662957) (lf 135250937036836) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10537312389) (lf 774708756708950046) (lf 10537312389) (lf 10537312389)) (node (lf 101716973625493) (lf 6420241643651337650206) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 15973179502) (lf 1728595) (lf 1728595)) (node (lf 1108019665060905138) (lf 6789149506826970382372) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 990895282651873428) (lf 918839888039215168) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516157) (lf 7084369471799921393704) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 7969822176946659196936) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 9002902928456405270596) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 1044943972181082182) (lf 1138823)) (node (lf 29140078370853) (lf 1080976073842098252) (lf 29140078370853) (lf 29140078370853)) (node (lf 855787295240175770) (lf 117659019165736) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338079) (lf 1098953083654373384) (lf 6510338079) (lf 6510338079))) (node (node (lf 13490004103) (lf 3227973) (lf 13490004103) (lf 13490004103)) (node (lf 101716168319113) (lf 810727103401459728) (lf 101716168319113) (lf 101716168319113)) (node (lf 918844288368394372) (lf 8855256909476329340980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986798663) (lf 1107963581578215438) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671497359) (lf 3375473) (lf 10671497359) (lf 10671497359)) (node (lf 12953428137) (lf 7527082315773431414812) (lf 12953428137) (lf 12953428137)) (node (lf 1679437) (lf 131954818023496) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 135252279214136) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 963862690173468712) (lf 14429708439) (lf 14429708439)) (node (lf 65424633159703) (lf 810734799982854174) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 1044953869060997208) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913385) (lf 9003074047650059616292) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 1099005860212703312) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 15033983072) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 7527136367765052981292) (lf 4362592311) (lf 4362592311)) (node (lf 17181712600) (lf 107761535320076) (lf 17181712600) (lf 17181712600))) (node (node (lf 13624270987) (lf 3539277) (lf 13624270987) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 918813494458548240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 112162266251316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161893) (lf 891794095449096212) (lf 7584161893) (lf 7584161893))) (node (node (lf 1225023080250851340) (lf 3383707) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1466419) (lf 900805693018800156) (lf 1466419) (lf 1466419)) (node (lf 1062962225558880396) (lf 10402988040) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 14496235600) (lf 1974385) (lf 1974385))) (node (node (lf 12416360585) (lf 11544059948) (lf 12416360585) (lf 12416360585)) (node (lf 9076653869361651925158) (lf 7527172388865490616350) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068102) (lf 90169080578056) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1007723) (lf 8560262118987189125158) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1105927) (lf 3457325) (lf 1153056760107286632) (lf 1105927)) (node (lf 100617059360903) (lf 6346391609265000529936) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 8855401020266358947884) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 8707610877302113878028) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787531) (lf 3391835) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906218125) (lf 7379409283991684235292) (lf 15906218125) (lf 15906218125)) (node (lf 48933166948361) (lf 918834385179476022) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 882787995705966614) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 819744752848519196) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 6346436652957855711262) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192781) (lf 12349300792) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177961) (lf 135255500439656) (lf 16175177961) (lf 16175177961))) (node (node (lf 1269899) (lf 864790095440904244) (lf 1269899) (lf 1269899)) (node (lf 11511056563710617616424) (lf 7084324435803647606824) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15101272279) (lf 8707601867903835865096) (lf 15101272279) (lf 15101272279)) (node (lf 3187075) (lf 8707908139066776682552) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 6641602564839673528336) (lf 57728185999369) (lf 57728185999369)) (node (lf 680003) (lf 8855301942174068244526) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 82472901722126) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046280383705464964) (lf 3342691) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 7084324429206577840156) (lf 16040583343) (lf 16040583343)) (node (lf 128106595131529) (lf 1080969471202066496) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 11140726822) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 810733704834072708) (lf 864780749256523806) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702859460773) (lf 7379472335485979164702) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309215443) (lf 16510050422) (lf 16309215443) (lf 16309215443)) (node (lf 16443654372) (lf 9002758795676143108132) (lf 16443654372) (lf 16443654372))) (node (node (lf 10551816850382935736334) (lf 12885450816) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1007677) (lf 7527136365566029725736) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 7305793433487435923464) (lf 1728715) (lf 1728715)) (node (lf 3178765) (lf 1062957271447371844) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 8560262136579375169606) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 117653516222531) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575901) (lf 7084333445201925619756) (lf 4362575901) (lf 4362575901)) (node (lf 53332555800657) (lf 8707836055084459556872) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 110512261111941) (lf 3211591) (lf 110512261111941) (lf 110512261111941)) (node (lf 15637881001) (lf 819734302656217104) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 864790090139303988) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 107762072190996) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 3506547) (lf 11745222795) (lf 11745222795)) (node (lf 16174817453) (lf 8855247889082935050268) (lf 16174817453) (lf 16174817453)) (node (lf 44535388872717) (lf 117661435084876) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143666995246) (lf 118760409858116) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615985488019) (lf 11275624488) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104703966975552176150) (lf 98966650126366) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 5460866824533992112136) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986815033) (lf 7969822193439333613606) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 1108019656671526992) (lf 4630814725)) (node (lf 1368103) (lf 5829873768000938803216) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 900814489111822380) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 127552744914956) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888523) (lf 3342673) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 963849490866536464) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 8855401024664405458996) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 8560262109091584475156) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731956877) (lf 918841536031588368) (lf 9731956877) (lf 9731956877)) (node (lf 12282405043) (lf 7896125283639350624284) (lf 12282405043) (lf 12282405043)) (node (lf 16040681671) (lf 1044920334828765192) (lf 16040681671) (lf 16040681671)) (node (lf 62129722695761) (lf 16375513168) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101165137297544) (lf 819750800632234030) (lf 101165137297544) (lf 101165137297544)) (node (lf 9076653868811560468630) (lf 109961766567966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 108860778528776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577847487) (lf 1153051258119880742) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 4764803079) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 7084261372214724771856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 175926223028284) (lf 131952938975276) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876069) (lf 8707691942095406694412) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720901) (lf 3318163) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049810471) (lf 8264852999531353325596) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874249) (lf 123157516910646) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 91270471270436) (lf 15906726091) (lf 15906726091))) (node (node (lf 29139004465157) (lf 89620667334684) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740197) (lf 7084306415907579953182) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750363153) (lf 1269840) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990771) (lf 135255768875116) (lf 1990771) (lf 1990771))) (node (node (lf 10478164980977407000588) (lf 12080021539) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288719529) (lf 7527055300772736909352) (lf 106115288719529) (lf 106115288719529)) (node (lf 778333) (lf 7305658325498614562824) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 1153051259327840312) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3473723) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342766245) (lf 774698306382430224) (lf 11342766245) (lf 11342766245)) (node (lf 1728707) (lf 109962840309806) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 108861181181966) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3342697) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 8855211860285916020764) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044945627757707400) (lf 123158187999296) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057873069) (lf 130853024677926) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832446984211) (lf 10940039198) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759972) (lf 94568603549726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369429) (lf 2097275) (lf 48933972369429) (lf 48933972369429)) (node (lf 134706416615604) (lf 8707691955289546227748) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 86441664369572064459407374) (lf 109962102210632) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1007679) (lf 8855301938875533361192) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 8707745983091911983112) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 8560262135479863541828) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3457297) (lf 9003056050843736145988) (lf 90119)) (node (lf 303139) (lf 13423370312) (lf 303139) (lf 303139)) (node (lf 1548459) (lf 8855337967672552390696) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 8560181037701221892104) (lf 6241820701) (lf 6241820701))) (node (node (lf 9740205138888510980100) (lf 3440961) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637749927) (lf 7527055287578597376016) (lf 15637749927) (lf 15637749927)) (node (lf 97926681079912863791333380) (lf 117659421818926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 134149948997646) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603750407) (lf 3260781) (lf 25840603750407) (lf 25840603750407)) (node (lf 16174669997) (lf 7527055294175667142684) (lf 16174669997) (lf 16174669997)) (node (lf 7181279307) (lf 1080973869248577608) (lf 7181279307) (lf 7181279307)) (node (lf 130307497500845) (lf 108863999754296) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777031044682629126) (lf 810740302842593320) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 783713202218582046) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 828753601303609382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 7969885242734605287460) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 1044953867785797712) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 14362001443) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559213) (lf 810742496564248620) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 9003074032256896827400) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7379454313395251101828) (lf 3424585) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154468875) (lf 8265006115321614434320) (lf 3154468875) (lf 3154468875)) (node (lf 12027736550504384708614) (lf 7527172400960118521908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 134150351650836) (lf 16040911015) (lf 16040911015))) (node (node (lf 6420178585566483398790) (lf 3424633) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174817425) (lf 100066027552796) (lf 16174817425) (lf 16174817425)) (node (lf 100344827939109294114947084) (lf 14362001492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974511) (lf 17181474884) (lf 1974511) (lf 1974511))) (node (node (lf 7896026205551422750854) (lf 810742501865848876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 7379562407478526738462) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 7231790284410349322248) (lf 119311441748119) (lf 119311441748119)) (node (lf 7047159865) (lf 8707745999584586399782) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 9076897081329353392216) (lf 10000375941)) (node (lf 88859811120685952419553314) (lf 7379400270195359711248) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581247) (lf 8265060173910305767468) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 17181016076) (lf 1876131) (lf 1876131))) (node (node (lf 24740957888517) (lf 3539285) (lf 24740957888517) (lf 24740957888517)) (node (lf 11611234445) (lf 123154966773776) (lf 11611234445) (lf 11611234445)) (node (lf 57730333745223) (lf 7527136373262611120182) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789159081) (lf 129752439291926) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82814444134824463330082835) (lf 9664225296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8929043885775664726162) (lf 1080949679992766492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13557612686) (lf 972854493581082636) (lf 13557612686) (lf 13557612686)) (node (lf 132507192107241) (lf 130856380121176) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118759605043336) (lf 963865988708352046) (lf 118759605043336) (lf 118759605043336)) (node (lf 35737953558569) (lf 1008893184392724510) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288983) (lf 134149546344456) (lf 6510288983) (lf 6510288983)) (node (lf 16510730430) (lf 972878680488017976) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 4764917767) (lf 4764917767)) (node (lf 57727112241189) (lf 8855148803294062952464) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559225) (lf 8264961095818015064110) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 1062926485121794060) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552868493) (lf 3490145) (lf 112711552868493) (lf 112711552868493)) (node (lf 11142328850567594852366) (lf 6715371533333206204444) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595147973) (lf 109964048269376) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722712109) (lf 129753378816036) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10537312403) (lf 10469531676) (lf 10537312403) (lf 10537312403)) (node (lf 103916265447589) (lf 8264898036627138740254) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716465226405969936) (lf 15570264168) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16577880275) (lf 135256305746036) (lf 16577880275) (lf 16577880275))) (node (node (lf 121506572181645) (lf 12215148598) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416622761) (lf 8264952085320225423400) (lf 12416622761) (lf 12416622761)) (node (lf 1007711) (lf 9002758780282980319240) (lf 1007711) (lf 1007711)) (node (lf 3482023) (lf 7969885260326791331908) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 9003083072441500418116) (lf 1204357)) (node (lf 1400995) (lf 963882481382768716) (lf 1400995) (lf 1400995)) (node (lf 1564827) (lf 1080956277062533160) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 972852292208951304) (lf 14832738461) (lf 14832738461))) (node (node (lf 9740205152083120300036) (lf 3547567) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12416524453) (lf 6715425569931664982032) (lf 12416524453) (lf 12416524453)) (node (lf 125907571875973) (lf 7527091336166825705524) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 9002893891570336563214) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956875) (lf 3244399) (lf 9731956875) (lf 9731956875)) (node (lf 12953444497) (lf 6715425576528734748700) (lf 12953444497) (lf 12953444497)) (node (lf 13758980235) (lf 117661166649416) (lf 13758980235) (lf 13758980235)) (node (lf 1080994218401956012) (lf 129754720993336) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14429642899) (lf 900812289283219496) (lf 14429642899) (lf 14429642899)) (node (lf 65424767508519) (lf 7084360459103108497438) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587207) (lf 1098986069473263684) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 8707908128071660404772) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 1108004263508508752) (lf 2483101701)) (node (lf 125905692565637) (lf 15033172003) (lf 125905692565637) (lf 125905692565637)) (node (lf 12684992669) (lf 98967589650476) (lf 12684992669) (lf 12684992669)) (node (lf 15101296856) (lf 90169349013516) (lf 15101296856) (lf 15101296856))) (node (node (lf 11476770955) (lf 3440973) (lf 11476770955) (lf 11476770955)) (node (lf 15772000427) (lf 900799095949033488) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 918833285667848244) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 7305793440084505690132) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 3187075) (lf 44531361898505) (lf 44531361898505)) (node (lf 1080969475363537040) (lf 8855301932278463594524) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 130305886822541) (lf 123159664394326) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958119) (lf 134153707094086) (lf 1958119) (lf 1958119))) (node (node (lf 12416376969) (lf 918828892922937388) (lf 12416376969) (lf 12416376969)) (node (lf 135802505322663) (lf 8265006123018195828766) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 6124994647185017716744) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338057388088) (lf 1062940778772955174) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 1153051262549065832) (lf 13221666949)) (node (lf 100617059377319) (lf 8855139796094808195088) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819226783) (lf 1008900880974118956) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 8707601870102859120652) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15906218149) (lf 6641539521041959993372) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874309) (lf 105565330604086) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 17181098006) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013723795) (lf 774708756574732316) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 8855446047466539712540) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 11006861348) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194345) (lf 129757942218856) (lf 16175194345) (lf 16175194345))) (node (node (lf 1286299) (lf 11677491246) (lf 1286299) (lf 1286299)) (node (lf 4362543157) (lf 117658348077086) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 6789140484234552836104) (lf 5973385289) (lf 5973385289)) (node (lf 141303419248833) (lf 8707836081472738623544) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 7379454313390888255504) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 864786791604420654) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 8707836057283482812428) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552966797) (lf 3195235) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 8855193845887406506012) (lf 12819226791) (lf 12819226791)) (node (lf 128106595147913) (lf 112163071557696) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 17181212708) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12147990677) (lf 783715955963707422) (lf 12147990677) (lf 12147990677)) (node (lf 134702591025317) (lf 6641602572536254922782) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 16375832692) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 7969741127546529169444) (lf 2007157) (lf 2007157))) (node (node (lf 990895282651873420) (lf 1008911880586788928) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499763) (lf 7379517376979811090472) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 8560117987306438590472) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 1153030369411907652) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 1062958370958999622) (lf 1204359)) (node (lf 24741763391493) (lf 13691543628) (lf 24741763391493) (lf 24741763391493)) (node (lf 1548349) (lf 8855446054063609479208) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1107960283043332104) (lf 6376054815) (lf 6376054815))) (node (node (lf 9731907717) (lf 3293509) (lf 9731907717) (lf 9731907717)) (node (lf 128105521160357) (lf 8855247882485865283600) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412634141899923931268) (lf 100067638165556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 9003074035555431710734) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745239183) (lf 3441009) (lf 11745239183) (lf 11745239183)) (node (lf 11611218065) (lf 810733700471226396) (lf 11611218065) (lf 11611218065)) (node (lf 59928820162635) (lf 963882476215369804) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856929839) (lf 17181376568) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12282159239) (lf 1008898686447255592) (lf 12282159239) (lf 12282159239)) (node (lf 93694038668630720082395158) (lf 7896017198347805163550) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 1062968267570511960) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913369) (lf 1153051257985663012) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 140753058463824) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 16107462768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 864785692092792876) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 108861046964236) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3178833) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 8265060158517142978576) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 963869282075836468) (lf 1646665) (lf 1646665)) (node (lf 7047258153) (lf 1044916484390387732) (lf 7047258153) (lf 7047258153))) (node (node (lf 1225023080250851336) (lf 756694357259911184) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3691421747) (lf 8855337961075482624028) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472097464460) (lf 738675560167014408) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856946281) (lf 15570108496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14563844233) (lf 11543273516) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651925142) (lf 900806792530427934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 972895731106496662) (lf 91268592222216) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249001711) (lf 8707908129171172032550) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1006706695) (lf 3506477) (lf 1153055660864077932) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 6420178585559972954128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 117659287601196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 1153012773467504652) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049483) (lf 3440987) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739076749) (lf 7526983236581629083676) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 112162400469046) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 1062931982679932950) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465171) (lf 864780749122306076) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 6420223629252828135454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395921) (lf 12349038648) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248952557) (lf 17181769832) (lf 17248952557) (lf 17248952557))) (node (node (lf 1286173) (lf 900818886352863267) (lf 1286173) (lf 1286173)) (node (lf 106115288719541) (lf 94569274638376) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564384969) (lf 9002749773083725561864) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 9003056044246666379320) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3277113) (lf 11208417415) (lf 11208417415)) (node (lf 10920724715757726105608) (lf 7084324422609508073488) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1614019) (lf 105564793733166) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 90169483231246) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980976582794) (lf 3178857) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452239) (lf 7527046286976412385308) (lf 16040452239) (lf 16040452239)) (node (lf 128107668906121) (lf 12885590080) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429734148749316948012) (lf 118758396592166) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1237015) (lf 918823944785068062) (lf 1237015) (lf 1237015)) (node (lf 134702859460757) (lf 7527046288075924013086) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 16509788278) (lf 14430134419) (lf 14430134419)) (node (lf 134706416615604) (lf 1153012775078117412) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10551960965571011592206) (lf 13087801408) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516147) (lf 864783493069537320) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 882780299124572168) (lf 1728667) (lf 1728667)) (node (lf 3195149) (lf 1098986069003206724) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335435) (lf 3391773) (lf 8707836089169320017990) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 1335380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074925) (lf 95669054717996) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 1153040260990173192) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11342585993) (lf 3227975) (lf 11342585993) (lf 11342585993)) (node (lf 15637749897) (lf 8264961079325340647440) (lf 15637749897) (lf 15637749897)) (node (lf 12027736550504451858498) (lf 7896071253637961613364) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257863) (lf 9932767252) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911367) (lf 3539315) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174653585) (lf 98966515908636) (lf 16174653585) (lf 16174653585)) (node (lf 59928820162573) (lf 123158993305676) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648378493627318318) (lf 127556503011396) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 118208171532435) (lf 11274838056) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407757334) (lf 7084369466302363254814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 76974940848136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986683961) (lf 8560118003799113007142) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 8707908156658962727000) (lf 9463472261)) (node (lf 30239724216359) (lf 6346382602065745772560) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 8855337969871575646252) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 129751768203276) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559941) (lf 3375445) (lf 15944059559941) (lf 15944059559941)) (node (lf 11068316684945203691532) (lf 1008885487811330064) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 40136939708425) (lf 117659824472116) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 108861718052886) (lf 7047028777) (lf 7047028777))) (node (node (lf 9731956873) (lf 79170474631184) (lf 9731956873) (lf 9731956873)) (node (lf 12148170899) (lf 8265060165114212745244) (lf 12148170899) (lf 12148170899)) (node (lf 13624729743) (lf 10403020812) (lf 13624729743) (lf 13624729743)) (node (lf 1657386792662171752) (lf 16509747280) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118757323341960) (lf 864786796906020910) (lf 118757323341960) (lf 118757323341960)) (node (lf 1515577) (lf 918821191039942686) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 9127460872) (lf 1777753) (lf 1777753)) (node (lf 17181884654) (lf 882806687403638840) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 1543626759) (lf 3440943) (lf 1543626759) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 7526983229984559317008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 175926223028280) (lf 7084360467899201519662) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315726437) (lf 1153022669072302092) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743109) (lf 3375457) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049777679) (lf 8855148809891132719132) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745161) (lf 131953610063926) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 101166076067876) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190509573) (lf 963859940924637212) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973740181) (lf 7379454321087469649950) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843385361) (lf 1007696) (lf 62127843385361) (lf 62127843385361)) (node (lf 111830139851395719213236274) (lf 17181802604) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10478164998020038606868) (lf 12080930868) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953526455) (lf 8855220874082240544808) (lf 12953526455) (lf 12953526455)) (node (lf 761939) (lf 747672310303211528) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 9076897063737167347768) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 8855211853688846254096) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 918829987132964910) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 9530114062) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204107) (lf 3359083) (lf 17043571204107) (lf 17043571204107)) (node (lf 8781505959233624260750) (lf 94568469331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262138234951729288) (lf 131954281152576) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307900154029) (lf 134151559610406) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 30238650327047) (lf 10603749406) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002857885867424759956) (lf 6715398556030482104350) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 747687708499165220) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443539636) (lf 9002839860469435924516) (lf 16443539636) (lf 16443539636))) (node (node (lf 855771350710796430) (lf 963880284506996808) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 417835) (lf 105564391079976) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 9002893888271801679880) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 8707836088069808390212) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490065) (lf 1153049061109858372) (lf 77978150488493595035746308)) (node (lf 319523) (lf 112155823800355) (lf 319523) (lf 319523)) (node (lf 1548443) (lf 109962437656616) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 8707754990291166740488) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605864921497911300) (lf 3473729) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 783705505637187600) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681115941660810297348) (lf 123156980039726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 135249460641806) (lf 1892455) (lf 1892455))) (node (node (lf 9961376916589078724614) (lf 3309933) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12953444521) (lf 8264925057125391384604) (lf 12953444521) (lf 12953444521)) (node (lf 12175328511995280900106) (lf 13422461000) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1080994218402152652) (lf 12348686392) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10256777044238822162438) (lf 819747502097350696) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772796967) (lf 8855220868584682405918) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 1044926383417786406) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880279) (lf 8560262117887677497380) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1089541) (lf 3359007) (lf 1062968266563715152) (lf 1089541)) (node (lf 125906229469349) (lf 14362632278) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559197) (lf 7896017206044386557996) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401323098192) (lf 78074720927756) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1138699) (lf 3457353) (lf 1138699) (lf 1138699)) (node (lf 7181033515) (lf 8855301925681393827856) (lf 7181033515) (lf 7181033515)) (node (lf 14430052551) (lf 900818887158333492) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 135249863294996) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 864786797510852752) (lf 7527136358968959959068) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 130305886871749) (lf 1080987063388209236) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194287) (lf 13288210502) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659209) (lf 819749701120606252) (lf 10134659209) (lf 10134659209)) (node (lf 135802102669463) (lf 7527136360068471586846) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 7305577260705321746440) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862825560) (lf 9002893904764476096550) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 1153055659521900632) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 7526974222785304559632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 8855355984270085161004) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 6125057699778824273932) (lf 1925351) (lf 1925351))) (node (node (lf 42333143932933) (lf 3359063) (lf 42333143932933) (lf 42333143932933)) (node (lf 15906218155) (lf 131951059927056) (lf 15906218155) (lf 15906218155)) (node (lf 48933166964745) (lf 864791189650931766) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461640) (lf 130851950936086) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10134659219) (lf 13087408144) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 10469670940) (lf 1482805) (lf 1482805)) (node (lf 15973564558) (lf 10403037198) (lf 15973564558) (lf 15973564558)) (node (lf 141303419363565) (lf 134154915053656) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 237595) (lf 1008901984982138926) (lf 237595) (lf 237595)) (node (lf 4362543159) (lf 1080950779504394270) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 135249057988616) (lf 5973401673) (lf 5973401673)) (node (lf 17248952545) (lf 1062950674377605176) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4765048839) (lf 3522869) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174537) (lf 86871082516496) (lf 31338833174537) (lf 31338833174537)) (node (lf 17248559293) (lf 8855256906177794457646) (lf 17248559293) (lf 17248559293)) (node (lf 7315693637) (lf 1098955282677628940) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 3514795) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328850567594819598) (lf 7084306414808068325404) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 110514274869385) (lf 918839882737614912) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930564993069) (lf 130852890460196) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 12147925139) (lf 13087506460) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447573) (lf 8855193846986918133790) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078755344) (lf 15838961772) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16577880243) (lf 17181868148) (lf 16577880243) (lf 16577880243))) (node (node (lf 846763051944411276) (lf 12214362166) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526441) (lf 8855247895680004816936) (lf 12953526441) (lf 12953526441)) (node (lf 680011) (lf 1153012773199069192) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 8560181070686570725444) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 1153055658179723332) (lf 1335429)) (node (lf 1466531) (lf 1008918477656555596) (lf 1466531) (lf 1466531)) (node (lf 1466539) (lf 11274977320) (lf 1466539) (lf 1466539)) (node (lf 123160135041180) (lf 1044909887320621064) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 9731907719) (lf 3178821) (lf 9731907719) (lf 9731907719)) (node (lf 11342749833) (lf 7084360451406527102992) (lf 11342749833) (lf 11342749833)) (node (lf 125907840311429) (lf 819754093865517108) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927751) (lf 1044913185855504398) (lf 7449927751) (lf 7449927751))) (node (node (lf 87420906365063) (lf 3285391) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174817455) (lf 7084360458003596869660) (lf 16174817455) (lf 16174817455)) (node (lf 1925323) (lf 8855446071655795523656) (lf 1925323) (lf 1925323)) (node (lf 1067481769849749676) (lf 130854232637496) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546503) (lf 918826693899681832) (lf 10671546503) (lf 10671546503)) (node (lf 65424767508503) (lf 7379508364282998194206) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 1044943975603830854) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 9003056033251550101540) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 140751984590928) (lf 4630585349)) (node (lf 125906229436549) (lf 15033720928) (lf 125906229436549) (lf 125906229436549)) (node (lf 864795044384964764) (lf 7084369473998944649260) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 140752589652184) (lf 91268860657676) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 13624254603) (lf 3457357) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 8855337954478412857360) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 7896125296833490157620) (lf 15503909063) (lf 15503909063)) (node (lf 7584161895) (lf 882786896194338836) (lf 7584161895) (lf 7584161895))) (node (node (lf 44531361882121) (lf 3219847) (lf 44531361882121) (lf 44531361882121)) (node (lf 1080969475363504272) (lf 105563585773596) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 1062970472097464516) (lf 131955757547606) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 135253218738246) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563860617) (lf 1008900885470511148) (lf 14563860617) (lf 14563860617)) (node (lf 135801968320663) (lf 8855301933377975222302) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 7305586267904576503816) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693417238545760312) (lf 1098969576328790054) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 9076897090125446414440) (lf 13221798021)) (node (lf 100616656707719) (lf 85771570872336) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564847) (lf 1080958476085788716) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 1153011673955860492) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720907) (lf 3539287) (lf 86321394720907) (lf 86321394720907)) (node (lf 12684992653) (lf 6715326497336932417564) (lf 12684992653) (lf 12684992653)) (node (lf 44535120437257) (lf 8265042165009354391606) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110232232) (lf 7305658333195195957270) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14161207443) (lf 783715955829489692) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 123155772080156) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418185) (lf 11141341222) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248952559) (lf 130857453863016) (lf 17248952559) (lf 17248952559))) (node (node (lf 1302683) (lf 13087653934) (lf 1302683) (lf 1302683)) (node (lf 3825639465) (lf 123155906297886) (lf 3825639465) (lf 3825639465)) (node (lf 6510288969) (lf 7969732104954111623176) (lf 6510288969) (lf 6510288969)) (node (lf 141303352131776) (lf 9002983986652628320312) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 10134610055) (lf 3473719) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 7527028265980833103888) (lf 57728185999397) (lf 57728185999397)) (node (lf 581699) (lf 7896071250339426730030) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1153049057351761932) (lf 6778560549) (lf 6778560549))) (node (node (lf 6346382602072256233604) (lf 3228003) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745419407) (lf 92369446043676) (lf 11745419407) (lf 11745419407)) (node (lf 128107668906181) (lf 963875879145603136) (lf 128107668906181) (lf 128107668906181)) (node (lf 59930162339885) (lf 101166210285606) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12147925125) (lf 810737553727979550) (lf 12147925125) (lf 12147925125)) (node (lf 134702591025301) (lf 6715389548831227346974) (lf 134702591025301) (lf 134702591025301)) (node (lf 7718215763) (lf 16375570548) (lf 7718215763) (lf 7718215763)) (node (lf 7852679253) (lf 8560036937906308562980) (lf 7852679253) (lf 7852679253))) (node (node (lf 8117414155484147122316) (lf 12885426211) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499755) (lf 8264961092519480180776) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 8707691939896383438856) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 972885277557784644) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 1098987168514834502) (lf 1335431)) (node (lf 55528088969221) (lf 13690830915) (lf 55528088969221) (lf 55528088969221)) (node (lf 4362575925) (lf 123156577386536) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 140746615816200) (lf 1843297) (lf 1843297))) (node (node (lf 11342520453) (lf 3342661) (lf 11342520453) (lf 11342520453)) (node (lf 128104447385737) (lf 98965710602256) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026930679425286276) (lf 7379562419573154644020) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 90169885884436) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 3457393) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174653609) (lf 7896017197248293535772) (lf 16174653609) (lf 16174653609)) (node (lf 42336231399437) (lf 1080976068271833164) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856897071) (lf 108864805060676) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429642887) (lf 1080956280485314600) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407855654) (lf 8264952079822667284510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 1098997064589541464) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913337) (lf 1153055656032239652) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 1099008059235991632) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 16107044931) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 8855301941074556616748) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 9395896332) (lf 827427) (lf 827427))) (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 8855355968876922372112) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 1080962874132299828) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161865) (lf 1098959680724140052) (lf 7584161865) (lf 7584161865))) (node (node (lf 1225023080250834952) (lf 819744752043212816) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 3691405331) (lf 109961632350236) (lf 3691405331) (lf 3691405331)) (node (lf 8707854107422429315212) (lf 747682759421771784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946257) (lf 15838576720) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14564139157) (lf 13087637548) (lf 14564139157) (lf 14564139157)) (node (lf 9076626847213796245654) (lf 8265042151815214858270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108004270019068054) (lf 101164197019656) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249001663) (lf 9003056034351061729318) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1543577607) (lf 3522861) (lf 1153056760912593012) (lf 1543577607)) (node (lf 8486322024707362447522) (lf 6641539514444890226704) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441187619047702584) (lf 8855446056262632734764) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 7231952416195958210572) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093899) (lf 3490139) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707709974640019669132) (lf 711654508668895260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333810761) (lf 12214501430) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176133265261412394) (lf 1098960780235767830) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 46731190509587) (lf 900809546141335580) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 6641584558137745408030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418129) (lf 13154345028) (lf 62127843418129) (lf 62127843418129)) (node (lf 17248952553) (lf 130857722298476) (lf 17248952553) (lf 17248952553))) (node (node (lf 33537050976269) (lf 918833290969448500) (lf 33537050976269) (lf 33537050976269)) (node (lf 101717107974313) (lf 7084333443002902364200) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272265) (lf 1153011673687425032) (lf 15101272265) (lf 15101272265)) (node (lf 3219847) (lf 1153049060304551992) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 13355901063) (lf 13355901063)) (node (lf 10920940896786378440712) (lf 7379472327789397770256) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630403) (lf 7527172397661583638574) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 91268994875406) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980775231620) (lf 3211625) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384971431) (lf 774704903452196892) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044953874296258756) (lf 8265105220901695832128) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13429720636300764741676) (lf 127554489745446) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 30238650327059) (lf 89620801552414) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702322458773) (lf 774706002963824670) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 2097179) (lf 16309182611) (lf 16309182611)) (node (lf 16443654324) (lf 7969822192339821985828) (lf 16443654324) (lf 16443654324))) (node (node (lf 10551960982613777399830) (lf 918844286085726280) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516139) (lf 7896071247040891846696) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 7969876220142187741192) (lf 1663131) (lf 1663131)) (node (lf 3244301) (lf 1107993268392165444) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597579) (lf 3440925) (lf 9002983994349209714758) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 688195) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074909) (lf 7084360466799689891884) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 8707908112678497615880) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13490069641) (lf 3260743) (lf 13490069641) (lf 13490069641)) (node (lf 8560118005452542083208) (lf 100065222246416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027664485213765386246) (lf 8265006135112823734324) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 118757188632596) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480967) (lf 3252619) (lf 10671480967) (lf 10671480967)) (node (lf 12953395345) (lf 7084369465202851627036) (lf 12953395345) (lf 12953395345)) (node (lf 59928551661581) (lf 131955086458956) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 129755526299716) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615985488007) (lf 13087604776) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957927) (lf 7527091324072197799966) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511405016791359471638) (lf 6051162634893771505672) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852597337) (lf 8707691956389057855526) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 9003056061838852423768) (lf 10000343173)) (node (lf 30239724199943) (lf 6641530507245635469328) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575607) (lf 109962706092076) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 130851279847436) (lf 1925349) (lf 1925349))) (node (node (lf 24740957921293) (lf 3391829) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532865973856059428) (lf 1080943082922999824) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933703852103) (lf 123157382692916) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807456308923179341512744) (lf 10066984982) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731940489) (lf 1080971122617221136) (lf 9731940489) (lf 9731940489)) (node (lf 16308936883) (lf 8855355975473992138780) (lf 16308936883) (lf 16308936883)) (node (lf 16040681615) (lf 9396248588) (lf 16040681615) (lf 16040681615)) (node (lf 1657386792662171728) (lf 2097232) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118759605059732) (lf 918829992434565166) (lf 118759605059732) (lf 118759605059732)) (node (lf 35737953558581) (lf 8855355976573503766558) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 118756383326216) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753999085758) (lf 8707746009480191049784) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 711647911599128592) (lf 1384489) (lf 1384489)) (node (lf 175926223011896) (lf 98967723868206) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852597349) (lf 7969876222341210996748) (lf 7852597349) (lf 7852597349))) (node (node (lf 112709673787525) (lf 3408225) (lf 112709673787525) (lf 112709673787525)) (node (lf 11142112669538808283150) (lf 86871887822876) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 99135754527527676485877828) (lf 7527172407557188288576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1071986469458493610) (lf 11006509092) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46732801187861) (lf 1008895937198424092) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 7527028273677414498334) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192721) (lf 14496784472) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 134156391448686) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164998020038606860) (lf 12080144436) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12416639145) (lf 95668786282536) (lf 12416639145) (lf 12416639145)) (node (lf 1007709) (lf 7969741112153366380552) (lf 1007709) (lf 1007709)) (node (lf 3326211) (lf 1153055657374416952) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541129293829) (lf 3350935) (lf 22541129293829) (lf 22541129293829)) (node (lf 128104447402149) (lf 94567664025616) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734412161093) (lf 8855355985369596788782) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 118756785979406) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204103) (lf 3178861) (lf 17043571204103) (lf 17043571204103)) (node (lf 11745468585) (lf 6715398554930970476572) (lf 11745468585) (lf 11745468585)) (node (lf 1044953874296258696) (lf 918844280784126024) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057823949) (lf 135251071254566) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47832447049751) (lf 13087522846) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 7084333437505344225310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 828752501791981604) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 1153022670682914852) (lf 2023543) (lf 2023543))) (node (node (lf 87421510402190) (lf 1080973874818842696) (lf 87421510402190) (lf 87421510402190)) (node (lf 94905178124558540946620442) (lf 900812290088566824) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 1153029265873731592) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 9002983993249698086980) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 1106053) (lf 3522833) (lf 8781713136357328388164) (lf 1106053)) (node (lf 1351843) (lf 112161125466188) (lf 1351843) (lf 1351843)) (node (lf 1564851) (lf 8265060171711282511912) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 9002902895471056437256) (lf 15101305037) (lf 15101305037))) (node (node (lf 9740205152082650513412) (lf 3506497) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128105521160359) (lf 8855220860888101011472) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840344261) (lf 131953073193006) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 17181032462) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448974183116652550) (lf 3162479) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11745435793) (lf 8855220867485170778140) (lf 11745435793) (lf 11745435793)) (node (lf 1679563) (lf 8265105225299742343240) (lf 1679563) (lf 1679563)) (node (lf 1080994218402152620) (lf 118759604551736) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671546515) (lf 864783498371137576) (lf 10671546515) (lf 10671546515)) (node (lf 34638441930791) (lf 95668115193886) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 107762542051396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 8781623046772594769956) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 872488965) (lf 3408159) (lf 1071975465952673872) (lf 872488965)) (node (lf 99517413499013) (lf 14362001475) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 8264952087519248678956) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474265) (lf 6789068428839538032652) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1006739467) (lf 3293515) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 105562780467216) (lf 11745468587) (lf 11745468587)) (node (lf 15503794375) (lf 8855337974269622157364) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 17181081620) (lf 16577781927) (lf 16577781927))) (node (node (lf 9346855575561) (lf 3506553) (lf 9346855575561) (lf 9346855575561)) (node (lf 1080969475363537064) (lf 864776895999770652) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 130306960629957) (lf 15033172052) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194287) (lf 118760544075846) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416376981) (lf 864785690750451747) (lf 12416376981) (lf 12416376981)) (node (lf 135801968418983) (lf 864777995511398430) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441649815) (lf 666607517010395144) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862825528) (lf 891803991053746214) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 1153056759033544792) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 702640712344371216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 112161729380396) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 6789140486433576091660) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3408215) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992677) (lf 6198817663272125448220) (lf 12684992677) (lf 12684992677)) (node (lf 57729259986953) (lf 7896071254737473241142) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461608) (lf 134150485868566) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12013707411) (lf 734173611149213724) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 8855401011470265925660) (lf 31339638579237) (lf 31339638579237)) (node (lf 15973531790) (lf 972858891627593748) (lf 15973531790) (lf 15973531790)) (node (lf 16175194349) (lf 135254426697816) (lf 16175194349) (lf 16175194349))) (node (node (lf 253979) (lf 1080959579020197934) (lf 253979) (lf 253979)) (node (lf 3825655849) (lf 10603888670) (lf 3825655849) (lf 3825655849)) (node (lf 53332287332425) (lf 17180983304) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248952513) (lf 1098979471933440056) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999399) (lf 6641584550441164013584) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559289) (lf 100067235512366) (lf 17248559289) (lf 17248559289)) (node (lf 7315693605) (lf 140746884251660) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093893) (lf 3539297) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452199) (lf 7379454319987958022172) (lf 11745452199) (lf 11745452199)) (node (lf 128107668906183) (lf 7896125303430559924288) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722662989) (lf 134151425392676) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 99516339626131) (lf 756694358199435294) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859493557) (lf 92369580261406) (lf 134702859493557) (lf 134702859493557)) (node (lf 101553901350691461164236816) (lf 15838699628) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16309182643) (lf 17181884534) (lf 16309182643) (lf 16309182643))) (node (node (lf 990878240020267148) (lf 13087719478) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864792845495992488) (lf 98967321215016) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1007699) (lf 828737103596027912) (lf 1007699) (lf 1007699)) (node (lf 3547567) (lf 8707755023276515573828) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 972886377069412422) (lf 1597573)) (node (lf 1351717) (lf 1080976068271767619) (lf 1351717) (lf 1351717)) (node (lf 1466523) (lf 8265105207707556298792) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1062924286098538504) (lf 6510338135) (lf 6510338135))) (node (node (lf 11342520455) (lf 3195205) (lf 11342520455) (lf 11342520455)) (node (lf 15637749925) (lf 7527082309176361648144) (lf 15637749925) (lf 15637749925)) (node (lf 1026932878649893058) (lf 8264961099116549947444) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927719) (lf 1098956382189256718) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956871) (lf 3342703) (lf 9731956871) (lf 9731956871)) (node (lf 16174669969) (lf 7379508363183486566428) (lf 16174669969) (lf 16174669969)) (node (lf 1663115) (lf 123158724870216) (lf 1663115) (lf 1663115)) (node (lf 1080994217999302828) (lf 134152767569976) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12282224791) (lf 92369916166184) (lf 12282224791) (lf 12282224791)) (node (lf 30239992635415) (lf 7527082316872943042590) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 118757658394704) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 1153049058962374692) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 1062977062656868432) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 15033172035) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 100067101294636) (lf 1564735) (lf 1564735)) (node (lf 17181712604) (lf 101164465455116) (lf 17181712604) (lf 17181712604))) (node (node (lf 11476787339) (lf 3490125) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 109960827043856) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 8855355988668131672116) (lf 14430036103) (lf 14430036103)) (node (lf 7047274537) (lf 8560172037099036901396) (lf 7047274537) (lf 7047274537))) (node (node (lf 1224988445433233416) (lf 3416479) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1080969475229286544) (lf 7527172387765978988572) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 990904631520952460) (lf 131956428636256) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958063) (lf 17181491270) (lf 1958063) (lf 1958063))) (node (node (lf 14564139159) (lf 1008913530458210348) (lf 14564139159) (lf 14564139159)) (node (lf 7010591510958326464662) (lf 105563719991326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 675614716265152520) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007731) (lf 140748629082150) (lf 1007731) (lf 1007731)))) (node (node (node (lf 7231862348606289805445) (lf 3440941) (lf 1153055660595642472) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 6198817656675055681552) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564831) (lf 11543412780) (lf 1564831) (lf 1564831)) (node (lf 1925315) (lf 8560036924712169029644) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743115) (lf 3359067) (lf 95117487743115) (lf 95117487743115)) (node (lf 15906349229) (lf 7084261378811794538524) (lf 15906349229) (lf 15906349229)) (node (lf 57730333745221) (lf 109963377180726) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992018976014504) (lf 828744800177422358) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7748434236364146507923) (lf 810737553593761820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 131951865233436) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 12348489755) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419347177) (lf 134155988795496) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269907) (lf 819754099167117364) (lf 1269907) (lf 1269907)) (node (lf 4362543145) (lf 131951999451166) (lf 4362543145) (lf 4362543145)) (node (lf 123709622509769) (lf 8560027915313891016712) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162371) (lf 9076770962947600744504) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 92368640737296) (lf 57727112224777) (lf 57727112224777)) (node (lf 614467) (lf 8265006131814288850990) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 9003074034455920082956) (lf 15906709733) (lf 15906709733))) (node (node (lf 7526974222789667537028) (lf 3309923) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 6641602571436743295004) (lf 16040452263) (lf 16040452263)) (node (lf 119310502109321) (lf 1008911876090396736) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429734148749317144652) (lf 108862791794726) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 99516339626117) (lf 819744752982736926) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 7084324430306089467934) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933395) (lf 16509747227) (lf 5704933395) (lf 5704933395)) (node (lf 7852433461) (lf 8707610890496253411364) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 12886237248) (lf 1302559) (lf 1302559)) (node (lf 499739) (lf 100066832859176) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 1153022668803866632) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 1044942872669454404) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3293463) (lf 1107994367903793222) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 13691805772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575917) (lf 131952670539816) (lf 4362575917) (lf 4362575917)) (node (lf 53332690018385) (lf 8560262102494514708488) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 13490004101) (lf 3162439) (lf 13490004101) (lf 13490004101)) (node (lf 12416524425) (lf 7084369458605781860368) (lf 12416524425) (lf 12416524425)) (node (lf 1026932878448541828) (lf 7527136372163099492404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040927463) (lf 101165002326036) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480971) (lf 3482023) (lf 10671480971) (lf 10671480971)) (node (lf 12953428113) (lf 8264952078723155656732) (lf 12953428113) (lf 12953428113)) (node (lf 59928820162629) (lf 13690896460) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648379043718709350) (lf 13153992772) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 14429905047) (lf 11274616867) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 8855247890182446678046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 1099008059705819244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986815065) (lf 828753596270444582) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 140753326932048) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 16107724912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 105564659515436) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 118756651761676) (lf 843843) (lf 843843))) (node (node (lf 15944059559947) (lf 3244369) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723173) (lf 112159850332176) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933166964805) (lf 12080283700) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161833) (lf 140747421122580) (lf 7584161833) (lf 7584161833))) (node (node (lf 79724190736521) (lf 900827137522073616) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717969971) (lf 918820091528314908) (lf 7717969971) (lf 7717969971)) (node (lf 1062970472097415308) (lf 828747552714588168) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856913489) (lf 15972810832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14564139145) (lf 810743601377476654) (lf 14564139145) (lf 14564139145)) (node (lf 9076653869361651826838) (lf 8855337962174994251806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270018969750) (lf 107761266884616) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17248936127) (lf 1153049059096592422) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 6715326490739862650896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702584) (lf 123156845821996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 828739302619283468) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835723) (lf 3539291) (lf 112711552835723) (lf 112711552835723)) (node (lf 1433647) (lf 7895918118056491204636) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 117659958689846) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 1153049058022850582) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801122323) (lf 918823944650850332) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025198314593222676) (lf 6715371534432717832222) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192777) (lf 13288562758) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011731837160) (lf 134156257230956) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10478020865789331144716) (lf 963869282075574307) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416639157) (lf 7379481348182792060968) (lf 12416639157) (lf 12416639157)) (node (lf 123159866687688) (lf 6789149491433807593480) (lf 123159866687688) (lf 123159866687688)) (node (lf 3227907) (lf 9003074058645175894072) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786378424328) (lf 7527046280379342618640) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1663171) (lf 8855337970971087274030) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 101164599672846) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980976582788) (lf 3309929) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403384971407) (lf 8264916049926136627228) (lf 131403384971407) (lf 131403384971407)) (node (lf 972888033719779464) (lf 117660629778496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057873101) (lf 129753513033766) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47830836371475) (lf 10603487262) (lf 47830836371475) (lf 47830836371475)) (node (lf 6936804533563976614036) (lf 8855211861385427648542) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1089988771729391762) (lf 2097307) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 134706416615604) (lf 8560118002699601379364) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10551960982613777399822) (lf 918844280247222339) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516123) (lf 8265006128515753967656) (lf 516123) (lf 516123)) (node (lf 120960373571738) (lf 8560172030501967134728) (lf 120960373571738) (lf 120960373571738)) (node (lf 3293453) (lf 140750642348100) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335443) (lf 3473693) (lf 8707908146763358076998) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 1597524) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094009373) (lf 7379508371979579588652) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348696) (lf 9003056017858387312648) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261177481) (lf 3293511) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 864770298930003984) (lf 1400875) (lf 1400875)) (node (lf 12027736542807803314182) (lf 8855301945472603127860) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 127553281785876) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745222791) (lf 3375481) (lf 11745222791) (lf 11745222791)) (node (lf 16174817449) (lf 7379517370382741323804) (lf 16174817449) (lf 16174817449)) (node (lf 100344827939109294114947140) (lf 1008923970718318676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194347) (lf 134153572876356) (lf 16175194347) (lf 16175194347))) (node (node (lf 118208171532423) (lf 783720904101576748) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015777091751) (lf 8855256897381701435422) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215052822) (lf 7969624018563054534664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852597305) (lf 1153022670817132582) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 1153049062452035672) (lf 11074084997)) (node (lf 56628540203047) (lf 6715317483540607893520) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575599) (lf 918828887621337132) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 134149814779916) (lf 1990885) (lf 1990885))) (node (node (lf 42333143965709) (lf 3424597) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532865973856059404) (lf 9664364560) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874311) (lf 131953475846196) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388457) (lf 118757322850326) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 79724123619464) (lf 9663963152) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282388627) (lf 112160655638556) (lf 12282388627) (lf 12282388627)) (node (lf 16040648847) (lf 882790748511567884) (lf 16040648847) (lf 16040648847)) (node (lf 1657386792662138960) (lf 127557845188696) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 972878684649324680) (lf 95668451049518) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 31339772813353) (lf 112160789856286) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401685) (lf 127552476479496) (lf 5973401685) (lf 5973401685)) (node (lf 17181884606) (lf 9002893914660080746552) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174565) (lf 7895918111459421437968) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575609) (lf 7084369475098456277038) (lf 12953575609) (lf 12953575609)) (node (lf 7047258181) (lf 972854491232206860) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293082253) (lf 3440993) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567594852390) (lf 6420223628153316507676) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 99135754527527676485861384) (lf 900825484228100160) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 118758262374436) (lf 1941613) (lf 1941613))) (node (node (lf 10182836931262867980292) (lf 1080953531236483100) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702322573477) (lf 756691604454309918) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078755400) (lf 14496522328) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443662547) (lf 135255903092846) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663780156267462668) (lf 13087703092) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288703145) (lf 7084360464600666636328) (lf 106115288703145) (lf 106115288703145)) (node (lf 778323) (lf 8560036922513145774088) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 1153056756886061112) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3375425) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416524455) (lf 6715398548333900709904) (lf 12416524455) (lf 12416524455)) (node (lf 97926681115943860034904130) (lf 112161863598126) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 127552879132686) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603766799) (lf 3195245) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953444525) (lf 7084333436405832597532) (lf 12953444525) (lf 12953444525)) (node (lf 1044953874296242312) (lf 8855355999663247949896) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057823917) (lf 17181229094) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832446984199) (lf 774711505823563816) (lf 47832446984199) (lf 47832446984199)) (node (lf 9002857884217955877012) (lf 7379481342685233922078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 828752499644497956) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896951) (lf 7969876235535350530084) (lf 7986896951) (lf 7986896951))) (node (node (lf 104464276209814) (lf 13423108168) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564861) (lf 7896107275837910876200) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 891787498379329544) (lf 6510321693) (lf 6510321693)) (node (lf 3375377) (lf 1153040265016705092) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p38351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8da8bac0a901d945ce3ae8772a2e319f43b9516f822e008a12dc4470896096a8b6c445075d45ae32a8022a2d3030459d48f990fa23e23e8c7d111e5086e10180310572086a8b3c0a90245459605480f0a2c742a420887650685426e0e6909b0bed4586104915f8d4e096a8aec6070c55456e31591598bda15028abc4730c0e125a435c92510d54556239867d092d0806225820083d7072c0f55153815203ba8a8c1d1039603ba8a7c20b0552008a88cc059223145361c58246912f1fa43e8c7d1112e127a821c0150cad3f6e34a849f88da127a247c473091d3f3e7ed879f0f3a3f3a7edcfdb0f46410a8a5c46d00ca12828a4c3390821451e0da837ea28b20f43f445a3829a168c2bb514380ce44528a0ca950ede2afa89fc085106720cc89cc92d0fd5448e41e88f2a23311b424f80851247225c49587e8917f249445f49138e5e048c2a148b988e613bc3f0c04109291f5632b87630bed159630a87cc8ac31d1433b87050e0e1444891852b0aca44643f089130c2a1dec69d86b5068a0acc1658d591a9222e441987d5116a15840e881cd024a04a40968d451a620bcc03381229227159433b87450e0a1c1c89187b322321f843e684671ae21e646a847e18a4e19dc3bd86770e8a1b7c3f089130f9a18ac3b8864722763582489c6770e8a0b2c188913d1b011f86213840f0e22083c39d89130fc2248c89c87cd062244f46b0513988e61dac31585bb0f5a0eec1bb804b0baa12522b2c6770e8a1c1489185270a561c1c1598511227218543e487b3223218ac3bd87710c8e0b2c397913b227e04946b083450ac922e610180310cc2087a2b2cd591a7635242b282030062198445c87df043d44fe1a28615065a09746ac8d711a7635241018031042e20cc6b087d50f3222d46a8855f052e1364698513b89da1b1289cc7450f9a1ecc88c913908ce44ea89ec6970d8d44ee6b88d5d0f36354289cc40f0f9a108c22186770ef6119c165831106ee06a41d98d51182e0f1c66d51238cee1d1438287070f6e448c89382cf058a104489bc7610ee144d62198454a2671aec5fc51318832115a897c7a9225b1f84491448388d6120a24dc46d093544ae41891299256225a893c5ef0bea14ba001c00301954496101821aa24719dc3a282d10e0d44866b88d5d0f2e358288fc46b0cbe132c241511d8fea20d288dc6770ee1446633b85250a4e1dc43afc75f0bed445e1a58661006a087288ac2a7015e048a07bc44f0f8103ce079800901ed41fe223907ea21f443c30f51138f1a1efa888c621221f1164886c8e311ca221a885c1cd03fd44262fd85c70c35441e3e4910588861f02881c59b220342f44144291840e00fc33f836b052208d287fc04b092143f63f587d3800a1f543e950f9889a1f0a87bc673091d3bbe10483a1050e096273cc05500ae0164029805121f239e475d8eef05da082487a8f2921ee1a9c79687991e0609fc1d08252a1ef43d4794820921ee096c78183ad0f323cb287dc661043543e609680551d7a04b402b805300a239ec77882ed0d5243d486890f71e660eb478287991e7543de104827f074209623dec4490f7943d6104869d0506095a879c3ad107543c633886c6a1df0d0420850ed86720ec2439c90d10e543ae33c8527092d2036496880c920f24ac48350e98d020134249489391b2224a873c92d106520ee3ae878e8fbf1f7c41d40b383a202ca872c2eb05ce1042871c60721c3141c29747e7905e18843f388e6a1b300640d14825a1b2209286fc25b0d461a9c3e150dd8d4e096286dc20904b5419e3049066a1b324c446d50d78c9a1dca86ac53f1e4908060e68121040142e60e590b8a1a71cbc3e050d184121aa412d50cf8f8e33e23fac91d0fe9433632f86650e81432e68d87c51a39203e486880e9203247448050c98c122cfa863c75d0ee121963f38864a18b24b444750c38d520962860c901123a2242462c931118942fe40d88dc909b24bc42648cb91ca232a85ec7e1119142ee46588e510dd42e6305842503d542de44988d9107141a63059068a16b218c492881ca167223c49688f4a1631b5c38350af8d321b12367c6cf0f3a1e7c78346cf9e121e8479f46cd8d9a18ec36749159e1e3d143d18f4e8fc71f8c48a50ad881a0bea855c0e703d542a6105820d0821429e07c82faa14b1adc39f50a38f261e4479f435b83760d6c0e050a18862420a84fc7e3100604c284ec881103724bc40d4805910e04c43f2c7e51009426e0a681fea1332204430c92f10c1425e23b84790bed42562df856b0b0d424e2b5859aa12303a411382d4a11f0ce4845508d88322cd2845c2a7084e1042844c429210f05ac0f44c61886610c4630508585c60fec1cb508386660e5a840c3dd038141fe0e6818f03fd41f633e8494a0f720c441ec92b107922263f3888891d31f444748638a0f30f7404790778326070242ec91710b9215e4988856a0eb05140115073839a0802838c223053941be0e3843508b207dc836c87f20d724c4412482d91ca20b2834c1cb01d6419e21581eaa0cb10cc831c419038a116405e888703ba20863f28820a0c3071405e81dd20bf04c482ec81b125e200222ec64d0c8a07340ff8191031e1e3a0f4c1cb03d1116e22e83e908b5416e0e285ff0832076a82cc1c70c2210d40fa46258142070a311c6250bb2188a82bc50d0a81) (ReplayFast.packedGroup 6 0x77a0ebc1c503ad07660e281d888ff11ac23f448188d61202469c3bd214107e60e381f883eb071c0fa41f3838e07ca124c205049109061028240894311b42504245840a0912121c2050485128e23684a29117133c8ce4871911621c2417c88b105d208e4458822900f222c403487991ca21e20a1c8e5028522be47288e290fb239445747dd90fa1f723f7c87d0fdd141646c85048fb723643ed489f91b2227a40bc8d9102d1fde46c87f6915b245c45648a5922e2292424c9171091200e48b8802914724944514863924a218a43bc92f10ed1f6649787d8915324bc45446d592621b5243dc93110f5219e4988866916f247445b47f3925a1fca3e7c92b0f9d1d6e48d875a91a324643ad46d591f61b5231cc8f10c71233e47786388bd3235c2f448a791a617a243dc8cf0bd121e646a85e890ef23442f44505914e14121fec87b07f9202643c83fc8fb321dc1fe41439012050a002c7d900091f5e3eb80048f9f1f3c00247db8fb600123eec7dd0009469633b91a4a49f193438351db80be476a926c6090c5546fe03291be876f11d41db425b8412096a8bbc20722ed086e333821a8b4711e42d14fdb80ca3f6a88bc26d222d43fe23990fea1d711cc87550f788e643da833c1cb20cd432630390c8829f073c0a742b184160ac212bc20904ad0956104825483cb072c0f241e78396079a0f6c1cb03d908de1038236846b081c11a4231840e08c2119c2070465094e1048252892311cc248449788e6125a258c47509610d0e10683428aef11e42bb422f840e08ba0fec1cd03f907ee0e681fa892711cc24950dd80e64372906c6a524193bbe0398eeea1eb01bc87a51138892444a868c07721a143a623990e8a497061c0115215850204ec0514285850a4852924c06904120a041768256a48f17b42a252458cfa1f82921c1510379467601b919ca48313a423a85a5076d48fe2f68542a3bb19e48ee508f888a423a423c87d108d47a613391e8a47b0e74208523b82460c948b3832d015e48e63a982d4a46f141c2995123a2461af23e8c6890fa1437610483ad21b9469e8d386bca46b1f4c44c52338be216e2918c20907461a9c12a522f8a0e150212cc20904b2095c1ce90e4a39b08248e6522d8b0648ae46e88bd925e22f28cec46b0cbe4672914c27f2429489e84e8452a42f11b490b52258a1a1c120a6c75f0bee05342bb522385a20cba861c1490bed0d9e10480770d5209fc8618257073a43941b3870ea443081416d8244890b11ac2424247840a091a8f4c2050d1647a244bc689112d487e0938084a2bf01cc10483ad22bd4876344849ea42b082490a521b8052021a90cc1190045485e2c784a0919317a4464892511a548561d090c2a39b1a9c8e648f98fde23e435e52138e5e43e2908d139010d483e3039208a31f01d48c7520d88ea01d42d784b0902b018440a520b85361d2c36448ff925a23fa904c5070bed1fe649587f891db18e4476871712172474485490f8e32211c43e890ea37b19cc8de449588e6011c24a5207814a041a902c7c50c5d21d6498887507f9473e34d91cea4070b3409f5201884e0dfa8f8d1f123b547fe8fc8082a3fb19bc36b87430e1147ee319849ea3f31fbc43e88a1093b11b424e51f7871246fa8dcc065237246fa8fac209218546de03291b6a37346e442351f388e612528f8c1070ffa226a8f7c67123a31a64363488f911e24b403291d0a3db00dc2be8141090a06144468811925620428f5c6350c6647a61c48246a3cf17c42d851dd88e6011c8ee51b7a36e46b404551e58a0e1512045c2050115478e33986c683ff07fc8b351e1828206128c7c69b08ea139c8c750f585da43d28efc6490c96008a8d6d1ad113d47762958492a39f19cc8e751db8d1a127a1d5c2830ea21b1a1d3c3a7075610428ecc4e30d9123ae49688eb0c71475e1048258a3ab1a6c27186730d950db61b68776a3a71b4c38b51d191323f6a8ddd1bb01054536102805701171a4c8a640898112000404551cf89c61b128e6c3a304b1472e235802d090946f623991bca393468c38251c79036209a89cd139111d47160f08170a38700b48d051bd809646f28e0c69d05061d5436351bf840a1a541234eef8d3a3bba8dec4ed092946ee3f791b990fa22847ed51b788da1a442c684a0a36b0bbc87a51b3889e442a166c2cd058610428d8d0c5113146be3c7869f220d46b646c8844a3570b4429580f0a353211c369873310fa243c38c51a7a25223ca8d2c707234719343b851a188d619a42bd84848fc311d427287e0a33f1d7433e8656a33b15f4242519b8cfa22e283ec47320f9210e1c88842a3331a442ca84a0a32f021c3f6c8d90fd90ede352806b09610ed61da8407076d465601d813722c9464e33886caa22f080c88b4843840a210a8c8c8410ffb24743fe518f8b4e12c28c6c20504ca0914486d145010d210e3458061048d205610281410712091c0c288430703243440a437d870210041be518b894a16c2861c0772185462639187baa1a7113486951879942461620a84171855460e22487bea30346048c18ee104d63c228c1c26f04e23b6a8c0cdbf1b6a09b46d8517f840e0114117477b886a184488747758a0e150a387c77b0c7e1dd2385c70f0c7a1c2a428c91710a145f63b78cf2a2f7151c2a080b1024521564458854a2f30a8417151778d02)) (q (ReplayFast.packedGroup 6 0x1c8c3e0539b81b64e6a9cfc3c908a94e761108376a737033c0115399821602ca9cbc67923e54e56433878311a54e4e35b87aaa71f18249c753918f8a18c29c7d06703d2010c069816300454e364358828a71705c40dd538984aa43443958546a70f1a8c12a538188564e029c2c82311854e0e4448928a70318249ac4b318b922cc29bfc6b70e814df61f2808f03814dee0b5837aa6f308841bc53778ede1ea29bac4ad0cad4dce11d83948c5b174431653718ede34129b7c5d10c554db61e6876f0d6e3f4a9b5c85d10d94da630487cb0c5d4d9e2e18622856b0ad43ec535fa6be14829b2c41b0c02031c9b1c15d03bd4d8634e8254a6bf22b440f535d8cfe08c29add12d0f594d6606f81eaa6af012411753558cea08c2766c60903d5376621e83db08d136b6401882a9b573b346d6806500c636aa6d6cecd1bb201846d64ecd80aa015c02c8ecca6a7015c2628695010e248c25053518cea4d3e01f8232a69b065c92bc4eb24ad476633991d8a69719c43399008a6934b7c4198088a34300e498190b72341078e02181710396078c2fb534780da41d29a2c14706854d06330802b0fd61fa4873883d11c60874946841b05424d029a1c0871cf202229a0c68b00ae4a341238333086e2026171885d10114cc62aa9330a67f48448d0533d8cea1b1a99dc4ed23e549ee2c0927aa673049488c42f980de0be299bc675251d471602191c502e242a48c6533587120f42999c02909a24b12495c045046518de43f845883031fa4408883d0fd6081496e8389028218dc120892b03014cc64478482a65f0204419821ca617012498551c580864712847c681009a423a996c0490cfe0dd411a532b808e1242994c4e109214c9e340804d092d17a62b585e8a64b220422b53238562104236dc6db05614c860168086a63f05242bb521f804e014c90f531d8b4e1384497531b85160dac11a5319804e1a1c09693178e6e23e647c8084a62b1a0402691f28b4316842fb52b1a56208728d3c687234d4c4e02692c2a623012c83e530f89c647ca961c27d25854c3629d85f6a6170a4c33a930986d208d2981c34d26054c1e33886c4a60b19b424153038cd60872928c66d24a14c063468027025a4462284c5090db94bfe34d86c8a5fb0ce41d952b1a562058297dc68f04894be694087e8a5ef19cc27686caa5eb0ed41c48beaa5e701dc12c51458d1e015c09582db010a451412252f18d36139c36552ef80e64b0a976d2eb04b218ec11a823306b20b048728411073e094a975c2c706c608ba974c6a904ad4b9e1608410a5cb014c8ed92e39246020a970c7f1019542ce24190b30d794b7e01b834b04394b760308389048d4b6e45f88a6a5b319fc11a52d7867211141d952d58c7608ca969c67509d61a6c36552d18316053a967c295007e01a496152cd8cea08ca965c6730fc14b2601c866d258a0d2c963c8950fbe0872962c57d09094a0e94186bca4c71a5c93152c38d3a19d4847d1d704ae08d48478232a5831a0411a52bf8d0208ca95ed25f0a8d4aee0208490a5730b24119523588da48d487952b7807e08ba95ad0e707820872959c06b09d6028a958c80f106d4abe02084f101454ab60b584290c1607a2955c0390cc21af447a90c521ce120c892851105664652946c68b04d209121a4c7eb0fd2439c41e821d224a0914123841b06920a8421b87d910d20e5a29bc05704d2486a298c5310bda14da90bc03725194186354811304ad0be617c9060a42b008c0cc8122a3f748548ce418182820602879c063242d22d635390f28ac700cc28c85629167187c43b88dc8ac7158c45a88b3218a44a48fd52a986720dda953c6a704ad4a961578656a547053c01152a18bea150a94fd1b123b54a763228704a5371b6c05582b0a53306240115297888241ca94ac6970cde1d0c36352938c1649ba55cc5c30b922ae288fc517223d4a4692e8562a51f1d2c89e528d8afa1202945c66f0d8d4a262248410a50f119c3a6832ca3d301848f452858f66151a8d3c49f0e6e469a941c8f3250344a47ed527f8ec61e3a93ec6070a594676019919ca4f719a4242527987fe0ee23ebc7d7020d49de02092758ce6124a939c6990d9549c60348281014549be21281e8a4db11040fd526b871246e2934c5450a0e499e05680eea4cb0cec0a752638e921b12144c28900d2028a930c33f029d1ff630581e68faf1ff43eb525f850201a4850525d916e224292dc679246d47ae020806b23d549663aa86cca4af01ac49652558d2e151a929c9170a8d142e28580b2a4a3146424151fba3f6120a90ad0b32417197c35e51f78d4212c28f5c4b10c7647ca8cfd0dd1db1467628c911ea1bf437c7ed51998be2150a8c8c74d064d46360668022a27718240f350fb820e464412250df9142211c12250cf8e921b32855d2470c55428617790618d46095a498c44f20e524be35484b0925b1a6c258492b82021f4a492d23f0c55053684b814c84b309fc12c491d80ae463248dc41f20c1158636b8560922b082486f46cf8d9e245248cc06f2429245e34b920a91f701848f543ab8cde0eaa478c473233d23be236919891cb01948fb48e3840643ea46cc6732275235e3e290ce83b707140ed41f1838e07c20fbc1c703ed235630590aa8433080c10c421f8406087a10bc203042d0876101821c83bb07140ee41df838a) (q (ReplayFast.packedGroup 6 0x45b2a74c41708a5539e3019420a97b1814a5e54e5889604840fd54e38d4a16ac258525ba4b614ba9c7c42b271d538606f93d6a9bf236c30f53bf889e04443e193bf03f953763e690d2a9b7183c2ff861ea9b3181c3145103a20607d2a6bc1f71b5a04caa6ac5450bda18a2a69c111027d534607c81f6a99f044483950938b7a424aa66c44f0f7d532e0c78447075d532639180f6a98f155409854c58886338aa5dd4bb0a89530e0259396a983182c0f554bf8fce07daa5ec0bf03b9337e2e48cdea977459c0388540a97317f43104527807e0a349ea439b8a4a149c2fb439987360fcc1cc54b78afe0d440b0528d80ae4a32a5ac04b092d52ce01c866d090946b687991ad25b952c6873821aa39319dc8e454af9a76049c6a250dba1b60c1c8eb544f80ea4834a2754ad86a20872a55c065234d513e2d3944ea247448c12254a980da068a8e8c29923a142de33690b6a94f19b401c92c6a1bf019486f50b7807242da963d27b06a24b1aa52c039260a14448e454a3807219b489254a184fa0b4a821c017208542de24190b72249527e96f91971071437e34a90dea9371d3c8d253498cda4d2296fc66d25bd525e33c80470a56125aa31c65f0905517e3c685b885a701141694d7b8cde518a69bc04927a934d632387709a6735ec6998d3504be34da6c0cd8128be34e2a36c78d0771360e0898043027d35f66a882711ac135ee6be826b04ca35ea6becd8304c235f26c0d46d1b0a09846c0546d84d209bc6bd545f9a6a098c699545d8cf2123a939c7510d3a51b2169c67b05a608ca890d273224235341d5c69d075544868908d5104ba097ca4d5273a24209746a88d6104da526a890c25d036e527c93991cd224206dc0d585f3239a16d42fa925728b949ce0d581b704ba17cca2f94970cde13ac9399256a8bf525c12e945ea93f0974033806900d6527ca4bc25d292e526ea4d8d48a93f17d494a8548a93b04ec2a1549b807e4f52a4cc13b0a894bfe3a8866f25fd51a60e781d128d1525e6a682631ac14f5616593d4a92b44e490d531b8cfe4c6aa49c88d05ae524a958c66b06a24ac2a49c83d048952464a680bd133d523e4199116a0f741ec892548d8976127aa45c4e324c544fe3368039227e4492a44c5f503a2073409182f30a81521e2fa81cb0bde074407980ed008e14b2a42c2710111520e1308084a9031a3c39b84cb04c647eaa3fc04b02e151f61d08252a1f70b6c34790fa9b1b13046c6525da4ba120aa3dc6a5096151e632d82690d7951de3a98d76a8eb10642ff877aa8e741b422b52e980ee4ba2a38c4d90cc209bc98c546f90a22212980c4c12601145628a887aa8db19bc364546b8b1e4d4aa34c64128cf190c011546588ea1502a31c74f0d8d518627586caa8bf17d4a2ed2950a81516e34e86c6890343143e98155090149ce93985b4850f1a7414386c6a8b319bc38494578c8a1b1288ed11d019508de0248236a5c71fac04044a180b212821bac37502e123be97188eea2d7073c0e8865322d551561328086a3bf073c0e891dea8a71a5c2a054518c8a1c32a27c1cf0816103c0e681a3035e0ec26c6c4d90a7e3632a26c6112849512e2c4838300aa4782a24c69d04ad511e2d283b29b0f11d42a44d41886a115a69fcd410a36145c69f4d419a8214746c354458d124462847c6a900ee423aa21c0c703b951062e48abca87f1bdc37e8656a87b115ca1dc86b1105067e24484fe8337066c0cf8022846f0dd411b5439888e068488547778c8e18ec3bb5437888e063c0fd5435832207f2a19c191221550c62ff9420a85f17fca10942da17e187aa15c5ff284242fc31054298c4604c4403c80711cd509e03f8134a84b07dca11c8250c3d48ce9198548a843107c05e81dca83f3fbc70684bb2021507626684cb1c41506e7fb8dfd09b24012a0cc24d0769505e2d08542909f0f2c427541582d60df2a09c417276150466e88f8b04d23dba11bc67f046d503e2578548a7af10a49eb540d80e212c2a05c24d0aee1d8c1da540984960ed2a03c7c527ff1c949ff53df8f1a4f7a644c3cb078a3222a02c77d0f7d500e0ca81c0a6ef0f2c9bb540188921e3a9ffc44d0f814ff63be90f8a7f7182484453f981c2079a9fbc4430f924faa9fac6a704a94fce2b9814ea7e312bc3ba53ef8d6e30129f6c5eb0b694fae21083e108d14fa60378252a7cf0a8437580c7057d4f9611d82dea7c747d42a353e1a41a24bc1d853df832e0eca1a3c34710e94f760b2816d00454f6e9d787ac86af106c10883cd06ad4f6628780b2a7af05ac0f253d58cf608ca86bc67721ae1c229e9c7630aed4f4630493cf8f9218ba9e6c0b50bf207aa9e5c07304a5217e33d8230905b20b442f53c984760b729e3c6090c5d178630392048a47148c2f0861aa78b0fec1a953c38efa1eaa9e0c33307820d4a410c8531042077a9dfd20d0a8d4ef62fd85c90c354eee07090b8a77317242c353b185420afa431c5070a59213e3b784172762220422a83f507e60afc1aa8863109d4ec6426886127614ede39381130a894ed604d83e303854ece2b585bf0b354ec615f83fb06a94ebe4328928a75b1e0c1cb53ab82e6166a9ccc50f27311f6e128916c8dff1f6c46746f98dfe1be432b53a9923e1eaa9d3c8af124d4e9621580df03ca058c0b493590bda0234011914f027602ca9d1c4492743) (ReplayFast.packedGroup 6 0x1acc1eb95688d671bcc359830321a61c941dd8731169a116c20c8cd918ae21fc4408431017a53b4835881b219656bc0ee46b38de60eec63186b32b9a21fc440881b109a318c4078cd88d671bcc1f186b30776318c66c8b4d190a3054a648419179a114c07f887f2b061df48c446b38776116c43f888110362d3420c94bd10ae318c3988125219633645158a2f190a305438095cb11fa2f3407f958305ca1df43888507271252ec2a086b323aa14c2ab4c6f306722d34acc841926f21c946959569179a10d4309845910fe2204835881b03ee52f407c91e51a3556665a6841906725664ae3cc8518ae4de421982a11a56116443f906b10ae56a6ac495a9179956665a68419067232149bc84331a56116443f906b2b122f3439195988de7336437990d308621bcc3988b4d08320f1422b887f110241ac40d94bd06061c948658c57284256be2ec95af179a571c0fb55cf82da0ddaae6c45329d2106457b53e5990a2f3447e80ff2b0d1bce66c8c63078a1bcc22d887f1102206c426880e92071064a5e480f90ae1cc41a28b4d038a1064a5e8c8518ae0a8483294e7017a0aec2ee81d7057e199c43a8035066a05844078903106e1bbc10e86d327c91bce1e286f31e2523f660a823b19091bce5a68419078a116c440881b297a0acc39887530e9a1d547858f0d1e121b4c37986872a3e23f2ae5c44f0e4630545a68c850f8652f43be8d1b2b8e560aae4c7110efa5442ae3c0f923c9571639194baab8736cc1648ef1025a38b2ae0c1af221556fe07c95bd894a151a255c195095616daaddc7252ae556be39395aeab7317ac2f88534ab6f0aecadac20f06f956ce1e7845aab6310d4ab555af82424792ad6c20d2a8d53960c894e4ab5714747dd554b8e5e552aad4c4472996063c11c82dd01f207eaad3c5f9211156961558410aa8b071c83588572a8a21d2ad1c7e50265492e0c6924aab43019c051559f85420af2aced16f20e5550e0759542aa07113ca81559b884e10441bb8227229d5666213844906720734a88818f21521e2c3c381fd2ac60884928837702ca05b48b786410ee1427e84f882aa2df04748b75597880e1f0aac1c86710ae08ec1e19582ab2b0cc443a42d987f60b641ca5593887607da90cc11f243156460e7833b2115046e2e981c0822b046c08a558f844e05b41be553b8672072c214816b26860ddc33f953aab1b174c0df558b841e0ddaac4c0ff0876541aab1d4cb031e558c12b5389a7d24e22ac3ce7727d23bb2ac2c851103d55b61e7956cab074dcc1fd82dcab03459c0039164aaff1dc41bc557d884e112419c816b26860ddc11082290ee2191c3c383b1076655ee0398256aaf307442fa85410a8a12a409155778ee20deaabac16702de008aab9c1cb0a0e182cab8d53d0a8155be83681f0aadb0f145f6556ba13a1162ab4c18f29c9559e83681f6aacb0f14789515fa2be2454ab1c06f03f9558648a806f20e5557e22487c2aabb15dc904555b8c1648daaacc29f0821555e1048656aaab10342018378822b0454011555382ca008a6c3c4771b0d554619e8768aa9f0de41bd954d809208ca4d7c9ad135e195aaa5c44d2a220a9c09094e505fa437417d55498a1a1b72aa3c33b0045551616e838f03e1550e30581ecaa1f1e2ca8747e58fca221aaa0c5f10a8154fe352878eaa7b43e42fb86a50ec616ac3c754878bde17d4a438532aa7743e4a9cc44d0f161e1c95255379e663b741318ef0aa6b39d473982631cfd54be0f4952f03d54a9685492a5082154ce198840d072a08e417d5531808a4b32631c43318c554be02180f091db427422d46b39df23bd477e8ef70da61a1c359877f11d954b611d8e7498c710c4631552b867a1042a94c17d03e1549e31f863b0f1d5496a56837eaa47240441a5521882242a41558656a8cb11dca32551f920e1c5a973c42706b24b9aa8ec06904a5546e869832caa330fec16f5517815e0ac2a8ac3590821544e3889511889e1f0aa87c7870cad5436388873eaa170aac2845509874a442aa83c61303ed541621a81f6aa0703e48395501888e10429d6c17327594ae602292b8a9ff05f4a7ec61303e953ee2f8852ca9f34afc119803f09fd52de38882dea95b103416a472185c6215c43f471f8e3e1c8432b54ab885207a20c0c06103014cc62ad93308fa312d43e8531989b24c622b1c4b50ac54bb613d92eca91b00d4a5b51ad8d2a46b2a3cc4bf29554b1e33592c6a1f7017487d54558d1651e29dcc05728a94cd62fd93b8a5e7099499a52ef8d524bca8f8c05f23e1469e25f91a684fb09f497751fb899647ea92dc50724b5424e3079092a91719aca5653df8ce6522a9bdc05929194de622493dea68710a49bd52c5804e4d0a928c42726f114de26d8536a0c301dc83051ab80624942468c0372589072602391aa828707240a146d58f621b523d7c7af11a11d6e3d7875a8a0b11bc28254f7883e53ba9acc607246d4c1601c9304a4e70a0c939534b8cde4d2a8ecc69b23b1470e26891c2a4f700dc93d531d88564d6245ac5a911694bae14592ea9f9f01d498e4fcd9f9e1e443cc87971f9923560e588d4a96b19f4a5a52bf809a4afa9a8c29526a149de2789276925f01dc4975177809a45daa7ac5710cad53ce2209432a9e317f42a88620a78b4f1415d54ef8c0a510aa76c60508ae4274a2154eb8496)))) (q (q (ReplayFast.packedGroup 6 0x55642f140fd81fa2d32adbc16d2ba103f6ae380fc842b085415d45e3883e0de41bd820f02a2178aadac4432c6d35b615082ba90eb442c08b819a8bc758f40eb421582a256d20bdc04722e903f667c81c501fa10842218c852c7e107c150964d2b6e0cc419c8867118a05eca79910b02e6336469584370f0621d410a85e30bce35b43d0859a82f70a8420f8bcd087605ec66c55cb88861f1c9f555b7817a107c9f288191096572cadb564d817a107c9f2837906f6083cb1e95ca81fb03f4b22564ba2ce001c8ba5649889e591e88587230a0e54449068540ac8b01f467c55c38672570ab21c5172609590635a8740abaf1104b1b55cda5d2151a38ec43b10ae575c17146e58f0615ac2df817d0b3503f6210871d01fa073422094f3190a58fc15090a920fe55848859073030e03e45188b4d19b21b9421b885705c61c44a88875d0f1e45bcb0195cca1fb0ce49bc46ffa1fa021a07ed3e5190a10845e6964106724de4b1f82a1169a375c695841f2b12209c40d884d01fa1bfab20cc85179a10ecb1f82a1169a336420f817b0dcb2064372563fa7ca315ab1ed58505751c7609293e50e3a0ca2b1dc0b10a1a4c8a6efc6770ce21d5a6ebcc57017a2d326e4cdd71b9209b46ef5639ac1a4a9c1d9471d888658e2284c71d0a11561eaf78f092b0e09a46da563988421f1c23456378f8e4e82b1ad5ef1b6a3bb41348f08ac071a5cb0156338776116a897d12f110558c63c1856b2207184c881562fa0ba04d2b16d167000e454ab15d1f50a9158a60c681fcac4f1e9c2bf87aaac4b12942d95623a8f23c0ab10c2631dd91f6e0c987daac3f049c717561d8f821efc394950eac37034c0595619894e151a37cc6f92a92195ab0bc5072c01585611d8efeaa5b03fca9656138e5e0beab08ceff07163c4ab07c4b91bfd583619c83aeac17442c0369072ac13109c0b780e503c957ee21395faac0f141c2a452258a861dd49125605a27a1b1cb01c6990f8558062528540abff1dc41bf5541aa823792afec66f0ce25492afdc2290ce20de26becd7d1a6157e69c393f50f8557de03380a30012048a38bc7110e2d57d635a873eabe715dc2fb55f1abe209ac1328ed8abe336cc12f8db0abdf57bc13382651b7d57be77a82711b6557b67a08f430e663cfaaf5c6992bd31e3c31f86c6abcf0d7420855e5a2de0cec20855db8476576a0fdc339031e07eca6555e39f3e37941358f7285eb442c17a9072abbb09b476c41fb87661a9c12b806f03f55766213822702de0dda738c06f00e639c2aebc7110f814f96ae38cf907c24f92acdc44308d14f96aee8bcd2b8e33e417f8c85063234bc07f93e5087a0ce4aeb8c15084e049435b95d92b360ebc1d9878b04ae01bc6a28e7f0822470416086712aa9566e19c8a310312064cacd81d102463512acdc4270822566c0b6914eabb3571c67c93e5087a57629f2d5dd19b2575c60a95c719f20bfc1e393e4abc301a495355dda0fe571caeb95dcabbf01a48eb55dd99f2305417f88fd19b254ecaedc3c71dd957662138468abaf571c1888cf8ab8f114403e54578cde515c38255c383420ecaaccc4490f1a28aaac6c0732465562e075955aaafb46642d95545a7ea434412980730b6d55066ea82631c410e4e16e83fb072554ee2279560aa670cec0a2837691fb23f466c54ad9d0e04ac79e508581ee533488590730e221df40b980f921094eb607c82e2a6871e343e1515f888e442c1d28a2b8e461f0a284c6f70a111bfeac582ba8ddb109ca5683768dcb539c69346b38dd63cd219ac72d21f10bd60c3916e81fb05440ed86031a4d01f6359807d01fa0ce40e58429088a10440b583d706ee4d0c33f8a312a720ec417a953a81fb01f435983d7067255f462b84172b8d01f6359807d01fa5372157c56b02fa440a109c2af2a9103f60b58429039633645158a2f089a1c9421883c508b621fc4408885110641ac433884d100644b41818c57082e08045e692132b761df468d80c122be03e407e80fb2a66104414f82bf05761b94376820f06ee0dfc1f1876b182a1e9c10986af04c60e5419a83370dfd457e0f8813102e605f42a78d2b1a1e174c252880faa8216ca3c0c6b50f591c5e3be87c28dbb143439486dc80fb203c03e86b2854751bca094273894a13da03ecc8519b20f1463184290396116c43f886700fa315c20b82a102f62f343918215089e41cc3e18411022e117415842158662101ca19910b275a34aa0bdd06b01fe55142f181f680fb33641e28c8508b62214424887f10ae41ac5178a2b0e62318cacc915f07c623f460a958d179a03fc0f882dd05ca560c0ba817b054a0a8c3c0877f0e2e24243e988eb00fa0854139558d8396113c16693d6a2bf321466c816b08520ddc107822111fa3054139807b00fe343c8af8bcd01fe56240f88d2b02e656328afd15f2b8556664338c850662101c39187c30efa4dcc18a8c148d671acca6e9598abab55aca5e55a98c2641ba9d5c77d27555666359959907ae0ce45a68c850f9a11249bc8419086634ac6bb95c708b2109c43f841120d6215c14f95a8aba7088c1bb55d184460df2ae6c09520e1572e0a881db03ae180c05e8c4aab331acca6e9598ab5f1df4909515f889e4e1c8af9510ab331acc407c125101e55a61f1832c901f1f344075565817e417a407d56519b11bce07f906e8d67) (q (ReplayFast.packedGroup 6 0x41aca128cc699875bcca268439152e30b4b6e8cc2ade72dbc52c96dd17495bc65ae8553149d5bbea3981f6addb10eca2656eb96b20f1c5cd56e9886e51345d756e7878a2db2b72c68f10295b8e21980fd16f131d62ac855318e95b863e38cdf8b9a337ab6fd6012a7e1502b6ec553018250a29b9c43726e54b1e26692c6adb7172453c4ce78bfa17ec68b4cc78b9a2ee25d4cba90c22331c21c81f720d6236c31085c31542154c6734cc78b86331a5d4c5c317512eee2e48bbaad9b1c8c22487c3067210a40b583d71b0d5b2e11995fea84b1844a82515f8c2210d4a124d8786f61d74abb4167adb6059c22787232a2210a40e590a92d95059eb6d96cd0852072c22790a90e46544419c87871b0e104408e915f2aee059ca32914eadb75824b6656d18aa6568a6c3c7231b0e5b42b6cc60f221d5b2eb65910aadaf0cec8b756d5882e29f2ad1d5a308b55b4e2ac85531a012ffe2e185cd17fd5b460fe81990a1e1512abbc67f2aed5b3e3078596ad9b1c8ca88844f0852072c83f82012866421c22e89312a2e54ac3c786a522b15b2e0c882f50ca619243c756c9822250d2b5fc013000e05c2b20c54d2c814276a7b909d01f95af622394cea9df0444498536b818e1baca774395997a5af418b90d3190a5b24b5f90d308861efc88287112d7a5aec60a83cd0efa2f3421d8cd918ae23f419982a105be4dac1ca56c9ad7a0c5cb5f8c15079a34bcb5f8c150d6e0f6c62b82111db64d5478456c78e1e3deab62c2a105bd5b0e95f885f2d8345fc29856bf863a5af285ac76f21695af6b5a8ac2ad771104a6756b9a4624e1c3dd56b7a2fe4d5c0f256b580fa5ace3878f652cff59fc65e56b18bae1b3aa4fc02d293d566e212959aa0875a148218656a9535aa4a5455cfab9e2fb45f183bd17ed5abe07283a982d207920a5c3a9029550f6218943cad5b06ac88556ab8ba65892b54c0190026048a296c5070a5a14c42f782ccad4f097c76e5043a086007409156a58a7e13d2b0fce772c3e36d2b51c1ad1e0d448689082d490b7108cacd414b829621663b283428bbb0ccc20e81c5054210dc171880910b2216c2ee881b109a21ac0ef82bb06960e5a9c6c43927194d8e20e860326c5546611d83c72a324dcab50c2532a3a01cc0dc569f838a071c56c56998c1605a4b4c46db83121b6aaa1c42b2a855a763668f52ac5f02fcb1794bcad3711048854355882a0d52b4cc0e703cd5a5e168832aad2b12bc03c5629a2de58a401147d58d4a1f52b49c56b08fa160ab48c2a108361f62b47c28307695a3668d8c570dd634baaacc1cb2152182c46a850721365562b45c3bd28e55a260ae8ea2891b1234298543d877a50f285ac41d216a5972b43c5d903b55a1600d801502451c5638a86ad0e7d5a0e3c185bf0f515a063d9950b2a1d59fe3b78d26acfb195ca87872b0f851d9e3b38573068559ae1de965299933324b358c9c99930f2c1e08cc886830d041d8435386660d4a3b4c5750ed159ee00c800b01dd59e620c8458acef597469355d58832575285ac15d216959d601d80eeace70cfc1d956718f1a484a48ec4c50d2a2472b37c3cb29d14d0e2249342acdb16fc9bb566b878a323aa77d3b12b0a53bab34c7c721a5599e21a80fcaccb0f2c22b46db867e53aa17bc2f70db5598e21a8458868f0d1c15d42e58cea08d2170c2e507ea0b82b30c6710d8e191c3b9565f8dbe14c2a1ed43d11a5597620e860302ba076aa7fc43929fd591640d81daac4309bc7ea52c1809a4b029c6c17d0c260e5c9c681f4ab9f573c64783c91991573e1df83c3193942d685a8354aae3011496c5539ac423c229f2c04500860dda99ec72f2ae149c620b82bc8db3105c15f45498db215226ebc011000e03c257bc2232b9d24ae01d927084a310a4b2f407dac8a01f4210843f15ee0f4c186830504a1178e39a8f0c84a3305469786b706724f9462b8a31145a01f4b2f8dd7169a178c12890e503a2073c69d802302da24aa2f1c3392c1a0ec43c5965d267a354478485e30ce254e299ed5f1267a57bab2ec1a52bd3067401f837695ef01f4b2e8cd900fa10fc9f28c57061a0c146978c15078e2bdc9568d1b0e161bac7854af799b230541e38d2f0d6e3c24366807d27ca2bdc39792130a0e580cb0095e8acbf05ac49593d6acbb119c86955738e5e55ca57bc12501e62bdc717562bac560beab2dc06b014537961338de4acb3176c2cd565782425956283872f0a89594e2188452aca319d4338837caafb1294abe564f8c9a19143c7564d8cee1c1a438c871125158fe353878eac7b0ab49ec419d86ee19fc1194199833a0664011552f808601141be407d80fa58f26d9cdbf1b66098c6d851699c5a38e46cd826922d10f7e2f6850f2a5d01f69f2807d024a0f7c221846727420ca28b4ce2d1c72366c7158e351c7600ac330821d09b2439c47a945495ef45a457b80bf18851b6e05786daac7b01f49f2812507c60c92151c2a301f945a605e9168ac6f141c3918544aba7206ca10559d8ae617da0b7c42902de574aaacd0972b3903f620b845880fb4f9403e80fd18ae34bc956870b1a361bac2aa8f3480fb55643e3807d11ad574606094c6a6eb15142a3850d26e924ae33f892b06ed19fe1bb867f06f55566aac807d2ab233e2ae3c7230a0e52eaa80c3392a01556607e84292b3536b66d6812e8bc7) (ReplayFast.packedGroup 6 0x1a16253853b093203e48c086850b7613840d4837706fa5c9420984050c86053490c85f9009e02d4b408b6122be2fd2342d181068a13fc0e1804b2e5245d44bf8933129202f48b44617a476109c192419f894e1c8c29d960100e21f1c0b380990c2a1d543a980f928ca081c0cf84270606445416482292af2552432b952b085e11243da94a90d0a01ec27484e50a62339c306875f0d9e0eecb9b8ab917525b44ad1845b1776185cab34685a5d214242dd84e10a62339cb7e88752e1e561c5278ac70d0a2d7243acba514b22b3c342c0bf2de914260dd83690381067e29d960100e2185407c9465064a4afc226921302320bb4109818f2a4e08cca7c8045007e16ec2988ce70c1a330c99e915f1ac23534698826916cd063e103833907ae543c1d7822d253104866d995372e5a23c204cc7550ea61c8ca3281670f8e113ca888121033e15042f880990a120c54342818f2ac20f8c14e809510ea06948854875822e0df43ae87710c8645bc9259264831f1c8ca88844f28ca1854acc83392a121e2c2eb818f299608249248ae7037d1a162f88121089e0734a328207044645bc19d963b06de061c0a7450981321c8c2a085070242113ca32832510ea1424248848f0cfa426a284c72328ca113c090832510ea073421390a901325444398850927121a14573837d1b0e44dca19952696032c046e78dcb04c609bc6e44dcf960209c41338dc89b97372c1348f6896032c046e7825f04d637226e7cf9b04c237aa580cf771eda09946e74ae782da05948b74685a8ca04841928875039a109c85485410a0e415c3be80f907765ab4ae0910b05ea50cc0d39527064a109c8548ce7068a009402780b5059a0cf489b86570d0a2b9c4788b011d72198410e883121ce241c47a86bd14da409c8e9902494db15642a58a6c9d733b747c38f7f1ed63e0c32f94789603408c7c28e171d723fe4963903c95cf337c55c845b10fe2204442881b10062c0457348f191e23ec4131826f1bb93ec66e682691ed523c67c28e1704c23ec243ac1cd084e42a416082272bc914b676f8e371e323cfcb9a8f3081331c8c2a0850720ae0484a88844f28ca14b447892152ac2026424b864310ea549a04cc09907c641c290ad327089e1e1ca84878b242a54961be867d2e49485608e81170242012c24b8643242a442a478c0a109f114b639185410a0e17c482b9511064a109c296932711e254943ae95638cfa1dc2a92d3272136125cb8e9526a137109c023804b2a4923c60e6844f21520ce4a84878b11e20de2296c1cd089e109c854872328ca13e404b82f48a131c8ca88844f067254243c59562833f1c8ca88844f0eaa1d4c0b3909b0a5a591c18a8723089e544484d86a50a76067c272848709c2122486383150e465804a88811d022e048422781cd28ca1424b6f95612c9e545ca9596d72e670f8c14e56d7a5d61b3aaabce37116b3cfc7988f431de63d046de865b00ae4c62284c44f0f0e542445a9555053a1424aab48b5840e09e490a960c833f5444227853122ea011404c819f2b8254bc14e88b522155a06307861f11b62374462881b2d9e07742b58b448a5b048422787c7064a591c0e6844f084e42a429d87232a221d4ca3296010a5a121c244968122de5b7ca9f833b0eba0b04b99452d839a109c85485310a5a03a4b6b509b8a76073430a860d261a5c8c3b1909b0aed5cde7a390a31e895cd67a194811de52c7e3919599089212c43c587c2960304c426b812e95cf423463081dd16022b9cac18b1eae6705941bf57318b861724676572f8962191c2bb572d825a2ae2b95d703086a5ba2b69d7032da65be2b94c16502da4862b93c33b2e415c9632b8771040e0df2b91c5ab26195c860b2814eae3f14ec3ea571d8322174c2d9571b896245eab8cc1c1037a025caa94af1817e2bc24ddc0ff13755c5e8af96f32e115c5620b89b0ae2717f467557119e0e3cfc3cc8f4682cf1c8c0b385450bda4222a9fc7c32a5654fab87d6330c3e1844b86c60f17955c2e44388af2da61882b84d12f08b5551e21481cb2152551c2085707838606e42d385d6ac67239c4449632ae0b2ae42528aab8b92173455556e18f8e5b842e185c9094a33b2ae3d6fd2b8d562e3d687ab0ed61df4acb837eaaff191c31d8770a10f081c106957e87bf1c04ac5416787be059c18d830308524f5c84385ed2b895c0e2e48bc680ff188c47088e710062224b7e970100fd5bf6b7e944c80ff29645ac8ba300fe04cab80d15f2dff5bcc22d56fda2be10ec21c8c5eadeb154ca1443dfadea0f7ab7dc0e129815bd609c93d6aaff1954321957eabff081c32a86432bfd0f7e95683df089a059cac093d694bf5134b668a5f2b8d5b36528855316e5297e20b96cd221e183c52f56e7a89a188cae388e71112116c07e96e6add3339c66396f903e241ac43f845901fa5b542a98c46ad9b03f444388af0c46154c5df55c799965ba45be55bb90fe41aca55861103ed52ae2e18bca87bf5b340b3842903961c8c85487c329561d4cadd83df2a560ba4b7a55bb8a0e56ec30595c70a650f7e214872307be5b7c2a086a500e2483425885a502d64f5c8ca81baa95710a4089810f02165194b7a9575295607942f585ed01b25b7c2a08023241a4992b7cc611086a52fab7bc5c914b95bd621481cb0c9a545ca9556f3879e2d9ab6ec45b10fe))) (q (ReplayFast.packedGroup 6 0x519452f820923ea437403b91cd2e322c7a52fc7230a8e484c352844d1262151428785f123ca339ca328731068a0bec206840304160d94b82876900d6297c2588cdf01461e14b81816d2aee18441dd970b08b5297e0358a592bd20694b8c4a59812e06c40d592a28ed345a41b481290c2f049c6dd43659cfa3cc47a18e371dbe3cfc7798129014e098c87d40af8f8e059c03f86150e4647942a387550a8a143c28685f528ca02bc226921306061a9407983650b76169492085d70952185c17391f521ba4734253836f0371185e226893119ce0bec0c7840d0806549c3c7875d2a9e0eec30b8769116a184430f88e71112116c55348b5949e29623b4cce70ed2184430f88e71112116c43a8f331de236ec1348bfa90eb04a40958d9a8ed3339c5278bae86cb1c8c8f293270a8a143c28685f10a8e51941b2920d0a121d7e035803f01450d9610384a5095213fca7c80972a4e008c19c818f075a5c82057c2070c2a1c8c3e3807f23ca151c3aa85450a1e17c46739465064a4ba416482c10452089c1b280af0b761c8c2a285f5084e129c498850f0be2151ca329619094a12a427486f92a7e008c19e842f02ca053c0b981af01322994b0f95ef16cd1a1641281f486d339ec712812d1b410d963e38325044e0b24391807f0a8e479499387550ea60d943af965b19be089c10385450a1e151ca3283690a12070c03a907486d315142fa8229040e24c42f8946507760dac973836908b61ed40dd887f2aa205cc83593750d091d7e7a08e7d1e6238dc78c8f3f0a3604a42658aa886cb1c8c03f85450bea1f1c19284270582129c11382290a8e4794993820702ce1d54498850f0be25194b0c84a5095213fc37c953f00460cf421787b502ca1da40a7829102e65c44b98970320b241ac43f95b308b21064576419fab3224ba057c5d7095e4dd42d38023067a5c8204cc611284607d203fc1670f8e1c8c3a98755013201fc18a8309033e02bc8bd806700de5cca116c0c1017a2b4a057c723062a0c240cf96a92d0a592c038812300120744057954906ca2c7c868822d0a6247cc33e9733052e0df40d986ce8a5b10d4ab3422da1a201c409181d1001214ec0cf96a92c96185407c8ce70c1a124411685a10a5a337cb69970486cb14eca3286152c0208b4306853109ca121c1f1829d21a21124174d50f0f8508b629d930d0aee0cf43af87630f860ffc1f18378833f1854145828d044a067c2a0905722f617c4283806d264e13e40e085d70b721e243c29042833f0894b54964b0c2a01c409181d1015e55240cf93150a621834986972f095a15c4821419f80e2048c057954903a214ec112964b2c02067c29884e10a121894a54836f094d067e29d960100e2048c0e8968501f2519430a8ce70c1a4c9cb8f84ff0f8616ec217844914be5b9a03fc7c702ce026430a87550ea603e4391819f0a82141c6738365163a01fc909830305d20bb43be80f3045a5684020816d10ea16ec2eb81b72b320df4661876b2e2d21d6391852d19be0d6c1dd81bd02e65caa116c7230a82141c079844d19ce185407c94650e620d148b4822d0b76175cacc8cc322be2d9c6d99537025a5b3452d80c7147108b607c822d02e6048466f835b2dd20eec6e7843516cd048647888b480ff0d9439185410a0e339c28785f10c2a03e4398834502460c94b16806d00ce01bc21382d522d2103420487c30efa04842dd85d710ea56648c0807f2dfa5bc243ac5bb07760f5c0da96fd06fe21d45d4c76b2e1104862d9812117fe22d258ec7c702ce1d4c3aa8099033e0d9439185410bea1854a328207163a113490982e917525ca4616803f2b4130b60e181b90b52175a5d4c3632a292c762a0850719ce143c2fa85f101f21854091832500da019c03784270582129c28485bb0bae01fcb7e85b92de21ed49739586894f0ce494443658e461504283850f20ae03e4a328365094e1134909830305da2c7404b8ba909ea06dc0d685d3036658341be8bbbaa4e431a5d4c5070be2125c321867d2e5248641be833b0356053a58ecce709f213f42dd85d30c2e24cc661915f2de62ae2499c78b0f0e58340d495248c2f339c1dd83d71572330a253c123064a58b40038067084e0b5427c84fd081a125c33e91472aa90d962a085070a1e17c4a328207264e13d427c8067012e06b48bd972904274994011419f8f8e059c04c86150eaa1d4c07c872328ca14ec038819f163e47d41098617089a484c18182e90d4a483425885a5045a5684020816d007606f429883bb0c1a4cf46ae835badba337a116c1c106b606ec1b2972902da104432191751aca521c6c0848f1a7e2632109c071163e14ec3919465040e4c5425392130606084c35284b10f0a195c116946922ea54f4298860c894f4c5410380710a765194b5494bb02460c9429881d1015e08a43069549261a5cbc25694f4833f01c429d87c702ce026430a87550ea603e439194650e620d14b00819f0c2e484c18182ed0426129cb6f8655067a1d74b94837f06fa10141dd953d0bf2183458e893309ca025c8ba8530963b16ec55c8baf0c22513421c8c2d152e50bc58e4ab9a2be293e22d8887115e2f2c307861e926713fc0dd852902e645a409088b52e62116c43f906b0d0b4164a5544a7a4261df408c844d094e01c419c83d70f0e0ebc0c48685012e069401186432e49) (q (ReplayFast.packedGroup 6 0x143c2f8854728ca067c3aa831b0b2604f403583650b7627e452f8213012606f45348023241a54cc1ff87c2842706ac049821286cb01ac30a8a4f06c92a86ad58fc486cb024c53483650bae16940d987c3080e0ffcaf44a6980d6081c1198a5f004618ec19d92d10961293e0db809306ca0d8c1ac8a4e8b271c8c03f81210a8a143c187831b0eaa063c2a3819f277e059c3e38615157204fc05a80f5008a05b4b8383bb14d2164c66f4a6999ce18545348aa10c22187c46f912d17f623c42eb85a50f860ffcac586bb19c52a865ac8ba515422e8a534c0af158e116c3bd9537110229a440d81dc958f02bc3bd8a53158e2d745a88b53086653b24fcc5cd0b9227e255cc449163e0f5c03a960c949f06ac0d895ff2545164e0578ce708b6220440d81dd055f1734598418f80fe0c84391807f0242151c25284a9093215142808ce702ce1f1c04e818f21f21f0ca888a59080e0ffc21784490eaa0c6c15785bb149e0fc41f780af175e184404c861f11b641ac462887b19ee164c55c4a4f949e2ebc308861f11b641ac499cccb29fe33da157c4ff264e2d04b98883b08b221fc83594ab20b205cc15783bb126606fa157d7311076116443f906b29564164157859116c317246914b4191e22d040578bfa9683339c5278b4117ea1e0c5f4483b88321d762e18b48831f01fc04e87230242151c25284a92c3212642a2850f0a1a17d4673946502ce1f1c3be87b50eaa0c3c18d8a5905621d742dd883b0826063c8398b4199ce293c5d786110c3e236c83588c519ee2ae62cb94ff0ad63312527c77b14a6293a0c7c5bb0efa0f5cb5e818f160204fc05a968117ea1dec5b0475d856212a452c877d013a1294a3284ff264e2ae43c795272a7e1d7424b841302da0df41dd82af008e534a157cce7055e5cc422d88811036170c2e48b411892510c68942af91e2293c5d78bd517ea2fcc5f4861108760aba527c77b149d2ae61eb960d15720624a338496963b3cfc77982671e0d2ae6006848b2a1d2a5e021955294db2c7c868412180fe0c840904617903653da1add00f2046131c70541218e4601fc089810f14b2185c09d813906361d543a9810b022203e430a81670c1a339ca3287c7024215042f8835b0b76175cacc96fd14a629b42dc81af2b0e3c2c7828e2f0a362d72536cce72dfa1df45d7970110fe221c4578623152e29b45ae4a978a962ee2536cb81173a10ccac14a6995a2152c5694a59a7124a9caaf435b8a120d6c1dd95ef1313070c0b68165004617344c445099e7e36f4aab82691de5048607c87230e620d1430a819f163e29b452c930d14d21f0c20383ff152e16b428481c122d20eec1ad8120952f12c4b9786470c76002c0a496ca926752d41bc461780fe04ec3aa811101f2339c3e387230c2e415c27c84fd264e16ec49987c3085e1124a268a530ba62a5a499c5bb00fe043c089811101f21c8ca3287c70f6a4a9c2e98ab92b8e0f5c4994ab98b76457c55c83bb1266294a3b1cedb05723c2a30bc07f027604e418d87550ea6044c08880f90c2a059c3068ce70f8e1c8c29d92e9094a29b498687630f8610bc2248617289a294c54bcab9175d29b66b28d691ab235846a68d311a76196c02b8269263129a629d85a10bad296698686a52e4649fa529d6eb079e0f145ab434188921e1c1a049f587ae068a30bd731015e185a3b1c7230f6a1d8cb6f857707ae0624b0648b582da013a30bd5bb08b1067e0cf91f4815f106420b8afa80ff059c391807f23ca151c49880af062a0c24079861706d20a3414b88b5248206cc3e1840707fe0dda45ac07f0e46059c8f285470eaa24c4057831501e60c2430b8369052e01ac14682810a8a143c2f88ce728ca0d94b7088b507fe104c3e180a1012a5c0c9068611086a06f488881650aa615644fa8022916b421c04a802306760594a99814e8ed339dc78281291c5d185e3e38ce72e0a2a9cb6a877b14a6296c51c8a5106e710cc84e436986d221d430b8e34815f1f1c0b3807f0e4647942a3875512621d4c2a2850f0bea339c0578373084e0c0c9748a590b761da407782c3094e20ec3e18407085e4f9445a84a514da2adc54b94c514d22a862a59536952f58cc30f861114c929b66738a97298a29b42ac96fd01fe54dc5ea4a97ac66187c31186110ab22ee245ac3bb19ce5c3c58e88b515422a5c0be8098963b29b4b7e80ff013231b40be8c5e94db2e945ac85532a6d20ee25387b50b4a54fa3b4c4270e620d1491c84090f861a942d2924110761da48c08a6e94b31c8c03f85470f8e059c3a98755015e0dcc18192e923ca24c42a2850f14b203bcb3a8043008e13fc5368cdf037605cc0e183bb08b621fc8359059198d29b673e8f311e863bcc47882db14da2f5a52cc72300fe151c3e381670ea61d54057837306064ba421391e51262151428785f128ca1cc41a2923906ca1034204820b2e0a1f0c3b4806b14b2361c52fc03d2aa5296603586a52e0a339c39183bb14b2129466f963308b621fc8358cc70c2210d40fb862101fe31d252cd46514b25c6a1b9c6150e4647942a385450a1a17d4a32832501e6113490986a514be169492085d70952138458e820905ce47d486e91cd094e543c0dc83730d052c7617d840d080620ecaaa8d870eba06a48b6878e9077100c20681b507ae20ec1bf4a5fa4261c8c2a2850f0a8e) (ReplayFast.packedGroup 6 0x37d62678e02945311d42398a291bea380425a8e0a945311d42398a29098213347f14a2988ea11cc7f684bb201d1a1630884390d09277e50f86071462174c30589650b7628a42b5860f29b6236c46e88e710ae231440d88892cba277c51484b308ea11dc3ba854101f21c4439789cd29ea27cc21083e1088611a43d982e1047243b44f3823b0f063cb42cd926b1e2157ce51b855d128957be289887aabcb112c83947498e925192af1c60701dd571e3049096ab773cf425986490c821d5436255ab88ea11ccad58f15097e3c6aad5c4b509963ca2ac1d58308ea11ccad555b789a6583aad5d5ab1be212f46f955ab899212dc6ff558389a2560aad1c339084e4e72ac9cd592b263cf29afc0bf26bd564e3139096ab1711d423b81110a85561e28d8f1cab0711d423984d7098a3f8291ec39f247955e60938080aaeb014c09584d9010941f602a907caa53198435e507d805609ac04348ef80aa23ba78fc04120f93aee33295289827304c79f8f31097e3c9a74cc6bb0d6a2d922c6c58d1d761644796458d8b1e16347644d0d9a1a3a642bd8ea29a1b15fc2be8f1e9827304c79984c31e49304e26a84bd1e51223e25a888f2c85245e2788673122d30066868c130d6a3002686c6b70d763432242c039090955c6276931480bf017c0948562aac3017c90e5529806654a2aabd1290d124deaaa9c05924354c260249308a29b09948a65551a2524dea378c6d30e661bc2a23d1f5288e24baaa4c05524b954fe016911e91ff23fc37751cba3f2021a64ac65f09a6472a644cc8919820f0464a5539808a0b24a98c13922c91f5623a87d486eb01341ba552f804e04b404255298a3a120aa92c4b32629497626993208acf145c332925d0acd548656286eb156d545621281e4800312d428b8665093e000424155098cea0a3c1658230aa031cd436982b90de146462339190a2471a2c89154f99b6609bc1348ed8a9eb10cc22c83ed05c553b621a861122210ba622282e8a98b0f14b2954a986d655c28d6c25f235920ce41993028007000c0404985abc6099412f8dd4930726144c383bd1305529614794a4a90700aca4154a5859254c28a5c69522950a5614a82d29d530d44754548b9db63bb41308db4a8f300e410f546985723702a33d56b20b551461ff8401241a33fe49783ae956b409481a857b1fe12ab667f8aad0a962ad267fc5590aa633faa21d4431ba237b412f8de0a887510c13582651edd510e7bc82611f3950962ab855d1551508e3758bd2a7c342fc30e53dda45618729e2d1c703e94efe35b83c70f594ede22589312216061c08a53758fc623829a7d10d0c45249e4658926a6831cac2a0533d9d724d9a98cc4152cc94b4630785c30c3d4b1e03794488dcb184c3725131883244c2951c4392a511b6e1ee86da925704f4495529987c656da944c035291549fe08c963ca4cb00ac76e4349806a0d2291dc269268112062358480a473106c9e252358cee529290ac063246947b623591eca3a701d49f04b39967216f459b51cd8a96188a84dc4192135468e2d38fb0a2eb37d42658e16a2d3151428780f4a28f107c0ee5131883e30da45ac227116943ee008800701e943a62e48ad4a137489c0ee49f982ca27e283ac0ff2dd941b621a9130a0c303fcac94fb180ea12c27cdc011000e03b2342c6850c413e1e64085bd1905124e02384929f0b43742d84f8397d2124237cc65705561be26c0cd691bea360470b4f7f8c7612c27bbc41f03b53db610083249ed3101c1ff83789e87188c75cd10d08b539f600c800b01e138de28e8e349bd7154c2ac8b2e9b9f134c7f64dcb839a54026e4d315059214c26d0c41903b935a66b48ff9097640626c0c4b91c0135a626384d31fc53536a97916493f315cc4fc4b5daca22d7269fc5590aa6172467e4d358aea55da663d0e9091e43fc33e837c998b19dc8d1870c998734d4aa74c758ce219d41bc4c6d8bf633ca616c04b06f92ffe83680fc97d3013484d4bd5883e53b25aec23316b92e762ff85fb148d0cee19d833d2be52e0695481a296fb10a4ad6837b06f2081caba4b5d833a44dc1be4b5982e602625a8c20704120a725a0c431221d2cc65288a3929ee296a564c0bf15912b1e30887e703e52ae62e68d0a81bb03740114a6d867229a622483ae94b310ec5ea4a4f8cf64d3a4fcc33b25a1264631d9450931f17fc2fe8b3e931301bc52c45938bfa2ada284d5391db50d9600480070245067e2a98cdc82cf5444227920d22150486213952080ff01fc190807f0e4604848f2810f0a0e15040cf8b1f276e29b4085811101f251940b387c70ea61d5418d8139027614c423d92bf06ca2c0428485bb131114260c796fd16cd0d961dd836519be27e422d887f20d64f742dd81bb02e64164b814365831e185428496fd0bae16940da87c3080e0ffc217837f0ed60d945ac8ba317362df411d86bb1de90d960c780af2e02443c44085df178e084e45e8582833f01fc190872300fe04842838541094a059c0c791e50216043c08880f928ca1f1c83087530eaa0c6c09c813b0a624afc244848709c2084c0cf83bb06ca5cc422d887f20d65094a55436591e2555a109c33908921f0c86383d72c1a2c04aa781890826008c4c8898f12ce261c2de877a833f070c0e081650345063e2ff85fb1689048603f83210e4601fc0c781210a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x59f238fc00f0e3d0bd600782f4aaa3003cb0e5219801e48628b7c00f22dd04560078114a54b003c952550f801e543a9c7c00f271d066e007819aa87f003ca1f51c5801e47129cdc00f27354e9600793a4a29f003c8a74657801e195a011c00f004554c62669642a56b1a2c02b826b005654c412380870cc24ad43f5553180ae09ac015890ca9870b44a9852238ea2488aa4fc05724764e72a4ec68b2a515256219885d110a1152a41c12b22314b0e02492c2a11f09e48475331a92a4cca3e8c69500ca4cc43e89528a8fb55443f4546580c6469aa2fc069035a026c953d2a70766094aa12c02b00aa021aa0ec68b1029505617e830101454e7e6588c2b0dd632fa89cd1ab227254ba9cec05729054dae176947ca2470b6c02e9122a69f15ec681527da6e232a23c5c5070e5e43e4ab991e50a821e2c3c6811f096149ae30480e1231a4fe2919c435083217fc8f8d56b03b9463628385338a66530c87050978aba44427efc4ad246539ae206840306ed037605391f081a3003c06880dc9ccf003c06c918c9cbb3f143ca90349c6f38dc7338e5f0a2e3972733c51b0a3a3fb271bd0251cd614647fd4e099e3a16047ab4dd58792116a51bc16b273928c62ff8419221d287e1eb92d6942f16547934a03882a4e7a4f9c4192989279e2ae8f4293bf15749a749cd8aba188a4dac4151a812676135949e92fb236c96849658efa24e2329c43d0ca524f61e990ec9273110c3e149379dfa3d7c16d8e848ca70f4c97e464faa8209841378fb68c93592c7754641aba6237229ac27104da375223cc3e1282911de05e8e4288eb170ca17400f801e5192239c4bf09b237c2007c723001d027e2a98f3c803b37f43278e08802f206c8a3400f803a28c40078017142e154451b40218a32145c71d4017813e003c00e80171462008423984770a5e11d409c8774804328dc2ab89df1405005e51889371272005c4ef95fe803b003c04f86490c82175436295ab1405003e29a893d001e11dc239801d0042571c23c927d01e900863298021127a027c2dd8a310c46239c44489f312fa599c4da4945928a259482887951fa925963c8879f1fbd25167ee90550f32413a329c021127a027c2dd86531462188c4738889136a27cc20b94c520fe279a329c44f2bfe24f4007801d2b8e533caf184788a6b24f429a464f8972388229ac64f0c821c1a010c0211e7911e632786410e0e11e430386531e6911e632786410e0e11dc23990970a6a194c6b24021927a00843e48a31013e16ec23c8a1f0c46237440d8945136a539c4b244798c82192423a8473139a1f243d9809f0c92190423a84790d8a175c2dc81ad2e1e280a329ca37136a1bac50b4021adea571c2128443127a027c23a800f08f200744ce85d7004203c40f281a9036a16e43d984688043517c21281cb0886193c23a8021001e11dc329801d06160ac42a18411068654c49eb499d933a1924320847508e60c7436384f908ea11dca4e49cd813a13e418e86c6933b24f4007801d01e2193c320870908e628a450b493d927a110c4ce95c7013e1924320847508e60c5c00b910b286606b42eb84f906221b1a49ec99d2b8e1f344e684731fee24f43278641002e037c3828e67206e147450b49cd933a571c3e696d2933b027cac9872f013e25944ce8a310b76188c473888913e6106422c843313992676388809f146e28c42dd862311c21f8c39f86b706222672514cf171c6e3cd2508d41d283527ee20f936a927b11dc239860b01d614ba3a4d09f03ed027e4fd874914621924320847508e658cc27b84f50d8e027caf94939802e24e449e49fb9e621d245188a2908ea11cc2e18f3d0f6649ac4fd84f70c92190423a847309ea028436349fd886a59e249cc5511271244e2ff8912927b28442a9958b1279244e20c94ec802f11d400b8477003a244c2a04937926e24f42ac89fc926f15742ab8936955b2ab42a89424ae1f11d4239970f283e12e4b88c4c71be55c3e23a84731fc256dc80848ad915a2382b85d10d08ad5c1e03f93a08c2f185c46e570588661162a2fc47508f2065ca2f56d3a99a41fcb6957018bfe246ab7ec2611db92096412861cadeb072c3059096ade70f4c23456eda0d64182b75c3c508a95ba630196e78ede4252b70d65d2dbf4e142c356dd8796116ab6bd3830f595af621096bcada71924329878f2da3113ca1953f98c164fe2b66c3cf1e114e3619983c10f064e320cec42107c20c749f58407062e0672124c69304915b2e04e81c2ad7b0ce41e9837aad5b0ce41e9843d075d5a06110837cacb742fc31149398aba24e2b29c37f036a0de2b25cdc704c23bfab23c55d0c4158f67a28f07069a3b7ab1dd5f1291558b60b99058ac1f237430d4749ac5a583c3a48630ac6728a4501562dac1e192432086c50c8211d423984f72c1e192414d86c6abff11dc23c95feac3f1bac71d55c78396571ab07ca29140611d423984f4abff07342fb55bb8b1a3afa514ca292c3e12f4b0795bb2bfd587e239960f08ea3c52b07ca29096e133c26484752b763ca2affc47508e657fc7f284d51fc157fe26184bd1fdd28a651484732c1e587c14d95feac3f11d4793560f88ea3c9c25986490c821b2c23995ffabfe3fb425c9022abff12fc25a8ff89ad335a426284db09a23f92ac1c4b7098637da514d583145149ae23a84790b61) (q (ReplayFast.packedGroup 6 0x81c4a795f104be09b40d68ef521123bcc3aa91730f423d924a7c209040e14243aa8f12929708241038e2b1c5a097c717482984820494104800d002a081c4148e2b1c5a34ec4cc826304c226b41978e391b364acc95787511c6638c471a888f1c7520a64cc8125001a006c0768829085207843fe86430caa081c197894b1d2a253c6d881b71dbe1dcc773857f1435253e10382091db209a477087551dd5252e092800d003603b441484290422276a414c125001a006c07687fd0396192c3218655041a0c9422292a48ffb072c5034241929626644a78241017a030441480b5003e195410689590ffa26f44a6860b0a0e17dc1ee93790aed1ff6414894f048202f4060812512b61ff405a829706d11ff649880b51cee049c07f8db5128e1ff44b9495b88921944321820712b61d8c3838a0b8ea64e824adc449002a006c091910b07b20e94a8887230655256609281cd2d0a3544a5782971a61255673982b91d01253e2228241018220a44a582090416434c397967105f603e44aa830508ca253a4aac201017a030400f865512b2256c4a3895512e5256e29686110c2628844ad8a0b13ab1e2c4afc5d522b9256600f865512a627a44aac1cb0c165572296c52d08b5090e20b906e8483252c4bf83dd10520494120899f0486111c4b4968501fe39da121c241041220a477682071db635444a5897f024a190c106838307620ebc85482431062439c41e88f5237e3c0c906895506561194789495589661cc4361949d1e11090e0188217224a0d1433591731e1d090610388291db60824776894b12fe1944321820d07060b5c22294eb0762090441f90e7043625547854241a37e090c1208f030d1639e49068f0909d636d24aac3090e0d20a641489b0929f02d4ba694c1131920a61dd820913aa253c536894b2e9a02f4104820d2996251c092820702e6065c4ad861312aa0ddc0d28959053a521c15c895f024e07cc41490bd17fe0ec43be93b297ff10f4222968506561d44740495f9a6237048548751087a11141954955817a10844a9843517fe07d24a7c94b13aa5d3405e8207129e257c0508955206e06940cb81ad12b6171476f834b1d3940de1dd8209041a29a24afc9d50776003400f895f02e206e24afc94b13aa5d3405e894f28ee081c10483bb053a0834a6589470ca205cc0cb895b0c26521c15c895f1b8637043a8964c92bf1aac4a38127025a07cc41587e312be1d443aa903692bf1d044af5487817a251c0928015040e006c6d881271ce607cc091906b060a21fcb338952a8ef081c1a68db1025a3b724eac3bb016a4f5c4ea946993b61dbc50d47fd8412083430587fd03d606941ff83ae93ab02d49eb86430caa1de43288209041a081c77382b91eae1c3430587fd03d63ce41ff812d075e06946e1494b816a27544a593d72c9651a40608a12a8d3072c4d183c91352281e21e8425215127564d886510c86082410389d51db6142415c8f0b0ea21c1a4eac0c104ba02d409283d707b60c94197844513aa51a40968a069a1b0ae47704a078412081cb7e8ef093ab0494105820d036206dc4ea974f082251dca4349d58c86003432a820713aa08443bc8a07092e343476f574f8ffa10b2a34c209040e36cc6d8875128d126b621e846388c642a2393c1250412082c1eb83db13460c9419789a9088a10d420a845310fe41ac39382fb01f207dc30890d30f8a26b27b6c447039a097409290a908c63db24a5d74f129602fc4d5964b84ba04940068015040e0824af880b52ea20974092800d002a081c10495f1016a097c136964b1de95d3e06080bd12ae0974092800d002a081c10495f1016a5d3cba8ced904ce3b84b25d2b3255e592c298574f84ba003410382092be2097c13682b91dea3bdc959964bac9648baba6c97f017a2522ba5c26113311ef6a8787bcae931e243dd57478e4a1f0a7e5d7471f961e4c7eb57478f2a1e6c820574580da01d491f5521aa4229f2437c8af10dd04ce09988070c4137c6ac18df081df004400380eeae8712943ba508382fa0f043c18439210558c62df9630ae8351cc0fa573f86720f5c1bd573d8c0a02fc84d573b9e223c1c3cb8f08ae7304440fe573791ce222407e54b98aa652e2b9ac5530bfa53b2b99c17303e15cb633890c6ae571724af95729900e04cab92c109001d5c6e21286091d9a5c6c0f457238c1e57cab90c5530c45161e3b78586ae3f1e243c28656ae375a6cb0e9296ae331844830555988825562915c5bd0ad618749158586ae2f1f2422187beae1f41cc007910aadbf5b7c0ed56e18c060574b7056f58e561ca432b56d3899a44e283dc02b04c2015c83d8246acfb0a6c321913cac970a6c94a5633812e024401156298e0a1c1c16890e0859f0b3c854519f84ba099c8cf561d8152010c007408989a20222affd07307fe07aa527d2bf149e14c2476c8ed28411216336857d090955e602980272af1417679d8e8502563712097c12f20ba0772af9c5fb0c3d578e24480e70a5d574e303862e8a1b14343948544ab8f1a8c177923d04a956b632f86870e6614748595347894e1e3a007c00f268d0ba600782e8a76f003c9db4b7d801e2df2090c00f02411be600786f8ab57003cad64ae7801e2b9aac9c00f2e51551e0079546952f003c54b4a5f801e297a0ccc00f0331562e0079628a497003c925556b801e) (ReplayFast.packedGroup 6 0x51c44bf8f5305721d447ad438b937225ac00a801f0346270c0be8eca85e30bc47b0846105e2082477c83ff08921ed47af869313c60e2c1c88f0d1d8a069c0f486090f991a4e71f87cc85e31edc10488431ea60bc422184490f721a4c193829926491a4e1048eff05e21ee47b386930892113c22188431ea6081c77583ff04160acc3648f5b05aa199c49a832d2cfa0a646e389bb20f524d61038eeb04123bfc09e83132e96371a364c2071dd6082477f864b0c8624d412e8261065a1b246e384eb0276489249ac2d11c864ee46e3893527fb0c4c4cc493584120cb4b4282991d0e26ec09389349087081c77582091dfe098c178844f08921ee47b393b91b8e210c092968529594ee61048999052e4c964dd89e2a23b1e647894843840e3bac3498015003e015c015911d010a44643f48f2f107a210c3cb8ecb1e92169c0d1511d89b23cf2018c031223a4492952c2091dfe1edc77c52238c0a426a900c5d50c6146a621a968b29fd467e1de833306a945ce38893fca13f106421a8611122611640949566a10f184481bd7190aba1f9a751c1252d0a082c106861101fe1bcc6a28e8708263a8c2084e3d889a104271cc209040e38ac7168e251c7238f416d82631301274620c9466934b105c379495192a202f44d249cf883a52f2120c24113a20f0c4e745cf8b9e18aa7b6c0c128253bee2aa8ef3aaca240a772c4352ba93ac635a896c9d57117c73b4ea388c21f3274ec4152e693a56b8c8e7981fe427a5ffc0ff0a59264e325846107fe190c104820b040e0c4c5ff82d501be04f40718e3f089e252436383d89293261c4ca89671292264c6bd898c9c7f25d44f74e338412081c77c8ee504c63d325ffc2d117fe19443db86430a8e491c09f87e12c51369620c860503b535ee2a889129aa307f43258015027e151c0c8809d09612ffe18983ff027604e4105820705aa26643258209040e35ec1ec4a2192ea28b250dc4671dfd17062e094da8ef3276c00f800d02e22584a3486430caa1de4b448a1a834310d421889790342278a4baca1b0c8619543b88bff1b4a258471983d712ea0eec2e884190c06115c440881b03b605446a8915d144125d6217943312e938ce1dd8a1b0832276cb2e8db3a16a206c1f993249b4b2ffc6d28db31c6636945ff85d1001a007c71f829b02e2070a71fc5d10c8619543b986ce9c67174432186550ee6192c36386ce9b6736945ff820d0f8a4de478983cb078a273a6d2c961210e109c5ff85d1136245746d24db18c9619548c4940127413546106820724012ffe512896117fe286c2df89db28d2286c2b596e097ff35442138961083225cc4bc8a250c2610d484383bb07ae2ffcba04d5192c226c46a88da58832284ca7b80c7213a0dcc40f83f51392214415f94070d85354632886431aa21f143838d9ba2ba181c321800d0baa47cc4314d518c96190c32a820d040e53643b8965307fe1efc3c789b707ae06a41be4bff82fa278a534c1512c8928864d88bd51425281e3e294c893c33ae496849bf8412081c1ec49bbac223d9a4dbc20907ae58341ff9086935b1f14a6c49a38c225caa4b9c1cd12e5111e0be96308343111c104820d034251b24bac435086225ba4b9c44f215125c6219910e92db115c4acd3830f5520a636189b08ffb0974393c64b0c861b1a361ca330dd6284a335c4cb21650f66a7c8db31dea09847704247848e0f6475884cd1d550f6625d84c11d59091e6d28da3096a369a120c3bf079227820f0c125001a005400d82410e4e091c1ec876b03c219ac5be80ed1c5e0a6c3cf8e388cd7276c0f0866b035a091c0f083d90ed61c9c14d86ce8cd7081c12383d904120834a65812522da5a14335876f137e03fc4ba466b9cee0d3473941e1848e08241068a69040e1c9c104824707b20974120838303c238ac7168e2f1b3619ac1a6802b043a20c441c883d0fda46fc8a68e331c82483425993b883c30494393824707b21dac0068015003603b40788b7d1052276c006801b01da07843fe86c283c3072c32586430caa08341038445060a27bc1e58edb254a0d440f08e969053081c104829d024a192c321820d0d8a0c243a588290762111cb4291e49053483491746c38412081c14e86c306550f661ec86430caa1dc21ecc01b001a091c00a8125048238fc0768b7d0ffa3c3c1ec8829088a5a147418959079626ec4b8495992da03fc4db48298036003400a8b7d040e3b9c7878d6b0416083420881e11d460d2c4ed43d984120834a6542478e4e09740928643041219541c183d507b220a43b98efb12b20a6414b8f4f1b861a2c02b8247107a23cc12e820104123bec34582071dce198419587310d7a256e26c8f3892b31c9c321865507aa1dcc414895b12b20b5c1048efb0ca2190c14c829706120bcc7a78dc30e0e3d74345928d23523d5a4adc1252d0a256674182971b8604ac79c48298e4e0f54a344727824a09044148959077625fc7b6872712d125664bf8209001a0054103801b129603b4078860b12b21424a4587fd255e488c4314959801a006c07680f112fe1ff44d492ad0792268a414c8291331253e3e28992905320a41208125001a006c4a580ed0396281c006801b01da03c43058209002a08341038325065e11148b683b1129e3b6caf8919f1dc24abc3a88862929f0cbc006801b01da03c430586430412))) (q (ReplayFast.packedGroup 6 0x12860af8349046b12543198f50843f5494340815f092a3d4410f82691172371210fc04d0d020a2c1198d71046a4b9c9ea8f592572390498d8f6302be12547a8821f069306dc6e2421f8cba3d9c96287ed11ee1af439987b71ebd057e24a8f511e8e227478884a1092a3d4410f8f2d113a3c448f08f4702be37147528d6f1ae6198413792151dfa015c29b92f90691485624a8f5102be37141378661043e3cb444e8f1123c23a947a384db005248a403b827f1d92428497480551ebe0bb479d905d262d478634586871dfa3d7c03b91bb84fe428244ec49529963d4210fcea51e8e057c6e284951ea2136c02c821f1e2209c444bc8972aa5087e24a8f511d4a3d1c0af8dc5043e1286774804d263646ea10fc3bb00b21a2424c84db005235bc6b9866104de021c3f587e91ece439c8948467043a128487983450b1a0d2477e827f07420f9a0afcf47092a3d44752804124aa3ba433092f7248a3cb434487a31e223d9c14b949d08ce226444e880d21ce0e04a4f9483006a080c0a080630b1e478490a8383014a0f9c04e8345043e057c15980b903a603b4720549f9e8e12547a8879d1e3e3d8aa4ec4951ea21a24a4bd0f3290706ac76452459e8e12549228f50a5ef12547a884d51e75495624a8f511e8e52bc14891baa4a73f6c77e5245a48a46ee3ce8f628c67136479d45ad8b5a390224ac4950ce646ec27686331b8a4b2c92946339d4a12548dd8f3b1d0a18cca41925525ed4b969728f5ea90719cc9784633825600a4029825d05320a3c1418f111dd23bf41a580810fd606048738ec9043a463c3198f2d26771304a4151bb892a46ec6e29313a59619cc2789252a3773d1c24a8ea500f600a48dd93130532070a989ce8500f63cec82e84d7236a3cb48ec87551ecd46d602980830fd244a47ed92e51dfa46d47af51bb9d4a3d1c01484951d0a014c03d93131d9201d40398f2d1dfa131482e91baa62701ec97cc1730375452e742805300f601dc796858d20ba13148ff44959d4a1254033807100de37147968efd00524cec77492f91e8e52b426294971246452a97cc28f09da205692c8f66892b125477488152ae23d1a40acd71092a3ba447f8f2d26263bf475288151b8a00a426292f9292f5294720805725ff020c0968f3a91ff138c98a481589e24c5224acea5092a43d477e4003842e20d441c87f50fda000a2d6d4971eb112569578dc504c2527c79684e3125a14fc2c48f5f1e761a3c24a81391c8252747ac92ff05323c442d6881509ae23fc764549f806a3cec99cc695255e3714130849509824ce299dd2af1b8a09840158673000e01b40388ec91e5a51ac99d8f46892b465c7a892af1b8a098424a82991e22527c25984c109ae3cb47a3892d0a7e46f42d385891ebe3a94b728ec8a93f465c7a892af1b8a125414c8f1104c200ac02b80870fd61fa487393031ec6527c752931109c65152a4fd1971ea2125414c8f11255e3714015805704c2021c3f487eb21ce0d2c10e86671eb21d448e79455a5023cb22d6d2af1b8a00ac1308057010e1fac87393031ec61fa4894883d0ce635c42c4914b1e5a138c988853f1d4a3d7c1a5868f091e087496e86671d923d642d6839a892b465c7a892af1b8a0984015945500ae1254a38c7e9010d12568cb8f51255e371424a84e31e5a51549404495a32e3d449578dc504c251543398a6b025a125472054558ce6130426b8f2d25e23d1a957c06702760a6c9575197a8e2390402380a9027207247ac8739232e37140339455096613540518f47052e466ca7c8f10a8ab019c09c804704c61a2c33086bd11ea23cc873883d25023cb427280a3052e3c4488b92dd29b1465ea388e41027202a40e48f590e72098c02b802b09b251548cb88f6a8e303e46b78d7329d6371402b84d9025a51c4a4f54eb84c61984033813b29d63cb403291a71ebe0bcca8c84ef1e8e098c79680650cc2469c7af80a10f463c449438f66aa33010405182971e221e8c7a3950ba33653e63cf8f62a9d7010409d806704c614fc2728f5f0146527414b8f591e2219e445c94caa9b33a9496cc1a51d91430629f8e8491ff169c7a346f18d0e1cdc12e84cb241623d4862865f0cd64c140168ee9051a37121b8c2711b89000628b86d30e6e1a1c32f8371000223fc44c43718da6547c446435fa4be3d7c788828104da3ba401f85271eb2532c2778f211e76145c3cf8f63265a4b641b8835f1d4a57a401b82b3223e430437854cb8f463d1a1b3cf471ae21e8c3ce8f111ec60a4477482631dfa0d9c35584f4a9830a5ca57c7a31e2152b603680710b194cfe01684d1267d527628d86670436548ca80548b879626eaa43c60b2bc5111e21c8446a8f30574b745477898a560aa36c2712a911bc632d86f09307132cadb42418482260aa33c44d2e8d24f621e893ca87b12fcab054018cda51e29dcc6fb2a15421621b9084a477015c91d4f83886e5462240c03709010a8e21982a28e3f51747c146f98e3e1be219dc40f067537261658dc8a6931054a1e5325889255aa16cc43705b14896135934895ef0f8c57b507b8892554277cd71f0f7d3b162ac855d180538fe1e5933c94b317ec60649c3a2165c9449849bbae16187a49ac43514b1210e1ff94ce8d93082c106844308211a4e1048eff040e3bac16d8e8706360c8409d81391b8e390c79e826100ae) (q (ReplayFast.packedGroup 6 0x371412d84b30405096e6b8826b1dd2012496682e505d60d7484542039b8a016401a8f21005a41748fc8084814b069403494490d3a577c2228d71259e3ba476492d70766029425984eb1e763cb40318202848b43d47424203806a3c8424e8899218a590c0ffc3ab1eb1029601e820900d21a74aef833f00461034a2484451ae20a248e29398806b00d47a880a51b8a057e957931282870a6c6e24035814a371401a81a5014a37140a1815f03fe4af477e41ff814a371476482031142211c01a91e903623c420afc1ff1dd2050c79680a51b8a057c79d8661006a465c77e81a524be06c47648f5f06be5192101c0a51b8a057c2778f470966050c7968689006a43cc96c41ff82be02946e2803503fe3d8c050932c83ff057c0528dc509de20420a1c0a51b8a4b2c272815f1ea102960ff8f5104063ba405288ff1e59029601a81ff1ea2080c774930b1e2235c402582451d9209f477e826500ae08148de8f47040e05446b78d7308da131412d8e852c3a003c72080a5004e4b1437f891d26a61fac3f4858b0fe620f48df8387070a050c99385111e7604b406480cb083e0a841fe425b84063ba40ff8f511ae200d402582451d9209f477e869526163c4413294a51c823cec013933a848b00d40ff8f51237a080c774930b00f605cc0e0421b8f423d8a101c03503fe3d44339804b04064c3c7964203805600d40ff8f51237a3d1c03d84c5040609841358efd1e2243d47778e8520ba452c8da4203806a07fc7a891bd1e8e131402c84990056080c2c691ca8407080c77e803503fe3d448de8f47098a00ac03d807321ea3a1482e91b484073cec015803503fe3d448de8f4728d61a54764933b1d0a01b499c41ff83fe3cec12d93271dd107fe1228efd04063cb40af84b300f600d42438f3b04b63ba40ff821b00de3c44742905d287a248ca42425b848a3bf41018f2d0d1209bc015933b1d0a01bc0ff424582be09fc2438245006a09ec12d8ee884f73cec13f827b0fd220f494682d70fda23dc3f590e7048a09a4345815f096601ec01588e32a52465c15987310e723d9c7ac84670a5604fc195427f84d2057c01a94b51ec61e747a384e1264e3cb479d84a11dd109ee0af84b300f609ec774939d1e76465c82e427b848a00d4340825b85164c22122c26902be12cc01a8f11256a3ba412d82451c820b2411b94f884b700d43f4883d23d21e7c7648f63028a52d411b906906e9091602b84b32429080e03b8202843709ec98441ff806a012c6b881ff04e209bc78892ed1dd107fe1018f2d0d1208240af84b3006a35c410d8f5f0d460bbc85082791dd200ac79d933b1d0a0914092812d1c8258740ff825b22cd091601594448437080c79680591e76469c980865b0b59080e104815f096600d46b88f3b04063d7c3438737211e3ba4137802b2a5223dc3f695751d0a0bb4974827f1e2241f49628ec92c3a3902101c20323763c42101c15f09c2532a0afc03526223d8c3cf82451e22057c101827f1df9080e788815f052e080c01a804b272e14dc7ac420382be0a5c101415f84363714319815f180920463ce8f468a6f371402b868b0056057c01a93111ec6197479d91970e72417447c44a18d1600ac44e421b836200d20afc03504ba086c788815f1dd209bc24ac1b11b89057e3409308806b12547a880351e2212840af821b84da09120afc0351e2212547a894f90942086c79680351e22057c24a8f511d4a466c6e29315098e554ca478ee88943086c79680351e22057c24a8f511d4a12cc2778dc504e2016444b421b82be138410d8245a62a3ba210dc15f006a3c4424a8f510436542c6e24235a3461a8410fcf3b0e6e3d7a10dc0351e2212547a8821b1dfa08d495a421b806a3c4475284951ea2445c41c87ed02be3f3c764863320f900d624a8f51006a013634491e11e5900d60af84951ea23a946b8821f1dfa09fc0db8dc5006a00a4774804d0d024bac84792ed257208cc796806f1c820b042638e852b8e049c972403582be087c77e827f036e371424a8f510cc209bc12290a11ebe128401a84e11e5a3cec02c91a6840718cc6e24035843e3bf413f815f036e371412290a11ebe12547a8826f043639048ee8f590da61ccc3308ea5006a080c4c5952911ea439c4759289043a1d647b1834522e1091624a8f5104de3a9401a806f00ee3a14796933b1e75086e10f8efd04fe057c1228f632336371411a821b284a487c7648e851ce24daa122c21f1dfa057c24a8f511d4a4a244188811048a0d24259827f098e3cb491491f5125e512c76442459d4a4a2441c87ed0a6e4b146e2421f892a3d44752821f1dd2098c25085371b8a015c12280471c8248ec92a8f62a47709140238e41043e3ba424a8f5104c6128429b8dc500ae485410dc4951ea2198475280350fd61fb487388f711c6086c35e82b31eb21cc48d24245843e3ba424a8f5104c6128429b8dc500ae3a9401a815f1ade35cc1228e4125ce3d8c33e91f309c23cb479d9301267648eca9752e780ae12547a882631d4a495694488390fda4856a978f3a848b087c77484951ea2098c25085371b8a015c3308ea5242a3d8c94488311072439c41e87ed11ea09149ce86bd05ae04943988f6708ce5a5c7ac92458e723cea90ac4951ea2098c752803502be19f48f984e11e763cb444ed19726763a1229bc1b702bd) (ReplayFast.packedGroup 6 0x50c0218dc5006a3c8410d8f1104be4b7c96488311e8e44a427980c904b5086e0288efd03023ba406e80431b8a00d4790821b1e8e1214446912904fe13ac12d427f8286205210dc043069106060218dc503023d1c0db821a84fb4a7c7af421b808637140c08f47035a3b24279935101ba050c0288efd1e220ed41c48beb0d9a0c641e78cc083ff06cc7a3418183fe3a94985818083ff3cec0218dc502864b4c79680dd00a23bf401a8f211fb6226486292170a2e14647ac82951c8106067888143265a086a06ec0dd0287010c0a140dd89662052064c0351e4200e40288efd04be010c6e2869b231e06cc8c98ec91d4a3d8c0a085812561010e01a8f210192037478880511dfa00d47908181008607fc752827d1dd219d4149928e84fb015c3368261266107fe021818101ba3c440288efd26163ba40ff827b853219c494741ff84c200d4790805704f5010e0c080dd1e22014477e8057006a3c840ff8043261619c47748f6304c24cfa021c0351e42014477e818101ba3c4402b81ff26163ba4130804304f74cfc7b1404380a23bf406e8f1103fe4c2c7748f5f00863d6436980351e421994347820508d60db43ac88e9111a54c479d41ff80a23bf40c080351e42010c7ac86651d4a4ccc02b933104c23ba4a528e41005a22543f792fe8087037478880511dfa015c01a8f21005a010c12e82611dd24c2c3a8950905963a941b58f6324f622543f78083024a0f8419740438302037478880511dfa015c01a8f2100863ba49858ea5266219a47b1836b2a11010e7af8f3b0302014477e8057006a3c8433693311d4a1d4406e8f1105321a3c0169139228a390474282d10272010ca4983288303037478880511dfa015c01a8f21005a3d1c0c08ee904c20a6479d91391c8207fc7af91451d0a04e413d92f11e5a437c44782d71eb21d44168832884f700d4790866d0cde3d64a9885170e6a1b4c122c89112021bba0ffcf4701ba3c440288efd03023ba479d8299006a3c8494a874b1eb21b34a9884e728aa22320c0c0dd1e223d1c33a829325e23cb406e8f1126163a94149867500a23bf402b80351e4252947208f3b025a4a3c7af8fdb0ac622643988735218a1b1c7ac927b0c8e446c7b140dd80a23bf402b80351e4200b413280dd121a014477e826500ae00d4790802d242207fc77480511dfa099402b80351e4200b403d827d1d0a3cec82e8085048a3b2447d818109063a9428b828f1a6e3d62122c0511dfa015c13280351e4209f413d8f2d048a07fc774918f1e8e470c7b1827f1d4a4cc490b86650a223d6416591fc84ff0a3c996427d84f63cb40ff8ee900a23bf413280351e4214fc79d8f5f0d1e4b74764828f294a463c7208f470a323aec90b8f591a6e3a9213dc0511dfa099402b80351e4200b413d88a10fde021a13dc05124a507fe0288efd04ca015c01a8f2101ba267475281ff0fd6431487394a30566010c79d425b9fb63cb2122cefd1ebe24dc97d4043806a3c84982851100a23bf402b802d227254c47208f59008647f4a618f5f228a3a120ffc0511dfa015c01a8f2101ba099499040dd806a3c84064c4cd1e75014614180511d4a00d479080dd1b8a3cec266824503fe3c449128ee9006e43d4a528e851c82014c053851901061fac86287f30906032431a8480848b43d482e41ff81ba37147778ec900aa00d479084cd00a23a9401b80830fd6431493d8f63048a3904a548ee92a6207fa122c0351e4246ac774836b0e1d037601a8f2100a23a9401b8d71259e01a4774944905ae091472090f51d0a029c79d85190252497c7af825b01960ae47ac9273096613ac06e8f2c84b7146433687f70fea2414448950123563d642599272848b43d47428f3b048a096c79684eb1255096e764805b006a3c846b892cf1dd219b434e95df070601447528499096a09ec7a381b704b509ee2c691ec84b70144752869d037a096c27991931ec5091601a8f211ae24b3c774866d0d3a577c0288ea5269a3cb425a81ad1e8e0914468425b806a3c8425a927b048b223489491db0407497c7af405180a216241018dc50366495c7a381a50b19080e79d80351e4235c403d802d099a0914764805504063ba4961932d00de3d8c82e866901061fac86284830a2e14647ac94a11c81080e1228ec9006a3c8479d84cd00f61a746b8825b1e2243d4742905d04fa09541cf839d07563d641018f5f1ece4644901928684b700d4790866d099a00b413580a520fa3d8c3f590c521ce54c48928f59056609ea122cf3b0d3a08246b881451dde01ccabd8f1125860b5c12d8ee9048a00d479084cd005a014c09596d3010e39043f480430ff2481c01140a5a0fa09ac4194051806a3c84052930b1dd23cec13f944925d201440348f2d1b8a12ec24e8899218a54c47ac866f0ea20a1a13fc0a5092a02949858ee9048a3cec13ec12b006a3c8426682ef1ebe07fc101c5172c861cd494840a5806a3c8478880a51b8a080c87a8e851e764174266827d04b629ac187927305de300c7ac87351ebd09f601a8f21099a014c01692e923fe3cb2101c0a51b8a3c446b884b304063cb4273807725d23d1c961825b1dd243d401a8f2123423d8c6e28f3b1d0a41740298089227e1fac15990c52a623d6413dd49b1ecd080e25980351e4202946e2802d00b2080c963905d23fd080e87a8f11014a)))) (q (q (ReplayFast.packedGroup 6 0x146435e8e4111ea587487391171d49014601a80371b8a3c840168001010d0136021803d006a00dc27c8dc50002013447b87ed00bd013601b8dc5008600f401a84f90436013479d8f21005a00047a8920b0e621cdc39c8f5f1eb23d9c23380690fd61fa486290e7107a325410f80dd00a20c9c1458ee880d3010c01e8035006e13e47908dc5005a0004042853f20b9011602990c0806f000401a8f2100863d4432f80451eb23cec39c851700d21af433591fb11ea00dc01c8e41218a3a9477482c908fe08dc7b1857b03fd01a60218f510d161a1c1018efc808b149c77480451ebe497c77e80c900863d4401e80691ec61e747a384e904b501a63a386d7006a3c84000867721621c141598511216d011601a8f210a4e3ba401c8001007a010c7a8865f0d0e011485986bd0a2223d447990c521ce44a448394a305663cec8fd8e41007604f49558dd701e23a1400d91db22463cb477e84e90d520a04aef8f4704ae11143ce88d105ae3d8c75287190cee06c40d286d10cae1d841d940458086050c7a8400180023d6403480451b8901a60348efd04ba010c7a88d7104e209bc78881491dd1011601e80431ea200d403b8ee904da011203bc001030101a60218f5104d2098c6e285271dd1000601e803500863d440008efd04d2099c6e280459e2206dc1b34001807a00d479080431ea20114774826f1b8a0d9c92f84e91ebe3cb40008f3a808b00f403b825d006a3c840218f510cbe35c403490a11ebe1ccc36992ed008a390475d851d048901de0218f511e220d7c1b8406984ba010c7a880351e4235c4008800700de01a403b8e851b8a3cb41388f1125d608cc16482c11c82571c13e8eba84674bac117823306b218ec31e90e504aa0ac491e41498cf60b2c9ea82310012001c1b1835904b2439432282b1247a094a02fc0351e42010c7a8821b24b900f67b3803d1b8a00d479080431ea200b402f90c528c63cec28c8e41223e3d640a482350a22325432f827f1ebe1a1c35e88f70fda55d474280512a723ba2028d0e7006a3c840218f510cbe08743b780511ec505260218f5104ba052213fc0351e4200f46e2802d00be43140218f511e76447c7ac82350e8a344211ac0431ea200d4790803d1b8a00b402f90c528c6144464a90e70cbe1cc435b8f3b0a321cdc88f8e411ebe3d647b382d10dae15843848f630cf61dbc10e8ee8843f010c7a880351e420acc1658ee904de528a0a4c26f05a63ba202fc03d1b8a010c7a880351e422264484805f04ba09c4134826f0d6e1abc7888efd1dd205246b892e925de0b5c17782c706c63d7c42f87190da63d6210dc05700aa3bf49148ec882934dec79640dd80863d4416b82ef251a3bf2026c043009a3d4202fc8f50fd600d479080431ea2197c02f86bd0d121a1c79680dd1ebd017e3f580431ea21ab402f8f2d01ba087a0a1c7371e75037601a8f21007a371401680431ea214fc74295751e75017e44c80351e4200f49bd8dc480a343148739305294614441598cc4807b010c7a880511dfa0a0492f803d1e8e1e8c78887c321f20e7ca8e403d806a3c840218f5100a23bf492f8f5f028624ac72080332b5a3d6401e8f2d00be3ba40d98ea5294e3d8c0db8f1101ba1d4c7b3414380863d440a48ee904da3c440a180431ea20524774826d1e2206c4752803d1e5a1a2401a8f21111622348949496829300f479680511dfa017e01f80431ea200d4790925f125624647af8e411d0a3cec39b805e807b014477e892f0b121aa40348209006a3c840218f510cbe0a04495924923ea4ba4742838324fe086c7a3803d1d4a222c44a87df029200fc77491171e220a14764805b23d9052603482090046065c19f93f2807b00f40d28023029216d210dc92b05024ba493f82eb23ea0e0c35492491d0a24bc2c480690412010c7a881b30b4e3a94764814100b606dc7889447067e06140118813007e439c88b8ee8828706dc7a3405180a23ba40218f510286099c78882911ec606dc408414380a23ba40a181818a4e3d620a1c0511dd2010c7a8868b006a3c8432f81430d7a23d48628ebb1c820604796828d027a1d7a0c0c0351e42010c7a8868b0cbe4a0c0a1c043248a3d42028c0431ea2098c0288c0481bb010c7a880351e42445c41c8893246901460218f510d16098c0288f2d01ba23d401a8f21241620fc14b94c11e223d1c8f482351d91037601a8f210072010c7a88263218a439ca3188e30a220acc06e81430e163d620a1c0431ea200d47908039218a050a06ec0431ea200d47908039218a03747ac8143a23e3cea06ec73100863d44131868b006a3c8432f87471ebe3ceca4091231c824aac74240c9806a3c8401c80431ea2098c345865f1132227c86290e711ee518ca5988e3043a482c28882b30dd60d143b787311eb2435c7b14051806a3c8401c80431ea2098c32f8051052e3c4406488991142439c423821d078246fa064c0431ea2019490e40519e7600d4790803900863d44131865f0fa229ac09e813b1c823a148ce91b12879010e0218dc501923a940d880c91d4a060477480dd008637140288efd1e2209fc7a3814309d63cb48d692d88287060477480511dfa3c4412f80c91d4a03740a180431b8a069410d427f83023ba40288efd1e22097c0218dc501ba050c27981ad04374bd476440c980a23bf40c08ee901ba) (q (ReplayFast.packedGroup 6 0x1360228015027a04ec00686510c861dd402690e1248e1c1c3db82ce809b190c3f04045802a04f409d8643008a48dc29887e1247d011600f8015027a006c006804d13260c4c02294cf013f261c4ba894880bf26544c686eb12fd013600f8015027a0034414804d1c7625844d880c71425013600a813b0136013200fc01500360c744cc401b801a005432886430036027c09e8121062e11942308707003e48dc414805e8243005404f813d024205240f04121801a006c090809e830328a401095868243005409d825d024206020f0c015013e04ec12e800d030302141934121802a264c106813b04ba192c3218655009a04843bc41498416081c2029120809b02140268051064d013600a84610099027e0068209040e1ff41ec404d93260c9a021c9851f3e3df41308dee803709740068209040e1c9c7758f5304c63bfa006c0150412081c0f08043001a04f4324400d813e005409f804303c2003400d809f002a0c6c1908207009a1d2c0a48181142505260a48263206639b4101904a8293082410d404d8c96190c2a394610ead006e00a831b0ca2190c386400d801a078404f80150c86141c070860b246e14bc3a381490fc2151a006c09f2c6e006c00a831b001a03d4119830f043e01344a642338086390a10fc01506360c3c026899f018e26f2026c04303c2005410482071dfe3bac34982631ec21d2c7a940438086078404f801506460c6c190830f0412081c3a687530eaa491c10f813d246e38e471995372a6a08cc11a82370482091402682db0a363b6415c89aa848b267c84e89bc848310cc21a896a846f00541878957129a146c02642359352254c06389e8846707ac0f383ff085208241068207034a06c41d782410a11087e3aa89bf03c107fe328864b0c8619544f589af141a27141b9895c80870054a6781e1013e081c021813d1aa21c443a6874b254a3bac1318f5283c300541908998813f005418d8321061e081c09c81e1013e25fc0ff8eeb1c861d1c15c8f5a84373ee47d78e5304070ae428d89aa83ff26043498f6083c3078400a811101f20c8c18d8321061e027c4bf8967126a03f443f906b03ee18444a741e1802a0c8c190809f130d060676e8e4d0a363e4a0a4c209040e1d4c3a880ed8c9e55047b982691f1d027e00a813b008708241038042810b0824105844d2c2501460e5842b2151007e2f790a8802b007c00a846508c201440e590a880a3007c00a846108ca01440e690a880a32504028801f06320784006801b01da00543a6875508ce0c7c18686510c96190c32a9043040638e43b483c712a10056028801f06320c344a086510c96190c104800d0caa006c0ff90430406078400a80ed010a027c4a8952d2921027e69d818108be252a042c1e1041225a44b58947029225ba00ac94100a2007c18c81e103fe19543218651061a192c8218203063e08242128085278e005407f961512dd005632a86430ca2192c8218209001a005410389b9138a0e2c324809f2e86028a042c209040e39d4739808504be3aaa101c31f133107fe02895d7003d052605e823b1c59027e1048eff0476027c4de401f928205245168051003e36c479e872303fd068621384a6803f28b44f78643003e19543aa81a1144a080c2a98a130a0e01fc3b994690aee1de46b5860b0bed080e2e18209040e4cf4a9b8f3107760f141e5899916a2278c4ed81ad136d06863a9874d0eaa082410381a103fe3bc479a8edd1e6e54dc4cc8309062a27244d882db0572201407e41ff8aa61564509961713fd052602887c513de18549e38a2081bb1f149e340c99f7e3f4c2658fc680a328cc4a0805113de052406e8961144210642ff855d29da032206ec05113de052422689410ca2190c006820b002a081c00d81cb2a8e42a44ed841308561c1c4d880dd03c2278c2188333077a115444087cd03fd03760a4844d039642a4215820b0036005400695470c8619543b989b10ca21c1c06e8d9b0d8507fe6ba8eeb1af20ad47ad414980a20cac4a0864b0c861954106814903fe07342278973024210ac3bc41ff945a27244f78ea312f10526028832b139227bc4a086510c96190c32a8975085641a44b98a1312f2410c2aa80ff1cf50326100897880a32504328864b0c861954221805108460bfc4b989c9208603244bc4051888607fc4cc894100a228b42ae8209040e26c4194814912f218440f089e30872080c07c94d721a601ec233963a84070824105961283ff25040288a2d0aba194432586430caa081c182831113921c1c4d88149208625e474a80ff12a905260e686c91262109407c970112c1014602881488303118c4a5414992821f246bb814908461b220a4c961001a006c4d880ed08ed050e4ba87cc81bb51a47ab40c981fe02166a290a880ef175431540698f9a3d6a02fcd652151015e6b286c880a310940e586c8809b08241038ee31dee3a0413182db1e961d2c7aa40458416081c21582d480870f643aa8648807b47d47c240378f26000201ac05b014e1f5a000c0351e42010c7a8800109963cea000c0351e42010c7a880371b8a00b479d80010fd64314a31953f233a14447ac8e411ece0b443a9870a800301347888043006a00dc01e84f91e763c846e2802d00023d4432f957528da3a14764805100ae3bf410486a905da55ec02282791ebe3ba434386f10e6e) (ReplayFast.packedGroup 6 0x258c1b882f5144d0dc61b884810c262874301824f08d611c423697170efa165c46388bd0b0a4fdc0ae89dc890316fc50e437192f60dc40b3848108da3c92240c24f0f920dc4500862f0c0e28542a6824f2b6a28d21cfc607279d0bd62e882f5049f093c4f842f588d60dc417a8511073e1f247a48f2321ee12447a9804109b6371a1fec7c90c610bd631887cb090245743e5837113ee1ad41fe837105ea27da1fec46b08da12821a4c47108da0d22142c46b08da13a2127c285049e285217ac5cb1411093e12785bb22b9093e127817308e211b48ae82f50ba225ec51384350c2615240fa42f586e2059c17a922e8757580c36242f586e2059c1cf857b0d6a1784235846d22ba53bc39589430ab63f8446c901082cf24c429f8166849f162c238824f12c6287423f89dc849f0e7c2bd86b50bc20dc417a83bb078a0f3c235846d13ca266c19c8a6d26f2093c4978f271e2a236479442f5a366162c1cf857b0d6a0dc4235847112c625ec50e841907fa10d44b68d411102206c45e81db0b0605443b582f522ba0eac1eb878313c9162e2c592ad13b9162e83489b3082e15ec1cf86b5236625ec21a83cb0b161eb43b78a1c8b1741a41b88929111244d4a74878b134115ee2f08a348ac7141c30390d32c6e57141b290e324b647ca2b0c17d29fe152688085988a6f47dc3ba452fad32113c1064481a2ba283a142c285146a12049c8452b8f8a1c8c8c494d50c524564352940c8a4f1dbc7a244818902174428883710a4d120614284808a4f11ac2368f2f1e4613ce248848f000e3dfa26ed2db0b09128678c8f3f239e3c9a142c39f0a560a1450e86b508d611b430085cb09e6137445188aa873f0dc4500428586e228042a682850a2212841cf861307571744513439f850a258c3028435038e11c42378d5b10f60eaa142c39f12c60a14279860114390a164bd839f12c618244588855050a26cc37584170a4e57fc100811113963db44a14527936602d49d8820113950a16304842b20ce034c0f480e5089e0a12279c37114021534235846f0a3e148437580b520ce26ca1cfc52b073e149c4f2844909e625ea295c3710a9a2802293c4312baa25ec28ec44f09e7533c4a144a189422852274cd551aae473c6b144a186e2280450e84958a9a172c79843ab883218da1b8c371075625ea242c8cb110d0eaea7783aa890718242159067052207a21d5c5d5075649344b143ab9286175431883ab0baa120c8ae8a1489070e7c2aa84818f8a28d223fc76f2dc111de19c83d726f1118e2f585b2881717acb1243fd8c0628721a4c349118e16621d5c9f10f9248021cfc46b08de240c302935e873b09cc33984fc86e30dc450e838b0b7e289a1c5c5d50c6218ac2f685eb071358043d9918a86eb1e342db437186e2289c2ea846d06e90e1e07c906e870b027409f4375894a3c9a1b8c61306e217540e38a1d08d611c4236846f1abe3c9c78c8877114e138c46388bf1e7e165c3c8858286e317e403b436d80fa2b0a1b5cfd51c4209947db436786ce401425d902086cf134c2638fea86c702fc73c906086bf42fc4e7435d886e4f221a4c46f08e221da17acf0f1d2e0df42c093151e010bc6783838d1d7d0606038892c803f060400f42ed8d2a51f4a1242eb884a5562174c2ad01650b961728de904c23dd2172c25f04ca3732169cf6b04d63e62167c40721590ad609d95a085631574a1542958dae1522006c00d1df10a4e00689c285230034b0e428d801a1ef2145c00d2c650a2600696f4850f0034b8f4285801a5c3a140c00d2e3509fe0068e6681a30034068400f801a003a13ec00d05d1096e00693b684b3003437c4255801a2b9a122c00d2b2509060068a96846f003452f4235801a1f520ccc00d033108ce006958a843f0034925421b801a4c92106c00d05e9082e006907a8413003490c4207801a45ba08ac00d0229080e006950e833700340cd41ff801a50fa0f0c00d2735052600693a4828700349c74121801a195a011c00d0045027e1089238810b13a491f405f883217fc2e196d880af1e0c000405180fe5322018c4152351008620587c0803f0084718401b9cb63f2428d8fd8802b506c508903309a63852006c03100a2574c00a801f0036003409286510c860824103805706260c1c38380451dfe3bac79e8f5b145a28cc39c85571ea60a6c6e3805f273a04e43f594b11c85017e1038eeb0056190c32887071eb6199c79e82091dfe35dc743805d00be0bc4854842d068a4cba02fc73505b6271a02bc01b13310146018801b001a005432886430e0a3d6c9fe8828809b1724a264031803600549fe804d003e005401886430ca2003438380450285013600f89ee808b0384aad40318036003400a804500620c7418b846500be015a018c00d002a0214018899300a100c600a804d13de00343e6800d00620214193801529de0904b8a86090c56048422a809f1101048632586430412081c1dd829d0baa1b1204fc6090c560034414864b0c86027c05a913b0baa1b140da8b50813f21344d894131391021600a94ef0036003400a80850626027a042c015010a27bc4ba804d03fd02160068564809b044c04240458ca2190c3824031801a194432180450e0a011400a813d0276006c00681250ca2190c1038511009a449c8f28d491a8a34ec48b80a71ac2198401882b30e0d))) (q (ReplayFast.packedGroup 6 0x116468c888512be1f8c68581670ab61ad439f8711245d1a4e34983190d260c0c6958ac119ee320c3ee8bcb0c221fcc5a484190de51fce5608d2b19ee320c3ee8bcb0fce41a468c47e7ae3241ac46d861129711f7e5b0910e8fbb1f7468c9069169210646958693190610cc22784591102206cb838d232cba32ea3eecc830fba2b02293c5c90a4d1a4e34982ff0fbd1c9e40d87268fbf34ac56087df20d22d242ff8d2d0aba320c3f3875917951f9e3498c83062241fc6088cd72a7608ec1e387791dd91a4e3ef8d2b158234b42ae8cf70fce1fcc28882b30d251f9e69587e70fbd1fce5e5891320d22d223f3cac119ee34b464184330aba41a45a4841908b2221c4578b610c451f7e6958ac10fce2f2c68c87df1a5a1fcc17f8c828fe718442fe90368fcf08045608d190fbe0c446088d2b1a5a1574641907f1262335c9f4823b1de11f7e69585fd1a5a157467b87df17965be407f87e1a9ba320a3efc66b0fbb16b43e98b488faf18fc92747d5878a44d23e9c44f041a1f4621596ae8f9f182c93787cb82c6141c90993d30bed1ef622697068f171adc1e687ac8ef3119cb5c8a1a8ee73bb49b08f088ed3471ca18476184e237923a8d63b0ea258d2163c2c1058e10423acc6110fce5c623a8c6752c091d160b581bc8e6705a407295148e4f5974691472188864f443838b488e3b501c64147198dd60a8a386c5ad169224c48d9848318a6030415186eb140e34b2384c0f30e16587a383c0bf01fe1c1ca6393a11a591c1e07f87ff10021c7440d83ed29791bfe30385072a7a48ba37cc6070e5e496c9dc827c83d7053c011403583d600d2378c1eb0dfd00160f580048ddf07ac3ee46d983d61f3a36bc1eb119d18e60f586388da307ac3e946c9a6b24e5c871401f803e28a2361c4490d5f1f149d046ada65643fc89d4693aa96595c620468b8a1e586a344c43305421c84a744681886603f233dd52b268d19ae1008c828cd332ec608842518a65adc10886551dd519962ff8b4887f310d4308841701fa5cd443f83f91a31197e07c96368caf427c919465588ce3b6a327c6110c9d194685c8d188c9f2d2469682b118a5192e9ba937e8c87361c3294637a7d2094c039926c8c2f1adc1ab83cd27b50456af2910b030e04522bdd60921124f5c0b585eb01a6087c8858407029e08ca2b0d09d0dd6031ca7b83f52b0a1b6228ec7110903155cafa4471ab1e1bb41bb8703226d11be21184a707a6080c114955488db10cc888446b90fe0fe683583a9a9a258da1ccc7c921a50e4e30b94f0850b219c42b843104760e4a127c27f075107ae12784810ac207aa127d6d1073107ae14289f103d6106424083f90c1e093c1428399089e1374513878d13ca531444388af143a147431b89cd13ba5c1c51a43f9849e0a141cc844f09ba1df40f584810bfe0714238846d08de22cc30f83f907e2236c4f889bb118a11ac321451d8a3a0e661cc897a869311243c684dc850b0e644bd848129e615848d9817329e607ac24085ff038a289c142860f06910e660f584810bfe15ec1cc83f10c220fe488781eb090217fc2bd8399050a27c22bdc57b0901192633982888c8b19f4247400d8e520032321d6cf144d18de0f5847108fd18d620c817d0c265d02319c4490f0e1f0a2dac78d28cd16b621995d483d7093c0f58a2e8b4f1f34b5a45998c16072c2839743290e17dc085810f0ae6008a109c2130a59162e84c919e83d715ec0f540e781aa039c011457b8b9228722b0c5c30b9228621f7c16b13f24f5c13f8195011a06ea0f5c24f145e07ac2fd8a1c83d70fbc0f5446b87760f141e589e521fa27721f7c46b13e2093cb68897b0c220e641f78d79078a1f34acc89e488d70a141cc96d112f50a16235846d1af2357c6aa8d570f8e138451a82850d6a28020f5c1eb144d152603f87cc89d3113c3c695c289bb1efc3e187230f990fdea3387cc873311c423781c70c2222ca109c0f92e8507ae4b181eb0426093c23584711286285451785530c1e17f41cc8151143a4f742c24399849e28bc2fe860f0aa611ac23783990c3a23744548521018226cc21581e48733093c51785fd0c1e154c235846f016a0e62149c189032609fa109c213052605a40b1897b021224c2149c97b07ee0364066829287ef210c0f24293843e5ce2109c1eb0902137430981c708d611b414989b30856037c0f28a1d02a205a410983f689bb17ec2fe8a08852707ac240861329be184c0e3847108de21ec149846b08da35546ab8d5f1a7a4c9c2708d4b28ba0ae46b3429388d611b406c82139aaa355c9948d5e83d7093c305821301c207ac9fc969908020ffc51784dd05250426086810900450a4e149897a89bb183c0a8858908d611b40e38a1d07ee35546ab8d5f09d213840d481b519fe2792109c4810c1e084c4bd8a1d255a17ec83489dd1366106c83f89e505d62d044f844a188820832109c4810c1e11ac238846d143a250c2fd84e913ca128426e877d13ba5b3c214816b2e7e084c46344e988e211b42b044dd8bf611ac238846d09421df4b6788c7117a1dbc2c144a18bf6183c30f88db20d65c6490989ca8903093c51743f788d611c423785fb09b9084e3b5821287df11c4237861f07ee236c1f883ef10f50fde238846f13760fdc1fc88b28733186c456852086e301ac8fb42f584760e62127c24f27a2) (q (ReplayFast.packedGroup 6 0x201430f489f8b761c74555480591ce2224553843526322a521cec89f0ba60e7445596250bd617c42b8880501221926252960104e6192427e48ab870e5b44834859302e622acb7b8891111e1a142a89440873b227c0e5842b2da2174c45896250ae612942db8859073907b621580e5229e05a40f6439dac4a15c425285b72afa203c3dc82890822450c1ce48b1870e2234455489f8c2a41a4556889e81d703acaa148abada20e1c30a817310f653745328099086a10ec54048a38e4645621efc611297d03ae30580eb23190e1e1ef85bb070e41a467396d10606228c39195990e3a337c69f85cd19123ae431086112e051c76252871c914705ac1c3842b11552276b83807f11450e1e1ef86152da253748348ce70ffa22741c397032df253b407f841518b913ee14e932709f5224e3ce8f52870f0f7c30a87cd29ba41a444e8893065a05ac75b83bb04ba08841c387071dba44dc338867d20663fdc26792c8912718543e694dd20d22274ab48fc88ffb1ff444986110c42236c83597190b9231aa1efc42b2da20f7c1dd88b1060641a467388cf2b32232c46c861122be187c07f88e71112200246cc7ff0c46154c1e58b8e8fff239c4448b8708661ffc22c48cf99ce0eec21595991196233c46886230c3e154c3088ba491a3236c8359719175d233e62f83c118b5232e03f970702d646242038d86916318543e690691e7a22762ae889c913f1f3479e4897800216a476543dfada2225c44f83df1d72339c311861f0aa618445df489fa0d2227a44bc8970e1e185444a8f650f9a3c3cacc88ad862a0f9a44bc42b20d205ac44b889f00fe1c8cb8391892e92101c3be878504b208a45d4837e912f05ac834842b112e22ae03f87232e0e228e8c49749080e1e1412c82291bbe0dfa44fc9e71e8622762a98d1c912f18543e688931e791c0e17c8702912b45f465048938aba154c67448918b922a62447c5c9156122362e48abe900b10ac0b589f91009222e38791411ec91c0e19c83b88df71c0c37d81209087210c011487b8bf62afa3b0c76106d521deb94862290bf507c4c197111fc121561038573261a16ca403c623100e04d21b3c5c70c4500761b3801c9087453c285419f8ab2067a41fc5ed016520ce2b8918a90531054b35481591ce222498c47e1832a1f82408c55d195d20160f680e581a60392400cc6718ba0ef44da47ff882a2e623fec5c9174d12ae2e984aa8ff3172452347f7878e4dca3fad38727ea24e23f9c71112c91f962a591088fc3062c01147dd879a1adc9ad478f8316058c0de47218ba61c823b2d14f08211c86011828b28051c768bd8195101d1c362e48cf28e0f10ac51b46ff887603fc02646f9ae3203fc6d646e78032051c991417b82f6218a358c3cb1b66539a349c5cb0ede1eb2344c013096119ae20c91f08cd30cfc16640e581ca008a1c0c5c9189106160c2800587020012327c0c10dd60afa2eed12b2801158e35886e70e81112e19983c121690fe61d387652c7d0e1e0b59680822b112c3e8811486ab061c885433195820cc462983f906aa158c9b48b49070e1c722b1c5dd06aa0fe43e2864f16921bfc68c89ad0baa158a327c35501ba0fe22eec3f9140e0d561aa8cf70662314c560864f16920fe41c3839919050e1e3e480bd0d260e1c5e587212ba634621c3d3f719765c5c3be91070e225a6c83f81730bba335a1aacac10c9e2d241988c53083e34b41fc8669190619ac5e584350e5e0d548318d190bb20e1c8f2466b95820cc462983f91a5a193c5a4866b0cd3107c3868bcb20ca1764379464f87f24f44327465188ce3e52327ccf707f24fec65d86091a5a0cc462983cb08b622143f1864f00ee27546858d190dd65902327c33106550fe61fc95b51a562b04696855d0662314c3288b490bfe246c32780f90d11194656083311a560fe46968651060a304469185c90aba314c31188e10fc64dfc3758d19255a32ec1e686688ca315746298c830d265c043288b488d2703e407f868992622f2a328c55d1a46172431188db11c241ac4019719179624c407c8131016a030432843f99a5633dc3498ac10662314c344820107f11a261988c5315821a241fcc3f917951a26641833118a641fc8d9893100a2335c0b980f919760f1434495c926911a4e1988ac118a634ac67b8d2d0fc210cc07e887f11022214835881b10065c64a188bcb169214bc4988d1901f25742198cac10d260cc42118443220e1f24b8b93d106320bfc1888dd92a4e4fd45a48d2d190630449478cd7235e1adc11d87652ba636141668d19017e393a198c3310d2603745a486f90dfe178468c46ff979633dc20c9407190610cc3e28ac112061c1c40d844911025bac66b46f98d26281c198ccf71a5a1f7434982a7089a0cc45a4841915820d5468c8201179627f4440881b0e5e484c8f2922f01f2047c352906f096217646d080b50df2438c37f878f091245aa1aad5d51df610d407c95e517950cc60e5860927f610ac0f48cbb0822348c0a883cb0ede0cc422d909906a91f7667b8ac10d2634b464187e5169210643ee8bcb01fe10cc83789fd2baa17644408d191036181c28381db1b42054405a93591a46597465d8427065a0b2c1f1833b06ed1f963ee8bcb01fe10cc9fd906720d232ec05a8d19082a531c3f284588fbb46cc498848316921064386c4330e1a) (ReplayFast.packedGroup 6 0x18c06b8387131e009c40287fc8acb1e941c687ac8a9313d402084fc804f018c86980268947109c848425991c60822094c5eb29f5018e01b86150a91009e013871f006e018c03f80e9a3121c8c2d2922e80c700dc38f802701d2174c33e8f23068a0acc2c491890e4616943c287890b523d8479782591d961a3411480630946177477540e9806e01fc013c61502521c7c2dd8387004e2e74074856501f2457c532456582521c7c2b285a50ee915962b2871f0252185401b85d3000213743dd84070e561fe44fc8229044e0a244218571095e06542dc47f9884e594c196930707c644747a941298e3e16ec1c38027006e174c556867d0c463c5c23b88e711a222240949679148a11f45214219868a0acc12e82211dd60864a5186611e4613b47a9471f806e200401383872da211dc3fc871f1002009c01b83872da211dc2b287f99e92234455587f911225bdcba1861101f207dc835887f13e52346218843314fd20064748f4911a2009c55596d1100123a638f88d18aca3d2401380d7070e1fe444788052dee17246bd8abc903b459c16a471f80fe00da33ec48f0cfa1c7a013c0270606009c246c61529b9009eb6880270cae106401b8427091a5c145c194c52b662dec5a9833907aa088492883770ed6054482d881d103622fc46e93351163177cb95448d891a5b4401385ff0cae00dc440881b1206368405a8bbf0e020c54274c72300fe48bc29891d50ead123601386572da2106401b848d2e0a1164218847716f51236b688027110e22bc32b8471979e5c0c4e6419b80a200da08bc61501d324c408b847101d2066c8d94471926246cc08b819b089e1f3426e80f70f121e1414486fb0919085e34d85b6823b17245a24119878a2c8a013c387004e0464473888911b600dc08e830311d22c2208ec61520d613a2013c0270232239c444803708b60eec4988117023a109c4fc82550046089c0748470804f0e1c0138119042e0e1c013811911ce222446d906b006e1854274d4dd08b60f1423b8acd2e322bf210bc8e711120c0c18a88e92b662b7a013c03700a204644738889070e080422d83bb116223ac25284b3006e24c446884e901f2045ca9d942910ee01ec01391b30336089cb1d8217078a2bf210bc0f911ce222446d8857086611641f682dd05c6544c1a282b3236616a40cd8f27044e4a0476f8831042d23ae1c382af1bd604644738889006e27e449880f904aa081c113845b285221dc1dd80b500f6331c02748e991b641acb8c8adc916315742a98b3c82330e1c0c788b1070e23a408c88eb0aba23cc45589a315b523ce475855d11e504664748119116123ce4558b4282331294ba18507006e4d044fc971d040e15c408c48e9870e23a4475855315a6268c59b48eb8c42188c30890e891d300dc1c388e90aba154c0288b3c91d3188c468c5c9070e2d12458c3871162156459a48b1855e188a449c5c91375115e3c683b4856b17fc2fd8b26806f00dc22b88ab112600dc22b83870e02141c39195992c6e15042579115060657141b296a90a6205c445883ff062a0ad451583e70b5e06e2449c03708ae224c455c7232c2d224e01b964908ad203eb2d965c8e3b174c38e4457806e5b4422b88ab0b7620045554457870e5b4401b84570ba6200639196010a1e12942a3880f00da0c0c0914457ab320c0c22b8cdf033e14a631188d118e5115e22b85cd0ab2188c46d88e70ffe41ac444861120c2200222bcc89211a318422b8881103614a242ac5530eb114a66808b35139e32a201bc0370a52174c2b2888d1e9120160c885d310a914a61c38037173a2aac29488048fdf184430f4529806e2aac1c394e5155e14a444088dd0c46155c5498a87154a1a4621993188a53206c5268abf05e7597454a4129953e291c4f98a9881af2ab479e4037806e174c2b28f3d0ab215746884037870e16243488565006e035c2d985731e5e04a4b0b97430fde0bcc19641298d22159438783871eca035c7a480370b6615cc2db812902e214a40dd808f0d9a224a094c57102521e2437d40d78d2215943878037070e129425684af11d23d9447580d70a5305c442181bd03760a5cad040d79e921294257850711c6035c2948f3d1e4615642ae934e91d73d947a488d911d618fc362889291d703a437d853091d31594498853f01ed04a607488d92b7104662f586fb01d248da06bce4301ae3a1cb548f3d025a50546e340d782523cf201bc3870d2215940c78589032e062c0ca81911e921c3c7b280371e5e23a43f0884301ae046472188eb0fde0cb2474c70f1eca3d240748e4311d223ae0b985cd19123c4c0d581a71b8e3a9c093812d0afe2b1c5d940378b5e00da474c489012e13da471c1cf2b392366020804b0375225e283854124b60a22348c5652226159434884a5070e162446c96250ae63cbc3f783e7112d2156b1285710be617c42f5893110aa025c32448d9894a16240c58f2f2a361fbe259825d0142371c02c849d11421fbc043921b004a05c47534897838206f404b817086eb065c1ba4691955a159479e449b8b12126c24e869100c6225a467c7cd2225210e42180d70045232e933854291634c549cb82d4870f0e1c224878d0c2a137244fc4fd09ee19cc24b489d854e38f21cec43526310e1eb68838708560e741818723113e22ac0b5889c915721ec402ca650c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x243620b9734919f11148a445b58b6a233a484d66715dd241e38881132b7924169ba861a91ff1bac291c5510a46214c9d8487d886e08ecb6245238bfa22bc43e852291f715442a98a8691f31bac5a748f58a96154c53a48f39a0a597465447f98ff2188a475ccc71e4523a60608ac8912321dc79a488f82e655f2445cf050f323cca43bc6eb16f1216e3758c2e908f1cacabd4843882e311a41fcbbd0aae2ec2412cb3d0aae2cba142c3c3050918d621c8634849f002c12747018c1e1c021b7c36f2bcd1d161f087448e0f0f8c383481d8b7a5c8a052c02b01491de630480768ecb0034198475f89ca47aa38fc44f21091c062fd922a8d4710d4ba04683836e517a2f9c5ff0c3917762198b8689eb10cc21a8b8489e3106459f44df8bfe10644dd449dab7e07da24dc5ff0bfa2c0a243c0c714e511a6375873c88c31ad423e84de88bf105c89a4389a0e6102441f95fe870f09743a84063815e018c8c342f9a2620772172cf091e0a3c34b118eec809f3b6c8bb8f00804f013c52e400d804e0bfc00642878d3616c201fcfcd207900360138319004e00fc22193eb001a222a01fc027104a00fc04387f5050e4d0c2f585f10be60be4a0b403f804e003441294f314de110c211803f094a174c17287510122117c28483870592141c1c4445fac061b1c33a866f0936450c40e438785ca00fc2e9800d104a29bc2848b1d05960b24993801f111d0b962338026807f009c006882514de110c36684670ea2142438f803f262a0b2c164875f014606541c396072b720b921c3caad0e010c5621e96f2850f094c97493430d4655ec172412790b21d92027ca552cba28e2006c02705fe0032026c4a5024d00364128287009e585cba184a5004e0c6402694f30ba6049c18a84f5090e003218ad29509e10b46abf8944850f013c0139069009a063c22187c10e22444c41287f529e60c6436682d1050e1c7c6e480ec850f0134013844308460a1c23442d19d8a177460683871086171c39f93750c450a1e027802720d201340c7911329e60c6441286cd07c21de47a98e870e1e3d941438dc7036e1e747a4428784d204ac42185dc809f009c027804d220908ae7a9819b9b8e09a477f40d78a6a3882027c04f0a7e01340138423062253cc06b871f00ce450ca44885b07b60f8422f81ab05a1035e01383190622013c29f80d7024f174c03740d7809a035a006c4430019013e0138127009a108c22191130f7e1ca43c282870336013cb3d93eb1aee458a027d3d9009a444c01384430632108c027822b04521f846bb82d101ad013e9ec804d2226009c221831908460b5433c846927d635dc06b804f05a30c54b55419b86320c4421181cb0e6610449f5819b0fc20c549a2870f2d565454366849105920b44341412788120b0c154840d024d013e0d581a7009e1f82093c04d004e0c6421184691c86035c74381271b8e06c40d593f30515048e1a68ea8809b009c17f804c81632e643b78bc6810f4ba41ba954480df13f427b86732279013601387c711221184033882500de021c252802708ce0134a7985d322ce048c8bd80b1093a211c1c4c4a5071217ac2b88896908f154c2ae8117177a1844b8c906b11b65cac68a449d8e024cdc77896a71e090136013846711221184033807b104a01bc07c8087094a12cca79917b093a15745ed8b6514b210ec0268c0a893b3c9477888771e0a46dc3d9800088c32094448806f004e119c2308751093901be9f4943900dd1276013846108ce22440438825093a157460b449d9e0a12cc2c48dbb094a3c9402c849d1142211c3ac88331de2453434a92dd000216a475e4891810e12942e9849a8b7317ac2dc4833894a13f4139960323c501be97482f900de45ea3acc2f913111c7ea7995f68bbb2f5c3ac8b5a810f20940138467010e20ccafb85dd004e0c64366871e8bbb0c6436684671e0a3ccc6dd827114b21e8c2ee471f8e3e2ab2419d4f3004d196e3cc8000810f209401383190d9a119c2c49297010e20cc32d81ad03663af474d889124be5732448cf331e0a3bc4380941c8cb73ccc32d8f049067009c18c86cd0aba15645568ec5176e31dc3ba80ff1b924ba4a9a465b8f463cc2043c3190d9a119c159836905920b448c08ec51cf63ccc79a8dbb1dba196c0299265224a20e43f680871d32296441948439d3220ce3ac86b517b520961888026900b4d0c3c6883305112006252923e8ffb1b0424b449b8a8e150c3d991e685cb1ecc2dc42d389360b9416947f98aba34723b3c4ad28a513c6278806722ce14c2284c5090ece099caee47679dc2097c77a4761808245521b5c36b0ec237bc1348f9e8df71bec251471f9d8a37248c047019e663c141338ef08d1b18ec94e468b8be60c52129d0d127d24e1c12993f52b1917765ee8b670a531844412971889d34e5c870449b85ca37721c3cbdb0eb22d9218ac7670821066e154868a822f15742a98c7c80c71074596403789b6133c6f94027804e2a9c08b806327fe045c01b83870336141c38083152b8a13a21c3c027070e263c0cd849b0aa6339463486ff1749126e0318f3c8337066c08bc11700c6434a08bc117004e2a9a08bc063004e126c08b85290aba33ea10ccbaf2e3231ca08bc1170431126e79e855d0b9233c210cc063006e035c25984a51e5e17747a4849b1132439c10c832c8bbb) (ReplayFast.packedGroup 6 0x1f5c2fb93f90a664c7a37ed3990def26bc09f4567882a2f3421a84551102206cb3b8b4c84df043c258426d8c164c72134ccbd0642305467c83c906360c3c00d832104d227bc62b8c8508be220c896826d0e9a09bc22493430f8634ac146c77d2cda349a136c2690636315c10883c9274609b2137c755061e006c19083e7140604ecb1b426d80360c8418d89ef07ce3df2134c3c906364614187801b0dbe1d1c3a986fd0dee0a3463184551102213462b894d190901a60348dd31f1a09a47b842639f26119c7bc40c9806e032212fc40124f102960058007034501a6034826304de378a034cfb504c2387a00dc01b062e0c2c18e83230e165a340348c15014a4adc09e826d04ce49dc4d98a0b04be39447d185671f55282eb46870b1c963b742b38f8093675a343858e591f8a3ef42b3c5191a3509b692f8a0884cf159c133826d04be3eca133cf8b04ce3dba2b3cfd11ef2098c7ce40a580360c5c18e856726aa01a4191870b2d1a0c2ca21869d2af60e5436691c1096619c4052456780d2006c19183172d1a1c2c18e830b182a26cc118822f0c76001c12b85671416099c1388de094173ecc1328e1c936726cc505826b04da3872505cded04de3f424d9cf791f1609c46e8406980360c8c4e4401b80d2006c09e831b06420c3c8bf89b3182a280c3aa874b1412010a501cb010e4628224d9c32107ce1124505832107ce112418d830f182a006c8bf813d07b248c45154037936600dc4b049b38992135426b8df68037006c03445679fa237b41348f9c874738341ad84c31bfd03268ba8e0a814b3c2c6e08ec31eae029477140259e6a3d2c2658f1c8037280c18d8321074600943aa9355182a32f41e68f7d00360844621402587460c8418d87311406049460a8cbd079a26cc8bb935d045e0094b3f8fd71f8e03242b38fbe9367346c4d98c5694134ba43ac854693670f3410889b31c8d0e8e50484490746282e3aa93a08747282422483bb061e0c8418d8a0314561df41d283a3182a32f45078a0b26ae06ec2dd967f18ae106c67c8c85225e44d2507c723013a023409d8b1f0a8d282e68d8a0b0422315a505cedd2822146c7228e4904d23672504c32107cd280e5048a0d14061c2c1f384491415283618983210e15280e5018a09863601a2501c70b06421d4c3878a090892280a504ca0b0e15280eae7967f1fb9280695383ae820b01743fd81049193102420683dd075d09062b588c90dc9087e0de81b9013a175a0a7d3af0d250426a1a89f90211043610f85eb221607f4203810d021209040a749ff8126087a4fbc1b9013657a24f8c56b0b7e165a4f7d1772d8124f61e9833918ea1b1ca2d8699127927ae04d908093d304fc04d832693cb107c9f34773878e1dca4f1c41f03b6451c0a880b525524afc29849dd8c060ce4954837902a21dacb6f49db878e266a4e5c4670ee527262338394938f112442b88c505be08e453693ab21d927162e28eb0830b05540c249c387c606e2416c82d22f126fe3ea943b2105262e08996548b330f2c4c5453381c2141c2cc8532937b0a84340946f24e125be20b896e93731b9488092a28237027408d49b7837216a40e149b5999a05f468349b39dba146c7bc469f839a24c422794cd01ee545c34f406980d2346a4d8c3d704a126be087802292eb533cb9c8409030e063410f81e1273119ae302866a92d310644b44965801e0702034c06919f11b563c186d48dbb04e492346d5878e05f437290bb05e918d69b1938528f10aae4ba8920850b0aac36e406980d234bc18086d519b20c4c142956d11fa25945a686351a56094c3e68efe92cb5384387967f0f9a0f9c7ee46d5990a10cc2248313182a26bc5a6841908b22204442881b0fc625943e686d50f8126be219931d0856538406f85f91a4e32f40f28a0302a2220445e87cd22265b9c6954285990a30545e68433126246cc83f80f902e655b466c828510fe44d45018419197a53845a649ab811a008a128c33904a101a6b46870b00d126a63c186e50b7e23149d449a386260f9a4d0c10f2d29267e1c2899d8bae06f236ac7110da9211e22490ed25fa211c3e1499b8d6e589a469c86711a5266607c97330375265620b86eb2826213444083cb2269258e36892e28dc305940b6802285530aa49cc46d58d6e258a281c5d32af90a9628187130dc20a9436a4993878a18d24c6c56b0b7e11fa4c5c3cf17c526263d685910f4d261ea3c938526c9173e25291590b9d2616113802293035ce4088974512ff491c8fb923e92f70f3c22a4979910225d645e947892df25bc9d8497381ea04fa4b7d46f08bd25b60c0854492d710cc1e1845292d359741e49226800b00140c14967877a18d24b2c6051b41258e39d851b214925867f7902309a238324aec5cb2045255e6c08d691be1255627f869b09ed254e08b8a8292a3157452d494f88721e0c881494d8422567a4a5c2111c5525264f38c64928f105c4a2c55129d9250e869830f0f992506a7b8c1a85830b04735470380f61d420ccc221084e372c154844906720734ad28229044e080c0cc95110e0607f249bc4492e0d11be22484270672072c20882a92b4a0f4caec846f16fa194c03990ec8d3f1a7c33d4935855a233a3fdc6d10ff524ae2ab86229247105c20a8c20923b155c66e46418c82188a48cc6eb19f5245e20b841514e1)) (q (ReplayFast.packedGroup 6 0x238446f906b0fc644b41118b09285e306c3b294ff18ce0ce419e856719010cf6643842117ba1adc9bf86df0672211c3be87a50ed60de414282290405088e221816b2a2a02d49568c7f211217e40e5855d0c46238440188dd109a0f8409a807b037205cc04c868507ea0fa4633864f06720b3460d41fd87c210840fa81f702e603e40dc89f7011a024c206850b2b5507ee11981fb00a207f45c38c731906088c2fc85ff21122c22111c435013205f449b8c6683fb01445c3861118e610d40fe8b0909be0f1423b8c6683fb10d430889f902d607f49eb94e1142a033406c827f18361f84046841703720eec4dd41fd801a306c20b8a150ef5061620f91470172076c017818483f707f47c3805103fa2e1c30886150f9a31cc21a8223190e31cc214816b067a2a24a708a15128207ea19ec9e707760f141e78c6717ba082c11292a885ef17ec84b41fd80a22e1c0fe82338b9232020fecc8718e618440fe823318fe53c4473888903f656cc1898bdc846710d430892ad044728c458441fd990e003454489df03f731ccb338c1a83331b649704133882e17ec3bd40e981d23d22028d4ef00a1045e2ff94311036237496840518466088c62e845d00a21104a79833107c20664188857b063207ec31b849b1612183c220893101f22a2408b86210266238403d88030ea204c405f8bd88333066422093eb29e60cc449887c701f20d720ccc44127d60f8421081cd20fe24c412a87c72a7610441948b0902d64f5c3a39539232a0cf2028ca8100a22bfc22e8c69017e154c2fe82f70eca183c2e185f311b62374462881b03b205440cc8c5f0f0650a407c81fd02e6424c63542f798320bdc1a140518c2a5b44028857b0d3d1176639844127d653cc19883e120fe46cc3e3953b08ba0c4423a8c6517b6170c1e396a30ea111d69568b09126203e4a9d860f0bfe2a245ee855d0e0604ca22ec93101f24ab4584835d9836183c1ae8475150d0d763068a888687014463842f79502157457f85ff06850bae9d387aa844753bc111823305d6003417b8a8d15820c44533907f23660c64545817315260bd62e182f485ef0bac11182330fa61d9430782f719420c4483f8931236603e40b984a10bfe0d742ae862111b6231422e860f27661e0c649445d97c21dc4646435d99222f9416cc78305b225f217bc2eb06320d72175c223152a088c11982f705d61174a798931066203e458d84a30aba5c0461544a38c1e11d461444a196322c2c57085c310e1117660e8b0d193e17fc2ae8343aa06246a175c2f7089e088c11981cd20fe46cc0c38ca1084a09543878411068621643eb82eb273e3d6419483e508ba397217bc22304660bda22ec55310210d76111823319410bdeada8ca0853f2c6ca178c2a8447113ca67822284ab24c4227951705ee1174a8842238c2a5b441118427053e0f8483f89310af6128412a82272b1e0b041bb91372a4e19dca8884a30a7a0d7214fc2230466014414f4199884e0f5c0cc429fada20cc42bd82b50c2a4b4446d8857084e113c0e687cd09ba03dc395867b081a0a7ca1b83d704aa361a14fc44f039a109c26e80f70e5619ec14f8711199610dc9d689308ee31e0c16c4223889e26cc21083e120fe4fac498953b0f8e0ca425082550446025457b9299067b0a7419e96510ee121c635b89488d3f113c214907f0d3d0bd635b8783078e0bd443887aa92931e0c1e382d927511b5e1e393928c1b1574b80435d8c1a0cea16cc86710ae0f1c7c182d906b914162e4942e87131c4c282876d0dad093e2ae965b286108cea778948831b0f1464541118222533cb9c83ff030e063413f824f071208ca4f7d4cf08125ce4a69939913fd250644388af25a2320a495c94118fd06660cc92a8920b171c495473d920a1cf2086d08927ae0364066810c821304240b681090322024c0dd410585be0b8c10281049293280c62e894914062a224a4ca0313de15ec228861500a21f344a48b070aba3cf24a4c9ef0eca170c21381cd089e114430a80510f9a03dc39584dd001a19eca6d88dd11ce206c444905b2b6627cc0a88a1907760f5c4a44a199cd608845ee4a158bf63202501ca03142a1d943e9860f0866170c5188b1a942b280c2288615230e5c1443f8887118a22bc22796d12366137419881730efa183c2e1965925a1284e5ce8a31221e105c51d4a118b860cc2505c5bd27c11a7e26e87cd2c9e1a7a501ca0b140610cc52689ef00be1d92507c5c31461280e5018a0b88a215ec4d94a0393de1d943078433031e170c9688a3111ce2d1444480512b66116c5a78aed07760f142ae856706722c8a4f7c45113670144195494d8bfe106484b4747a55a35349eb4701815e063c88745678442109c1bb925102a21dac3804533a10621c4b414395884a5ada134c43512d107ae04981b103d5006e65e82692d7609a42218323063a0c2c00d813b072a1d6423387511829006e134831d182a09a419183950036141c2a2831d0616150c974846708ca14cc9dd969f08860c5c62b8bcd08360a84108843b079a159c05a813d22fe4a6c6b68d331afe1044aca884a8acf09a4191839508ce0c7418b813f256e59fcb63453384d20c2c642426984d233e2136c1892ce509a665e83cb29de105400d8bcd086a1154440881b04d2349cb2e826d169909a600d82690ace182c0e58507008a) (q (ReplayFast.packedGroup 6 0x3a600b80250a2212849eb90890bda01441f081752b02151494d8dd702d6072c210844308ee566c48a83290f660004a958289044a594414e80a1155a222a068c3c71f39009601295cb002d009600b80e9091200941f0817508ee0c7406884431a3a263c0fe85bb07de027441941fd8876513404c80f902e6140c6698d0118121ad411d40d187c2110c18b8477063a57e40ba843b031e0bc419e86cd03fa0344256c5c90b9a340a178c3e102ea063c221831708ee0c74afc843b067a1b340fe80d10b920bc42e68c3885e30c5c21d861108ba18842ab8d0481a30f844fc8611289a187c07c845d27e2034409f8a4f0a122f4a0fec33d07c205d40c78443062e0c749f5847713f21844157944d0c3e026407c88db02e64fc48f2906b01a21ecc09f81fd0002293c0d9850905e22b8a11dc23b0ee5117646e881b11b641ac20f914703b602d422e417593f205ac9eb80cd01b209fc3f0808d03710096074801702ea01442448025131e2adc84386ff1a2905d600b80e900a21224012848908ee063c23c8175157e421c694417582ea1bfc5624175801a10ec3089087153a24fc53e972b0b92237447088af289a026440d87e3023203e4080810302ea451cba180c3155e1bbc2ab86b50e2a1d0437186e90c7111e60c78121949a421c5a74025801a422495685ed27ae56042a2800d27ae4a6c9568dd7016a1c2c0b581cb07c210842218477122a0ca439587292a560484b288225053a11e403d80a10ec21be45549521004907fe283922f297612b40ff92368af71ecca0740e9802e122402880e889e3024c4d540e981d20c8c24e42918522070224ec44308ee4fac127c31d179e2e845b386b7078e08ec4e540e9ab6a2efcb8192ad001a00865e78a6516f2093c56e4017802e0cc4082848900a200840748bcb0636184462983a9886617f420b87de81d3005c67b4021802e008468c401781d2005c2448105075213c42bd85fd015e1c8c3bd843b0c2216ac33b849c8b5717342e482af06e630e2278c4a113f216ac2fe88552daa22343bd43a981d2005c2448021020a0ea430884f109121bcc55b831b0c22122421d87230c1a19dc0fb80f92b7a0fba306c43b0c221c021f7c5c90b9a33f21d4c4a102d610ec30889f91086339c3798ab707de4f5c2dd827f137602340ca83bb0371005e010848901d204141d4971319d615ec308860d165a30dc46e80c7002d1286a70876487535c4c21d89f919e6172483a944d154e03e484493d7094209fa074c0510912041401083a901d116ae84493d704fe043c250c4af247d0ea65df83a915ba16b41b98a6506362de21d4cbbf2e060ea41f794e10ba612848e68bb88753003453284a12e4103a60288bae80430084074810509121874956857b0cca16ac21d86110cee0ea22d5c43b0b55187601080e9020a122421d8ced2e6217ec2d5c65f289913a615093c8808b182c02280e109d114a62ac8528804303a408284890c3a10ec308807f2c6e1c8c8c480f9004248bc2d5857b03ee4c342fc915f0cef41ac43f86810c6f1724627461d891203a4082843b2c6e22ac07c8c6d19be5132306d72b19e515ee18d876481d3041402880e88adb2dd42e38b7081d32f2cb8180e886bb174c1ae40e980fe03a2251c5c916e9128647388892dc5126e31094f112a10cde2fd8bc682c355fc98341198eda15b43bf83370f5d0416244849b0942041408c8cf708761844251883b08b221fc440906b103607dc82c810102061d742ff89d11b42050401785c902c2202c51186d8894718445188b4882331224082849b0942128c08c857b0be71724694457b887618445188b4e823310ec30881190b76047420c891308b2155c43f906b03ee416407c81732afa1724682451d905641ac42e887f29e9046621d86110c2a28c428e898f0c3e239c44483490232116a28ec18f0c2228c48af80990c3e03e40b988e10a0647943f1851d1669128e67d870d0945159e085854286bb129404e974309ee043c085835c894718543e684890876049459685ff013251340b980f90202159c281805b0c22338c251817508ee332a251ccf30d6a128c2ff861f11c2229446e881b0c2a1f344f68ceb0726031423e8461186e258c33e825d0d9a40122b3d74319c6155c79e450b8b922d0a062c0c502b60762251c551123904160288bcb00a2122424d84a1175e2f3cb8184330c2a1f340828add0832116444388af0c46154441f85d31e9104162198add0bfe10644e8845910fe22044438857103622bc6d086230aae049408283131772013604e804d2c2d04165e3802f086605545bc8bb9054202e4b0b871102091286a7084a119ee4f5c95680b51a5a314c38c8d18894327e40b593d701b2033413f87e1011a270c193449b86620034195448983f6317223ac5c70ab2187222ec15103f9110647d895286f30ce4214816b27ae0a4c4fb435d8912008a1a1cd87108d0cf604e83e1067a5d0c2e9816d02162592163c16b03960f84210843d06720b1c954433d8ba65b2a111c3390e0d07ee02881fb2b6a088a119d72b1901088e1198b8704460f84210831718360c745ee82511612107c3088c81142a5cac46d88dd20d6206c495914703b602d40a881fd0872319cb5e91a513c509461f08443062e0c740b5951504a25a8409e875084472e1c643861107c22a242ae862311b6) (ReplayFast.packedGroup 6 0x264473817d1112087c1bc8ccb0d0230ba10fcafb0d022cb20cec085068a00f400b860f0b1207ec10f8a110339087e1c08c6d134a21ea0cec345007a07ec00b80850c1e187c83a88e7154e22243408a7c810b0d1401e80170b8602141a2824f007a07ec21d8073002e162430a944d013203e40b9817d043e05ac59184211bb2194cb56831d25d24a12042c345049e00f400b819d0109093ead3818e833b16245084085868a0f8401e81fb087601cc00b85890c2a513483a809901f229340b9816b21121d1417780850bad01fe48f87a480e70d1401e80170b1201440fd80732956536c473888916f21a045d78345007a005c2c4805100e652aca6d88dd103617fc5bc8f7702a2190c30a842107c2087c03f8339087a5af418e8d872afe55ec1d8407f8c2a0d1401e80170b12190c02880732956536c46e881b0bfe2de47bb8151043e07ec052819d0f8e093a039c345007a005c2e18073068a00f40fd82a10876190c2ff80170b121854a6d809911b62374473817302fa215c40d88891eee1a040a8821f19960f5c2248a6d2e0e08e43e694b70f8101ce1a2803d03f6005c2c480730a6a0ce41eb89370b1210ec2ff8315013214d40bb8173289a040c08082a480e7074c1a2803d002e162418a807311ba22f40fd843b0bfe02640b9944d01f2190c307861508420f8410f81510bb614d462780b51bb20c7484a838500fe24f43b596b0843f0f8410f42a588920ecc3be8589062a183c51881d300e623843f188dd1036236c46280f90c1e269c61a8c330ad6165c24c80c50eea30c2062c8c50c1e15ac2cb85ff0aa2031415286d10dde22642b187150c72127c3b6847d0c31190e1a2803d002e183c2c480510c8652ac36d942f14c91b6e1a2803d00a22de2321c5ff068a00f400b858903f610ec36d833907ae1b8c37c8a1129b6026446e88e702e6206c4448f770d02054455384210c851be63b495888dc717fc2c4831520ea29f236dc43b0bfe16243598a11013205f454e46b38bfe1a7e2e190748ccb2c8c11d8b488c9b170c68c45358a6a314a2d5ccf702fa332a29ac23b185d0dbe089836e8a13239c44480fd087f10c45d0416f87c610a419c86db0cee1f6c0b7802285df070c0dc85bb16b100f6177803d060a1a7a1bcc3d706f10e062fd8c4e862b170c1c042f194b6158453142ef86161a7a173c5c915e901cea6d881d15e900f617385bb00e60804177842902d60c5434f83e1087e422495695150e8a57a42f591950cca00f4206961285df0b9c03985c30b9217341988d0513f2025c145927f04125d0c07942e785ce01cc17782f1154e05ac84492ad2a2a0c346eb870b232a00eca9080a3010a3d02178c2ef173a0b9c03982d7154e10841f085090c22293430f88dd10360bc449f8a7d157e0cf4061815502a257a419c8a9d0872026401a944c8a13080453282ef80e60bbc34f816b21124ab4a8a919506df1cbc923431582d610a419c83d72bd10bbe1b7861105ce01cc0c7861f11b641ac32682ef062a50bc23b8aed0c22063c30f88df225a2c8cb3483c7169e1adc9e19212862b0b9c1b786110c9a10fc03983e108422f4c28495e903660c346ae90e5062a2c72284c2e706de1844326843f00e6063c30f88db20d60bbc2068339185e10e4a26850901f214d2177c611066253fc17785ab285e30ba177c3e108420bba326cb2d285e30da29ad5df2c250dbe173807300f608041b7816b175e4ab4a8a8bbf016a154c403436f85ce08040109669175d0bbe19c827d2bd10b9e228869e845b23a41168b7280e701cc1f0869e855b05f435140d7855a035c6f742ad855a58847be42ad84d614d47c7427d86721f6c33b86e080e701cc0e1816d0382113434f842104fa1cbc909824521ba0bec20682ad0fc2549c863954e84fb0ce43ed86770dc2361c90940738f7a1a7c210843f04fa080432680730a12174c3a891d70d9a0b9c0ca9181037235f41b7407380e605b437192cd2c760bbc359945a8dc74604b1a954d05de1acea9390f880e706e403980a516b9193613e85bb04021934198872f242626dc2d282450a8d1a7e3de848c8c9b183c52c861f11b641ac5b394ff17dd09f619c87db0f7a0cbc21086770dc20ce4210867f088a361cabb90ed0c9a0bbc13e468598ea1b2a33bc1d1126919969eb92ad1cfa375c0d14073a30258d403981a323ae002c96a461d835a46ca1fbc3f7299918662fd881d0ad648b22cac0011d7a1654792460d8c1e262c19845db8bfe50b40ec45ab969253fc59145098e5a1e2449c42598a0e0962250d64511b912766c089571ad251dc6fa445da64e30b21efc4c120310cf620f85ff03b50c5663a960485e3451c53e423ba9fe05f483588db26ce4b442ed8619129d07f6210831482eb5b8c5d74017802e56d400b8175062e1d920bac02502ea14443858d2d18a61544359417580a2122400b802517963464629833102ea199421d8611169211745b0861e82eb4eec1984025802e56d401240e9a85a53da012c489004a17f40ba88550c22005c1f0844308ee03a40fe831d2bf20c5c11d8cdb2bb6305a11dc43b0c2217f42a894f107be2374470881b0fc608eca7b8c2f2bb62f4a11dc5110e162bec47c846905b63bda0fec00d03fa2374a788ac483fb206c52694f714f905d600b802509120144074849d001a2b745bc89fb179d)))) (q (q (ReplayFast.packedGroup 6 0x184420b96670de6221c457850b0b860cc4ba182ae8a1758dc4e69655160d137e57c8aef0aba1054a7685fb15e911a62088005007a2b2cb1b8adb05e611a44e64411800a00d401e8b9d122e28e430884352c6e292c50994ed0aae1dd452184a50eb90e3e002803d06bf295415ac47f14b90ab6b2e8abe847f0f2c44941338312008a01ac035000a33cc2e482b5007a176c67986110c3e237440d803d165a597465040358ca600d409982ad047e0b7e01e8c2a855b04cc156847f28ea58dc21a82df06be0dcc68b435f871e31ea16fc43506be1c9416f435f877a0b9e5ea8d1685bf33549a185c31a450ab6099803d196e1724a3a4133ac6e263c09982e7007a0d7c57742058c22522a099d637131e04cc08e835e830b0ef41564133ac6e10d4308803d162606140b981f520d604ca0c2c03d16262c4430885350fca207458785031629055621a88148267236cb9540358ca618442088133131e05541028035030a3114626965d1032206c83588dd20b220743f2817318a255f461d4185830a35ec61f40358822194c099898f02aa081421a803505be34541c7c3cb17a90b7e0aa898f08fe081201ac205083210d430881252cce158443f888112262744835881b0aae05440ae815902a641640fb81dd19fa28140b98035013a06fc28182d71a260c9ca7f83dd19a1081620c803d040a30844a28c28840b184401e85350c3e188410285c919690816b3385610aae21fc6558ca320d616f482c888f195905564c78155082a0814579894515f108164c7815506be14d4285898f0c221884b3394f110fe2ce4412906b2c5a55f20aac03d16322c444a38aee8267194c208813302aa081411fc47f189d08163298133083217fcb3388811036077405a898b13d1061621a815d13a1055626f803d02aa308c2de85c7184a5d0c60f415589be17fc308803d0a6a18840aa8cb50aae3294ba1815b8b8632ca0aac1250b7a171c36d85c70b7a10642ff84350c22071cb3386d110fe2204442888913a20a84835885710361f8c2bf815502b615e482c81f700b604048f2871105be08140c286ef072208fc1c7875b0fb21ec431c86e9137a198439d46db994e5d0c65c46d1883217fc21a86112cce21fc44089d120d6206c0aa815b20b207dc0ee803513a65d0c4eb44df883217fc21a861109be026430f83bb02e6237440d924303b504ce3298b450b9204ca29ac4352e6d04ce00285350265148e5cb8b6b171e1584565446995aa16f42e38ad12e862b5a208c005007a16ec208898f08d21b6c29186110c3e237440d86d08db711a459646d18da230ccb2e8c1c8da353dc19e8ce502ba325a234c411131e16ec3298611086a187c4738889263216ec2344653800a190c325847f178d192e0028adc8c8700f45cc441188220ad42dd8005007a176c308861f11ba206c321864b2cba33ca325c03d1941190e2088b2c8bb72b3c291cb8b08fe2e9a208c5bb0822148c29ac18f06bd0ee622483b88a471044b1b80050b76148c17994db0c4611fc5e28bc10aae174c5d94523800a2b5456d82f3103a241456b85d315a110462dd841108d310d43088005146204ca208c005007a2e445b584112c6e2e5a208c411103a24145c985d31719104647388890d02116c24483cf060e2d521afc4150ef504ce01e8b1315de04cc565425582e2073c861414b86be1882061c17311a5001600296d1236641fc0b9852f0296030c198819d0402183c6738abf1902345c66a8553066610dc29a414b800a14bc8d9818702e624c407c907f089e5b440e6803d0402014412a870f01860cc4321820702d2176c21295b52a2a104405a814b2a221c442de860f0bf6148c32585530c36236c4708857118a1f8c84984690f0630ba234d17908d210dc66d464b99a634743c1855d0c95148e55b8a7d2a422b1420d85228c8701440b9844f039a00f432184250822052c63f8a8918ce154c3c1864b8ede40e2321c44f0bb7185426e877d212642f446f881c853f00f48c28970847b548481a4117a74e4ef2088c8bd2dcd030e0888005853e001406194f319e5030ea77829f157e0cc45a28117189d0016100829f29de176c0028c4f00a22d1405cc5ff079623b2002c93101f2162402881ef173a29e4523893b150a0f2c21986810542426c4e8887f018602e40a9885705c60b74388951126861df454c9349047a00122edc20129de0cc4307805105e6170c0c7861e853f0a7c100805108ff597440d88dd0b9222c423f429f853e53cc596829f29e6113c10080510c2a13743be83cb08b6220c896811d26ed0bce1e58eb8853f53bc01e82f30bb60cc430785bd103a237440d965d053d176e100805129de41fc198881d11be44b459182a58ede0a92179d4ef007a2b0440e88dd10360bcc526456387ba502229ac5c307821e0c30d886f072d10f69ca887e862b2d3c2ae8a4c854b0f04b414251814a43ec86c80f4849f05b404b81c2833b0804028400fa3ca2824085800f2d5901ce03993bc82eb1edca9540858dd61544325861a80e74dd43a0403d868a00f400b860f0b1201440fd808529560cdc30f88e7111205d41a2803d00a201cc0428add033a0c8c128821f863a2d9a0cec345007a0144039808515ba4ab45df8a650aa6572c5e7870b112102161a2803d002e093c2e1819d010a0d1401e81fb087601cc00b860f0c3e) (q (ReplayFast.packedGroup 6 0x1dbcb49404f903a237445e856b007a18642c2834f06a2013a097c41b042204ba0a5c22f0296038401e821905be17f421a86110c6e00f48c2948a8433248c6108c3f0bf60862117c14b040b00145bc414b807a08bc2fe814b0466243454a888d040908fe0cb9080829708bc0a5803d0466090c2fe8417128a10d4308823f079626ec19085f2847f18442fe8417047e09ac10c8c0c84d718442fe841707921deca76852d0b76152c07c82192afa3412121c5fd082e1dec2e48cb6847f05cc0cb86a307920ef45f74233845e052c002803d1732105c1e5823f178e1c3cb81876f1e1e3d141ee85d317422ee4a62910d046508fe1e58615178e1c3c3b78f0f06920f9a119c54b06cd08be01e800501c22efc20b8ce71962345c10cc4350c2208fa109c58b2cd5067e307819e8297105c070803d0296184421a8ce704260cc468c89450752086465d8205061e3e1a109c0e119ce084a10ccd21047e32e2109c2130295081620b84350409084e20b85c30ef5052e0028bcb007a00140a541ff889213720cfc5c3291505565cc821116cd038607080270c16072c0028219033e084c0aa80e103fe0cc210cc005004e03840aa8219154e084c30581cb0a0e48242b8822f11c6174c2528649112e0354145422f98da08cc308822f08ea338a119cbad174e24145d1422f98da591c678421984260384198881d02aa086467897311399086640e8a9e84270384013860b039600141098219033f48243919599033d086610988db118a41ac0aa80e1004e182c0e583310c1e086490496370e4648bc2b480f9093207dc2178a2b0efa5cc42cb421982aa00145d7421391b641ac0aa80050c2a084ca6e8218842703840aa8aa683ff31b4968415582aa038400281ff048609ac3088435042611ac11742138c220bcc20a8435042621fc835823284d7090c5ba881d0662128c4e6862316ee15644558b708487236c8358b790c2210d4119c1f701f200f48c28381212e58dc62c422f8c220e741794213886a4c6421a8611007a30a417b8c2283ff0554070800514a229e4308843503fe5b6caf941ff807a2054538415582aa184421a81ff2cce21fc83581f701f2221c45784170de61854b1b94dd046507fe0aa80e1007a14d411781ff15561844b958a910796084a117ca1103ff184443d861e82ab0384013860b0396001401e861524120554391814b06620d240cfc5712ae607fa0a5c14b178d055600280e114ca18540aa8331069214242384155807a00140708a6502aa067c117414b82962072117ce3f1731067e2ae8bc482ab17ec30a860f0b7a0a7ca6e8b868297239c444856d08b504be1df835281c3009c01ad6fb08064fe40b1969901c24e6437e828b0089009e01a8027007a328405cc47f19e500d659680278172052c0138611006a03e421a81f720d621fc32b8155007a4c6453840b9804e184401a80f90485009e0028155029600d407c803d004e02e45b98b6b14a202fc4e7855320bd02e6002814b02aa009c2ff8035007a02e40cf881b110208bc07c812e833f5084598412f825e37540cf83092de1067e41485ff04d62374310860f06625c04acc8a56825f29545c785532e0102e6002803d0a4602e417840278296001401e812f033e0554002812f029617fc01e8027045f1a04b6e8488825f0014097803d16d6052c1178881103659745ba422f800a00f4b6e8b6a825f05540a585ff000a00f40978027804e2202097c2d7055e00140aa814b006a03e401e812f1052484c5d0878d0c1a08ba135c5ff004f206ca108026825f10642ff8a55017a508407e88ed025e207c1fa8851057609ac1848b54855f05540a585ff000a00f4157906306bd0abe0028155029600f421882af08d20ad2157c03d071e29520aac03502aa184407c843503ee41ac43f8113055e4c6483588db0c220bce01e972b18450abe21a8681263212220aac14b000a00f40aa82af16d611fc5ba42af800a0abc116847f0796220422f8b82855f0014321422f8bfe08b446e97030c3d08b640d965d178d067e5b58b690866137a0aac1130069052e01a80f9007a192c308843503ee41ac43f9319121100d6002803d006a055411685ff0822067c5b78a731862307430885530295067e002803502aa08b420880f3007a2ebc3088aa7017a50ac712819f0aa621d464b80a1012e2fc4117894a845b2cb40aac005006a00f415785ff0832055432b82f3045a368440d888111ba5c142bc8b7316d62da42a988290a1618822bcc5ff0cae001401e88ed0adb0f2c5cc450b96da183cb38833085e70abc0aa80352c6e0bca26fc9d102ba2dd2179c657000a00f42348b7716d61574179860f06625d0c5ba856d101d0bce32b8b770aba00f45b585ff05e61882234c6570bfe418c476906508620f2c1c7cb971712122415896710c19055615785ff006a00f41c78611082211a426f8a7714e2055431088f50e4656f428544df806a10441c78435055e00f426f8a948a174b44560446988220e3c3088035007a11a453b8a7114f60554a784469882200d41c782af007a11a421a84dfa13a27440ae8ab088d32a4c2b08a8e882358dc01a91e50e5e0caa1c7c2af006a0e3a157c005006a00f415780f3082211a426f84172e6a2cfa26fcaef1d3a2bca234cad3045a154c71a4411806a2932157c035007a1044234963709be) (ReplayFast.packedGroup 6 0x3a60748b8c847b17ec2e48bb90c2241d4b958ca926e2344463c855d060a4fbc1334073829e009c13185fb007a171c2ac870f047a1844294807305760c3424440738ab201cc15dc76f1e7101ce0138425007a122418296b70d9a15642fd85c70c3623844018cbf17ce1ad40398d0d284d0ad610886b91dc108f601395b5007a1c3c0a78559004e098c0028b990ede08f40a8926f2a2a182c9958ff308fa2efa11ec76f0ab2171c5e786b504ce44242ef9335118222f43f189210479099e47088df0fc644b411ec73f0fe61e92088c5fb0c1e0444b07414f810a2abc01395b5007a1c3c04285c9004e098c0028a65152a45040a7870b155a08f20a7cac5084a182c0f48151029e42e405a841b0c22071c2fd85570d6a186c53788db11ba237c182884d117a44b454485870d260a8421d85e7068d098e2e4800504c6099c5dc8611285e2cd2133c263043e17ec2ac8641004e001401e82670c2214a458d861b16122d3c46f86b5225a1a4c1e68291860a2bb2133c5590c822b72131c085000a00f4526841f14ca04bc54a421fab6a009a097c5fb02ba0d4a010c5fb02ba0d4c010411b814a06e2042c02706460212074d3710f8e3d92070c2910385021604285f301c200f401380e907ca0e541dd93bb010a1c2c2e48cb7181a084413186eb1a2d03a604285f3010a16ec013812f013a038418593bb007a1c2c074831d072a170c6918087181a046c68b412f804e03849dd8085007a0fbc25686eb0e161724097826707760f941ca821f0422098a133c085007a009c07093bb07de12b4375870b0b92170c55c85bb06160c741ca86cd010e099c10f412f8b9a329208dc6eb288503860748d29004e02142dd80e1025e03a408e86110576046c1f28393009a345a08dc09d02360ad40cb843919a90aee2e68d04856b17fc30882ef038205440b993c50679087e2e68bfc825f00145e380e98b920212070c0850b862d82042c0272b6a00f4002802701c20d5c38780e927760c74673870b072a087c30880850ede04bc2e990411f12084460b86eb181102166738c0d1a52021468b412f804e00f43b7812f055e0f6c0cb93430f1a0ad438883b505ee497c6888c17037205440a742af99b6334c0428bee825f1dbc30f83c111ba237c430912d025e1eb460b86b51809087e5e78bc7177e05543b786eb1f2103a60708027007a03a41ed819726861e341da831d2142497c18440e9804e0c74002802701c200f43878357043e0abc2e982bb1e8a1dbc5a280e91a2d0aee0708005004e00f41ab821f009a0abe0c786cd0fde237415d830b055d0aee40d8b232cba3352157c1c708720ccc1578c0d1a0a320435d8d632d210abe3b7881b10c259740978aec843f2f3c5e3821f17420f6c0cb811b17720c74157421f8ede0aec10f4357973232dcada85fb0c2232fc1af8b1b083e0d4c1ab815119260f6c0cb93430f1a06e492f83b486bf4eec18e829e86af10e42fd8611083e03a430f944d1962237447080f910361f8c0ee80b5070a32a42ab86b52a1a47921a9c6110942187a157cadd178e0abc5b3429f997e0a7c658434f8ede345a184d6bf03710bde37585510e790aee09793af277d0abe0ae814e82972d245a2826b1645038601395b5004e00f407082af05760c74387839502960bc2179c2111f210bc66968d29182e1dbc13583cd0422336c1ed8f7a829700f4013870f063a0aec30882af029617f417982f1010a3032179c5fd010a3042178c6110bfa154430d88dd117a236c37581c70836144438580270ad60c2c042876f17ba365c2c1851511fd0aee0a58027000a0c74b868bcf0bfa02145b342af8296009c002803d1732184418e8cbf053f17f40428be681d318442fe80e88297009c191802702964eec14f8d19004e4eec01e82af0e1e345c01393bb007a1dbc135831d19a60f6c15acd1d04663022157d3bb19610a7e013814b277600145df414b804e56d4070c03d0e1e063c01380050c2a03840a58611053e187c23f88dd10360cf40a88d23271a33541ed830b190210ec177809b013a4adc2eb963c853f2d145a48005004e00f4070814b0e1e09ac59183db063a2d3c3b7803d15da08ce1e682110d6e3dec9aa8fd282972f1c23f8adc81c3063c5cc8611163632ec30f823b11ba206c19e8151031e185464983db0616122421d809905de05cc04e899c813f05140d14027829630dc0a5870d02960384b898027000a00f430a82af154e225411980c10aa6188c5d78ca111ba21544268861013e31ca0abc76f0ade055c99a409f86122fec1e6809e84871c5c39f4027804e052c386402782960384002803d0c2a5c4c157870f112a3d147b287cd004e174c5d786110c3e237443088a9117a338c2a5829e804f18540a5803d112a009c3878f650f9a3d1415780050bae090c5d742af82960384675429f99e6328420d847d0ede1c3c2c185e50a42147c15c93c119960a7c3a69342853f40348bb8f94829f1dbc1e686bb029e0d5a121ccf719e632842fe86150ede15ac1358ccb089213741218151212a230c432835706422fea121c77d0b86106c04e8243016a0a4c0dc83bb07ba0c3c3d48bfb18e62484108884d1ad909ae3b783c10a65090e2e186150642079c0f28bfb07fe0f3445184dd09321df43d489272d9d08ce38587cd12321c3c44a9052845f043c25485428433))) (q (ReplayFast.packedGroup 6 0x2372019c005002e00341988153149a29945ce8017000a055c54a83e1087624fc006833108460acc22192d10476170c46d88dd11c22a74a268099103622f43f1833901f20404081817302ee0ecc1d7877d02b205440ec8abf0ad6161406280330331056619c83770cfe088410192e9052a0a120abc01708fe2afa0a9c0172b6a2d3c5e786b3158903ee07d82ce825f2bc46184107839a10acb0587d106aa049a082c60f1416597206fc55d0aa62ef206bd17f26ae079a053c3c11e1d01ce0d4965080bf083c98a965f0579016e352826e809b062493040259a52057465f4017800a0c040028317009a122402d843b0c22037c082809d0bfe001430a805f084e005c01285c301320c6c1898a310f9a16ac5fd820b07ae0ce41148c7501ad017e082805b009a122404e800506360c4c02f807319362f7c2e98273010e20cc64c92c1089217241f382d280e710ec30880df020a106451884590b9221fc835905903ee05cc07c850302b5017e21d861101be170c5188ca080b7001418b804d0912001403980df0bfe016c5c5801725a2239c444815680b71224002807300b6005c5cc405b8866017c06f404d800a0c5c131810500b6037c23f800506360c4c67980df08fe107408285ff047a029c0268d22814f037c23f8611083a17fc1e5812f0d4608f407c81730a0634846bd8d1280b7001402d831704cd016e30880df083a17fc0928435079604bc3518233213603e4053817300b62744281810702b2054c4e087fa84cf037c23f8c6a84c7001418b94ef020a0d1404e80df000a098c23f8b8317822e9c2e984a504e610cc27e867313a220140a889a30385098ea7780df083a17fc23f8b83174e08f6219819e846710742ff819e832306440dd420592ea036c4f74105800a0c04082412f8c2210d41024105820a037c0978005062e08cc67194750b86005c654423388fe3412082c005062e08cc09780df000a08f40398489171a2e8c219805f020908f609780df08fe53bc5d9412f800a0c04002831701be001430a85cd046608f41a28105025e170447388890f9a055c11d826319f6332c35a820b06720f5cafd8f5282af00141a2807302ae037a131d47501bd08f611985cd01be53bc11e9475194202e406f423d8b9a08f43118557179d08f63ff8bae82af2ebc20c815706262d9a119c31b0009037e002831b01bd08161e596ee81bf001418b80de83cb033c4d740df840a001406f842b03ca058c3e88149043f033c37b4205965a2d3c10f8233031e081421a8611082a08f42ab84590ef621fc83581f503ee05cc07c85bb166a55f43ae423d8c2210542368b08846753bc56e421f9636087c30a8205002e00943e6818f000a033c213823306720f5c10582292bf619fc370808d0326035c536824d15d908ce21a8b2302fa1d7404c421f800a01cc56e4205860200120fdc3d704f9055e219897a8223172c08841558aaa0d8a0a7c43709d100de2dd8036826b53841bc40258b12009200bc345002d04be1a281fa819f033c154412189760bb208bc4190d6104462a6846081f710341fc40e9839e1b9a039c30100a1014e11d8a9c809f0a2c83b8022804f3f2c7ac40218d8e13fa002c005189e087c0028c590b92013c010800500a629f43b786110bf6009c843972b1836237c182912d0f162f4a027c00518b2013c02980210c2200142e4802727760c743b78c4717a6154408b878a80a7001416f404f8042001416f804f083a18dc097404f800a2bea010c205000b009cada80211a5200f40108053000a009c0398425178e32dc2ae804f060a320484393cd1d29013e21296b7181a013c775808584220f3432a4073804e56d40028021178e014c3088b45056234a2029c08500422afa027ccb704223032010c21f007a1c3c0908027004201cc0a7804f0ba6149c2e986110bf632fc2e490871e92122423383050f1e047414f404f8242053c01e870f004e008421285fb010a0cc42de907502aa013c64383052d6e0bc2027c03d004e0084090814f010a0cc42de85fb20ea0554387807302221c2c027830518fe1dbc3758f56809f1c2c40e88db20d653fc2de8611004e10942fd803d2d6e013c1ed82ae809f2074470880311ba22f42de85fb009e014c0608763079a3022029c55d096604d4098802d00a603ec074899702ae1bc2088c55d0b7a109430581e902a204420aac611084a072c2448305053e182c3e581e8829f00f4387802100e602140138a95111a2b148a0814f0ba60554385952120810556212860b2d3242e40f480d502a2058c01187e10c2e4df4537414f810a00f48a08ac5111a2a543878121004e0084198826b153a053c3859521156e154481a414f87b610940e5860b2d3242e40f480d502a2058c0118617032629bca059208824300f43878027004201cc042800514ca2f3c5cc97030aba1dbc0908305170e0a840a783310ba640a20a7c41b0aba17ec30781110c36054446e926f109a182c3278bbe82432e6421296b716ce05543288232823b5a6485c80d50e4100860108611029e08f423f8085004218440a7823d0bf6009c18a8b4f024204743108b090ede237c896878b052108f601e85051635053e01e8085152a11fc5264021810a001401e8b9908362b74b81802081d3084476e40738bf6009c002803d029e01cc387823d0b9203a483a830d18f1) (q (ReplayFast.packedGroup 6 0x48202bc0c50062281c02b8031018a03dc29791b31262120c0c3817320fe081c0b4913b016a02ec66d8c2f132a334a07bd1b31262120c07c8173050241fc6658c37086e0ccc1e0878308360a841cb886910da213442e91790e2203dc3e28cfb0c9e14bc67540e790d6220c89a40e5800a169a062c031000a41fc8d98cd902e610dc19983c10f060e5c6938867123e0a9202bc057006241fc8d98a9d02e602ee21e882880af00c40298281154d014e0028ac2806717143c04031806200140198c8480a310cca399588806700cc018c0dd006100ce0028033086610545618057179900c6002805100662e1c5448c870062319c6428105082a11241e596dd110a1f8c3bc8c790ab61ad412189c480a300cc20a805100a62f3c1e58691110644b45e3876f0b7e1eb435a87791771014e0298033082a041402bd58920d621fcb324053806610540288a6508a2014c833832a80a710544df8a9d08921a44441912d158a11441a29141157e16fc9bb878b0efa29bc072832a80a300145618bcd007b184c3794033807a014c85c860b24de058c0739069084a16240e5803300a20f6c6ec87c7065209341a0955c80a7001401e8cf90bc241a41954051800a4f445e68c851a4e336407f89b8807b00f4ada800501ba33e201ec03d00a20d1401980050e164f44b468d1b179a321462b870f2cfe03fc0608e6f2b023a4a028c32b007b001401e8cf327a2349a01ec03d00a2014c9e8800519b209ac5e6405387b60c449e88005068a346c6978c150aaa1c3cb3f83cd1f8d0146002842b068a33e467d8ceb1d9a1de42aa8ce326562254387847d1fe500f65538033800a4f445614017a0fe2a72006c1cb119d00160628057000a00f4006830300a1003600280c50f7a055c02b848900660014006803d002e41a421987650c1e170c5188add000a00f400b87650b86063c83a4033800a003401e801720d2055c5328005002e2e7401e87650b86031432f915e801b03ec0ab8005007a00cc00b87650c1e015c24484330b86014c518800d018a5c1c20380bb0e0e056c5df8a530aa64cf20adc7e70476334a029c005007a005c3b280fb00a629920abc0570912001401e8033002e055a07dc005126e0312002c057033a005c07d80050606031207dc057091200143b2815b0866183c0bc80fb141e2b2a0bcc057091200140bc906917321f9c658417980ae2a520adc05700662a34636869f17150566153842705f60bf4353962b0bea19ea0a9c42707ae19dc0fd833925521f6c4c241198412037a07dca950cae2c6a062c0c50066123206fd2130e5e03ea062c01700ae12240a9843300a2031400287650c1e0564532811901be15748348a0f15b5046600287650c1e046499e83cf078a2d9c1118ba082b301445cc40c580ae12240a98051000a0564834876502b6195c062415b8c2210cc5078a4c82b300143b2800d02b24b442fe85930c9a1fe20acc489000a1d940ac88db11ce41ac444958929fe10cc22d8459153a0f3c20c833914de1c1c526415982b217f4658415982b2421c54a41598d3e2a4a0a9c01700ae1224028803302a61d9400241578eca054e6368aa70d3e2eba08ccadd14ca25345e740e587ba09b407281932831041e21a843e820b10d42ee4057800a0414aa581050fa6063c00b800d0662015c20a823d161211fc640410580ae005c00683310796170c08281070bfa04648348ab713ce0c0c68e41198bfe003419885c307962e744f38303169d041e006833107962782082c4150c1e04142fd8c8110f61bcc19b4105882a067c11e8435170d015e019805718e6185405cc30329b9015e0198c6d002e003419885c3154e0d1483a8baf089e02e483f810700ae332a05cc03301722cb205dc66515b902de85180008067001417f8033000a1f4cada80050066014400b907f29e60cc418880b717ba321c544855d18ce170c9b386b7079a1e0c17540b7806656d4002801720fe0c44a798331126203e405b80bb0aba24c407c80510b864d9c46d88df225a04143c587710ede3352082caed08fe303205dd1b302e653cc00b833120fe2a7417a8a6e816f2d3c60b8cdb0bfe0b62019c0052b6a005c00683310c1e00cc834831119ce02dc2448441190216f430d8bdd190e237c3b787dc816f41a467384430622005c00683310c1e56d405b80bb210e126c2ae94ab16ce238446f86b70fc644b485287110f861df43d587a5079a0f1c3b58b9908de2e8205dcbcf0fce347205bd06919ce005c00683310c1e29945628a1114de187c11d88df153a44b41638a9522821e2a04cc8bd12421e92019c017000a003419895b5006612245448c87161215742ff8105190100ce0028033002e0034198860f02a61574ada80c50bfe188446e881b11b6219c04c908717320f8421185c3178e15ac05b81dd03b20fb41f483eb02a202ec5d087830fee0c445b340bb8672271cabb87110c6502de2ff9087178e15ac307855d0c4223843f187150b86237c89688db118a22bc4bb80bf017602dc0ab8ba10f0604649d996cf02fe05e437788a1093e120435a87130e821594331863882af15ac30785ff0c4223843f187150b86237445e881b11b607140ab83ed07d20fc40ea89c71166161484a90cd0711055e19c81db13ba05441108342818b11e456e40998aba005c00683310c1e17fc8438621045a) (ReplayFast.packedGroup 6 0x10d43098967131a1a8c66a8d0502e61ad44e2877d0196040c606414b931a158468b403f803600bc088870f15ba10d4b37814b168a220c896803e82232c6c088860712be18ac5cc8731086a184c07e8cb7195221fc44086030d6a41ac40d91472a0a02d407c813f013606dc5f386cd2d9904462b08cb082075b0c36682b481970f74b478f08805f006c01780cb0206501c2f081050796263417340cb805e2d3c3e29391240a48042dd85f921922b745a28b35043222ec43390830d862c8a017ccbf173232dc22386c31925006e00d802f29de0f2c5a48bcb20da01de39388808037001400d94ef019600bc03b8110828f163450b800080ef01dc4c68301189d01de0828077170e2f1c4bc869080ef0f2c20a8613132641b44c686a319aa21fc4428c4f02e6112483587e32a0a03e40b78d050baa027403b8385037617ac2f685ef059a051c0f1416f8d6a27143be87c30e2257d439d854d0dbe345c07193588223032c0178afb15ba1c3c5a2814b007e24a4444869106022c2201fc76f0b7e0f2c019966d0f161eb459a877d15da1aac2ea83dd007d0406002801a8197032c696831b18a5032e01780cb0202040e4c68d2882030c6c4c68c4e81972d3c18d8afa805f05bc58d802f29de2e62017cc2b197632dc1808c5d0c06184c21a841913b2049422c887f11022214835881b114a541c0fa8da103b603e4080810302ee02d401783850db204fc65487f100f60444065416f997e0c6c6154143800a315a056c0ad010d00fe01f8fcd1fa61e6c826412b9e8a04ac7a7408782de021c3aa87cc810f050c043800d06620d2414b83e6810f021c06480052cfe1c3c6e1895b1e9d021e002967f0e1e3d940a1800d066206142e981ab036202841f385b50f1a021c9f6825f03d106160028143001a0cc4b3f85d3030a1f3438783e704ba063c0cc94670b5e13f20ccc00d06625b443e687230e39063e00683310ba603c439884b31d8e370c7a28f4f09fe45dc7738661284a1e5c3f6800111ee1ecc35e86871eb906160068331028603c41ee85b5064905be00296b282b7065c22b4143800a0034198870f2cfe0d246648f0e82571e5c00040c9800a343a01bc0c9006e04ac4b084cd1ff104ae26c8dce824f001464e876f19dd04860028599193a0f345fb40f180fa4f440784119981a1dbc5f340f1800a048409580f100fa1ccc006833108860c643c68119139210ac0e5878f0e420044093412b80fa003419885d30242046600283190e1e59fc08c4121862201f208ac195036601ac2dc81e881e3001403e800d0662110c18c870f2cfe0c4408a81190ba612ac078918a8233001460086cd1e9d0456002800d0662110c3df87c307b6065c1da90a1095649646008f4e81e310ac2f5857303da1a2a05cc6b5226501f603e80ad8c1200349b7833080fb00341988053000a0394387967f2b3233244568f0e80631054109400d8062080400280ad27f601f405693fb001a00c405c816f1361003600280ad27f610a401882a7022a003403e80b9868a04840ad40ad817202b44ea8030815b02e40189407031e02e401880ad01e22a54356870f273e1c2c08c8f35196e3824750816902c606cc1048dc102563a0208cd39f0e163d042df8cb681e31de405c40c399f630dc3758cea815b02b49e880b8815b00c405c9407015a03c420a8031079604640a18cd5178e1e0c06141438062050c1008ba082870a949c18828823310543098119030a335208cc3cb0ede16fcad7970881e300c46658cf304d608045d740ad8062434c05c870f015a0f2c30480f103d2050c694876f0b7e3c3c0da8f4481e302b405c907f0b1200c41e581190e1e06640788bc6833302b405c858900620f2c08c84150c2606741974143817241fc05685890062046438781430c123b340f480b502a206645e3884f10ee27545df4199815a02e42c480310796046420a861320de1a8c07c8173065e11141258563119206620a1c3cb189e03c63b78f0f07ba0cba056c03121a602e4018814320fe2ebc67980ad0802100c19786130062111412583dd075e0ec40b9877d0f664ecc17d88cd01f220bc0f940ad817233cc2df8895006233ec0a18c370c12162476681e902a205a40b1861717f6092c1ee83410aee078c05689d501e106762018401086a51cc222824b07ba0ebc1d881730f66429c0fc41998f660bea0c7c0b90062050e2c48119839610ac0a187d1113a004c08c40b9800a02e465e40fb800a32f205cc0b900620c3407d803101720c142c481cb0f9e001421296b7182a315c385968d2cfe1c3c17940fb80620bfc05cc005006202e467c83f720fe46cc3be8cd902e64d2205cc0b9000a00c45e68cf918ae10d41e594e9110644b41469212817302e4018c03101f6063c9fd8c5c831f03ec9e880fb031e281c3e9832a831f063c07d93fb006232845cc861301fe5624415906b100621fc0cc9069230e41ba0ccd3fb173232840cc9667185506669fd8cb1173203fc83380b501ba531c65f418f81f64fec0188a9481cf039c1cb417f800a349a0bcc00500f9056e0028aba82af001467741218242001403e8a61088e2a6a090c005191e111c5ca40fb806203de0028cbd018b00141b64057800a33e2018c031018a0a0483f805718ce31cc3c18415077a030e218845510fe030c8d940c5800a015c64240bb84c2))))) (q (q (q (ReplayFast.packedGroup 6 0x7640db87cd034e0a3407684e7039e04fc8cc80792e4e07820e7c31702021f341898005036e53840d79739034e0a340c583d703b203b427681b5043e033c0878139041e22d4ad541a7843e0c4c18b810107ae00140da818b035e06dc3e682cb0592089c1148359027e07940e7972704a617ac2f885750bae125c14484f9050a08d43dd4005862e04043e683d729c20c04189818b043e033c00281ab034e4f2c10280a503b2079c08781392b5608ac129c7cd2bd6083c114913d0f75083e213837f050209ec363868d05aa10243e041e7862e1f3408084270626033c09f82c9051a03b414a86730ce213dc1bf80752b5507660f3818f03ba07644c981d4800b04040678005021e04ec1074005862e1f341898005013a0a32002c10107ae0c4c10283170f9a062c067800504e60a54339825309ed0a56363913d2c310a0621395fc84e7001427e82538952083e37081ba800b1b341399033207e3b5c71084d7000a083a0c5c0cf04a61f840c5819503c206bc0d5821f02020c4c18d8317116a1f3414684a50916152403790570e0a1b1cabf8be884a7033c140810106260c6c180831707ae094c3e682910376268437042918ba60a3636682731ea50a06067827f89e227e408041eb835607aa13ecd352e4d087e07180cf020209f40b6816509e2087a13ec101084e0c5c180831b0626038c13e833907ae0ddc16082cb246e17bc0d0427da7121f341318efe84f3455c3154005800a26d2139c005180109be00296b484db0014b3f426b800a5a32133c0051991098e00288fc84c3001446b424f800a432a126c0051535090e0028c8484830014697423d800a346a11dc005154508ce0028ab2845f001468f422d800a3362111c005178508560028cf484270014695420f800a2ed2105c00515b1081e0028baa8407001461341fb800a32720fcc005188507ce0028c5483db001462541e7800a303a0eec00516c507660028bec83ab00145fb41cd800a30520e2c0051651067e0028b3a833b001458b4199800a29220c7c00515d106160028c0682ef0014582414d800a31ba09bc005169504ae0028d24818700145e640a991b2124203fc0b70255016e05481372ce9013e3049089015901160028cf902de01142e88cf6808b030c022805b19f501162c4804f02ee011419c83d7029a112449791d3075d01166798ccb0dca231c426881b0c26013c67186b5008a2cb430185890b561e0c03f876b137203e40bb818513522fec1dd830701360c4c639813f186e44c405a82a1042a077a0a6c00502ee0f5c19c8cf9009e338c0b786b519e611240a68787033a1ecc14495d3031e33ac6638a6d0a9a11f40d48198833b0f5c0278ce30d6a33cc917854720ae33ac663810b021e080c2a6847d0dc20666b288fee831f001467c816f009e338cae9862f21a633ac663923f0d06153487a885e80ff15ac0b785bb0b36231403f414d800a11240bb83d7067205bc67c804f19c601145968cf30ad6184c2c485bb2306484c3e192fd0762211c3138c730e2206a421d831304f230dc1be92a9054210144e3814d1096141c4f28cea82ef013c6718045165a33cc4c68ca082df001467c8631000a013c6718cf922ba33ac679862b02ee172c0b787530e9a1b7471b4177800a33e40278ce322ba33ac679849519f5052e3c48334809f013c061d4ef175d013e027818f19ed013e0028cf9033a33ec2ea81770c122cb43038ceb033e31cc02789fb186d013e002819d19f2175404e81770c0e33cc2df8ceb009e06640cf8c7301860c4c5fd86d5199611240e283851c6e4c9c0a587592c0623c20a5d1e3029507162f7866903c1030e385868d06260b2c945814a809f001467c819d19f617540bb860719d633cc2df858903de02740e4804f0186033c0e28d932392365444a81cd21d61174005800713ea23620e6c4f71b1212a42c086e11a8d071628d87390a2e350c6c88d89008e19cc8ab40c381861c2c6c9404f800a33e40ce8cfb0baa05dc2fc860719d6182459681c519e615ac309819f18e6027412088a710f2332c45f885328f227946508c3707ae033c0e0824f0312013a0e4c5bf1e61067e0028cf90baa0dbc0bb419d831e016c67b418f800a0e2c67c4045800a33cc67c9381186e063c30484b3008a33ac248847d033a481467d40458966063c022419d8e621534375870b1fe10666280822e831f063c67b800d000a001c0058cf904fe05a489d418f800a33e4304862b000a174467c41858f0616fc9d989270dad05de002862b19f105be0028cf90c0e4c9c23d8609165a33ac259848f09224cac87b863b000e01040a58c37018e39a46cf84d90259052e180831304ae23c45fd405b800a162467c920527221f142ea87232312491c02d9158825b3fb49958e5e822301ac25841038a761682065cdb51db600ac12e8eed0d2a032c78081031cee4cec78241039db636d4782800501f21a540158d531a9e13047ed911921be46e444c889b024a04b421b90e7116e38bc02380a903923c2c3339125043a0acc15082b70666459440485110e6a157a065c25d09760164015947109764a0203bc0570037032c00d94ef169232ec5e5843500ee59ba065c02f007f001407d8033131a349a019c005169900bea77801b005e04441e5803f0296257c0658bb901622f1c155803281970f2c39884170566) (q (ReplayFast.packedGroup 6 0x749c083170716006c0b74029800a0e2c00e4021a64e08a4010401d8006024c18d8313062e0074002915d1a3a00a46708cf117f211f436680b90b963fe498a849121fe123c478800711b2070c31d83a121b500a600e831b005200ac0178d208057000c0028029034e00b4180809300060074002915d00520c6c68e84f5005600bc5e4402d8052007418d800527020c5c0f240298052007400293810006024c18d83130602457468e867d1a5200b45998aeb08fa1b3435d85cb1ff100b6084915d1a3a34a427a8bcf0057106430080548053007400293810006024c18d8301003632fcb64841522ba13d468e8029178a2d0c22c8605005900a6189831b003a00149c0801b2d9232fc5a78c1704d22f3a00ec00500060c5c0b78029000618ac2fc801d2702024c18d8313086a00ac20c805588b200b643f888120d6206c00a402ba2ba2cfc5768b450a9a1ae4366895c8053000ca77801d22ba2efc24a8bc6803b4e040018093062e53bc31585f9177205bc21a908d08b221fc440906b10362cd400ac4351b42076c05a8151133204fa001c317008a007418d80050626175436680930602000c00a8029182d005618d8003003a0c4c35d8c168007007435a80052702174400d8427068a0c6c2ea801d002a189c18986cd01260acc092808302ea4c5433e851101c604fc001802b245e00b46c68d38805714fc03880550961000e76e8e611c1a00ac0014175863600142ea801d06261b340498dbf1e66133478d4083800a0c6c2ea801d06261b34049830100510156abf86a52b2e594a016c42726b2225c91782c502e900a66df8f33098213347948f1b25d24c541ec401d86360c4c00285d50d9a17440498301024a00740168c050d6e36fc2dd95b3079e220c784912d036a06bc3d687ab1d3e3b04014805511de020c79487eb25d243141ec927b262a3c6a00ec317008900561898301003a4ba400295d306361754366809303ee00543668f530336301200ec00503e6574c18d8301062617543668093024a150c3ac801d03ef0c6c18980050baa1b342e8938101260c5c98a867d07b2006c5fd405990be016426684b51c0501666fb84c11fc900b60178d08803b00747a98f2f1e46371c02c802d0106555c3f441f38bda18ba0f6c01b1129079e2f6862a82934fb49b74093862e011400281e70c5606b40d981b726de052400d8427019e024c04684f12b5609f20f3c09d027600140f38093011a189c91f90ab019e1ecc8fb87e127d9079e04e808d0c6218bc2e8897e83cb2cac0178b4683c318ec661402f848207b4017898b190d00be0f681e503c234a42238589005e079c2598c8719b6347418383d708fa1b3460b8cc70d763c6a0f6c1e50c26079c0f08589005e0774694844703da12cc0f98cdb1a3a0f5c23e88ea83e7079430981e70b8a07842c4802f03ba34a4223856b03da10642598cdb049e0f5c23e8373198e31647808427079e27741108c1683db45743018419086a141c66d844907ae116443f888120d6206ca8281f503b603e40b981510a8606e492092fc83cf34440f281e103ba162401786130baa027431585f91326079c0b981c107ae336a0f3c419086a1a8c0fa83bb104e29a40e141a1a29e06820f0c1e103cb53bc5e741e183a607761208613038e2d3c9fd9381197e34a4387924d0baa34440ee80351a3907763b785bf0ad61444300847d0e161ab410c8d8b20123fccaf788ba83b30fec1f5949505c507560239274839f0c9c8d29298834f2604315418f8baa4e42095cf0f2cc23c22042c15704860bfc0c781a7028605e4137812b010a03ea0d3c1570399063e0c78242826f107c41082be82570c2c095846704de014a095c30d05fe069c8bf935526ae4adc0c7826f08ca5adc0e681d503e604dc65f80bd039e057409541d5a6ba07349aa81d504064db40f641d5839a4adc9ab935522fe03ec01980bd02fe05740e7ce291c4e09c46cc41a782f2063e185805282b71554b174157860a090c182831d031e056c188831f0f924f44ae981570e1231fa0c7c311060a306a0bdc60702f64d620c4cf9b0a6d0616303886282b70c7c1828c8682af2a2458480bd1835053621d80ff105a5622093c877177d048657c88f91679021ea7996bb00ef00341984043818a010c1e580fa808701dc83f80770086021c0e281fb024208ec1dd8207030a056c3c6812702ae092c000965d029a1e6c40c843b01fe5b8483585df03ed06160218087038a07ec10a80ed931a055a03bc2670086099c1e281790499010e0bc823a800b0c6c18b80cf043e001403b8101031e1f34102842706020c4c07680430dc206e40e1818503124c9ca998b808313538427c80db25d2008c1b5818903b10616370842709da594406d86c72b5655fc1bd404386360c5c10f800500ee04040c787cd040a538421383010626043c2548385254202d416482c3030a010c9c483a7108d063e18d83170f9a069a0c2c1d503ba06140c784350cd5036e06d88b4834f0c6c189828c83171f341464077813a026c04680cf062e05240768077046e109c00280932b560dec33f85d72afe12c43658c13019103b6067827f000a03b40e0831706260c6c3e6829081db001410f80cf0fc2036c080831b02da563c11391c90dd9001618d810106260c041eb938903160c4c18b810129c20f5c00281af2e72) (ReplayFast.packedGroup 6 0x6dc0c583d707b602b406c820b050a0cc4028811702ed0a162528374845f07340c583db069208bc0c583d7036e087c387826d207a495c0af901d1ffa08cc814418b850a014c0c583e1020108be1398259045d062e1428053051a0274187818a851b080c144c73100ad0a16142846704dd0a160bc83e68193134406442818d72032213fc4d3019109f626780c884f7153c06442738b960322138c55b019109a626680c884cf132c064426589ae032212cc5c50191094e26380c8849f1314064424d89860322125c4c10191091e25f80c8847712ec06442378972032211ac4b7019108ce25a80c88457136c064422989b20322113c4d50191087e35d80c884371ad406440df881e037a043c087018504261e78108835f13b487b405d80ba06ba10cc045154d085602e81af1082242c16d868f0da61c6a107c7c50f75081e26480c884070c9c001832c83f71c2c7e990491c3e3ed413281e4828f051cadd4127824e2f3a081c69b020612c20aecbf315ca05745ef41f98d521a740a94037806e13fc064401d803a03220fbc54d019107ae28d8aa0805b0324016892d048d067633c88b8833305e407d40b989fa02e406441898052395428b8e5682a713e402cc0590191052e24e80c8825711f4064411f8b3e177c2ce40ddab22054a064c0dd0192338a078c41f017a50849d885d92dda212a064c0c927ee03c4387927d1ec903c63e480c881d7141c3979213245e151408f94e281bb04ac06480dd01e21cc40758c791a02052c9c08c3d0e161bac15180b5227643fc00f414b81ba03ac63c80f10256340459a89fb000630f2095c14b211a04ac21980dd08b2220440d8b350192181c39880eb08a234143018da1016a1b2491b965d1952073c00180f08297032493580f1825610cc0a58b35211a1164440881b01e203240c4915d1a01062609584330296423422c8883225a21fc4338857019217441988189177200f455741898b76037439880eb089e41fc30e95c12a76059c6678387078a1e0c38f80010f561ea43d986ab0cba0b920a5c451009e0322095c0eb18f1037606480dd0bc2344206ec45101920374095804f166904ae09580dd155d04ae0958ccf01d603240a585ad0d8631da0a5c12b199e03243618d1c82570f14218841908a6220440d89031a01037600180c9025630f468880dd166a17846808bd5079e0c84602412b81d610cc21a8c6120fe2dfa075c189155e06240648451009e062409580eb029610d420b8b350e5e479483180f90bb241ba095c0c9280e34440a58d0102562aba0c4c189131634020c4c5110192501c07582b30e16062459a86090c5e3444375830724b207dc7a54189829610d484e80ea829708045dc40eb987a062410080c9280e052c59a8bb91a2203ac0958d00829708045dc8189024a10d40a5833113fa21fc440906b1036541c48180f92caa34020a5c9fd01920664440881b1206052c1538d010c0e1cbc90991e50f0a1bec12c419993fa220440d88f283132abc1808c3c82f705ec91b818923c905ae0cc904f02d641520ccc1990f221e748234199a0a21e4c81f416b8f2e4112016c02d02d63ab426c8eae82d7134c2668eb28293066c59b80bd187d04ae3988ee5166a11440728451024a013a078d4bd155d036e2c78f2a81a71e342e88197029101f69c093fb00f900fe835800d90fe27f2002c0db01a6003400280f1268600fc198411581f626340bf40f18332034c07883db0f661f1c12081150d56097407d83cd04da04aa08ac0010d6e3c243ca870f1e9d036e00680d3045a036c07d40f186220732069c0050189003600287330332108c078800d02d64f5c84483e10662034c2f689f90fc2008c3a281b9022a019c2bd419984de0014029414f840632fa086c5d10375036606c81fb0832067206cc415083a0712060c1250181015e06c812500ae03dc092822d068a02b406dc033089605fa02bc057063e090202bc24101b256d40e6822d024a015c218817901f602b40cc803281b30904116805303d6015c10381cd03f2036411680570066053c06d40d988620434a70908927ae030c0a185ed019a03640bf80fd10fe2314372821313f2008c39184af0a81081e02983210481053e20c896b10fe220442b881b000a050ca7b814f0cbe08f20fcc10100a507ae0298323048103060cd80c103f1038e001814281b70c3c12140cf811a07aa05cc0b901b6033c0718e00840b1adc1e687a684071dbc694407f8e1e01fa0fbc6b527dd079660b94231811067ea7780c2833325a40bf4117a9ba0c0c0928179015a00cc0a1805701f6045c0bf40c1818208cc06381988183030405e819e835f1a3c910412f833604bc05e8b248197032c78141a7a2b218ba0cdc0bf01822bea0bac3d52b4505be39d851b0e7d042635b96d72b65038e06d84bf1c2d036e05c80cf09aa12f470140cf89b2135c1ef40b987460d6c26d84c52021024e2f5862a81070d0410d405980b2217c4c1847280ab1694270947a805b368c6d384cb1b5100ae09d923f06e2491a014cfbd1f8a146472c40218b425cba00ec6cd006d000e00180050c5600143038205005600a4213801d0006024c18d8313019e00b402a84f712aa036c254802121e256ac370837e80ab19cc8ec928f22b100b627f84fd264e12a437081c303760f5c05295ab22aa0dfa015c003000a))) (q (ReplayFast.packedGroup 6 0x2644a0641a7801e084c2ea820b0eaa1d2c0d3818101b1069e007874b0eaa069a121c6670cda3fc211ecedd24ca00e46f940819b5608744188839107a1fb40408daf1bb637fc4728de6845f3b5470890151f5a02ec7f940ed81da3fa41258dfa81db09a407642138416084c111d24d001d084e0e094ef038605140d1806d0006094409f4211804a0842105c02504160846101800f06de4dba105c00f0ba218c43a687550416070c01b85cf21fd082e00785d103ce52620f5c1c1038600dc0a2947e81fb087c07e83cf12b106261298dba805300a40f581888243048457d86eb167d08260128044840f04046dd41ffa04a404c8d18ed283fb40fc114902c839b07347ff902d04d2386a0e6c1cd1fee09946fe41cd840e032470a41c587fe43b20d8cf231e7a08cc797418b838a062a0bfc17f03623c6c1198f288363099c1238f14835704ac7dd419fa3160e94b124115801e031401981ff0f1a0454198418387ae0ce40dc89f701360ffc500417f9e4a3c5c11b8f328283086c39f410380e2040a08fc3c50f0644d4242811e826f36e411a8db6826b0004b9d879b0f323cfa084cff5202e08ec70941019e6609fc78b40ed9c0e08cc70840e3aa4e42ba06fc0d123ee49a2068c77511950176369805d0d1e0b6c48740c781420182012c00f0f920c7400780c701a200940018bd3278e2bb44fd95d31811031e0639201001d031e012828106460c74b4e40258646000c62c800f01a20c7419180df0f92347488393d1279e305c3888b4f0bf2031c20f802503be206440f885710a221f46b68cdb042207f465f4025a7a22d3c9fb802481bf0e7c00740dd8d4214fc25880dba1f604fa06cd2470c5d034600787c901a2003c185800318360e7c9e88c7f1612031c2e88c8327ee317431a8c8081a318c400740cf894e0f54aaa40cd888a037202fc5d506de18aa007c0cd08a2250c06682430866038c007823d00be040484e80d0819b000c0a18003001e0334135810100be05fc11e80450c020c2c18e8085019e034609a8032819f0a841e984210672031c09b81510685033609283230431017e0cf805f001e040400180e3019a0a24120826b008a03444b780b5047a4f5c06740d180be01141e2822c819f158401940cd851203341838242819b017c092821900be080c001800f04d60904071817f086a08f411681cd078653a443f8885118a1f8c37286b726fe084c39d890703ed017e001800f06160c74191826b0e16110c1168263039a57e47dc846701a1003e080805f06160c741f081cd001e08b413183c70fea3bb2007c4211bb20ce41f088471b0e1ecc0b6800e80bf0404a7780c302fe4ab401986030006050c20f80452cc6017c21a887f1102220c121906b103644b4187830703b609040e680cd045a16d410994fd02e6287c3be83cf13350336b318883225a090422687cd280a276a02fc00302860404956803302fe180c02286811102206c6d080b5083e076c0a8887f20d610cc02f82132b5253f4a7f80f902e608b408083d7133d017e02280030286040495680330a0e05fc30186811102206c6d080b5109a21fc42b843305420b5c20f89f906ba017c06682030e6211dc02b40cd87c6026c09f80f9021e042c17182dd0dc21c4411c93b5037215048c7829c816f06e40e1815304a2168ca27930d027d02b610d902280ff174400d4061836e02b41fe806080f702b40db915d00c202b43e481b700c2037c1f092bb0d9a056c38786cd076e05aa030c1b7015a4e4406c807f01b601440d581b703620eec0678e9f1e7e3b040a080cf00f602dc5d38b5f2b6622144418849225a080c13b827505ae018406682590305033603081411026205c4068845291a1e9c1c88248816f15fc2be8f4f1e3e3c6a03fc0ad035606dc0bb809d01b601440d581b7066203b400080cd236601fc1eb80b70f061e5c5ab8b9b02122e7a076c097015a06ac0db81b103ce18c404987b301da1514104820281b7014405681ab036e1b3404e84eb012616cc19881472bd647bc1eb907f01623d1406d8ec682b7056c7948f3f046a3c6a028c0ad00a206dc8ae92bb01be1b340c580ad00a206dc8ae92bb038b0714133827d1e61071678c82271e2d062e79f8f1b040e3cca0adc15b049a09f478a415b9e4e08dc78c40df815a06dc9c84051815a063c02840cd9e7e16447604051813a062c19880cd015a06dc03d8051158a29348ae8219156e106421a83bb0c0a29bc229887f11022214441906b1036212489694ff29fa076c54e83d7152a1adc13b83511311014602883bb036e02b4066809d03160cc40e2915d0c2618ac2f78ceb19f602fc03d815b0aaa055471a8413226231cc02d80df113901461dd81b7015a033404e818b066207148ae81ab036210d420c80510c5617ac2fc80ed05165cf484d80b524fe31fa0e2c613038a18ac2f6852d01f215143978202838b45745928b2b0aaa3cc42df8b26831702b40d581b702ef102c3154117900218aa07dd1f7021642aa076d72724c20f9a067c21f04362d92066c0ad009e06c430481e9080244ec0db80cd0126033a06cc1ab236502b60c5907f03160f5c07d818b07ae0f6c117809d015a03640e2811701da0cc208bc1b705090366117809d036e062c0bb82850662263411183d707b602b406c80530776014408b824282ef08bc04e80530776) (q (ReplayFast.packedGroup 6 0x26c1ee803127f6009c2ea8cc700a2054c14185d514da112403983aa80a3003c2ea809b00a20f74497807520e201fe497800300f212c412a86a5021604cc1da407980e2036a03ac003017624b2013c0090062003c9fd809b07ba0c8483c93b513d61b840a8816d02e601d450681f500f2009c27f810b05061b042868082804f0f74a5a8275075a009a03cc4f70ffa02e203ac00f0136014483c93b50dc203ec190800300ea43fc0a59459041d01d69da89eb02e6054419081f48063002400780310136014410493c7003500c6007800901360144018820880a3174411f4031801e006c3bc800f0012006c38786090396283422483dd01360c84356805105060eac1a0807500f606e41d78163080215dc76685f70272471403c85390062032c03f8f3503ee053c9a582691c4501fe1e58cb08063003c004801b0d5a1c3c0e983dd064253bc0018127273e00c403f86eb1a2e1dbc1e585e31f8d01fe62381f7189e0f2c0d5407b83520a4c89d4075801e493400d4051801e006c926800f0012006c356860903a628341ee809b02a624bc04f81a902d20ed412887b300a201d4800902f04d2387203ac32104ba53bc001812700623d3439a8fa9042a3a32028c00f00361ab40e98a0d01360c84a778003002a014409340158e1e004480490071fe21cdc0a7401184ce09fc7074009802a0044004800f0ba2175403a8025008a0eec001801b015e10d41f1807b08a621fc835843500fe53fc68c8bd518a501fe6178bd519a501ee5a48aed168a2c8c10f89a880eb003c2e885d50b7601b41f1820929de000c0838bcb16ce2de45d0878301f901b60078063804a01fc0224015802200240db800f0baa53bc01293fb07ce1c3c14c8a0d002a018c0589035209208a47114063802a002400785d50ba2004401293fb07ce0c8414c8a0d03a63d2c028c21b00610056004800f0ba200440da802527f60f9c19082090c1207a420981d3077653bc0018263024e4e7c018843108aa21fc4338014806307746964015a106314c3758d188013003c926800904ee002400883bb29de0094001801500a21c2c108809b05320f8c018803700c61c3c87f932b037604fc0b9920d01f214fc3e1842f00da02c444a956f08a901b681a9049044e4102028d391001d00560079391001e4dbc2fc83bb29de00940018209024e0484057845b10fe2204835881b002a026c028403180da00c412682531c3100c6702822b203500260088031001101b670e903b049e407a004c00901360a6400ec03709e602e2004c02529de003c03d86310012124401b8755003900c6018800f00bf063c024c025001e017c10140098012001c05281bb0dc20f9a018c01107c6084a008c00f29de000c0d3809b049200c42ea86250382051405281a3002201b49268972806309240d3809b001e020403a804927f60c8404d800f00ea53bc024809f02a2046c10494ef000602dc1318127273e00c4414887f10ce1dbc8418d22816f0824001870b016e032e1058fc4816f0f141e58c92813f18240dc81e9241a3ec41ff86a10f8501d6a7781c1038601d404f40498136000c02480bb01ba12c435287ba809353bc007809b023624bc0018627017624b4258829d0c8e02dc024825104a902ee003810f04a9020604094ef001e09240d3809b04f2046c190800302a60a3c14180e30176189c0b081230412049c090801b015e000421a837d08b2032c0a8888103ea206c1c68da519a5048e04d815306420584012828f00061c2c0b287c31ed207b4091416580060c843858d650136054c0b0828f24c618fc117929906fa05942bb85f70a1e14f44b9422f80061c2c01281ed050240d2091c0ed206902ee6e38f2304763cba040c00f27f653bc12481a7013609e408d832104ba000c0928153051e0a0c071945902c2048c0d482811dba08f4117824301020d347678de71f823eec05d8f968247054c0b0800328b20a0476e81091cba098c104939f02460ef47e3428182a65164076814f03ee0a041a7939e85033d643ca820a84f309240d3809b001e53bc0e081c3028a068c036892484c7336c42d8cd28493069c19080030e160c1c04d8249001e17440e081950386098c13b90ff04f20a0470c8df904fa3872140c2811ff608ac800428184fe032481d42798642058401342778716003a13ad32709c60a72131c1c322c216bc10784fb09ee1b040258278841f43fc1074249801e1744926800f0ba2070c0a881c102e607d6a7780030412049c09080af086a116443f888120d6206cb4381f4841f083c7028e19046a37e2107c20f1ff6093c7f3420f819208ec80d420b9bda09a47de402b801e00ac31541a78416069c124813b001e083c91f85470e9a18ba107c00f011a02741db91f7041d092604e802504061b3495d817f076e484a109c01b0411069e0d3820b001e084c2ea82490d9a53bc08d8152849300940d38203042609246c18025034e080c007820b04261754001826302264f1c12a42638416084c0d380250406003c2ea892f0d9a53bc08d80030c4e044c12a93fb01ae2c040f281190e161c3c8048e2304d240d212ac13f01ba45a2124c00f0baa06e48d1920d0d4243e20d3d4ef001e082c10985d50236069c0a987c504910946038810b0a761b84011816304a9046e24890ff023509260078003278e18bc06e8757248e) (ReplayFast.packedGroup 6 0xbc418883d00620a0c0124015801e1264360867300220a64016400f80220a64782866f0ce6003c00a81850cea004476e86270f921b04338825d1e2e3ce46ac8f250072040c9818e7b10721fb42e8804f24ae24b46dd80ef2af238d200dc7a11e55005600786710cde0a6400886750ce61afc360865904ba3b740c28027006a0054022823d00364c0c41c87ed0086000ca9040439fe240940448e0e802b061404d9521002900d614d86c10ce219cc008801b0cea196414c80450cde003c3e48f170f42010a013c7c9004e00d47f680439dba097415994a3106a24047e19029069a40946c780430f2a40ac37a87b30da6409a021c12b19e632dc1e28427019e335201ac0270f9204940c2807d04b20cc4b68803504e6345a01ac273178e2d14014cee519e5009e0c287c9024a013c0928edd01e6009c623829b008a00a40248e5e80530ae455a8148804f38dc0cd80490051003e3608299002219cc338800f0006014c02184430536055c0138167018603fc0e0920d0f8614fc01a404380860a6c02240159f8a40d43d09024801f1afc3e6829b00221aac0078675002219cc11e804d0886114476e86bf0d8219bc338863d0cb209740288e11002a463c76a8055068a0d2c75a8311060a119413580e9025214c428381e280ab087441b887325e60f447d6838d125e169481c40518cea004476e834d000603da026c4510cea004476e82990ce619bc33886c10c7609747e28ff1206a00e41a69303106e21cc14d82831c1e3eac11d80c925e607fa024c7a11cc901167dd8fc30192379a00dc01b1fe5004e0098f16805b3eec7e0829b005900d67448e8f0f2a3a42012c0251bb500c6013806511ca46fc04583830212549c2d48daf04763b42017cedd047a00549818fbb1f8200b611d8de6805704dc064824f1e29009e0138fed1be6093c7f04027804e032411d900e804f37fc11a8e0a804b3e8411d8fa6803738440649028802736ec11d8f2480231afc36080110026347413d8003158900666db824b1e29004e33986bf00220904337818480231b040fb82710ce619bc0018053030a2ada004c207001236dc1338dbe801308a4004400f9e0a0a6479940099e3609a408040038022003c00485e10006009401780448023003c00485e10006181c9b78d2c8007006ca77800f0022004c5e387310baa0024303936f004a000c092862f0032141c4c580310676080c05a8139027a0f8c2a287750f6e1cac49791a3075e06e40a88add0c0644c40ef881b110208645c387d517410066007801b0055004e00480350e6200240128019001e002439880110baa00940018307005a082405780131612598c440881b004e02d401840279b42180c640401380060824057800f001200b41f1809b060e004400987310baa181c9b785bb004a141c0138031067602d409c85450eea1cac24c91a3125e0ee40dc815100922c8c5a4817d023d0126ad881d680631b240e79358805b003c015c0630021009e0088009001e1ecc91791e500e204e402a90e2803700d400440199316080a009c00f2ba60022008c00f22ba00260048027009a004401682230006006c09e8037008e03d400c8013032e4e2a009c223005a006c09c813d000645fc01b80470056111401880f50156074405c8025085a43bcab192ef002500ae0078631004a012200dc02d0446003c001802b00a204ec01b80b922ee4ba402c870f0027006c012800303da01a400940598126065c0e088d9033e1242028c00f0c620094015804984061d34855402b861e044c09f809d042200aa018c13d03d500b600786310eaa0124366401395ca2f7c5fa8bd117e2261c5f9401180120134008800f00f601b2008c009004e0134018800f0baa0044009925902a61ab403640138012009c02680110025005607690151c2208ec7f94013801e07cc012854302261b0c1014011801e17540168609002249643174011801e00b438786090006035c0e585d50ba213cc4978031004a00540da913b03d204e41ff840304be1a9425893c700264f4c2fb853905f6080c398875300220f6408c401180d2004200ac00f005a1c3c304800301ae17542e884f3125e00c40dc83b51602058c352945102324f4c25893c71d9a01c40f18539002a1cc43a980118022387c818826920050046008805120163e9402e8e8a80a3099c13f8e1080230044804401582321c3c0fd81e50e160052016c00f0baa1744279892f00620094001801b00f201d4258863b0d4a1ddc11883b5036a00b40ae81ed00d100c6030808d035a00c402884491401014609e840d067e4e642784031827a00c419f927f09e100c600785d50ba204ec0d6806100624af48b6404d804e0024007800306720f5c028809d011a01342e881ad03664aec0c1830f00621b340bf404d811a04f409d800f0006024c0f3805909e21b84026405987ae0ce405982e90812100caf481a52c710146004800f27f6009c02883d7001e07040c981c30dc2079c2b383d7001e07040e1816d032e017c03f405180120f5c19c800f27f6009c00185d50ba2331c028830f00b201cc0a9807909621a9404040738baa0f5c19c80730d3202060e281e080e70f5c19c86850d960ffcb2881a9075d0166001892f03f2054c12b90f501b501466638339004a1b3410180590063111449791d322d9009e004800f0642)))) (q (q (ReplayFast.packedGroup 6 0x45cc0b74065803201ba02fc6ab0125016e00380e080b3001c3124015803633ca002c0150009015e00381be809b006c67540498032080a022c0030036013a020c3f303b100b6001812f00b62ada015c823105e02fc302890302aa273c17c893318e603346504021802a001c0e68021005600b481982651c4100b611582271c2900ae0e6802103fa386a010c049008643da009c0070099002e00380388013069400a400780ae001c00c80a7015648bc87b80210025001e015805700420164005800909e6001c6ac82291a6100ae02b8019004201647998003005635840058007001100860d6802c802b005404b80a1005a000c010808b0662010495980850f66051a020c015005a022c06381bd0142024401081350d9e1ecc3da870f06c22eec02f82451401005600c8003005a00e40158f310082126400a800304b20cc2020c019008200c4001802d0b6e051c1984041805a00e4054817e805b000c00d804f0042011402b80592366019401680b100821d7c0ce877500e2021cad0806705fa459a032c05700b200640129257006202f401580ba805b015c0bf805700b2000c8d980210032044403591f7005a02548ef806900560192034c057008a4794870808301d6459a032c1b700ae0164036402d80d6015c02c8003036e0064051803b00ba00ac0364021a1a6000c01691b30042019402880430032015c058806880430084032c059002a01fc24c846280430144050801900ca00840bf80738062029c3dd4065811e028449680c08037006400d807d00ae01cc001805300ca004c0d6969b00d20a6c060817e80d3004c36695f702fe0444350808880cb01f402b805300ca01a2036cf0524ae0edc32d8f328027004c055800880d306bc05880b30015018e001833080b7121c5204019811a0062023c05700710066023801900d901568a980d08047008c0ea80b8806f000c07784b1125a18ec249803700b600ec06f404780b201d4023808d0c8a016487b8055257643fc03b8003092201a41b2816b00f21ee4031407780b2064200fc059003d011e0468059008e007e01b801f02b5011e02c875500a1007e24c8014803302dc02c800300ee015c00c8013003e43dc005c00b0185007e0238775245e002c799818921a9006600c80b3000e01946ac8d31045235849ef80bc8033002449681810032019401280bc803300240778369156e007c04087430111004e00c80128177016419881ad0b2902de02a81b700ae016405b92410222495c16840b780ae019405881b0808f0194012922e80430194058400b816e092c1148f28800f010c023839b272e02ec00580070041030e79281891e65030679e8f5304ce08a4791875f1b8d02f6283896d245d02ee292945c816f36fc1238db88033006411982691b71011e0198083008e47cc31f863b0d1215da059c05909e502c627792ba81571a6c01340a78d2e009a040c05528ba0204346802702fd020634680270102000c0158059022251741034081a8ba062c3a7945680c31a5c042401b80b201f200ac01b002a028404a80590072124200dc015014202ac02c80a10315005602c80a701020184058801509d616c4b968f2700363c0a058c059014e062c055c059013b01443aa809c814f02ac00180a700c23c0a055c15f0006029c79487a300b2000c053815f203200e43b0879f2039029e020806b09ca028a052c3cb0319024e049824d04fa3f82007c225001e0a7204fc4f70045027604e80270be21d9a04ec02700620a1a04dc0270062085a00ac0590029024e0498fed1fc6091c7fc40938126403c11b9022812708cc1339018800b0434002408d831e0012045c1770009022606c8004809f013c002408782f60012042d15b0009020e90780048103024c002407f8c5a001203ec3fd000901ee1c5800480f31abc0024075935a0012039c399000901c6364800480db14ac0024069a80e0012032d5d30009018ea6a800480bf42ac002405da1c6001202cc5d10009015e2ea800480ab1f1400240538f920012028c631000901363158004809318a400240458c4e0012021c607000900e68ae800480674d640024015802a0012016c62f000900ae0088039156d009e366800f0d89008e0158dbd1e4e08ec78c4005800a000c0294005804e039401180e5000a049401680f301821c2c1358e3a805b00b41168199068a1c3c13680e504de119c053402d81ca00cc092907f018602140168035066100b630980e5000a0904092843b01fe5624413881b028600b40a680f10e6a1d22011c12527a2031438793d104da008c042808701fe3a0a011c02327a2010a011c0f927a204942128179000a0c141f2826d0e1e56d4022804921724a4c46a80d5028a008c0ca8076809301dc8d9824100a605e4387826d1d065aa4022811d04e23ce2022c70b04d63d5a021c08505ae56d40018005065100d601a85d3050900e60fb8011158900d6069800300a60d241ed96d1032e0214ada80c301fe0904138934308ae1c4411c82e110ae24440a040318d9a003c857402f8756003c366402d80a602d405e90b90065009e39880570892000c01382612741009e3988057004e114403b8114804f1cc4acc8056804b433c0079262802b045cb5285ce802309c413d8d1c801f003c0088f3c801f000c33a80110d820a64339867104ba003c24c80150536) (q (ReplayFast.packedGroup 5 0x15a002c00b0006006c002827300520132002c00b0036000c02b8003009a021c00381d304363cfc003809d0022018c12c8e5f006e00ec0114003886a0034001806304b2001c054921300623cfc10d8072800700fc00182a72ce21cbc226800501f20bf49f182fa800b10d4a8281f10bb205cc20c89fd1102206c0ed81510009000e0068011007e000c00f817300fe022405a80670436008473f802500623f7c0134073812a019a00fc43503e202240394003886a07bc07c81f102e6000c24880070136007a006c00d015b01ec031400d807e003446284350c26541c07c80a924261cbc3be8547093202544f88d16815300fc047807f886a01ce04a8c7e80db02cc056404f809e019c054806c805703e403f40178056005a00cc01900e502ae00c80aa814f0064053409b8032026a05acef3002d009e00c8026802300640088016805300a400b402f803200ba059c271002d00f601e801681632ffc00b40a980322462051c0190fad028677d8016812f055400b4031803200c204ad5d5002d024e83180168123240c00b400380060d92047d589002d0236a5e8016811700648e8408981fe005a043c0bf002d02162aa80168107000c079407f8262005a03ec0190e0901e600c870a80ef006466d4075803234a2038c019179d01be00c8cbe80db006461a406b80322caa034c01915b5019e00c8d1c80af006467d405580322d3a027c6eb186d0106050809704b6012201dc0030076015200bc01b0432000c02b907f002e080446840178082000c00b80568083000c02b96d115821e0c49880f9236605cc1e2804f08322afc2df82011512039c00183c5009e10640038a890082047c38884990109013e0018451009e293202bc00308a2013c52680190006002c55b8ac50ac229f40358a65086a01b402b833108ee2a741e289f324462204442888310361f8c8968da502a201a40338abe80af0064001843500162adc562856114fa10644c98a9d06720f5c22480cd08b221fc440906b103653f46d2817302a20ebc1d9805702ea5782036c00314ca2a541ce888110360ab2035c003001602d455b806b00da19ac0018451009e28e483f806e80d7000c0058451009e03cc03584272cf603bc038833907ae4f948a881a080e3000c038843508a2013c05a806f947e0f140374071800610d400580b50cd62ada035c003001602d455b806b086a19ac001806b086a114402780b5147a0f2c037406b816a01b40018451009e01bc1e2806a80df000c0058ab724462932036c43100d7000c00b8a6480d3006421383e304420df416091c905a9019e00c8003158a11440058ab714de01241e786b72c4e) (ReplayFast.packedGroup 4 0x2c00880450012001c5e3827300da01a40338087025604b2004c00900160042004c009089e001ca1980130086059c00e92bb00bd0026003902304b25b44031400580e2000e022800500060024007844d00f6001c10d802f1e7e09cc5a2400f800600140078063000e011c59f8b45010a0722007c063001b096410d80071e7e02ac03080268013006c596800916460f1422d887f20d653fc031807b0166086c003809d1e65002601a80630c2610d400683ed015e105458d8b0906720f5c044808f016220ac28e83cf10ba1c4457682dd2abe05d492882390012003c863400d806a018c01e8b08800b000c02280548007000c0028007007200340e9808300a6005c10d8067010e390a00bc0191ea5003600681d3005a00440418e43010233ac0278e62800b000c0e98005008e020a002c07b00c6001400d80330c2644c40e981c7002e00340168ceb010a38d200bc0670c0a021c0468e351a7a38ec41185130bd201d2006c435012a311c68b86030125001605180790086017444b84e10071000e00d80050016000c0068ceb00ae31cc04b861301590036002800b00060034675807b010a021c00180630c26005c49492130efa007c06682fd112a32841028bfa803f1134397921300c6000c4998ccb10564e344018ca100560562006c00b0006))) (q (ReplayFast.packedGroup 3 0x29200ac00b0036018c6758015112a16fc30080992129003e0078000802f00140228b2126922c4a007c00b000a001c00180452c9e549c03e800f0f6624c407c80632bda16fc00a801301422d12009c00b1a2d003e003805080030004007806f000a2eec001801b0023113c100820d25320122007c003236605cc031800f131a01d2007c01b008a0014035934900ed001683f80038006006c5d7804500062b74002800b00062efc2b08091012a2de440d810511020bf4b7f40098036002402080471262544429f80b9013e019444f804b05320162004c0090062029ca8880070072000c0038011178e09cc79840098006) (q (ReplayFast.packedGroup 2 0x6001800700021df40044001800a000c00d800b00022eec008400b800e002400140018006001c004800100c6003400d8003000a001c00580450002593ca93807d126203e48d9818702e6018c020800f0d56022c0e1815102e2005402580190b7e005c05080128033000c0038005001624c402d8f071c6e) (ReplayFast.packedGroup 0 0x96d10005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38351 : (runProg 6 (evenMask 217) (s38351,get4 s38351 0) p38351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h64 h76 h80 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38351 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3393,Z7754,(R u1 Z3 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4583 u62 62) u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1485 93),Z5377,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),Z6849,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z162 u12 12),Z3615,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1021 88),Z4815,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1734,(R (R (R Z5570 u62 62) u106 106) u126 126),Z1734,Z1734⟩,⟨(R u113 Z2558 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z314,Z3813,Z314,Z314⟩,⟨(R u88 Z1230 88),Z5105,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1871,(R (R Z5759 u62 62) u126 126),Z1871,Z1871⟩,⟨Z2776,(R (R Z7434 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R Z533 u12 12),Z4258,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1359,Z5226,Z1359,Z1359⟩,⟨Z2156,Z6378,Z2156,Z2156⟩,⟨(R u60 Z3008 60),Z7526,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,(R Z7786 u64 64),(R u65 Z32 65)⟩,⟨Z920,Z4674,Z920,Z920⟩,⟨(R u93 Z1527 93),Z5434,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6873 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u76 Z187 76),Z3651,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1044 29),Z4853,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,(R (R Z5606 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3859,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1246 88),(R Z5131 u106 106),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z1946,(R Z5839 u106 106),Z1946,Z1946⟩,⟨(R u103 Z2819 103),(R (R Z7451 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z557,Z4315,Z557,Z557⟩,⟨Z1394,(R (R Z5256 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2217,(R (R Z6733 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u60 Z3068 60),(R Z7589 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,Z7824,(R u65 Z65 65)⟩,⟨Z957,Z4757,Z957,Z957⟩,⟨(R u93 Z1582 93),Z5475,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z263,Z3712,Z263,Z263⟩,⟨(R u88 Z1122 88),(R (R Z4892 u62 62) u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1825,Z5653,Z1825,Z1825⟩,⟨Z2670,(R (R Z7301 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4042 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),(R Z5172 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z6070 u104 104),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7469 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4397,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u60 Z1417 60),(R Z5292 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2247,(R (R Z6788 u16 16) u80 80),Z2247,Z2247⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7697 u104 104),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z992,Z4779,Z992,Z992⟩,⟨(R u88 Z1641 88),Z5522,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2526 49),(R Z7010 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z288,Z3761,Z288,Z288⟩,⟨(R Z1171 u24 24),Z5075,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1846,Z5713,Z1846,Z1846⟩,⟨Z2737,(R (R Z7405 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4182 u62 62) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1343,Z5202,Z1343,Z1343⟩,⟨(R Z2052 u39 39),(R (R Z6326 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u113 Z2928 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z714,Z4470,Z714,Z714⟩,⟨(R u76 Z1451 76),(R Z5345 u106 106),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2303 45),Z6813,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,(R Z7733 u104 104),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3408,Z7760,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4595 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1490 93),(R (R Z5388 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),(R Z6855 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z166 u12 12),Z3619,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1025,(R (R Z4824 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1751,Z5588,Z1751,Z1751⟩,⟨(R u49 Z2578 49),(R Z7120 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z328,Z3820,Z328,Z328⟩,⟨(R u88 Z1234 88),(R (R Z5113 u62 62) u126 126),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u109 Z1905 109),Z5775,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2783,(R (R Z7438 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u76 Z541 76),Z4274,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1368,Z5235,Z1368,Z1368⟩,⟨Z2189,Z6543,Z2189,Z2189⟩,⟨(R u127 Z3042 127),Z7549,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,(R Z7800 u104 104),(R u1 Z37 1)⟩,⟨Z927,(R (R Z4688 u62 62) u126 126),Z927,Z927⟩,⟨(R u93 Z1532 93),Z5439,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2482 u104 104) u111 111),Z6911,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z4859,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1798 103),(R (R Z5615 u62 62) u126 126),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2617 113),(R Z7240 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z357,Z3864,Z357,Z357⟩,⟨(R u88 Z1250 88),Z5143,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z1968,(R (R (R Z5848 u62 62) u106 106) u126 126),Z1968,Z1968⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7455 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4326,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1402,Z5262,Z1402,Z1402⟩,⟨Z2225,Z6758,Z2225,Z2225⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7606 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,Z7834,(R u65 Z69 65)⟩,⟨Z962,Z4763,Z962,Z962⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5488 u106 106),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2513 113),Z6953,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z269,Z3719,Z269,Z269⟩,⟨(R u88 Z1133 88),Z5058,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1829,Z5658,Z1829,Z1829⟩,⟨Z2677,(R (R Z7305 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z441 65),Z4126,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1315,(R (R Z5181 u62 62) u126 126),Z1315,Z1315⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6294 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2871,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4414 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1424,Z5299,Z1424,Z1424⟩,⟨(R u60 Z2254 60),Z6793,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u127 Z3300 127),(R (R Z7711 u64 64) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,Z4788,Z999,Z999⟩,⟨(R Z1655 u80 80),Z5533,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),Z7016,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3765,Z292,Z292⟩,⟨(R u88 Z1177 88),Z5083,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1853,Z5721,Z1853,Z1853⟩,⟨Z2747,(R (R Z7409 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨(R u76 Z496 76),Z4194,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1347,Z5208,Z1347,Z1347⟩,⟨Z2083,(R (R Z6334 u16 16) u80 80),Z2083,Z2083⟩,⟨(R Z2942 u125 125),Z7490,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z720 u80 80),Z4518,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1468 29),Z5352,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),Z6832,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,Z7738,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,(R Z7770 u104 104),(R u65 Z24 65)⟩,⟨Z894,Z4608,Z894,Z894⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5406 u62 62) u126 126),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2386 45),(R Z6860 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u76 Z176 76),Z3635,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1029,(R Z4831 u106 106),Z1029,Z1029⟩,⟨(R Z1760 u106 106),Z5594,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2589 49),(R Z7150 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3826,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1238 88),Z5118,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1924,(R (R Z5784 u62 62) u126 126),Z1924,Z1924⟩,⟨Z2787,(R (R Z7442 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z545 76),Z4290,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1380,(R Z5240 u106 106),Z1380,Z1380⟩,⟨Z2199,Z6631,Z2199,Z2199⟩,⟨(R u60 Z3054 60),Z7558,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R Z7805 u104 104),(R u1 Z41 1)⟩,⟨Z931,(R (R Z4704 u62 62) u126 126),Z931,Z931⟩,⟨(R u29 Z1554 29),Z5455,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R Z6936 u16 16) u80 80),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩⟩,⟨⟨(R u65 Z233 65),Z3679,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1091,(R Z4869 u106 106),Z1091,Z1091⟩,⟨Z1815,(R (R Z5623 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u60 Z2639 60),(R Z7257 u104 104),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3881,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1254,(R Z5150 u106 106),Z1254,Z1254⟩,⟨(R Z1973 u104 104),(R (R Z5970 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2840,(R (R (R Z7461 u16 16) u80 80) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4362 u62 62) u126 126),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1408,Z5268,Z1408,Z1408⟩,⟨(R Z2236 u111 111),(R (R Z6779 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7612,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R Z7842 u64 64),Z88⟩,⟨Z979,Z4769,Z979,Z979⟩,⟨Z1606,Z5495,Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6966,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z277,Z3735,Z277,Z277⟩,⟨(R u88 Z1137 88),Z5063,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1833,(R Z5673 u106 106),Z1833,Z1833⟩,⟨Z2681,(R Z7354 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,⟨Z1327,Z5193,Z1327,Z1327⟩,⟨Z2044,(R (R Z6306 u16 16) u80 80),Z2044,Z2044⟩,⟨(R u88 Z2879 88),(R (R Z7477 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4426,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1434 u12 12),Z5316,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u76 Z2275 76),Z6801,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3318,Z7718,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1009,Z4800,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5538,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z296,Z3774,Z296,Z296⟩,⟨(R u88 Z1183 88),Z5091,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1860,(R Z5734 u106 106),Z1860,Z1860⟩,⟨Z2757,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2757,Z2757⟩⟩,⟨⟨(R Z510 u106 106),Z4210,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1351,Z5212,Z1351,Z1351⟩,⟨(R u109 Z2121 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7498,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4547 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1472 29),Z5364,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),Z6839,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3372,(R Z7743 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,Z7776,(R u65 Z28 65)⟩,⟨Z905,(R Z4651 u106 106),Z905,Z905⟩,⟨(R u29 Z1503 29),Z5420,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2446,Z6864,Z2446,Z2446⟩⟩,⟨⟨Z183,Z3644,Z183,Z183⟩,⟨(R u88 Z1033 88),(R Z4842 u106 106),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1765,(R Z5601 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3840,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1242 88),Z5123,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1937,(R (R Z5805 u62 62) u126 126),Z1937,Z1937⟩,⟨(R Z2810 u39 39),(R (R Z7446 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z550,(R (R Z4306 u62 62) u126 126),Z550,Z550⟩,⟨Z1384,(R (R Z5245 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2211,Z6714,Z2211,Z2211⟩,⟨(R u60 Z3061 60),Z7581,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R Z7815 u104 104),(R u1 Z45 1)⟩,⟨Z936,Z4751,Z936,Z936⟩,⟨(R u29 Z1565 29),(R Z5466 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z255,Z3696,Z255,Z255⟩,⟨Z1114,(R Z4883 u106 106),Z1114,Z1114⟩,⟨Z1821,Z5639,Z1821,Z1821⟩,⟨Z2647,Z7272,Z2647,Z2647⟩⟩,⟨⟨(R u88 Z382 88),Z4016,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1281 93),Z5159,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2015 103),Z6006,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2852,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4374,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1412,(R (R Z5275 u62 62) u126 126),Z1412,Z1412⟩,⟨(R Z2241 u111 111),(R (R Z6784 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3255 127),(R Z7626 u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z986,Z4773,Z986,Z986⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5504 u62 62) u126 126),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2522,Z6987,Z2522,Z2522⟩⟩,⟨⟨Z284,Z3756,Z284,Z284⟩,⟨Z1161,Z5068,Z1161,Z1161⟩,⟨Z1837,(R (R Z5700 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z476,(R Z4162 u106 106),Z476,Z476⟩,⟨Z1335,Z5197,Z1335,Z1335⟩,⟨Z2048,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2048,Z2048⟩,⟨Z2893,(R (R Z7481 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4461 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1444,Z5331,Z1444,Z1444⟩,⟨(R u45 Z2297 45),Z6809,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,(R Z7726 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3594,Z139,Z139⟩,⟨(R u88 Z1016 88),(R Z4806 u106 106),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5549 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3800,Z300,Z300⟩,⟨Z1193,Z5098,Z1193,Z1193⟩,⟨(R Z1867 u104 104),(R (R Z5745 u62 62) u126 126),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2764,(R (R Z7419 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z528,(R (R Z4246 u62 62) u126 126),Z528,Z528⟩,⟨Z1355,(R (R Z5220 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2140,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2140,Z2140⟩,⟨(R (R Z2997 u106 106) u126 126),Z7517,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z750,(R Z4562 u106 106),Z750,Z750⟩,⟨(R u29 Z1476 29),Z5369,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,Z6843,Z2329,Z2329⟩,⟨Z3382,Z7748,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3395,Z7756,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4584 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),Z5378,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z6850,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3616,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1022 88),Z4817,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1735,(R (R Z5575 u62 62) u126 126),Z1735,Z1735⟩,⟨Z2574,(R (R Z7079 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z317,Z3814,Z317,Z317⟩,⟨(R u88 Z1231 88),Z5106,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u45 Z1879 45),(R Z5770 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2779,(R (R Z7435 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z534 u12 12),Z4262,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1360,(R Z5228 u106 106),Z1360,Z1360⟩,⟨Z2157,Z6406,Z2157,Z2157⟩,⟨(R u60 Z3009 60),Z7532,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,(R Z7797 u104 104),(R u65 Z34 65)⟩,⟨Z923,(R (R Z4685 u62 62) u126 126),Z923,Z923⟩,⟨(R u93 Z1528 93),(R Z5436 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6875,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z190,Z3654,Z190,Z190⟩,⟨(R u29 Z1056 29),Z4854,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1791 u39 39),Z5608,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z347,Z3860,Z347,Z347⟩,⟨(R u88 Z1247 88),(R (R Z5136 u62 62) u126 126),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1948,(R (R (R Z5841 u62 62) u106 106) u126 126),Z1948,Z1948⟩,⟨(R u127 (R u103 Z2821 103) 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨Z564,Z4318,Z564,Z564⟩,⟨Z1395,Z5258,Z1395,Z1395⟩,⟨Z2219,Z6754,Z2219,Z2219⟩,⟨(R u60 Z3072 60),Z7592,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,Z7830,(R u65 Z66 65)⟩,⟨Z958,Z4758,Z958,Z958⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5476,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2510 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z264,Z3715,Z264,Z264⟩,⟨(R u88 Z1124 88),(R (R Z4896 u62 62) u126 126),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1826,Z5654,Z1826,Z1826⟩,⟨Z2673,(R (R Z7302 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z429,(R (R Z4043 u62 62) u126 126),Z429,Z429⟩,⟨Z1304,(R Z5174 u106 106),Z1304,Z1304⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6075,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2867,(R (R Z7470 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4398,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1418,(R Z5293 u106 106),Z1418,Z1418⟩,⟨(R u60 Z2248 60),(R (R Z6790 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7705 u104 104),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z993,Z4780,Z993,Z993⟩,⟨(R u88 Z1643 88),Z5527,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2527 49),(R Z7011 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z289,Z3762,Z289,Z289⟩,⟨(R Z1172 u24 24),Z5076,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1847,(R (R Z5715 u62 62) u126 126),Z1847,Z1847⟩,⟨Z2738,(R (R Z7406 u16 16) u80 80),Z2738,Z2738⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4183 u62 62) u126 126),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1344,Z5203,Z1344,Z1344⟩,⟨(R Z2053 u39 39),(R (R Z6327 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u113 Z2933 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z715,(R (R Z4506 u62 62) u126 126),Z715,Z715⟩,⟨(R u76 Z1453 76),Z5347,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2304 45),Z6815,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3335,Z7734,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7763,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4598,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1491 93),(R Z5399 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),(R Z6856 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z167 u12 12),Z3620,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 Z1026 88),Z4826,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1754,Z5589,Z1754,Z1754⟩,⟨(R u49 Z2579 49),Z7134,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3821,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1235 88),Z5115,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u109 Z1906 109),(R (R Z5777 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2784 u126 126),(R (R Z7439 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u76 Z542 76),Z4275,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1369,Z5236,Z1369,Z1369⟩,⟨Z2191,Z6559,Z2191,Z2191⟩,⟨(R u127 Z3043 127),Z7552,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,(R Z7801 u104 104),(R u1 Z38 1)⟩,⟨Z928,(R (R Z4701 u62 62) u126 126),Z928,Z928⟩,⟨(R u93 Z1534 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R Z6932 u16 16) u80 80),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩⟩,⟨⟨(R u65 Z226 65),Z3674,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),(R Z4861 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,(R Z5618 u106 106),Z1800,Z1800⟩,⟨Z2628,Z7248,Z2628,Z2628⟩⟩,⟨⟨Z360,Z3866,Z360,Z360⟩,⟨(R u88 Z1251 88),Z5144,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z1969,(R (R Z5855 u62 62) u126 126),Z1969,Z1969⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z7458 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4334,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1404,Z5263,Z1404,Z1404⟩,⟨Z2229,Z6766,Z2229,Z2229⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7607 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,(R Z7836 u64 64),(R u65 Z70 65)⟩,⟨Z967,Z4764,Z967,Z967⟩,⟨(R u93 Z1593 93),(R Z5489 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z6954,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z270,Z3722,Z270,Z270⟩,⟨(R u88 Z1134 88),Z5060,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1830,(R (R Z5661 u62 62) u126 126),Z1830,Z1830⟩,⟨(R Z2678 u124 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4130,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z5183,Z1321,Z1321⟩,⟨Z2041,(R (R Z6295 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u88 Z2873 88),(R (R Z7474 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4415 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1426 60),(R (R Z5301 u62 62) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2256 60),Z6795,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3310,Z7713,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,Z4789,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z7017,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z293,Z3767,Z293,Z293⟩,⟨(R u88 Z1179 88),Z5084,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1854,(R (R Z5723 u62 62) u126 126),Z1854,Z1854⟩,⟨Z2750,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u76 Z497 76),Z4198,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1348,Z5209,Z1348,Z1348⟩,⟨(R u45 Z2084 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z7494,Z2946,Z2946⟩⟩,⟨⟨(R Z721 u80 80),Z4534,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1469 29),Z5353,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6833,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,(R Z7740 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,(R Z7771 u104 104),(R u65 Z25 65)⟩,⟨Z895,(R (R Z4614 u62 62) u126 126),Z895,Z895⟩,⟨Z1500,Z5408,Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R Z6861 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u76 Z178 76),Z3639,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1030,Z4834,Z1030,Z1030⟩,⟨Z1761,(R (R Z5596 u62 62) u126 126),Z1761,Z1761⟩,⟨(R u49 Z2590 49),Z7164,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3828,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1239 88),(R Z5120 u106 106),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1927,(R Z5796 u106 106),Z1927,Z1927⟩,⟨Z2791,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R u76 Z546 76),Z4294,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1381,Z5241,Z1381,Z1381⟩,⟨Z2205,Z6635,Z2205,Z2205⟩,⟨(R u60 Z3055 60),(R Z7560 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R (R Z7807 u64 64) u104 104),(R u1 Z42 1)⟩,⟨Z932,(R (R Z4714 u62 62) u126 126),Z932,Z932⟩,⟨(R u29 Z1555 29),(R Z5457 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3689,Z244,Z244⟩,⟨Z1095,Z4871,Z1095,Z1095⟩,⟨Z1818,(R Z5632 u106 106),Z1818,Z1818⟩,⟨(R u60 Z2643 60),(R Z7266 u104 104),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3986,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),Z5153,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1974 u104 104),Z5974,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2841,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4363 u62 62) u126 126),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1409,(R Z5270 u106 106),Z1409,Z1409⟩,⟨(R Z2237 u111 111),(R (R Z6780 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3242 127),Z7618,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,(R Z7847 u64 64),(R u1 Z89 1)⟩,⟨Z983,Z4770,Z983,Z983⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5497 u62 62) u126 126),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2518 113),(R Z6970 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z281,Z3737,Z281,Z281⟩,⟨Z1140,Z5064,Z1140,Z1140⟩,⟨Z1834,(R (R Z5678 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R Z7372 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z465,Z4146,Z465,Z465⟩,⟨Z1329,Z5194,Z1329,Z1329⟩,⟨Z2045,(R (R Z6307 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u88 Z2881 88),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z671,Z4429,Z671,Z671⟩,⟨Z1440,(R (R Z5325 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u76 Z2277 76),Z6803,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3319,Z7720,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3585,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1010 u24 24),Z4802,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5540 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z297,Z3793,Z297,Z297⟩,⟨(R u88 Z1184 88),Z5093,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1864,(R (R (R Z5736 u62 62) u106 106) u126 126),Z1864,Z1864⟩,⟨(R Z2758 u62 62),(R (R Z7416 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z512,Z4218,Z512,Z512⟩,⟨Z1352,Z5213,Z1352,Z1352⟩,⟨(R u109 Z2122 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7500 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4548 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5366 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),(R Z6840 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3373,(R Z7745 u104 104),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3452,Z7777,(R u65 Z29 65)⟩,⟨Z906,(R (R (R Z4666 u62 62) u106 106) u126 126),Z906,Z906⟩,⟨(R u29 Z1505 29),(R (R Z5429 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2456 u64 64),(R Z6868 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u76 Z184 76),Z3645,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u88 Z1034 88),Z4844,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1786 u39 39),Z5602,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2604 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z343,Z3841,Z343,Z343⟩,⟨(R u88 Z1243 88),(R (R Z5125 u62 62) u126 126),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1940,(R (R Z5809 u62 62) u126 126),Z1940,Z1940⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z7447 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z551,(R (R Z4307 u62 62) u126 126),Z551,Z551⟩,⟨Z1385,Z5247,Z1385,Z1385⟩,⟨Z2212,(R (R Z6716 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u60 Z3062 60),Z7582,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,Z7818,(R u65 Z62 65)⟩,⟨Z941,Z4753,Z941,Z941⟩,⟨(R u29 Z1567 29),Z5469,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z258,Z3707,Z258,Z258⟩,⟨(R Z1116 u24 24),(R Z4884 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1822,(R (R Z5641 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u60 Z2648 60),(R (R Z7298 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4021 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1286 93),Z5160,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2016 103),(R (R Z6042 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4378,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1413,(R Z5278 u106 106),Z1413,Z1413⟩,⟨Z2242,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2242,Z2242⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7689 u104 104),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3539,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z988,Z4775,Z988,Z988⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5510,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6991 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z285,Z3758,Z285,Z285⟩,⟨Z1167,Z5069,Z1167,Z1167⟩,⟨Z1838,(R (R Z5703 u62 62) u126 126),Z1838,Z1838⟩,⟨(R u113 Z2720 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z477,Z4166,Z477,Z477⟩,⟨Z1336,Z5198,Z1336,Z1336⟩,⟨Z2049,(R (R (R Z6319 u16 16) u80 80) u104 104),Z2049,Z2049⟩,⟨Z2916,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2916,Z2916⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4462 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u76 Z1445 76),Z5336,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2298 45),(R Z6810 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,Z7730,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨Z1017,Z4809,Z1017,Z1017⟩,⟨Z1712,(R Z5552 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z302,Z3801,Z302,Z302⟩,⟨Z1200,(R (R Z5100 u62 62) u126 126),Z1200,Z1200⟩,⟨Z1868,(R (R Z5748 u62 62) u126 126),Z1868,Z1868⟩,⟨Z2770,(R (R Z7420 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z529,(R (R Z4247 u62 62) u126 126),Z529,Z529⟩,⟨Z1356,Z5223,Z1356,Z1356⟩,⟨Z2150,Z6350,Z2150,Z2150⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7519,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z771 u80 80),Z4568,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5371 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z6845,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3384,Z7749,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3397,(R Z7758 u64 64),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4593 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1487 93),(R (R Z5380 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z6851,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z164,Z3617,Z164,Z164⟩,⟨Z1023,(R Z4819 u106 106),Z1023,Z1023⟩,⟨Z1736,(R (R Z5579 u62 62) u126 126),Z1736,Z1736⟩,⟨Z2575,(R (R Z7080 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z322 u39 39),Z3816,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1232 88),Z5110,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z1894 u39 39),(R (R (R Z5772 u62 62) u106 106) u126 126),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2781 u126 126),(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z536 u12 12),Z4266,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1362,Z5231,Z1362,Z1362⟩,⟨Z2158,Z6426,Z2158,Z2158⟩,⟨(R u127 Z3037 127),Z7546,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R Z7798 u104 104),Z35⟩,⟨Z924,(R (R Z4686 u62 62) u126 126),Z924,Z924⟩,⟨(R u93 Z1529 93),Z5437,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6886 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z3656,Z194,Z194⟩,⟨(R u29 Z1057 29),Z4855,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1796 103),(R Z5610 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z353,Z3861,Z353,Z353⟩,⟨(R u88 Z1248 88),Z5139,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1956,(R Z5843 u106 106),Z1956,Z1956⟩,⟨(R u127 Z2822 127),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4322,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1396,Z5259,Z1396,Z1396⟩,⟨Z2223,Z6755,Z2223,Z2223⟩,⟨(R (R u60 Z3073 60) u64 64),Z7594,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R Z7831 u64 64),(R u65 Z67 65)⟩,⟨Z959,Z4759,Z959,Z959⟩,⟨(R u93 Z1590 93),Z5477,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6946,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z265,Z3716,Z265,Z265⟩,⟨(R u88 Z1125 88),(R (R Z4899 u62 62) u126 126),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1827,(R Z5656 u106 106),Z1827,Z1827⟩,⟨(R Z2675 u124 124),(R (R Z7303 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4044 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R (R (R Z5176 u62 62) u106 106) u126 126),Z1307,Z1307⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R Z6110 u16 16) u80 80),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2868,(R (R Z7471 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4402,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1420 60),(R Z5294 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2250 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u127 Z3298 127),(R Z7707 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3570,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z997,(R (R Z4782 u62 62) u126 126),Z997,Z997⟩,⟨(R u88 Z1647 88),Z5528,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2528 49),(R Z7013 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z3763,Z290,Z290⟩,⟨(R Z1173 u24 24),Z5077,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1848,(R Z5718 u106 106),Z1848,Z1848⟩,⟨Z2744,(R (R Z7407 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4184 u62 62) u126 126),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1345,Z5204,Z1345,Z1345⟩,⟨(R Z2054 u39 39),(R (R Z6330 u16 16) u80 80),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u113 Z2934 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4507 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u76 Z1456 76),Z5348,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2306 45),(R Z6817 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,Z7735,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R Z7767 u64 64),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4602,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1493 93),(R (R (R Z5401 u62 62) u106 106) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6857 u104 104),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨(R u76 Z172 76),Z3632,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1027 88),Z4827,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1757,(R Z5591 u106 106),Z1757,Z1757⟩,⟨(R u49 Z2587 49),(R Z7146 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z331,Z3823,Z331,Z331⟩,⟨(R u88 Z1236 88),Z5116,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5779,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2785 u126 126),(R (R Z7440 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u76 Z543 76),Z4278,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1370,Z5237,Z1370,Z1370⟩,⟨Z2197,Z6578,Z2197,Z2197⟩,⟨(R u127 Z3044 127),Z7554,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R (R Z7802 u64 64) u104 104),(R u1 Z39 1)⟩,⟨Z929,(R (R Z4702 u62 62) u126 126),Z929,Z929⟩,⟨(R Z1552 u126 126),Z5443,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z6933 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z4864,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),Z5619,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2633 60),(R Z7249 u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z366,Z3868,Z366,Z366⟩,⟨(R u88 Z1252 88),(R (R Z5146 u62 62) u126 126),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R Z1971 u104 104),(R (R Z5858 u62 62) u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2831 127),(R (R Z7459 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4350,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1406,Z5264,Z1406,Z1406⟩,⟨Z2230,Z6770,Z2230,Z2230⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7609 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,Z7840,(R u65 Z71 65)⟩,⟨Z970,(R (R Z4766 u62 62) u126 126),Z970,Z970⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5490 u106 106),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2515 113),(R Z6958 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z275,Z3724,Z275,Z275⟩,⟨(R u88 Z1135 88),Z5061,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1831,Z5667,Z1831,Z1831⟩,⟨(R Z2679 u124 124),Z7323,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4134,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R (R Z5185 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2042,(R (R Z6298 u16 16) u80 80),Z2042,Z2042⟩,⟨(R u88 Z2875 88),(R (R Z7475 u16 16) u80 80),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4416 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1428 60),(R (R Z5305 u62 62) u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2259 60),Z6799,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7715,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3577,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,Z4790,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5536,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7026 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z294,Z3769,Z294,Z294⟩,⟨(R u88 Z1180 88),(R (R Z5086 u62 62) u126 126),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1858,(R Z5732 u106 106),Z1858,Z1858⟩,⟨Z2753,(R (R Z7412 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u76 Z499 76),Z4202,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1349,Z5210,Z1349,Z1349⟩,⟨(R u45 Z2089 45),(R (R Z6339 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2949 60),Z7495,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z722,(R (R Z4545 u62 62) u126 126),Z722,Z722⟩,⟨(R u29 Z1470 29),Z5358,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6834,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R Z7741 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R Z7773 u104 104),(R u65 Z26 65)⟩,⟨Z899,(R (R Z4615 u62 62) u126 126),Z899,Z899⟩,⟨(R u29 Z1501 29),(R (R Z5410 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R (R Z6862 u64 64) u104 104),Z2435,Z2435⟩⟩,⟨⟨(R u76 Z181 76),Z3641,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1031,(R (R Z4836 u62 62) u126 126),Z1031,Z1031⟩,⟨(R Z1762 u106 106),Z5598,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2591 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,Z3829,Z340,Z340⟩,⟨(R u88 Z1240 88),Z5121,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1931,(R Z5798 u106 106),Z1931,Z1931⟩,⟨Z2794,(R (R Z7444 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨(R u76 Z547 76),Z4298,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1382,Z5242,Z1382,Z1382⟩,⟨Z2209,Z6643,Z2209,Z2209⟩,⟨(R u60 Z3056 60),(R Z7565 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R Z7809 u104 104),(R u1 Z43 1)⟩,⟨Z933,(R (R Z4715 u62 62) u126 126),Z933,Z933⟩,⟨(R u29 Z1556 29),Z5460,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z247,Z3690,Z247,Z247⟩,⟨Z1102,Z4872,Z1102,Z1102⟩,⟨Z1819,(R Z5634 u106 106),Z1819,Z1819⟩,⟨(R u60 Z2645 60),(R Z7269 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4002,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1266 29),(R (R Z5155 u62 62) u126 126),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨Z2843,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4364 u62 62) u126 126),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1410,Z5272,Z1410,Z1410⟩,⟨(R Z2238 u111 111),(R (R Z6782 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3244 127),Z7620,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3534,(R Z7852 u64 64),(R u1 Z90 1)⟩,⟨Z984,Z4771,Z984,Z984⟩,⟨(R (R Z1628 u24 24) u64 64),Z5499,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z6982,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z282,Z3739,Z282,Z282⟩,⟨Z1146,(R Z5066 u106 106),Z1146,Z1146⟩,⟨Z1835,(R (R (R Z5691 u62 62) u106 106) u126 126),Z1835,Z1835⟩,⟨Z2705,(R Z7374 u104 104),Z2705,Z2705⟩⟩,⟨⟨Z466,Z4150,Z466,Z466⟩,⟨Z1330,Z5195,Z1330,Z1330⟩,⟨Z2046,(R (R Z6311 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u88 Z2884 88),(R (R Z7479 u16 16) u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z688,Z4434,Z688,Z688⟩,⟨Z1441,Z5329,Z1441,Z1441⟩,⟨(R u76 Z2286 76),(R Z6805 u64 64),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3320,(R Z7722 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1014 u24 24),Z4803,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5542,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z298,Z3794,Z298,Z298⟩,⟨Z1187,(R Z5095 u106 106),Z1187,Z1187⟩,⟨(R Z1865 u104 104),Z5738,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2759 u62 62),(R (R Z7417 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z524,(R Z4226 u106 106),Z524,Z524⟩,⟨Z1353,(R Z5215 u106 106),Z1353,Z1353⟩,⟨(R u109 Z2128 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7515,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4554,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1474 29),Z5367,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6841,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3375,(R Z7746 u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3454,Z7779,(R u65 Z30 65)⟩,⟨Z907,(R (R (R Z4667 u62 62) u106 106) u126 126),Z907,Z907⟩,⟨(R u29 Z1506 29),Z5432,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2457 u16 16),Z6869,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u76 Z185 76),Z3647,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1039,(R (R Z4847 u62 62) u126 126),Z1039,Z1039⟩,⟨(R Z1787 u39 39),Z5603,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3854,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1244 88),Z5127,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1943,(R (R Z5812 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u127 Z2815 127),(R (R Z7448 u16 16) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z555,(R (R Z4308 u62 62) u126 126),Z555,Z555⟩,⟨Z1388,Z5249,Z1388,Z1388⟩,⟨Z2213,Z6717,Z2213,Z2213⟩,⟨(R u60 Z3066 60),Z7583,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,Z7820,(R u65 Z63 65)⟩,⟨Z953,Z4755,Z953,Z953⟩,⟨(R u93 Z1580 93),(R (R Z5471 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z261,Z3708,Z261,Z261⟩,⟨(R Z1117 u24 24),(R Z4885 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1823,(R (R Z5645 u62 62) u126 126),Z1823,Z1823⟩,⟨Z2651,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u88 Z391 88),Z4036,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1287 93),Z5161,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2019 103),(R (R Z6043 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4386,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1414,Z5281,Z1414,Z1414⟩,⟨Z2243,(R (R Z6786 u16 16) u80 80),Z2243,Z2243⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7692,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,(R Z4777 u106 106),Z989,Z989⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5519 u62 62) u126 126),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),Z6994,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z286,Z3759,Z286,Z286⟩,⟨(R Z1169 u24 24),(R (R Z5071 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1839,Z5708,Z1839,Z1839⟩,⟨(R Z2731 u125 125),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z478,Z4170,Z478,Z478⟩,⟨Z1341,Z5199,Z1341,Z1341⟩,⟨Z2050,(R (R Z6322 u16 16) u80 80),Z2050,Z2050⟩,⟨(R u113 Z2921 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4463 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u76 Z1447 76),(R (R Z5338 u62 62) u126 126),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2300 45),Z6811,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3327,(R Z7731 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z153,Z3613,Z153,Z153⟩,⟨Z1019,(R (R Z4811 u62 62) u126 126),Z1019,Z1019⟩,⟨Z1723,Z5555,Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z305,Z3810,Z305,Z305⟩,⟨(R u88 Z1228 88),Z5103,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1869 u104 104),(R Z5754 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2772,(R (R Z7421 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z531,(R (R Z4248 u62 62) u126 126),Z531,Z531⟩,⟨Z1357,Z5224,Z1357,Z1357⟩,⟨Z2151,Z6358,Z2151,Z2151⟩,⟨Z2999,(R Z7521 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4576,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1483 29),(R Z5375 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),(R Z6847 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3385,Z7751,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3399,Z7759,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4594 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1489 93),Z5385,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z6853,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z165 u12 12),Z3618,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1024,Z4822,Z1024,Z1024⟩,⟨Z1750,(R (R Z5582 u62 62) u126 126),Z1750,Z1750⟩,⟨(R u49 Z2576 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3818,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1233 88),Z5111,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5774,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2782 u126 126),(R (R Z7437 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u76 Z539 76),Z4270,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1365,(R (R Z5233 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2159,(R Z6538 u104 104),Z2159,Z2159⟩,⟨(R u127 Z3038 127),Z7548,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,(R Z7799 u104 104),(R u1 Z36 1)⟩,⟨Z926,(R (R Z4687 u62 62) u126 126),Z926,Z926⟩,⟨(R u93 Z1531 93),Z5438,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2473,Z6906,Z2473,Z2473⟩⟩,⟨⟨(R u1 Z195 1),Z3668,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R (R Z4857 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1797 103),Z5613,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2616 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z354,Z3863,Z354,Z354⟩,⟨(R u88 Z1249 88),(R Z5141 u106 106),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z1967,(R (R (R Z5845 u62 62) u106 106) u126 126),Z1967,Z1967⟩,⟨(R u103 Z2823 103),(R (R Z7454 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u76 Z594 76),Z4325,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1401,(R Z5261 u106 106),Z1401,Z1401⟩,⟨Z2224,(R Z6756 u104 104),Z2224,Z2224⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7597 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R Z7832 u64 64),(R u65 Z68 65)⟩,⟨Z960,(R Z4761 u106 106),Z960,Z960⟩,⟨(R u93 Z1591 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6948,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3718,Z267,Z267⟩,⟨(R u88 Z1132 88),Z5057,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1828,Z5657,Z1828,Z1828⟩,⟨(R Z2676 u124 124),(R (R Z7304 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4122,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1309,Z5179,Z1309,Z1309⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z6207,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R u88 Z2870 88),(R (R Z7472 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4406,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1422 60),(R (R (R Z5296 u62 62) u106 106) u126 126),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2253,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2253,Z2253⟩,⟨(R u127 Z3299 127),(R Z7709 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z998,Z4786,Z998,Z998⟩,⟨(R u88 Z1650 88),(R (R Z5530 u62 62) u126 126),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2529 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z291,Z3764,Z291,Z291⟩,⟨(R u88 Z1175 88),Z5078,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1852,Z5719,Z1852,Z1852⟩,⟨Z2746,(R (R Z7408 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z491,Z4190,Z491,Z491⟩,⟨Z1346,(R (R Z5206 u62 62) u126 126),Z1346,Z1346⟩,⟨Z2056,(R (R Z6331 u16 16) u80 80),Z2056,Z2056⟩,⟨(R u113 Z2939 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4508 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1461 u124 124),(R (R Z5350 u62 62) u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2307 45),(R Z6831 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3339,Z7736,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R Z7769 u104 104),(R u65 Z23 65)⟩,⟨Z883,Z4607,Z883,Z883⟩,⟨(R u93 Z1494 93),Z5403,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R Z6858 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u76 Z175 76),Z3633,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u88 Z1028 88),Z4829,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1759 u106 106),Z5593,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2588 49),(R Z7149 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3825,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1237 88),Z5117,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5781 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2786 u126 126),(R (R Z7441 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4286 u106 106),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1374,Z5238,Z1374,Z1374⟩,⟨Z2198,(R Z6602 u104 104),Z2198,Z2198⟩,⟨(R Z3049 u124 124),(R Z7556 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,(R Z7803 u104 104),(R u1 Z40 1)⟩,⟨Z930,(R (R Z4703 u62 62) u126 126),Z930,Z930⟩,⟨Z1553,(R (R Z5452 u62 62) u126 126),Z1553,Z1553⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R Z6935 u16 16) u80 80),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),(R (R Z4866 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),Z5621,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2637 60),Z7251,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3875,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1253 88),Z5148,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R Z1972 u104 104),(R (R Z5864 u62 62) u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4352,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1407,(R (R Z5266 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2235,(R Z6771 u104 104),Z2235,Z2235⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7611 u64 64) u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3530,(R Z7841 u64 64),Z87⟩,⟨Z971,Z4768,Z971,Z971⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2516 113),Z6965,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z276,Z3733,Z276,Z276⟩,⟨(R u88 Z1136 88),Z5062,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1832,(R (R Z5670 u62 62) u126 126),Z1832,Z1832⟩,⟨(R Z2680 u124 124),(R Z7345 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,⟨Z1323,(R (R Z5188 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2043,(R (R Z6305 u16 16) u80 80),Z2043,Z2043⟩,⟨Z2877,(R (R Z7476 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4422,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1431 60),(R (R Z5308 u62 62) u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2273,Z6800,Z2273,Z2273⟩,⟨Z3317,Z7716,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R (R Z4797 u62 62) u126 126),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5537,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),Z7028,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z295,Z3773,Z295,Z295⟩,⟨(R u88 Z1181 88),Z5089,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1859,(R Z5733 u106 106),Z1859,Z1859⟩,⟨(R Z2755 u62 62),(R (R Z7414 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z502,Z4206,Z502,Z502⟩,⟨Z1350,Z5211,Z1350,Z1350⟩,⟨(R u45 Z2090 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z2962 60),Z7496,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z724,(R (R Z4546 u62 62) u126 126),Z724,Z724⟩,⟨(R u29 Z1471 29),(R (R Z5361 u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),(R Z6838 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R Z7742 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3428,(R Z7774 u104 104),(R u65 Z27 65)⟩,⟨Z904,(R (R Z4616 u62 62) u126 126),Z904,Z904⟩,⟨(R u29 Z1502 29),(R (R Z5413 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2440,Z6863,Z2440,Z2440⟩⟩,⟨⟨(R u76 Z182 76),Z3642,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 Z1032 88),Z4838,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1763 u106 106),Z5599,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2602 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3830,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1241 88),Z5122,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1936,(R (R (R Z5800 u62 62) u106 106) u126 126),Z1936,Z1936⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4305 u62 62) u126 126),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1383,Z5243,Z1383,Z1383⟩,⟨Z2210,Z6679,Z2210,Z2210⟩,⟨(R u60 Z3060 60),(R Z7580 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,(R (R Z7811 u64 64) u104 104),(R u1 Z44 1)⟩,⟨Z934,(R (R Z4716 u62 62) u126 126),Z934,Z934⟩,⟨(R u29 Z1564 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z249,Z3691,Z249,Z249⟩,⟨Z1113,(R (R Z4874 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1820,(R (R (R Z5636 u62 62) u106 106) u126 126),Z1820,Z1820⟩,⟨(R u60 Z2646 60),(R (R Z7271 u64 64) u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z380,Z4012,Z380,Z380⟩,⟨(R u29 Z1267 29),(R Z5158 u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1976 u104 104),Z5986,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2846,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u76 Z611 76),Z4370,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1411,Z5273,Z1411,Z1411⟩,⟨(R Z2240 u111 111),(R (R Z6783 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3246 127),(R Z7622 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z985,Z4772,Z985,Z985⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5501 u62 62) u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6984 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z283,Z3741,Z283,Z283⟩,⟨Z1148,Z5067,Z1148,Z1148⟩,⟨Z1836,(R (R Z5696 u62 62) u126 126),Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R Z7387 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z469,Z4154,Z469,Z469⟩,⟨Z1333,Z5196,Z1333,Z1333⟩,⟨Z2047,(R (R Z6315 u16 16) u80 80),Z2047,Z2047⟩,⟨(R Z2887 u104 104),(R (R Z7480 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z692 u16 16),Z4445,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u76 Z1442 76),Z5330,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6807,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3321,Z7724,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1015 u24 24),Z4804,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5547,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z299,Z3799,Z299,Z299⟩,⟨Z1190,Z5097,Z1190,Z1190⟩,⟨(R Z1866 u104 104),(R (R Z5741 u62 62) u126 126),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2763,(R (R Z7418 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z525,(R (R Z4245 u62 62) u126 126),Z525,Z525⟩,⟨Z1354,Z5218,Z1354,Z1354⟩,⟨(R Z2133 u106 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7516,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4555,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1475 29),Z5368,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6842,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3378,(R (R Z7747 u64 64) u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3455,Z7782,(R u65 Z31 65)⟩,⟨Z908,(R (R (R Z4668 u62 62) u106 106) u126 126),Z908,Z908⟩,⟨(R u29 Z1508 29),Z5433,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6871,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z186,Z3649,Z186,Z186⟩,⟨Z1042,(R Z4852 u106 106),Z1042,Z1042⟩,⟨(R Z1788 u39 39),Z5604,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3858,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1245 88),Z5128,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1945,(R Z5838 u106 106),Z1945,Z1945⟩,⟨(R u103 Z2816 103),(R (R Z7450 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z556,Z4314,Z556,Z556⟩,⟨Z1391,Z5254,Z1391,Z1391⟩,⟨Z2214,Z6724,Z2214,Z2214⟩,⟨(R u60 Z3067 60),(R Z7587 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R Z7822 u64 64),(R u65 Z64 65)⟩,⟨Z954,Z4756,Z954,Z954⟩,⟨(R u93 Z1581 93),(R Z5474 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z262,Z3710,Z262,Z262⟩,⟨(R Z1119 u24 24),(R (R (R Z4887 u62 62) u106 106) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1824,(R (R Z5648 u62 62) u126 126),Z1824,Z1824⟩,⟨Z2667,(R (R Z7300 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4041 u62 62) u126 126),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1292 93),(R (R Z5163 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2022 103),Z6062,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7468 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4394 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1415,(R (R Z5283 u62 62) u126 126),Z1415,Z1415⟩,⟨(R u60 Z2245 60),(R (R Z6787 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7694,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z991,Z4778,Z991,Z991⟩,⟨(R u88 Z1637 88),Z5521,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2525 49),(R Z7009 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z287,Z3760,Z287,Z287⟩,⟨(R Z1170 u24 24),Z5074,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1844,(R Z5710 u106 106),Z1844,Z1844⟩,⟨Z2734,(R (R Z7404 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z480 u12 12),Z4174,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1342,(R Z5201 u106 106),Z1342,Z1342⟩,⟨(R Z2051 u39 39),(R (R Z6323 u16 16) u80 80),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u113 Z2927 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z696,(R (R Z4464 u62 62) u126 126),Z696,Z696⟩,⟨Z1450,Z5341,Z1450,Z1450⟩,⟨(R u45 Z2302 45),Z6812,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,(R Z7732 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z160,Z3614,Z160,Z160⟩,⟨(R u88 Z1020 88),Z4814,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1733,(R (R Z5557 u62 62) u126 126),Z1733,Z1733⟩,⟨(R u113 Z2557 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z308,Z3811,Z308,Z308⟩,⟨(R u88 Z1229 88),Z5104,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1870 u104 104),Z5757,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2773,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z532,Z4254,Z532,Z532⟩,⟨Z1358,Z5225,Z1358,Z1358⟩,⟨Z2152,Z6359,Z2152,Z2152⟩,⟨(R u60 Z3003 60),Z7524,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4582 u62 62) u126 126),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1484 93),Z5376,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),(R Z6848 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3392,(R Z7753 u64 64),Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38351 ok38351)
