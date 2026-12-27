import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s23355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297596391964716) (lf 57349) (lf 57349)) (node (lf 90673421238059478307651620) (lf 8855446067257749012544) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16309199059) (lf 1044925280483147812) (lf 16309199059) (lf 16309199059)) (lf 140753663541480)) (node (node (lf 1155085) (lf 783720902826508332) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1098963530625744908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 1108013059601662032) (lf 1728715) (lf 1728715)) (lf 141304358904001)) (node (node (lf 12147925139) (lf 98966515908636) (lf 12147925139) (lf 12147925139)) (node (lf 4094009373) (lf 135250333057072) (lf 4094009373) (lf 4094009373)) (lf 1892515) (lf 3391803)) (node (node (lf 8191210140077751713934) (lf 95669054717996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466154191170060422) (lf 972886377069330440) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449976939) (lf 3416479))) (node (node (node (lf 1597579) (lf 1008911880586788928) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 117661435084876) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269854716052) (lf 972868784883105830) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 16443547829)) (node (node (lf 95118293049477) (lf 12080775220) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091751) (lf 85222083657748) (lf 105015777091751) (lf 105015777091751)) (lf 14832803997) (lf 3227913)) (node (node (lf 10256777031044682629126) (lf 117658213859356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228309039) (lf 118757658394704) (lf 4228309039) (lf 4228309039)) (lf 827429) (lf 3162439)) (node (node (lf 10773348927598900822020) (lf 7084360467899201519662) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333810761) (lf 1071984262045827080) (lf 57730333810761) (lf 57730333810761)) (lf 15906676941) (lf 112163273441356))) (node (node (node (lf 90169886736517) (lf 15033983072) (lf 90169886736517) (lf 90169886736517)) (node (lf 62126769446959) (lf 85221547401228) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804653068487) (lf 127550328799280) (lf 135804653068487) (lf 135804653068487)) (lf 17248985277)) (node (node (lf 96216999387275) (lf 1080976070419546188) (lf 96216999387275) (lf 96216999387275)) (node (lf 1405158271937331252) (lf 747687708499165220) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 14967038111) (lf 3490079)) (node (node (lf 14563860629) (lf 7379517371482252951582) (lf 14563860629) (lf 14563860629)) (node (lf 1581121) (lf 1099008061853302892) (lf 1581121) (lf 1581121)) (lf 7986798631) (lf 3318163)) (node (node (lf 88859811120685952352403462) (lf 139649654702126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315529805) (lf 738668407435853838) (lf 7315529805) (lf 7315529805)) (lf 17114734831) (lf 963877533110681628))) (node (node (node (lf 13355901063) (lf 864777999537930270) (lf 13355901063) (lf 13355901063)) (node (lf 31339638579221) (lf 134150821412872) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272279) (lf 972886377069412422) (lf 15101272279) (lf 15101272279)) (lf 141304358887647)) (node (node (lf 9731948684) (lf 918826693429919772) (lf 9731948684) (lf 9731948684)) (node (lf 1564861) (lf 91269867634726) (lf 1564861) (lf 1564861)) (lf 140752589668568) (lf 3359023)) (node (node (lf 1946329101) (lf 918833291304992820) (lf 1946329101) (lf 1946329101)) (node (lf 5704884297) (lf 1044917583901540360) (lf 5704884297) (lf 5704884297)) (lf 1621353597059760200) (lf 3162479)) (node (node (lf 127555698237606) (lf 112162400469046) (lf 127555698237606) (lf 127555698237606)) (node (lf 130856783528134) (lf 738672807629848598) (lf 130856783528134) (lf 130856783528134)) (lf 70926084202545) (lf 1080971123556745246)))) (node (node (node (node (lf 155659) (lf 918841537910636588) (lf 155659) (lf 155659)) (node (lf 846771849111306380) (lf 139650862661696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8929188018558074372242) (lf 828752496758816804) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577896691)) (node (node (lf 9887797121270128132100) (lf 954857688666898476) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1499191) (lf 738675560569667598) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 1153051255569743952) (lf 6510321749) (lf 6510321749)) (lf 141303419248833)) (node (node (lf 12147990677) (lf 7896071240443822080028) (lf 12147990677) (lf 12147990677)) (node (lf 1581245) (lf 972878684984377400) (lf 1581245) (lf 1581245)) (lf 1990851) (lf 3522875)) (node (node (lf 6510092317) (lf 100067101294636) (lf 6510092317) (lf 6510092317)) (node (lf 7047028807) (lf 1107994367903711240) (lf 7047028807) (lf 7047028807)) (lf 16040943787) (lf 3441023))) (node (node (node (lf 872488965) (lf 12886237248) (lf 872488965) (lf 872488965)) (node (lf 131403384971431) (lf 139651667968076) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254295) (lf 9002983976757023670310) (lf 65426915254295) (lf 65426915254295)) (lf 65428660084791)) (node (node (lf 7526974222789667537028) (lf 12214992950) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135801968418983) (lf 1044920335634071572) (lf 135801968418983) (lf 135801968418983)) (lf 1826911) (lf 3195149)) (node (node (lf 12282159251) (lf 9372026939125384740892) (lf 12282159251) (lf 12282159251)) (node (lf 8523341855) (lf 134150821412944) (lf 8523341855) (lf 8523341855)) (lf 16443613413) (lf 3490125)) (node (node (lf 125906229469349) (lf 8855256906177794457646) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107668906183) (lf 738667307924226060) (lf 128107668906183) (lf 128107668906183)) (lf 1957999) (lf 1335440))) (node (node (node (lf 2617319431) (lf 92369446895644) (lf 2617319431) (lf 2617319431)) (node (lf 1369155863667154990) (lf 85222083428360) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 9076770979996205891734) (lf 1044953867785797680) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140753864851676)) (node (node (lf 9731956871) (lf 1144030863249358932) (lf 9731956871) (lf 9731956871)) (node (lf 106115288719541) (lf 90165322481691) (lf 106115288719541) (lf 106115288719541)) (lf 1843297) (lf 3227941)) (node (node (lf 14496743572) (lf 109961766567966) (lf 14496743572) (lf 14496743572)) (node (lf 96718788228421268288241712) (lf 1099009161364930670) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16577798375) (lf 3514795)) (node (node (lf 6715398561535624495238) (lf 109963242962996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939109294114947084) (lf 1062927584633421838) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140203773485231) (lf 10940022812))) (node (node (node (lf 1188989884648439812) (lf 1080950781652107294) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64325255864341) (lf 698139315498287116) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272265) (lf 1098987168514834502) (lf 15101272265) (lf 15101272265)) (lf 1153061708849987774)) (node (node (lf 1204243) (lf 7895981168451274506268) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 1071947981182058534) (lf 1564851) (lf 1564851)) (lf 942181) (lf 3244337)) (node (node (lf 846763051944411276) (lf 12886278208) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1459221260487163908) (lf 90165322481672) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 128108608430249) (lf 3342703)) (node (node (lf 11745468587) (lf 123157516910646) (lf 11745468587) (lf 11745468587)) (node (lf 130856783495310) (lf 972859988790083606) (lf 130856783495310) (lf 130856783495310)) (lf 70926084186161) (lf 94569275613228)))) (node (node (node (node (lf 1204357) (lf 900827139535339566) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 116561655005256) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327403610133) (lf 1062939679261327396) (lf 64327403610133) (lf 64327403610133)) (lf 16577880243)) (node (node (lf 95118293049483) (lf 864786795630952494) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508503) (lf 85221681266702) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241820701) (lf 9076861061328427384936) (lf 6241820701) (lf 6241820701)) (lf 3195139)) (node (node (lf 14295670933) (lf 109961632350236) (lf 14295670933) (lf 14295670933)) (node (lf 12684992669) (lf 1153022670079524920) (lf 12684992669) (lf 12684992669)) (lf 7315726437) (lf 3522881)) (node (node (lf 319523) (lf 109962706092076) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 130849266335752) (lf 44535120453641) (lf 44535120453641)) (lf 62129722712109) (lf 107212853870620))) (node (node (node (lf 2483134469) (lf 13423108168) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 131955623329876) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038389123694614) (lf 101160438923312) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1144050111280365782)) (node (node (lf 7527046286980976582788) (lf 1080969473349779520) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7010591510958326464662) (lf 747682760361295894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8523604055) (lf 3277077)) (node (node (lf 14429708439) (lf 1080956280149770270) (lf 14429708439) (lf 14429708439)) (node (lf 17114341567) (lf 1062968269717995608) (lf 17114341567) (lf 17114341567)) (lf 7449944167) (lf 3424599)) (node (node (lf 8412490009117514285188) (lf 109962840309806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15571026121) (lf 828739302619283468) (lf 15571026121) (lf 15571026121)) (lf 110621361578709332567834670) (lf 92369916755996))) (node (node (node (lf 4764852231) (lf 918820095554846748) (lf 4764852231) (lf 4764852231)) (node (lf 12282405043) (lf 10402267144) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 1071986461069115440) (lf 53332287348821) (lf 53332287348821)) (lf 134156258083004)) (node (node (lf 10671480971) (lf 15033565280) (lf 10671480971) (lf 10671480971)) (node (lf 12416639145) (lf 1044925283906158628) (lf 12416639145) (lf 12416639145)) (lf 8657838161) (lf 3162407)) (node (node (lf 1269787) (lf 9371909846634584522782) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151800) (lf 76971182751752) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911047) (lf 3342691)) (node (node (lf 8486322024707295297670) (lf 123157382692916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464460) (lf 738671708118220820) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 17114718383) (lf 878296495940796446))) (node (node (node (lf 145140366778372) (lf 95668787085358) (lf 145140366778372) (lf 145140366778372)) (node (lf 134702322573461) (lf 85221546786828) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608356753915930) (lf 1044953867785797712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 70927023743073)) (node (node (lf 14161191059) (lf 7527055294175667142684) (lf 14161191059) (lf 14161191059)) (node (lf 1466523) (lf 101165472088112) (lf 1466523) (lf 1466523)) (lf 1892581) (lf 3424565)) (node (node (lf 1302559) (lf 954875282463555660) (lf 1302559) (lf 1302559)) (node (lf 1468229558448218118) (lf 108856349163528) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 132506789159081) (lf 3162487)) (node (node (lf 1417261) (lf 109964048269376) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1098960780235767830) (lf 62128917192781) (lf 62128917192781)) (lf 70926083956785) (lf 109964250382408)))) (node (node (node (node (lf 1204359) (lf 900827139937992756) (lf 1204359) (lf 1204359)) (node (lf 34637904994319) (lf 139651399532616) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098999269854716114) (lf 1153011673150914596) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1675403390463279156)) (node (node (lf 112709673787525) (lf 11678122030) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424633159703) (lf 1098963530759962638) (lf 65424633159703) (lf 65424633159703)) (lf 1843421) (lf 3449251)) (node (node (lf 30238650327059) (lf 9371864809538799108124) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362592311) (lf 1071965573368102982) (lf 4362592311) (lf 4362592311)) (lf 893029) (lf 3227973)) (node (node (lf 1466531) (lf 117659287601196) (lf 1466531) (lf 1466531)) (node (lf 5436416009) (lf 1044953867785797640) (lf 5436416009) (lf 5436416009)) (lf 16175177957) (lf 105564056191040))) (node (node (node (lf 303109) (lf 1080976073842098252) (lf 303109) (lf 303109)) (node (lf 1071961176664260750) (lf 139652339056726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804653084887) (lf 1098979471933243440) (lf 135804653084887) (lf 135804653084887)) (lf 1144050110474928310)) (node (node (lf 1215988393071165446) (lf 1080973871396290632) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9076653869361651826838) (lf 1044920335768289302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17114603743) (lf 3375389)) (node (node (lf 100615985488007) (lf 94568603549726) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819226783) (lf 1071984265065775208) (lf 12819226783) (lf 12819226783)) (lf 7986864231) (lf 3391835)) (node (node (lf 10846928735012479320070) (lf 116559910174766) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663115) (lf 1098955282677628940) (lf 1663115) (lf 1663115)) (lf 140203907735787) (lf 864780749122306076))) (node (node (node (lf 10134610055) (lf 1144000076923781148) (lf 10134610055) (lf 10134610055)) (node (lf 16308953267) (lf 118757658394632) (lf 16308953267) (lf 16308953267)) (node (lf 1549291054346977352) (lf 891813886658396216) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 115457138711704186634616894)) (node (node (lf 11745353871) (lf 6346391615862070296604) (lf 11745353871) (lf 11745353871)) (node (lf 12953526441) (lf 1107975678689460260) (lf 12953526441) (lf 12953526441)) (lf 1153045214564942040) (lf 3375405)) (node (node (lf 1302683) (lf 918828893258481708) (lf 1302683) (lf 1302683)) (node (lf 140750441906360) (lf 81369229328392) (lf 140750441906360) (lf 140750441906360)) (lf 15503777959) (lf 3260777)) (node (node (lf 128105521160357) (lf 105565330604086) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040681615) (lf 1062930883168305172) (lf 16040681615) (lf 16040681615)) (lf 62129856946257) (lf 900827138461597726))) (node (node (node (lf 11476770955) (lf 112161461502028) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 972862741059141644) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810587) (lf 1108004263508508752) (lf 1810587) (lf 1810587)) (lf 17249067249)) (node (node (lf 46731190509587) (lf 6715425576528734748700) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362575917) (lf 127553751547952) (lf 4362575917) (lf 4362575917)) (lf 1876131) (lf 3211577)) (node (node (lf 855771350710796430) (lf 15033761888) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13490512007) (lf 130849266073608) (lf 13490512007) (lf 13490512007)) (lf 1049465172316979368) (lf 3342711)) (node (node (lf 59926672416805) (lf 8265096213702441074752) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513271053890756680) (lf 747687703466000420) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 141303419363561) (lf 131952670957680))))) (node (node (node (node (node (lf 155653) (lf 878307491996762156) (lf 155653) (lf 155653)) (node (lf 90673421238059478307651596) (lf 123158187999296) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916691) (lf 1071946878650023972) (lf 14295916691) (lf 14295916691)) (lf 140753663525096)) (node (node (lf 24740957888523) (lf 864785696119324716) (lf 24740957888523) (lf 24740957888523)) (node (lf 9002839869819446395028) (lf 1107970729880502284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728667) (lf 1071986461069115472) (lf 1728667) (lf 1728667)) (lf 17248952545)) (node (node (lf 14295408787) (lf 9371756723147742019612) (lf 14295408787) (lf 14295408787)) (node (lf 12953559221) (lf 140747891277872) (lf 12953559221) (lf 12953559221)) (lf 1990891) (lf 3440955)) (node (node (lf 4362330141) (lf 7084360466799689891884) (lf 4362330141) (lf 4362330141)) (node (lf 1646665) (lf 1044943972181000200) (lf 1646665) (lf 1646665)) (lf 109412288176133265261412394) (lf 3359103))) (node (node (node (lf 1597587) (lf 1008913531800387648) (lf 1597587) (lf 1597587)) (node (lf 91276186993368266130636814) (lf 8855446073854818779212) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1761367) (lf 891803991053746214) (lf 1761367) (lf 1761367)) (lf 16443416757)) (node (node (lf 112710479093893) (lf 864791193677463606) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 891797948303196180) (lf 101717107859607) (lf 101717107859607)) (lf 1810637) (lf 3260681)) (node (node (lf 10256777044238822162438) (lf 8855446047466539712540) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341879) (lf 127553751547984) (lf 8523341879) (lf 8523341879)) (lf 15906709733) (lf 3227975)) (node (node (lf 99517413531813) (lf 98967723868206) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852041) (lf 1108013059601661960) (lf 48933703852041) (lf 48933703852041)) (lf 15906676909) (lf 116561319952468))) (node (node (node (lf 1105927) (lf 17046683683) (lf 1105927) (lf 1105927)) (node (lf 62126769446957) (lf 10402881584) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804116066455) (lf 129749620490288) (lf 135804116066455) (lf 135804116066455)) (lf 17248919773)) (node (node (lf 9731956875) (lf 13691387980) (lf 9731956875) (lf 9731956875)) (node (lf 171527639580724) (lf 90170355744804) (lf 171527639580724) (lf 171527639580724)) (lf 2089183) (lf 3244321)) (node (node (lf 14564139159) (lf 100066161770526) (lf 14564139159) (lf 14564139159)) (node (lf 4362543153) (lf 1108015258624950299) (lf 4362543153) (lf 4362543153)) (lf 6912794663) (lf 3375457)) (node (node (lf 100617059377319) (lf 100067638165556) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436448781) (lf 738668409583337486) (lf 5436448781) (lf 5436448781)) (lf 140203907735727) (lf 1008895937198424092))) (node (node (node (lf 13356032135) (lf 900806796556959774) (lf 13356032135) (lf 13356032135)) (node (lf 29140480991253) (lf 135250333057032) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384969) (lf 1044943972181082182) (lf 14564384969) (lf 14564384969)) (lf 141304358887615)) (node (node (lf 9731948684) (lf 1008898685977493532) (lf 9731948684) (lf 9731948684)) (node (lf 1548467) (lf 972868789379727398) (lf 1548467) (lf 1548467)) (lf 140752589652184) (lf 3457327)) (node (node (lf 85837127663780156267462668) (lf 12215189558) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5167980549) (lf 1062931982679457800) (lf 5167980549) (lf 5167980549)) (lf 1621357445551800392) (lf 3244399)) (node (node (lf 127555698237604) (lf 116560447045686) (lf 127555698237604) (lf 127555698237604)) (node (lf 122059348295822) (lf 7305658333195195957270) (lf 122059348295822) (lf 122059348295822)) (lf 62129856716849) (lf 10940039198)))) (node (node (node (node (lf 9518673074317735018500) (lf 13087637548) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1062952877763674276) (lf 8855355999663247949896) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1744981) (lf 891802891542118436) (lf 1744981) (lf 1744981)) (lf 16443662547)) (node (node (lf 86321394720907) (lf 1080958478233501740) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339772796967) (lf 747682759824424974) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321741) (lf 9076861052532334362712) (lf 6510321741) (lf 6510321741)) (lf 1157564758318907584)) (node (node (lf 14295474325) (lf 8855301932278463594524) (lf 14295474325) (lf 14295474325)) (node (lf 12685058221) (lf 1044936279022436408) (lf 12685058221) (lf 12685058221)) (lf 1990819) (lf 3350935)) (node (node (lf 158333969612828) (lf 8265006130714777223212) (lf 158333969612828) (lf 158333969612828)) (node (lf 4899528713) (lf 118753162035208) (lf 4899528713) (lf 4899528713)) (lf 1071986469458493610) (lf 3473791))) (node (node (node (lf 1409359877) (lf 13087801408) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971407) (lf 8265105231896812109908) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426780905495) (lf 9445705834526858215462) (lf 65426780905495) (lf 65426780905495)) (lf 69826975031351)) (node (node (lf 7527046280383705464964) (lf 900825488254632000) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642742935) (lf 1062934734143586324) (lf 105015642742935) (lf 105015642742935)) (lf 6510338135) (lf 3162383)) (node (node (lf 14429642899) (lf 139648446742556) (lf 14429642899) (lf 14429642899)) (node (lf 12953575607) (lf 135250333057104) (lf 12953575607) (lf 12953575607)) (lf 15906676901) (lf 3178833)) (node (node (lf 99517413499013) (lf 100067235512366) (lf 99517413499013) (lf 99517413499013)) (node (lf 14497161414) (lf 738667310071709708) (lf 14497161414) (lf 14497161414)) (lf 62129856929839) (lf 1597584))) (node (node (node (lf 4764803079) (lf 774704907478728732) (lf 4764803079) (lf 4764803079)) (node (lf 1369155863667154988) (lf 85222217662472) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 9076798002144061472918) (lf 1108004263508508720) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140753864851644)) (node (node (lf 96217938927759) (lf 1080981567977685078) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639157) (lf 90170356006948) (lf 12416639157) (lf 12416639157)) (lf 70925010280529) (lf 3260709)) (node (node (lf 118759605059732) (lf 112160789856286) (lf 118759605059732) (lf 118759605059732)) (node (lf 141300197744825) (lf 1108016360619688046) (lf 141300197744825) (lf 141300197744825)) (lf 15638257863) (lf 3162467)) (node (node (lf 8486322024707362447522) (lf 112162266251316) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129757137707210) (lf 1152999578523009038) (lf 129757137707210) (lf 129757137707210)) (lf 16040943791) (lf 13087506460))) (node (node (node (lf 1188989884648439812) (lf 10604380190) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64324987297813) (lf 698140415009931276) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008925627905638600) (lf 1107994367903793222) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 1153061708313116862)) (node (node (lf 1543675923) (lf 8264916049926136627228) (lf 1543675923) (lf 1543675923)) (node (lf 1564843) (lf 1098969578946330662) (lf 1564843) (lf 1564843)) (lf 827427) (lf 3309873)) (node (node (lf 990878240020267148) (lf 918844286421270600) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1459221260487196676) (lf 891803990382395400) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 132506789388489) (lf 3375473)) (node (node (lf 11611234443) (lf 9371954895824997842998) (lf 11611234443) (lf 11611234443)) (node (lf 1071978770662473870) (lf 828744800177422358) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 62129722499121) (lf 95668787241006)))) (node (node (node (node (lf 1335429) (lf 918841538044854318) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (node (lf 6241820693) (lf 1071946878650286116) (lf 6241820693) (lf 6241820693)) (lf 16309182643)) (node (node (lf 112710479093899) (lf 918829991159496750) (lf 112710479093899) (lf 112710479093899)) (node (lf 30239992635415) (lf 1044920335231418382) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241755165) (lf 9076870070726705397868) (lf 6241755165) (lf 6241755165)) (lf 3219847)) (node (node (lf 117110136283269) (lf 7896125283639350624284) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548461) (lf 108862053679174) (lf 1548461) (lf 1548461)) (lf 7852597349) (lf 3547567)) (node (node (lf 1351843) (lf 8855355984270085161004) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 134148203872264) (lf 57729259986953) (lf 57729259986953)) (lf 62129722466349) (lf 107212988088350))) (node (node (node (lf 106501) (lf 13423370312) (lf 106501) (lf 106501)) (node (lf 855780147877691534) (lf 139652204838996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748167) (lf 1044936275599491120) (lf 119311441748167) (lf 119311441748167)) (lf 1144050111280365750)) (node (node (lf 1171471) (lf 12886081600) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 85222217875478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376054815) (lf 3162391)) (node (node (lf 12282159239) (lf 11275583518) (lf 12282159239) (lf 12282159239)) (node (lf 12819292335) (lf 1071975468972752984) (lf 12819292335) (lf 12819292335)) (lf 7986815079) (lf 3490135)) (node (node (lf 8412526037914533249156) (lf 8855355985369596788782) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 891789697402585100) (lf 1663051) (lf 1663051)) (lf 13503521126143666995246) (lf 878296495806578716))) (node (node (node (lf 2617434119) (lf 954848892573876252) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 101165472088072) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 1108015258624950320) (lf 48934106603593) (lf 48934106603593)) (lf 2089087)) (node (node (lf 11745222795) (lf 16107307120) (lf 11745222795) (lf 11745222795)) (node (lf 106115288703145) (lf 1062939682415673380) (lf 106115288703145) (lf 106115288703145)) (lf 106390194929471084095537232) (lf 3227943)) (node (node (lf 237595) (lf 123155906297886) (lf 237595) (lf 237595)) (node (lf 1153027620231151800) (lf 78070694395912) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911015) (lf 3539303)) (node (node (lf 101716168335525) (lf 131953475846196) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062970472097464460) (lf 81369229557780) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9372026984762366017710) (lf 878297595452440606))) (node (node (node (lf 1006739467) (lf 98967321968692) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447573) (lf 828747552983023628) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827037) (lf 1062968266563715152) (lf 1827037) (lf 1827037)) (lf 70927023743041)) (node (node (lf 14161207443) (lf 7895990175650529263644) (lf 14161207443) (lf 14161207443)) (node (lf 1400987) (lf 108862053597232) (lf 1400987) (lf 1400987)) (lf 1925349) (lf 3473717)) (node (node (lf 2080563215) (lf 1080976072030158924) (lf 2080563215) (lf 2080563215)) (node (lf 12027736550504451858438) (lf 5369102344) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1080992019110461640) (lf 3211639)) (node (node (lf 26941055131685) (lf 8855355995265201438784) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 9445705825730765193238) (lf 62128917192777) (lf 62128917192777)) (lf 111225898279995991998988336) (lf 112161461657676)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (node (lf 61026184060943) (lf 7896161338824648720460) (lf 61026184060943) (lf 61026184060943)) (node (lf 990910679573217428) (lf 9445705833427346587684) (lf 990910679573217428) (lf 990910679573217428)) (lf 16443662549)) (node (node (lf 95118293082253) (lf 819754097892048948) (lf 95118293082253) (lf 95118293082253)) (node (lf 93696104730989123407855638) (lf 1107970730014720014) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101304989) (lf 3547567)) (node (node (lf 47832446984211) (lf 116558702215196) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362592303) (lf 1098987171132375110) (lf 4362592303) (lf 4362592303)) (lf 7315693605) (lf 3260741)) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 1062968266563715080) (lf 7047159881) (lf 7047159881)) (lf 16175177933) (lf 107215269789760))) (node (node (node (lf 10000375941) (lf 1144026466477916236) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 131956428636256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415303) (lf 108857020432432) (lf 135804250415303) (lf 135804250415303)) (lf 1040507)) (node (node (lf 1215997189164187654) (lf 13422952520) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9076653868811560468630) (lf 1062934734277804054) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101321375) (lf 3391773)) (node (node (lf 118209782210711) (lf 6715398556030482104350) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325167) (lf 1099005862830047336) (lf 17114325167) (lf 17114325167)) (lf 7449927751) (lf 3440987)) (node (node (lf 10847144912193109418018) (lf 117659421818926) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1679437) (lf 1107962482066587660) (lf 1679437) (lf 1679437)) (lf 16175194347) (lf 878307490923020316))) (node (node (node (lf 11208351879) (lf 92369581113374) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 127553751547912) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549291054346960968) (lf 1062950674377605176) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 115457138711704186097745982)) (node (node (lf 6420178585566483398790) (lf 7822131141761518780444) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 499763) (lf 1153011674963247140) (lf 499763) (lf 499763)) (lf 123709958095064) (lf 3391789)) (node (node (lf 1269907) (lf 11544100908) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 747680004065902600) (lf 1630403) (lf 1630403)) (lf 1908841) (lf 3309929)) (node (node (lf 101166412513444) (lf 9371810780636921724982) (lf 101166412513444) (lf 101166412513444)) (node (lf 14966907023) (lf 1098959680724140052) (lf 14966907023) (lf 14966907023)) (lf 62129856946225) (lf 918841536971112478))) (node (node (node (lf 13624254603) (lf 116559508013140) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 1044920335097200652) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 1153040260453302352) (lf 1827027) (lf 1827027)) (lf 17249067233)) (node (node (lf 46732801187861) (lf 7527082315773431414812) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575901) (lf 129752774836272) (lf 4362575901) (lf 4362575901)) (lf 1925351) (lf 3277113)) (node (node (lf 999886538786652302) (lf 1144037461929738336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 118210990497927) (lf 891813885987192840) (lf 118210990497927) (lf 118210990497927)) (lf 1080992019110232232) (lf 3449251)) (node (node (lf 59926672416781) (lf 116561118134336) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396716473473078755400) (lf 891802890870849572) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 141303419347177) (lf 1376419))))) (node (node (node (node (node (lf 90119) (lf 900827139401121836) (lf 90119) (lf 90119)) (node (lf 130303739125901) (lf 9371954901322555981888) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309215443) (lf 1098968476816900132) (lf 16309215443) (lf 16309215443)) (lf 1990771)) (node (node (lf 42333143932939) (lf 900814493138354220) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002857884217955877012) (lf 1153006726154289164) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 1099008059235991632) (lf 1663131) (lf 1663131)) (lf 17248952513)) (node (node (lf 117110136283283) (lf 7527091322972686172188) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559213) (lf 891813891691561016) (lf 12953559213) (lf 12953559213)) (lf 1925315) (lf 3473723)) (node (node (lf 6509813789) (lf 98967589650476) (lf 6509813789) (lf 6509813789)) (node (lf 5436416071) (lf 1062958370958917640) (lf 5436416071) (lf 5436416071)) (lf 16040960235) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 1080971125838446656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 123158993305676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 65426915254343) (lf 972868784883367974) (lf 65426915254343) (lf 65426915254343)) (lf 1103514964915290292)) (node (node (lf 112711552966797) (lf 918834389206007862) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669479) (lf 85222083919892) (lf 135802102669479) (lf 135802102669479)) (lf 14832738461) (lf 3293449)) (node (node (lf 10256777044239291965446) (lf 123155772080156) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228243487) (lf 129752774836304) (lf 4228243487) (lf 4228243487)) (lf 16443580645) (lf 3293511)) (node (node (lf 95119098552453) (lf 7084369475098456277038) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 1108015258624950280) (lf 57729796874249) (lf 57729796874249)) (lf 15906480301) (lf 117660831580246))) (node (node (node (lf 1006706695) (lf 17047249022) (lf 1006706695) (lf 1006706695)) (node (lf 1369129474381430828) (lf 85221546491912) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8191327264458147414166) (lf 130849266335792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16443613405)) (node (node (lf 87420906365063) (lf 1080980468466057300) (lf 87420906365063) (lf 87420906365063)) (node (lf 171528109367350) (lf 828752501791981604) (lf 171528109367350) (lf 171528109367350)) (lf 1826975) (lf 3178789)) (node (node (lf 14564139157) (lf 8855301933377975222302) (lf 14564139157) (lf 14564139157)) (node (lf 70922862534705) (lf 1108015261108060268) (lf 70922862534705) (lf 70922862534705)) (lf 108203214782563847118569510) (lf 3408225)) (node (node (lf 100616656707719) (lf 105565196386356) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162573) (lf 828740402130911246) (lf 59928820162573) (lf 59928820162573)) (lf 16175194287) (lf 1008913529384468508))) (node (node (node (lf 891803995751956615) (lf 918821195066474526) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 31339638464533) (lf 140747891277832) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272277) (lf 1062958370958999622) (lf 15101272277) (lf 15101272277)) (lf 1153061708850118878)) (node (node (lf 1187982) (lf 11275567132) (lf 1187982) (lf 1187982)) (node (lf 1548459) (lf 1044926383417786406) (lf 1548459) (lf 1548459)) (lf 843877) (lf 3178801)) (node (node (lf 103914386137229) (lf 918839888374759488) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459212463857270788) (lf 90163174998024) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 1621357445551784008) (lf 3285391)) (node (node (lf 1400875) (lf 8265105215404137693238) (lf 1400875) (lf 1400875)) (node (lf 130855441318030) (lf 747680006884605974) (lf 130855441318030) (lf 130855441318030)) (lf 62129722695761) (lf 13087522846)))) (node (node (node (node (lf 1106053) (lf 878301994572759086) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 112163608428616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7852466261) (lf 972867685371740196) (lf 7852466261) (lf 7852466261)) (lf 16443662515)) (node (node (lf 95117487743115) (lf 11543904300) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772698647) (lf 85221681004558) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321693) (lf 9445840970003470270552) (lf 6510321693) (lf 6510321693)) (lf 3162371)) (node (node (lf 12147925125) (lf 105563585773596) (lf 12147925125) (lf 12147925125)) (node (lf 12685058205) (lf 1062950677531951160) (lf 12685058205) (lf 12685058205)) (lf 8929278100447367282850) (lf 3375425)) (node (node (lf 158336117375004) (lf 105564659515436) (lf 158336117375004) (lf 158336117375004)) (node (lf 48933703852103) (lf 127550328799240) (lf 48933703852103) (lf 48933703852103)) (lf 1941613) (lf 3506559))) (node (node (node (lf 2483101701) (lf 918844280247222307) (lf 2483101701) (lf 2483101701)) (node (lf 105015105872015) (lf 8855446078252865290324) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151174) (lf 8707908129171172032550) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13798732086116386390102)) (node (node (lf 7527046286980976582794) (lf 918839886764146752) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135802505322663) (lf 1071941933398343700) (lf 135802505322663) (lf 135802505322663)) (lf 8523620447) (lf 3244303)) (node (node (lf 10671546503) (lf 918826693564137502) (lf 10671546503) (lf 10671546503)) (node (lf 12953575599) (lf 140747891277904) (lf 12953575599) (lf 12953575599)) (lf 16443547813) (lf 3211601)) (node (node (lf 125906229502117) (lf 105564793733166) (lf 125906229502117) (lf 125906229502117)) (node (lf 15570903238) (lf 76971183046668) (lf 15570903238) (lf 15570903238)) (lf 69826572574767) (lf 139651064135806))) (node (node (node (lf 1543626759) (lf 864776900026302492) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 90170355646472) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1062977062656868400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140753864720572)) (node (node (lf 10671497359) (lf 14362476630) (lf 10671497359) (lf 10671497359)) (node (lf 106115288719529) (lf 90168208523300) (lf 106115288719529) (lf 106115288719529)) (lf 6510288977) (lf 3309861)) (node (node (lf 14497022102) (lf 116558836432926) (lf 14497022102) (lf 14497022102)) (node (lf 141300197728441) (lf 1153052356893474926) (lf 141300197728441) (lf 141300197728441)) (lf 15638257831) (lf 3195235)) (node (node (lf 8486285992611741450374) (lf 116560312827956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120960038027404) (lf 9076861011850404134926) (lf 120960038027404) (lf 120960038027404)) (lf 17114718439) (lf 1144021518205829148))) (node (node (node (lf 1188989884648439812) (lf 1144001176435408926) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93091568025198314593337364) (lf 738675560435449868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778315) (lf 8560262136579375169606) (lf 778315) (lf 778315)) (lf 1148553160883421374)) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (node (lf 1564827) (lf 1107976778201088038) (lf 1564827) (lf 1564827)) (lf 843811) (lf 3375413)) (node (node (lf 990895282651873428) (lf 963880282695057480) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 91264834125832) (lf 1630279) (lf 1630279)) (lf 132506789388457) (lf 3482023)) (node (node (lf 11745452171) (lf 131953610063926) (lf 11745452171) (lf 11745452171)) (node (lf 53331750395977) (lf 891795194960723990) (lf 53331750395977) (lf 53331750395977)) (lf 70926084153393) (lf 105564391891008)))) (node (node (node (node (lf 1597573) (lf 1080971124630487086) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 123158724870216) (lf 26941189316623) (lf 26941189316623)) (node (lf 7852433429) (lf 1098968476817162276) (lf 7852433429) (lf 7852433429)) (lf 1108019665060905138)) (node (node (lf 86321394720901) (lf 954858788178526254) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633258023) (lf 1062934733740933134) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101305045) (lf 9076897092324469669996) (lf 15101305045) (lf 15101305045)) (lf 3285391)) (node (node (lf 7822230220957683957892) (lf 8855355975473992138780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548445) (lf 1044943975603830854) (lf 1548445) (lf 1548445)) (lf 860261) (lf 3178821)) (node (node (lf 1368227) (lf 112161729380396) (lf 1368227) (lf 1368227)) (node (lf 5973352521) (lf 135247849717768) (lf 5973352521) (lf 5973352521)) (lf 16175177963) (lf 11275624592))) (node (node (node (lf 2483200005) (lf 1144024269602144328) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260774) (lf 123159664394326) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748119) (lf 1062950674377408560) (lf 119311441748119) (lf 119311441748119)) (lf 1144050111280234678)) (node (node (lf 25840603750411) (lf 1144019868133081152) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076653869361651925142) (lf 891797948437413910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8523603999) (lf 3277079)) (node (node (lf 14429642887) (lf 7084324430306089467934) (lf 14429642887) (lf 14429642887)) (node (lf 12819292319) (lf 1153040262265569368) (lf 12819292319) (lf 12819292319)) (lf 7047274567) (lf 3277145)) (node (node (lf 8412526040113556504708) (lf 112161863598126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679563) (lf 972854491232206860) (lf 1679563) (lf 1679563)) (lf 13503584177088541540398) (lf 878297595318222876))) (node (node (node (lf 4764917767) (lf 1080949682140479516) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 108862053597192) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348809) (lf 1153052355081388080) (lf 53332287348809) (lf 53332287348809)) (lf 70927023792239)) (node (node (lf 10671480967) (lf 17046831230) (lf 10671480967) (lf 10671480967)) (node (lf 12953526453) (lf 1071946881670430756) (lf 12953526453) (lf 12953526453)) (lf 141302345490649) (lf 3309863)) (node (node (lf 253979) (lf 131951999451166) (lf 253979) (lf 253979)) (node (lf 140750441922748) (lf 1062927584632881160) (lf 140750441922748) (lf 140750441922748)) (lf 16577781959) (lf 3178857)) (node (node (lf 128104447402149) (lf 139650057355316) (lf 128104447402149) (lf 128104447402149)) (node (lf 129757137707148) (lf 828743700665794580) (lf 129757137707148) (lf 129757137707148)) (lf 1974385) (lf 864780749256523806))) (node (node (node (lf 5033287691) (lf 105564391735360) (lf 5033287691) (lf 5033287691)) (node (lf 101716973625493) (lf 891797947766325260) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 1071975465952673872) (lf 1810643) (lf 1810643)) (lf 70927023611969)) (node (node (lf 7748434236364146507923) (lf 8264925057125391384604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295240175770) (lf 10402529328) (lf 855787295240175770) (lf 855787295240175770)) (lf 1990885) (lf 3424567)) (node (node (lf 86441664369572064459407374) (lf 14228455508) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14430052551) (lf 118753161773064) (lf 14430052551) (lf 14430052551)) (lf 1080992019110461608) (lf 3228023)) (node (node (lf 33538393350181) (lf 112163071557696) (lf 33538393350181) (lf 33538393350181)) (node (lf 1513271052884082760) (lf 9076861016248450646038) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 132507192107241) (lf 112163273637964)))) (node (node (node (node (lf 1597575) (lf 900827140072210486) (lf 1597575) (lf 1597575)) (node (lf 25841409253391) (lf 116561923440716) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098997070630109332) (lf 9076861023945032040484) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16443662517)) (node (node (lf 112710479126669) (lf 864790094165835828) (lf 112710479126669) (lf 112710479126669)) (node (lf 93696104730988573316399126) (lf 738675560972320788) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14832804045) (lf 3178761)) (node (node (lf 47832447049751) (lf 8265105201110486532124) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592287) (lf 1107994370387132486) (lf 4362592287) (lf 4362592287)) (lf 958565) (lf 3293509)) (node (node (lf 55528894341157) (lf 131952938975276) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286921) (lf 1153040260453302280) (lf 5973286921) (lf 5973286921)) (lf 16175177901) (lf 109964250185800))) (node (node (node (lf 11074117765) (lf 1144031966183538774) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622125) (lf 139653010145376) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441649815) (lf 1044943972181000240) (lf 119311441649815) (lf 119311441649815)) (lf 17248985325)) (node (node (lf 1215997190170861574) (lf 954875280852942924) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1515577) (lf 1071941933532561430) (lf 1515577) (lf 1515577)) (lf 1827031) (lf 3473693)) (node (node (lf 7896026205551422750854) (lf 95668115193886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325151) (lf 1153049058358591592) (lf 17114325151) (lf 17114325151)) (lf 7449927719) (lf 3490139)) (node (node (lf 10847144907794593103878) (lf 123156980039726) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436448843) (lf 8707836057283482812428) (lf 5436448843) (lf 5436448843)) (lf 140203907735783) (lf 900827138327379996))) (node (node (node (lf 13355835527) (lf 774706006990356510) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 129752774836232) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 1098979471933440056) (lf 123709622509781) (lf 123709622509781)) (lf 115457101795695841518534718)) (node (node (lf 9731948684) (lf 8855148809891132719132) (lf 9731948684) (lf 9731948684)) (node (lf 417835) (lf 91269867372582) (lf 417835) (lf 417835)) (lf 1153045214564942040) (lf 3457325)) (node (node (lf 1269899) (lf 918829992770109486) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 891795194289242120) (lf 1663171) (lf 1663171)) (lf 13282160193960349040712) (lf 3342697)) (node (node (lf 127554691580068) (lf 109963377180726) (lf 127554691580068) (lf 127554691580068)) (node (lf 16040648847) (lf 9076861015148939018260) (lf 16040648847) (lf 16040648847)) (lf 62129856913489) (lf 1008895937332641822))) (node (node (node (lf 11476787339) (lf 131952670802032) (lf 11476787339) (lf 11476787339)) (node (lf 6936804533563976614036) (lf 1062934733606715404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 1062977062656868432) (lf 1827019) (lf 1827019)) (lf 17249067201)) (node (node (lf 10182981059645083369476) (lf 7822230220953321111580) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094074925) (lf 130852286480432) (lf 4094074925) (lf 4094074925)) (lf 1990887) (lf 3309881)) (node (node (lf 999903581552459926) (lf 17047027838) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503909063) (lf 101160438923272) (lf 15503909063) (lf 15503909063)) (lf 1080992018976014504) (lf 3187075)) (node (node (lf 59926403915789) (lf 117660629778496) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 90165322580004) (lf 5839167571) (lf 5839167571)) (lf 132507124990184) (lf 1597608))))) (node (node (node (node (node (lf 155655) (lf 918828892922937388) (lf 155655) (lf 155655)) (node (lf 130303739076749) (lf 131954281152576) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1107975676205858852) (lf 14430134419) (lf 14430134419)) (lf 7986913395)) (node (node (lf 42334217805837) (lf 918828891647868972) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 698140415144149006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999920077649821850) (lf 1108015258624950352) (lf 999920077649821850) (lf 999920077649821850)) (lf 17248821441)) (node (node (lf 10537312389) (lf 100066027552796) (lf 10537312389) (lf 10537312389)) (node (lf 12953559197) (lf 101165472284728) (lf 12953559197) (lf 12953559197)) (lf 1925283) (lf 3506491)) (node (node (lf 6510092319) (lf 8264961094718503436332) (lf 6510092319) (lf 6510092319)) (node (lf 5973286983) (lf 1098987168514752520) (lf 5973286983) (lf 5973286983)) (lf 15906726059) (lf 3408255))) (node (node (node (lf 1089541) (lf 12885426211) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 131955086458956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106488855) (lf 1071947978161913894) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 6346382602072256233604) (lf 954863186225037366) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100617327796375) (lf 972862741596012564) (lf 100617327796375) (lf 100617327796375)) (lf 1810589) (lf 3326217)) (node (node (lf 10671546515) (lf 131951865233436) (lf 10671546515) (lf 10671546515)) (node (lf 8523341871) (lf 130852286480464) (lf 8523341871) (lf 8523341871)) (lf 15638241445) (lf 3342663)) (node (node (lf 99517145063557) (lf 7527091332868290822190) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745161) (lf 1153051255569743880) (lf 57730333745161) (lf 57730333745161)) (lf 8855504637150434525356) (lf 131954482741360))) (node (node (node (lf 1543577607) (lf 711654512695427100) (lf 1543577607) (lf 1543577607)) (node (lf 1369155862660497452) (lf 85221680726024) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9076798002144061571222) (lf 134148203872304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16443613373)) (node (node (lf 96216999387271) (lf 14228258900) (lf 96216999387271) (lf 96216999387271)) (node (lf 171528109367348) (lf 891802896575283236) (lf 171528109367348) (lf 171528109367348)) (lf 17114587295) (lf 3195173)) (node (node (lf 12349259924) (lf 105563719991326) (lf 12349259924) (lf 12349259924)) (node (lf 8657575985) (lf 1108015258960576620) (lf 8657575985) (lf 8657575985)) (lf 16040927463) (lf 3490145)) (node (node (lf 100617059360903) (lf 7527172400960118521908) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315496973) (lf 972855590743834638) (lf 7315496973) (lf 7315496973)) (lf 17114718443) (lf 1080971123422527516))) (node (node (node (lf 145136138895364) (lf 954849992085504030) (lf 145136138895364) (lf 145136138895364)) (node (lf 64325255864357) (lf 698136016963354636) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564368585) (lf 1071965570347958342) (lf 14564368585) (lf 14564368585)) (lf 1153061708850118846)) (node (node (lf 1187980) (lf 7084324429206577840156) (lf 1187980) (lf 1187980)) (node (lf 1548443) (lf 1062940781927301158) (lf 1548443) (lf 1548443)) (lf 876645) (lf 3211569)) (node (node (lf 121506572181645) (lf 1008911880922333248) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459221259950292996) (lf 891802890870751240) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 132506789404873) (lf 3309935)) (node (node (lf 3154485291) (lf 117659958689846) (lf 3154485291) (lf 3154485291)) (node (lf 130856783528078) (lf 82468741185558) (lf 130856783528078) (lf 130856783528078)) (lf 62129722695729) (lf 1144021518340046878)))) (node (node (node (node (lf 1138821) (lf 900815593925050414) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674252) (lf 8855392028460266979400) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5973385237) (lf 1044925280483409956) (lf 5973385237) (lf 5973385237)) (lf 16577880275)) (node (node (lf 112709673787531) (lf 819750799357165614) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424767508519) (lf 828747553117241358) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820749) (lf 8781713156148537688168) (lf 6241820749) (lf 6241820749)) (lf 3187075)) (node (node (lf 14295408773) (lf 7527172387765978988572) (lf 14295408773) (lf 14295408773)) (node (lf 1548469) (lf 1071957876786708536) (lf 1548469) (lf 1548469)) (lf 1876069) (lf 3408193)) (node (node (lf 303139) (lf 7527172396562072010796) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 129749620490248) (lf 57729796874311) (lf 57729796874311)) (lf 62129722712141) (lf 3539327))) (node (node (node (lf 73733) (lf 918844288233209928) (lf 73733) (lf 73733)) (node (lf 131404458746023) (lf 123159530176596) (lf 131404458746023) (lf 131404458746023)) (node (lf 103367511432038939215151126) (lf 9076861025044543668262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13798700558169410289718)) (node (node (lf 7527046286980775231620) (lf 954868683783176256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968320663) (lf 1153006726691160084) (lf 135801968320663) (lf 135801968320663)) (lf 6510338079) (lf 3195157)) (node (node (lf 12282224791) (lf 1008898686111711262) (lf 12282224791) (lf 12282224791)) (node (lf 12953575583) (lf 1044953871208480856) (lf 12953575583) (lf 12953575583)) (lf 1892455) (lf 3244369)) (node (node (lf 8412526040113757855906) (lf 7527172397661583638574) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127557845983430) (lf 972854491231944716) (lf 127557845983430) (lf 127557845983430)) (lf 13503584177088541573222) (lf 878288799225069596))) (node (node (node (lf 2617368583) (lf 900805697045331996) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 91269867290632) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1071984262045827120) (lf 1777753) (lf 1777753)) (lf 140753327849660)) (node (node (lf 11745239183) (lf 1144031962760986710) (lf 11745239183) (lf 11745239183)) (node (lf 12953526455) (lf 972867689868099620) (lf 12953526455) (lf 12953526455)) (lf 8657838169) (lf 3326245)) (node (node (lf 14497022100) (lf 117658348077086) (lf 14497022100) (lf 14497022100)) (node (lf 106115624304824) (lf 1153056754939986038) (lf 106115624304824) (lf 106115624304824)) (lf 16577847527) (lf 3309923)) (node (node (lf 8486322021408760414342) (lf 117659824472116) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129756131049612) (lf 738671705970737172) (lf 129756131049612) (lf 129756131049612)) (lf 16040911023) (lf 92369916772382))) (node (node (node (lf 145140366778374) (lf 94569275457580) (lf 145140366778374) (lf 145140366778374)) (node (lf 101716973740181) (lf 747682759690207244) (lf 101716973740181) (lf 101716973740181)) (node (lf 778267) (lf 9076861042636729712710) (lf 778267) (lf 778267)) (lf 2105473)) (node (node (lf 12013707411) (lf 6715398554930970476572) (lf 12013707411) (lf 12013707411)) (node (lf 1466539) (lf 1153012774474874918) (lf 1466539) (lf 1466539)) (lf 13060808272824844976162) (lf 3391797)) (node (node (lf 990895282651873420) (lf 13423149128) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1468220762355195910) (lf 1044926379994693640) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 128108474212521) (lf 3195253)) (node (node (lf 8633859947400709554314) (lf 139650191573046) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843418185) (lf 1062931982679932950) (lf 62127843418185) (lf 62127843418185)) (lf 62129454063665) (lf 109962438402120)))) (node (node (node (node (lf 1138823) (lf 11678277678) (lf 1138823) (lf 1138823)) (node (lf 61026184060967) (lf 131954818023496) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704738771093) (lf 1107975676206120996) (lf 134704738771093) (lf 134704738771093)) (lf 2007157)) (node (node (lf 95117487743109) (lf 1080959577745129518) (lf 95117487743109) (lf 95117487743109)) (node (lf 34638307581975) (lf 1071941932995690510) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 9445840980998586548332) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 1237015) (lf 112160655638556) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1062958374113345606) (lf 1564735) (lf 1564735)) (lf 7047258149) (lf 3195205)) (node (node (lf 1400995) (lf 116559775957036) (lf 1400995) (lf 1400995)) (node (lf 7047094345) (lf 140746078945288) (lf 7047094345) (lf 7047094345)) (lf 15906726093) (lf 95668451541038))) (node (node (node (lf 172037) (lf 954875284275494988) (lf 172037) (lf 172037)) (node (lf 1071952929991475342) (lf 131955757547606) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610110881991) (lf 1071957873766367280) (lf 122610110881991) (lf 122610110881991)) (lf 1112522164304265398)) (node (node (lf 9961448981879698046982) (lf 918844284810657864) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9076626847213796245654) (lf 85222218137622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1843423) (lf 3326231)) (node (node (lf 14429905047) (lf 8264916051025648255006) (lf 14429905047) (lf 14429905047)) (node (lf 17114325175) (lf 1062977065811017832) (lf 17114325175) (lf 17114325175)) (lf 7047274535) (lf 3342681)) (node (node (lf 1368103) (lf 8855392014166615818286) (lf 1368103) (lf 1368103)) (node (lf 1925323) (lf 1062926485121794060) (lf 1925323) (lf 1925323)) (lf 13503584176538450182190) (lf 878301993364799516))) (node (node (node (lf 4765048839) (lf 10470162460) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 10402529288) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 1153056753127964720) (lf 53332287332425) (lf 53332287332425)) (lf 115457138711704186634747966)) (node (node (lf 11745222791) (lf 756691609286066204) (lf 11745222791) (lf 11745222791)) (node (lf 12416622761) (lf 1098968479434702884) (lf 12416622761) (lf 12416622761)) (lf 141302345474265) (lf 3326247)) (node (node (lf 1286299) (lf 139648580960286) (lf 1286299) (lf 1286299)) (node (lf 140750441922744) (lf 891794094777597960) (lf 140750441922744) (lf 140750441922744)) (lf 16577781927) (lf 3211625)) (node (node (lf 128105521160359) (lf 7527136373262611120182) (lf 128105521160359) (lf 128105521160359)) (node (lf 13624729743) (lf 891794095449096212) (lf 13624729743) (lf 13624729743)) (lf 62129856946281) (lf 878307491057238046))) (node (node (node (lf 9597722763) (lf 109962438246472) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 85221547048972) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 1098997064119550032) (lf 1810635) (lf 1810635)) (lf 70926084087873)) (node (node (lf 1220629) (lf 95667980976156) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 118757658394672) (lf 4362575925) (lf 4362575925)) (lf 1876163) (lf 3178809)) (node (node (lf 105014031999119) (lf 14362673238) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503794375) (lf 127550328537096) (lf 15503794375) (lf 15503794375)) (lf 8855486620552901755048) (lf 3252619)) (node (node (lf 26941055082509) (lf 9371864829330008408128) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271053890756684) (lf 747687701318516772) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 141303419363565) (lf 123156577935456)))) (node (node (node (node (lf 1204363) (lf 918841539252813888) (lf 1204363) (lf 1204363)) (node (lf 34637770711055) (lf 9371900864724097204300) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098999269653364884) (lf 91264834207782) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443547861)) (node (node (lf 112711552868493) (lf 954862086713409588) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107957927) (lf 747682760227078164) (lf 101717107957927) (lf 101717107957927)) (lf 1810645) (lf 3211529)) (node (node (lf 10256632915856606773254) (lf 8855401011470265925660) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8523358271) (lf 1153030366660919366) (lf 8523358271) (lf 8523358271)) (lf 7852564517) (lf 3342661)) (node (node (lf 10773348923200854310916) (lf 139649520484396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047028745) (lf 1062977062656868360) (lf 7047028745) (lf 7047028745)) (lf 132507057627309) (lf 112159850332195))) (node (node (node (lf 11074183301) (lf 15033720928) (lf 11074183301) (lf 11074183301)) (node (lf 62125695688749) (lf 139654083887216) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804116164807) (lf 118753162035248) (lf 135804116164807) (lf 135804116164807)) (lf 17248985309)) (node (node (lf 87420906365067) (lf 963882480107700300) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737953558581) (lf 1107970730551590934) (lf 35737953558581) (lf 35737953558581)) (lf 17114587351) (lf 3490077)) (node (node (lf 12416376981) (lf 98966650126366) (lf 12416376981) (lf 12416376981)) (node (lf 9371810785588483047582) (lf 1071986464089030764) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7986798663) (lf 3539291)) (node (node (lf 10847144912192639614982) (lf 131953073193006) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241787981) (lf 9076861010750892507148) (lf 6241787981) (lf 6241787981)) (lf 16175194343) (lf 918841536836894748))) (node (node (node (lf 11208417415) (lf 783713206245113886) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579237) (lf 130852286480392) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384981) (lf 9076861034940148318264) (lf 14564384981) (lf 14564384981)) (lf 141304358953199)) (node (node (lf 9731948684) (lf 86871887822876) (lf 9731948684) (lf 9731948684)) (node (lf 94905178124558540946620442) (lf 891803996086911014) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 140752589668572) (lf 3506477)) (node (node (lf 1286173) (lf 900818892795478068) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 82468740972552) (lf 1728707) (lf 1728707)) (lf 13282160193960349040712) (lf 3539307)) (node (node (lf 1044936279962468516) (lf 7822338321638029361206) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040845455) (lf 738672805482364950) (lf 16040845455) (lf 16040845455)) (lf 62129856913457) (lf 1008913529518686238))) (node (node (node (lf 7453250302387237781643) (lf 1376400) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 1071941932861472780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 1071984262045827152) (lf 1826971) (lf 1826971)) (lf 141304358904033)) (node (node (lf 10537312403) (lf 7896017197248293535772) (lf 10537312403) (lf 10537312403)) (node (lf 4094074909) (lf 134150821412912) (lf 4094074909) (lf 4094074909)) (lf 1892547) (lf 3359035)) (node (node (lf 999903581552459918) (lf 8264925065921484406828) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14430036103) (lf 108857020432392) (lf 14430036103) (lf 14430036103)) (lf 1925227) (lf 3219847)) (node (node (lf 90671650296583557193433100) (lf 9371909865326282195008) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430150867) (lf 972867685371478052) (lf 14430150867) (lf 14430150867)) (lf 140753663541484) (lf 783720904101576748))))))
set_option maxRecDepth 524288 in
private def p23355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xea44138c0903ae25ba413c54b06b60ea41c0843d17c2011c21d8c17084600bc161812504ba209c6d8862f0a72304c1ee8173178536c63028607182a149431245919822303c2c88c0a9b5f305c6d6c53f1a99210e0c88543037d1d362a687588b630d0c2a6819517fa07441098249048a164c1b34591809600bc03586a70e161c9c6d58bf90b62305c6c28be10b2215343ac8c09009600bc03586a50e821bf43a6482788160da23a6c2890c5336bc16245919b562fe42a6804b005e01ac353870b0e4e16c460b8d8517c21d64604819503a2084c5fe804b005e01ac35287410dd636b460c86a70e161c9c29f83730dfa1a7c3bf874d06860b1412482450c5618a42c884ef104e19f442145b1809600bc03586a50e821bf4353870b0ed21bac6d58bf90e4e16c41528c0905120b141528c091b5f0d0c5fe45b18a9a06540e781d103ae084c5fe8c091b5a30642d8853b1826197c31a842306dd16c61b984230c6a194c32f8c130b02176c2d84dad8bd20d141244dab8096368269dc191051a34ec0374da9842a06f26d3c2af1b3e2f826d2c6371aae108c609853b06e5368e0c88543037e0dcc14484230c6d368603786a70e161c9c6a24d9f884e0dba212c53f084a0dca6cec33d098e05f26cdc7410da9366623e83ca9b2f140c2e94d958a2215826c9c2170379364612485db0bc230446c7c63d1831172628e840d06d1112e31985c90a191126224847b089502e600480b89b1b103c1b44d8b808a2f0a001c0470246000c0364d89805e01b20d3c299034d361e1c185150ac1361629f842b06e535de6bb804b1b071d6c03682b98e821a9215bc2b705d20ae2090c04d02e604826c0c5250af1069e0c881a69aff0cc46664d2f9a5e158a356c7770d5935f628484fd050f10f41c041a78a6e014c0df4113834e044c141c28705c60a0a670c06319c11dce25b84de8c5b13bc316874d0efe1dca6bdc4c30b8219926bcc3b507c51db624c868309bd1b763b686dc9aef14d42b04d758b0a174a6b9c077014d05fe17382e1097605fa6b8c0d1004935be2d483e09adb0cd419c81d09ad70ccc1584d698a160092279c4f109e6174a65ac2270c7632d26b0c70b0eb91b6e6b086da9acf01dc06d4d65897a121a6b1c0770155311603b80248c73182431246358c6a13f431c4c41988631142eb8c409ac31e043c34cc782b2331c2434d5f832a35762ab81d099e70cb467944e388e611dc1f044e189c611cc2704d5b8936344a389c78f0e130b7c389870885370a6c6acc7890deb1dec37a4d578a9e197c3194d55841608440f580a899db0ce4676416f82ae05ba6a9c4bb09b5354603b80a89a9f05740ab80a89a530dc4694806e9a9b012c6964d4b851e06fa6a4c32d069d351e06480e49a8b150c1b84d4388fe0f8a6a0c2e705e6082269fc1950aa6143269ec1910532019c69dc1bf1a7332dc34e443581e610d42044d37896e0f8a69ac06b0d8f1b1c699c77f0d3d1ba63bb86e89a63157c0de8d2f996e1d52372c77d0dc934b61b88d2b80d634a6390877d0d39349e0f482329a4b174406d83e29a47151c2ba4d2186360d2268fc77d0e41347623c84850799067e0c7819e9a37016c68b4d198a8e15ca68bc06307c5345628a839706cd344e25b84da8c17182c2434d118a2a0e6c2b04d0f83d201f406d40b1898e0cf433540ad815a003c0584cb9866a32e230dc61f0c3614320bec15902f93436244845709a5342e198866a9a13128c3274693876e130c2e3866b05d6162a1acc64d0c9e1824294850c86af0d6417083568d23002c34986908ee332b43a14759832a0a8c0eb81ce8df7177c29885628def145c0cf469588760e02347c6f70df61a3c34a87710eb213a631784e90ac1341e12c82f49a0b094415946f999fe1be2681c7650df5340624e84868d5f1dfc35747618efa1d8254bca97090d1c763a0871c99ff1dfc36346cf8c1218da34bc6970d9d01fe0ae807e99fb33541b447358eca1cd267dc3b50799335e2998cd699f307442a985570cd933de0ca81d09947126c6514cf58206043c0124cf383d208e20b6c4a102d933c62e883e699df0b646684ced898a056406c817e99bb055c66e4ceb832a15640e84ce986120d5266dc15719b5339e38d86b18eca1ac2672c4970799338e3bf871699c315640e747458d761d1266fc7810db51cce3a487328d331a64398476b82ae1daa66ec4a519b70c1c0b74cd98e3a1d043664ca5894a32923b5c4a70ed5335e000851506ce158466ac7170efe1d5a3b5c31502dd17ce3b585f299a707a411a47838a9215ca2bec4f10c6515ee2bd84f10af91dae3c187850ed53346182834e999f0b641a74ccd85aa329a665c0a302dd33260cb819905e932f618c8cbc8d771e0435d4cc781e605f2377c7810ddd33161ae835f090d330e1fe842e998309440f4830b05e932fe1868109193532f6127829a997704440a74cb982b204bc0be4cb78efa1b42388c78f06921a6e34d87108e971a3c3a584ee996b196c3c586e38eda1b8a370c7850dc132ce0768024996305640bf4caf8f1a1b063a486c0995b1e143c14cab85c60aca654c2d3194f0c0c1a74ca582ae0294651c31102dd328644680871185327e28184f3062a129c64d816d0ca20424312416d82ae042c0b64c9d8a0613ec0ac817d026204bc31b4c9b82ae05b264cc3b707c1) (q (ReplayFast.packedGroup 6 0x2e660582ad008630245b48be108722fe402d8bc30a9a15a400d802f00d21a743be86ab0d6605cc391805b1786010c14480b9023d1c8e0e582130179199e5f08bc302e62b2c5fe80e50686216c43a832f02f115a65f08b691812010c0068019002e10e40388bf90d4e016c0e2870b0e4e361460b85691b3e30322b4cb6900e21a843bb86c30d3e1dfc38b8bfd178615a4604802f08c6119c31b86090c22305428e836906ce10541dd8bd101ca05cc1a1818b02be02a408a8bab04fe021c181830b11050ab65b48c0918161c8c5f0804308722fe42a682ad181a15e4292866718290ab60218be108722fe42a6802f00d21a7c353877f0e161c5c3938d85182e15e428784f506d2102c15644398a8634ea156cbe11596016c5e18173055a10e40bd8948855b18dc2358631055a12e40be89488e4705340218c0917c22da4017806d0d4a1d0436a872517f2016c5e186a70e161c9c6c28c1715961c8c072843902e605ec4314725851a210a391cbe11596016c0e28bc301ca18d40b98863098e05ea372c19519c1108615386070c5e209c36b441d883a11d42104125824a2da2356c0bb0d5a1c8a34ac1bd0492191e37286d08c730b9411946198efa1aca2d7c28d037d09ce13c84170c4909be139826f05e913ae1da83e6854f064430c428f851e0a341538c168883184417a433b807632ca143c54b06b60ea414342c589fe140401242c3853236144218d9b0e490aae1ad854907521a52150c53b06e1049660782a102490aa624c8d12854313ac2728da50556143c6a58da50a960aa41508c0900e21a943a086eb0dfa2ff40ca835b1596147460a82c3051233ac109863d18320d146c88c130b0a08bc114850d0c8e183417a42c3858a0d146c742a989ca369427582a905572fe40248638855301c434f877f0e2e065427384e50a1e352c6d282c3181a152c1ad8acb0a3a3054304850d0b0a161c32382a919d60aac3198441067618f433542a985520ab417a42c38a960d6c1d483810ae610ec21e85d50bea17ec60b8be118263064023806f0caa1a9416185ae9b4f13946a64da59816012c2728d289a9714646084667808e199a413c70b0ef11dbe0ca81ce8ecf1a7c0344667805e1724225cd3300d10b0e3a0876683a3007c0574125981e04940e8854b0586305c2258c0905422fe40c880490a8218e603786a50e821b540de8db317f9109660983dd17850a8660b8523032a075c0e78575054217d42fd842488970b0c60b80710d4a1d0436a844b17f2064402486198a82352a225c44b181a01c435287410dd61a7c3bf87170a4618641448ceb04262ff46df802f06ce17241dd8c150c7a30641a282451b2207c460985850b4d01c6037800100e1186634f86a50efe1d0438b86fd058a2ff401785c9068a16c66c78c148587112c606861917f20124037869f0d4a1dfc3a087170dfa0b0c6de8c08858716c4161825d0c7118662a581950c3230240eb8629854a073a30cc44b181a1864000804700e22f8434f8443055e1dfc38b82aa8c33112c606806f0d3e1a943bf87410e2e1bf45fe802f0b9218e460a825d0c7a209c163444b8a960d6c1d483810876305c29185730bea17ec6bd8c131832195450c41d183a22fe46d58c0a83a3303c2a68195024a148c0e88c0903ae073c2ba82a5054217d42fd8c17084b199c6098c190caa25f20e8cc0f0a9a0654605804b024a148c2258c0d00de1a9c352870b0e821c9c375842503a20eac1098bfd1b7e15ca212c4251b4e305a225cc0f0a9a06540928c0b0096148c017806b0d3e1a9c352877f0e161d0438b876f0e4e1bac314828903a2084c5fe8dbf06ce0eec6d7821305122b2c2258c150c3218dc3198da508720cec60c866b068a1614122864583e2169a30cc5030c0a169c0f88245057e1862225c609089618dc1af835d087219142434dbf8baa17ec1248827868a3062314cc0b009600bc03586a50e821bf4314475986860b12225c6090c7a18dc319844b08720cec33545918a863532092cc0f0b22209c606812517f201243ac8c0900de1a943a086d50d3e1dfc38b804903222ff46de8c170a8206f46d9cdb3042e304a6dec02f06d217242078639182a09e45e84db387ba2f0c10a8bfc8eb336f44138c0d009201bc34f877f0e2e1a943a086d50dfa36cc5f08759051e305c22182aa8eb301240c887589b7b209c606804900de1a7c3bf87170d4a1d0436a86fd03220a243acc1bf0586150412e8639182d16c6144828d05560a9e2218be0824b209c606854b032a0a9c604875903ae2f840e7804705120a940378c170d4e1a74214870b0efa1cdc359812508b20b3c0c38968854f30441538bfd005e01c434f86a50efe1d0437587170b6136e606780e48557152c31b86091b6a3052153c827181a06541ad82891b662f8415382ab1b7136ee1ee80e49b7300bc6dc80711a6734cc38b4db9959600bc1b48367081e01c420583c717a21a945d580ed0e8200ec37e8025058601e412e82f51b6f059408a4db3904e36ca6dac02f0b9136ce15e8117029918e601783690b92102c60a85250c71209e2a5835b07520e0421e843b17c2305c023806f0d3e1a9c352869d0efe1c2c3a0877d0e2e1de436a86fd0d66209c5fc8db18322150414c81be904f152c1ad83a9070210ec60b843d17c206544138289052233840eb8c08904f) (ReplayFast.packedGroup 6 0x1c2274c5610ac6365428985ed0b623042212c423039e302c031806f074e1a9c38582ad19d6084c34e877d0d561d7402386fb182608c405e8bc2855b1de43ae806f05120a9460b853309d10a3e5b480750242108c0e78c0b00de0e9c2ad8c0903c60ab45f08443182e10943728bf9051e18ba212c06f0846073c6058c09055a2f842218c170a660e9c14484248c5f14cc212c68f0eb10ab603783a7008e18bc21181cf181601bc1d3819519c201c414486fc839f01bc1d385350096073c1b9412180de2da403a83a7055a048433380bb0d662f841518bf9084a1b443be869d0c5204fc5e842a3832a0a8a359c0bb00de0e9c35985b4884b01bc29b8191037a1d8c21246b3832a33841528c17085225da333c2ad06b601bc03a844f0ab60774031855907620e02314c02b00d904860378075089e156c1d8812081a7034c01245b597f218a4038412180ea2da4604806f0ab6078c156835b074e25b43338be100c216d41c08bd10ab200ac5fc80490241199e1ad806f074e10a40238c170aaa0e04031862f97f214dc69d45b596d201bc03a83a70fde1fc4076887701ca039c02c803b1889104e0c88d9282430d6c037806d0d4e1a9438587410eba1b5437d8121182615441c0412180de018c02e8bf90ec62f0a03acb6900de0e7c5b48c0d02420ab4333807517a102ee0248765032a2fe203ac07517c201c4353870b0eba104c60b80bb0c5e362a209c6a70e161d742da40bb8c522fe40ca82af19c101d6015804700da1a9c385875d00ea16d460b4075805601bc023806d0d3a1df435986ab0d4e1c2c3ae869f0efe1c5c075836d159a2b2431385550c5218bc5fc8bc3032a338403181cd0512084c091811f096614541b480bb07fa104c03a8731885a11c4398877b0e75199e6068667028a30222dac5b512dd18a603785370d4e1a9438587410eba1b5431786288ecb01240238bf917c20a8e1518ce08ec714dc2e14667855a30340908b69028201c433386a70e161d74317c06f07ba1bec60946298b862f0a156c2ad18150b8e2ab8628855b2da4025806f072614d4156412180de156c0f1812102862f82156c1cf06e104865b4804700de156c0f181dd02420e0c1568063005e01b4353870b0eba1da42da8c1708760b8a2dac06f0a66361a171c19500de0a946ae8635042617443298c130a62177c2da42ad82420e0c5b4804700de156c0f181dd181614d40e78d8506e6305c2118557054a0ab2092c6a71ac2157a090cb6900de156c0f181dd024a0a241718c0b06b6018c2ac8ceb0702108c0a28bd1005603ac1cf8120884335843534121808e01b434e877d0d6604845e180cf11750b8e023806f0a6a0e4c0e78d8506e6305c2118557055b1b3c60a8513028a2f440158d76839f01bc1c982ac824b011c0a28bd1005603ac0e78c0b06b6018c2ac8381084604920e7c06f07260b444ee406f96d2073c0248191181e2eac2a5806f07060b8c5f08581005e305c2a08bfd0c5e218a171c421039e01bc14c8c1705c6363a317c1cf1b662eaa171c4210512073c0248191181e2eac2a5806f07060aac21d805d0c6e18d45e184f50ae617045fe82e31826085429e81bc850f0184143442188422ff22dbc3db090d10860e781910092108460b854105c606fa210c06f1b1e073c02481911756303c15582e300ba10840dc458186b60184221838085c71b443be869d039e01240178066839f2fe41718c0f1756152c037838303ae360460a8063032a073c1528c170c0e0a240e6821306b60e04211857b0af217542e285231826304429c85810b661d8c3bb87750c5d109610b84248013002405d4421842a2f0a171cd4b17f22da40248bab0842018402e8be11b2200bc1718c170a8234f2171c06f181e0e7460685231822149427a8c0917c2352c5fc828d178601245d5854b087618dc3188653066e0ac417185b71826197c32545b7832214f41108581037e1d942db4d919756352c607854b00de0e0c6c844219a962fe46048b69181e2eac2a5835b00de0e0c1c08423051e366c60a8421182e0aac6c74421809215042104d9b975601bc1c18c0f0a96352c2928d9183b615e26a5c06f16d2352c6c7c39d1819352e5fe8c0f1756018c1438be1008e30241558c170522306601780670dfb1a943a086fd0eb12eae5b4806f0716302a1f4c3b5090d0f961f2847d07d12b2e3be86aa90c706f442dc6d10efa1e1634e80668c8f191c123469583221a523b2c6d70e161da205ec17301791bfe1a182488d6b1e1437f82de824b048c03380b98d6a1d94351406f981e049405c885b00ba2f0c5b4806117c2018c5fc804317fa01bc606882700e20a6434f86a5182e1dfc3a087170daa170c2728dbc80df2ff41d481910a96085403786a50e821b542e181b90a8214f41448c17182610ec31a86370b8213d42b9485b80c2018c5b4804300ba2f0c5fc8c0917c20a345fe8827832208540388d3903711c8e198868106a91c86207803701f902e660780b90249170e0c88da88173302c05c8bf916d2010c6d042ad8e421df434e8070817302e4021801b00be302c5f08b6903ae153401780690d4e0ab4385842308561c9c60b82a1054a304c31b8635039613d42e185748ad3148c2c285f50b4d09a6134841501f910e62728370855b1a9c385872706dd02e660580430172017c5fc8da116d1))) (q (ReplayFast.packedGroup 6 0xf46de8bbe8677321c5d2828719160e8c0ca805d06b6371c6b98bbf17ba01dc19d422d990e2e941cc8c9318a62e941168bdd0056019c34e8cb7082630bc350872f0d3e33fc671804d190e01745a28dbd177e35cc6d9cc1d007a1a926b9cba50056152c29081a11b1a36441358c8b18be32541d481d71b0108b66438ba51ae600bc1164d7387322e92116cc531926013464385e300ba0d6c5d2806b0d3a1a8465b86e90e5e104c61781951b662efc03b803b045a00940768bf48dff3074352c1d50d4908b608b8c9318a6104c6178195009a321c2f1805d0a960d6c03b803b045a33dc0e6802503aa03c412b81d70dfe0ad417082eb04160fd41dd80ae8dff2d140b385b787ae16da209c53d082508b601d8c531926013464385e3168a084c12381f10dfe35cc1168dc49ae7059401d807700ba0d6c664878581fe009237fc0cf1ae501366298c93174a2f3410d86ff18be1e1465b8acb1ba630bc35f804c9bb70fd46ecc72f0d411e1637f8c5f1bae2e9402287849baf2e94013802d005630745ee8dd583b2149c13a81b28dff2e9401786fe9ba714f439e4dc984ce37226e8c5250ae51bfe6298c9304362e940228dcf0d421ba437f85e3190d373e0338ba49b9b0eec6e5c52106cd372628f81a092bf09944af4dc78a42218a365c6cb01f93716617853d0379370e29e8049044237060358d39037936fe1ce8c8a9b7b178c6d9c3c307e936be2a583a90af1367e6cf8c6e9b530e8c6434da5974a0e646434da38ab20732696c53b009600a46964da1974a367e1c88c869b371cbc1fa4d95981e30ba6c9c03103ee067a6c8c03704ca06826c7c52d0365362e09580f48abb33fc2ae4d878eb6158a6b2c3ff1ac935f601c85211b1a099437cc71f0d2e06820c6c34303190b1e37c82c69aef17542b94d6d884e0e341b94be18a8e2f82352c54d0a4e1dbc0e681b30d4a06c26b0c305069e0bac107404d809a2fd24a0c96d1281357625e84ea9a970e5c64346cb8d621b2a609c109061a129464d43d58a6e304a1e7c3cf08ee0f526a2c54300ae085c3af4c45806e311269ec559019e0732698c8cd11a234be22888c699fb08c42a98cf68eb308c43ac484390861dea08fc0eb023d161e167834e840b0bd403cc2050b0e01e2675c033078633aa67cc6dd0e0133ae1fa872d0e56338c68f84388d5b0144150821b0d5933862f785dd180511ee23d848107cd15763ab855c8fdf347c3f740bd88fe12141f1407980f207ba026c04d017933563bd83c30ac93346198835499970cbc1aa4cc18a8e148c2fa8574997b14946914ca389a20fe22b2c56507e931162078364982f0fc44694c1589321922609c7630bde34ba608c4cd07f1303e68f86d6981b131c6584105820a03d23bdc0330ef5302e28e8368980f2ffc2148c06981315242bc4bfd8b8a07325fcc30719352f862fc857297a306540124bc389ca0d9a5d5c47d09b5159639787188ac71594272856296d312ec0bd4acd898e0602564cac7090d25b6262817a90c70f0c1b3443988720d9a421ccd50efd1fc63bf8515006e33f23f7c7550efd1d8e02787628f0314dc0de477f8a2a157a3bec55104b51dee1e18d148ebf1d7c36b4779811600923bbc4bb19611dd624d816a8ed301443b2c6d70a8608543afc7270cce06f23aec5f90af51d662a981cc8ea712543b94751898a0cf4658474f8ab2096a3a6c54b04b502d605a86908e93015c6d14121998a04823a3c0471a79182e29b860a89d305642744741832a33e239fc0450ec51cf602485c28587015c161472580ae1c9237bc18f0ded1cee2528cca8343063c0d0416382a6058a39cc2bf197905d60aa8174838306440e041b9832206e20dec191037906ee0c881ba8caf18ec32b465d8c76197232cc63b0cb1196e31d865a851f0e6c14747058e921c12394c7490e8d1c2e3a487288d4f1c2c35346f18ef61bc2381c7810e051a363c0868c8e5f1ddc39746c38eee1b0a354c77f0d51002e3be800a8b071d7c2c145458ea61512277c75109dd1c5e3a784ee88e31cfc23847058e7a11c2381c73908e10b7e38182de8e031c1416f468d8e020b7a005c68d00150a8602882a08e0f01846be46fd80ae210a21ac35f08691b5e02b8d448da30cb4668438182ae328a07ac15b01e907be0cb81ee839b06540e641cb832a072a0b4c15702d105ae0ab816a836b064c0da41b3832606ca0d7c193035d06c60c981b0839306540e4425b86b60e020ccc19904b510261af840882f705640bd418182b206020bcc15902f116062aa85808d7f017c3a646b780c633aa2d7c127004908461cd85ae841b083417282108d6711dc1f3428f806e0a3a355c47308ee0f8a352c33319811a3e35f82df0e921c1a333c70b0dad18be1da83d08c17064410b85df1a6116d62c2850c8b5f00dc6888cd5051d13a60ca8d6d02f1110e240844c884b1314171c3b507c10ab60ca82e2851f14546c641cf8aae0a9436741bf8e821a9403841218c16121c0798408817706440df4075832214dc2d7406f80be06541578d5c80072ff45b4807502420a3c212806f074e108c0e78c0b017616d403783a7032a33841518289055a2f8438586a70d6e000a212c28f16d201d40908423039e302c037855b03ba10945f0844300de305c29983a709d216c638586a700e113a6037875d09d1109603783a7084a) (q (ReplayFast.packedGroup 6 0x734149811f168a1a7c34e8ce319fe347c36b8371185e13940ca805b03aa075c6298c1d18be364c016819f03422efc0f8826500ee2f7401d8367077602bc0b38cc5090e03c401246198a8606f2238cd351b250d1e27281bc839b000400481cd17490a4e0048001174a0a4c0e6c04b03990a4e00480010526073214bc0ef03310a4e6488535174a0e4c1b88ba519220e4c39386a708e1091602d8cfc845f00b469a83be844f14dc02487810176093c19082270dc61c020f9c5370a2e17bc2af411f801200045d2811f07ba367a08fc0010012047c0e6c3dd18dd062e20a8c0a823f00045d2800900ea30bc024811f0d3a362208fc0010012365403ac05b0eb1002603a8da5174a2f34022802f00d61a7465b8009031630bc0e68c1d007e375408f41cd974a00bc6d28bcd008a01ac34f8ce300ea00240a28c8b0b92073409f8bf5057a33fc07b818b185e2d0c5a3819f03420bf462981f3104e0a4c14b818d8d6a1bb4136415f8a6e344203acc5f1b4a2e945e68045005e01ac34e8cb7031630bc0af8bf5056e1c94146807518de32440b9814d075225020afcc5f1b4a2e945e68045005e01ac35086c30d3e338c00480ed0282322c2e48c95039a0914117834702be063462944118a0618920afc00902be104408a4245839a36945d28bcd008a00bc035869f19fe002412e824488232e940178da5179a0114035869f19c60d9c67f8009007e00ec60e8bbf010e067a1a3c4cd190d07366d28ba5179a0114017806b0d3a32dc0c58c2f09ca0732122c1a104f63072114c1190d21087e28b802d0a6e011434f869d19fe32dc37b81a10e7e1e0405d824f05fa087410f81f58d6a1b64101411f99221cfc62940b580560e746c6400997ba2e940c58c2f00562f3402280670d3a32dc0e68bcd174a01140c58c2f17ba00ac0048c5f190e019c05a8bf50d3e338c27285430a6e31bc648828719160e8c6c640b58d3a186465b869f03220a3407581b9016a047a0e6c5c318a500265ee80091922314c0c58c2f174a00ac5e680450ec61b5415c8c9300d500265d2802b179a0114033818b185e2e940048c1d00562f34022869f0d3a1a846718cb70dd2314c10a85c3039a13942a18c9518de14941148c8b1b5207d2114c0010a8e0ea42b98be10baa0d1c64b41f5974a00ac6c6400998a62f340c58c2f042a2e940ec852700560114033869f0d3a32dc56585c30a8631bc6d78c8b00121abc5d2802b031630bc0c88bcd008a1a440398bbf007a06cc12e827701fa104464a41cd8a3e09ac03386c70341067601f8dd4831707d464881cd174a2f340228001005e062c64a851d033a317c1148c1d00ce1a7c6718cff034209ac5ee814519160e742e4422983ae149c691419d974a00bc0008dcf0d3e33fc6e486fe831707d464881cd179a1cc40ea8c1d0e122e940178bcd008a314c0008553039a07d4648824500d21a7c671819d19fe1cc40ea8c1d0a420d9c1dd871718be364c5df819f03e21a843618bf504ca2f74114803b002e02bc0af81730686062a398ccbd00011c5e29281d71a451bae0ea81b2845307d46488b45045214846d94229974a00bc5e680450002154c0e681f51922091403486a10d861a7c67f8ce306ce0eec0fa8c910a4a07340008d2303aa30740cf81f10452105e07280ac848b14941c18572845f2e94017840b082e36fc1b4422998a607d4648819d17ea07345e680010aa6057c274817303160d0c1218c5f03ae24c20cec1f519222e945e68c530002154c0228b4500be1afc62f86eb0ede33dc0ea8213045e08a460e802d00ce1a7c3508ce319fe1ba46e48c950e1209741328bdd028203b46458343048a06740fb8bbf073a0da4205860505ea183630681988dff307429386fe8e132e94022802d00ce1a7c67f852103411bfe0ea8d228dd707d46488ba5179a314c0228289174a1afc60c8c5e8c0b00ec6db458391720dd4465454589560ff439841f598a6352c64385ef0a8907365e68c53039a07d46a585d50a8b361c238c07117490efe28b8d9286df361c0354219865633320fac5d5174a06dc02280010b522d0c5a38c910ada17e40ea81d7190e325c60e8c5f031e00b41a28dcf0d3e1a7435082b919c633fc68f86e90e5e37241258249192a07cc0fa8219073214841b481a106ce102c12e825f077e0ef431287090c0a160c38b854506de0fe425583fd08e107362ea8bcd18a600045fe8c910bf2321c64b80010dd6317c2a986ff039a084c6eb8ba5008a369403586a10dd20d1e1a382488dff1bac62f8ba5008a018c6378ba50722375c37f806a8dd72e9402283450dd6018c637839100e21bfe350872f19451bae5d280010aa62d140e6821304921bac15c8dcf004e00b437f4bfd8002154c6948bfc9b0f0ae46c34d29974a01140318c6f072614d46944dbd8dd2091a6d0c517024935ce0f782f48b1316240f7455d8baa158a21bc5170a62177c2ae8d92886700a4022806a824b0494035433b886e10cc2434001800232445d2833b19270e9464346cb8d960682352c3bb06cd0cee6298c930002324419d8ba4837f06fc3ad433b80e20ae43ad86fa845b14846c64001800231bc6d08c93000231bc29d8ba5009b00bc6a64001809a314c6498ba5168a0174643822d0002011c0248bf5185e0a1c64583a300e21a7c3508ce319fe1cbc19d8c1d0d4a) (ReplayFast.packedGroup 6 0x7dc0fd8ad28437388c10d821515d1388e242847f08f2120c5458217152d386617382f3041e121423c8afb1c3229c23b2c2e705e6083c24284790eca2bec5388e171c330f4456181fd100e0f1457a4e1794e22bec0ad815d032600941ad83c70a3200cc5798e1706ce1c7c52886a71c31385e1c58a508ecb0b9c179820f090a056c23c815d1c2e388c7148e2b032600941e9835b1c5a29bc5338a75009e1d941c58a449c5b07ec7164e2b85da0b9c179820f1c2e38a41198e23090a11e471581fb07a638b61e388069c5729bc5338a6d042a07e43ff480982b605744044e299c460b9c179820f090a11e41e88e2903f638aa714ca770bd638a453681f91c5738544034e2987ba29d453b815b02ba064c0128e15070a1fd441c882f0ae20eb2712cd3900d520260d8819309ee0092403c15b02ba201c40480249c47056c0ae8e231c4a0092713c48508f20f42712c2e705e6083c0c98ad314fa07dc242847907a6386c4034e2385ce0bcc1078e1714fa2b9c1ad8b170a8600cc52e8e218716353270ecce30315385e242815b08f205740ca802506b613dc1e98e1714fa2c5c0198e1d15a606c40ea8a5d166e387e1cf85351a9938760fb88091c370f0c59248018a4200cc1ad8b1714ba0e2c4004e19809601aa70bc479090a0f4c0928479090a0f4c0fc88091c2b0f1c1e08a769003012c238412589ee0d6c09281fb078e2022092ca7514da14640d881d5148a29ec017839f0096179c29a81248a2329fc53e851105ce0bcc1078a7102b60bb40ae8a6f046a085c3ff81f914da064c012835b14ea015c1c4860a8fff056c0ae88010ffe0092709c1f914d9384622b88ba9c1f1dac01d8df08e0712b431d8153091a1c0a706c27b0a59382e1ae83ca9c1316642ca850c8c431874310850c82770cd4260813b02f9381e27e84f10c49381619a812f02f1380e260813102f53806260813102f904e619a813902f1218625e844307d52136426818510c137fe197833d0d1537ee5c6838b18c5325e1c2839916f5302e18a864c885b302c4a4842d192d36a62538da89be3129c6f84cfd85f208f467e452d8a5a06d26f0c4a7197d08ee16881c503b508de11d82eb046d356e1868de099fb079c1014cb38102037a508c59b079510b6605842d13e120c6204860f056d10b64a48c0b19fa10b46f98a188217042c20d442d885a284c2308d5a885b252445d8cb3085a284408584651bf510b625a831d02aa10b4313862b106227726fcc0b301bd20c641888330936356c3b58df10116025407f8141004a0adc0e2896e885b20c4419849b0ed637c46ad809d0116025407f8a0d004a113c24783fd0c7610b432c866f0ee510b63c387890e061a641d9842d06da37e26fec135029937ee659814e9bf312dc06483e29bef126c65f4cb3981632cc4a44df5813a1daa659c49919fa32cc6f84df3893212e433d84de9be30c5464d4d95893236526ebc4991bad302e6058df08aaf155c0e54df192de285c6f7c2d91b7d37b620380f49bd70cb46674de9860e161a6f3c14509c1302e60588ba9bcb0c243274caf896a0ca43158cae9bc7016c0e44c93847e079c2c98087040531be2d68c5f865212d432d4353866219f41a94c39859e352261acc350c7a30e2605c94918de314c4c88a1518be12bc1838cdd141a164c1f88c9314320ca4605867117f226c2605cc0b1a91378608481688be70fc42f94ddf8a5606c26eec32d1999104629484110b4d375e343864e9b2f13f46cb4dd58c1e10225fcc23f17f1356630882968cbb356432e4caf823a197465781749ba7093c3894dcf8a5606ba236c49b0ee50f261e4846d09a5371618383529b7f1a141ab4db78a5a14ac3284cdd813a33726d9c1e7047e080a6d4c3150c9d36961da83ca9b3f0c540b64d958d061dca1dcc5a90cb5030e1dc80c29b27071c6b545878656161a637cc6f12910b36166834e9b13068c129827c97eb0c4c5fa4d29812e34a26c3c54d0ae5352e2d6865a9a53023401240c3818601fa691c1c5056132ce0a28d129947356432c4785813e039a1c0c49b0702326c01d80910f092fd624c8bf48aa7154c0e54c6f98de22ea38bc3110e2d31be6378cb313e20c446514cfd994627c2659cc6f192e32cc4f84cbd880603d2659c7171947060c4884bf58d062fd238bc49b0e2d325e50a818713e1324e1988c92992b0cc41828c938cfa0d52648c1090501322e0d18c8b0c7a082a645c1a304fd321e1828b4498df314c62f88bb0137026c3b54c5f942a06144884c538d0e30be24c8772983b11846894c1988ca344a605c2d912dd2ff602d802497f316b42f94bf58b3a193a5f1c09f041d17ce2f9865a97bb12ec65c4bcd8dc608925a3c63b0c56093c5a34bbf86122d123acc3390eb12e963158a3696d70bbc1054b5b85d6082a5a3c7130cb92d1619683549687126c5fc49418c561962498c2fd091e021c413c0fb02c51d6606587768e670b641ab47318e661e32392c52d035d1c5e04d816e8e13070c1194701893605ba37fc32b059e0d4a02ac6ff0e02015c02a8b5a8e031bfc5b5805316b91bfe023804900962f8a376c5211b251b0e0228066852736440e6c6c700e1059e01d811502ae059c243411f80b232ca004cba5005e047c000800907ba31bc5d28c8707220734035411f800200241ee8c6f174a321c1c883d907be)))) (q (q (ReplayFast.packedGroup 6 0x8440038151055e290453c8a770bde16d4356836d14da145c01680710d3e1a8415c8ce30e5e1d6c2af85310a6629fc117843b07ba0fe41fa80e106d212241de854511950abe2ad8159055e0efe1d6842c855f121423c815d02b60efc1e680070a56064c13d8029008215741ad8025101216142d381a500e21a7c6718807055e17bc2f68b2d031618f459442af855e21f2404c04104f6204c2f7880890272c9c2ef8808877f010413d83bf000609ec038880b8d3e338c3bd455d8aba09ea404c1bf0df63354593480782b605740c98025007e1dec55243bf839a0efa2aec07105721d6c2ae46ad8b6a0d6c0ad815d032614ac0128027007e29a4038869f0572338c3ad818b0df61dfc5408a7f0a6614dc2c28a8314de182469f45b594ea14d4025802f0ac7360c3bf427b84f6297c02085df148a335452b4561890a11fc1f0443780e61ab213dc00704f617dc522855b0082121423c8a57079a17bc1e18a0b11820eb4157c3dd01c109ee522804114ca295c2f68cd4839f10ec0e7422f95062b641178437009601145a58b1d07ba2a6a108c041000e14540ad8157055e158410887570eb6338c67f82b900e2291452480330dda0da42e48a4d0816298401f827b02290abe157869f0eae01c42b185ef14ad0abe29b853502b605746718cff051e0abc2b1875b057201c45228a55149e29243768195149a00fc1ad8024855f14dc29985310ab617bc2f682af14ae36d459485b50c7a2d3a2dac5290c1218f45a68aef0b0a34fa1d3cb1f0c7a2c6a157c44f02bf20244194041800e29c40208af9055e294401483a700e21a7c15c8ce30eb6057c1ad8af30a6a34420afc5150b92057c688880715fe2b742978531160214a430481950b6a2bf2404c35b075d1ffe1ba842c87f7103c55042af80822be4157839715e90abe0208af907f6009c57b8a7114a20abc3ff806a900f14cc2b047ff8d3e338c3bd8af4855f056c0ac804b0092011c5798add156610f409e82af15ea2c041e18cd68e43056c0ae85091ad10fee0208af9000e0bcc0ad82e702ba0fec0128193032a13e4283820915ba14dc57a8a71090a11e41e68397108617542d343fb95ea29c424284790e410b160c283fa808329c4242815b08f2057402082c5004a2bd4390c3cd0786039c3d042c5858a2bdc17382f30326082428380070a4629c4242847f05da11e457a83cd0786169c2fd85f516062bf4335883b0caa2c0415583e0858b064c17382f30412141c02082c5000e148c39087ff0ae2200668e85a68fff148c2b98af5089e11fc23c85fb16061364265883e8fe71f740c188208e4329c40c982e705e608240ab87e90f62021c68e87f2858b056c0ae82c48e3f15fc3a546af899628922d8c40f12e101060208af714e229441ce8af5078616c45508565188916c61ce8027007e2b0c2b28dc68083009c020852f0a962bcc7108a508083009c0038a7105e60b9c020803f14a20824561851915fa2bd41cc8d2d1b8e2bcc38f82870d4e2acc023806a8a33148c24284790bea161405cc3cd0b4d010601380070a4629c40ab8aa1017217d42c283d307060ea45798af51a3a2944020804b0786169c03581ab034a1a7c4b088e119c603ec1b240b99542009c003852314e22bf40208a5115ea0e646968af3075215e405c81d515b90f4e29182b38bea15ca091c5430722353205cc049050e1d341558ab308462c0407587b3053202e4091412582b60bb41788159027a050c15940678d8e019a003c00714e22bec0928519078e0f4a2b2c5b10e3d0f4e5288027035e0d9c38f86a700e229420d7c39915e900260ac842c800f0f4c52e83d305ce0bcc107812514fa009c4008ad3007e001c59b839f0012387c58b83dd167e177c2988843164900261e982e705e6083c092802714fa2004569803f000e2cdc1cf8a9508661a7c671877b1649001e3ff880115a6149c55585650d3e1a7467186af196e347c0038009162e1b5c57381d50a9a15d42ea8ceb16490026293854b035e0ea41558579001207540ec8ae7054e2c320d7caab1662386c62240078a4e001c0258049008e2c5c5738abb03aa0a1c0d78b3104ba1c822b2c5650f6601ac5988abb00960a1c58b48018dda1b3438e87ff1b8e2c923ffc39916491ece02380668acb01c41d18b2487a70b9c179820f0aca0f4a1e2c3d114ae0f143ff43d3948a11e424283d303f61eca2b2c801024a009c53b85eb1c2a14641cc856506cd200e1d283dd16292006242847907a207ec17382f3041e38543ffc0e7110d1ece1e389948dcf33fc3734765873229da288c049082510861cc8b26824b0b9c179820f090a056c176847902ba1d943ff81930336202470b802507a60d6c3d9842103f6049453f8a7514de144411a85db042e29ec40a8571148a0e2c408442186b611e424283d305e6055c1768a7d167e2c5c210823515ce085c40980870f69108629d803303aa297459b838b009601ac2ef84210efd1ece17382f3041e1ffc0ae815b0326009427b81b51012055c17681590fa21ecc654818310051ffe3b282e705e6083c0ad82ed02ba38647138e130ffe08d40ca880b00491ffe709880702b605743ff8e2317a22cfc569821715ce0654400802497a31ffc403848502b611fc0ae83c5164e0f8410b835b17a22b821f5c35b07d5388e70a8a7c9c27388c7098a7c9c47) (q (ReplayFast.packedGroup 6 0x9262fa8d1883a7121423f8d6e834b02e40d28a75009600bc035869f19c6369c1b341a5808200a42a28041042202e40418007090a0bcc173847f08f2120c0d28209159234b40e941a5834a00a40208007042202e4041848508f20f34124836503aa2b7c024806b0d3e1a84671872f06ce14741d385f107e90d960ae815b0326055c4ac896b11c21fd41d58025007e06ac551896101f6119c4b842498052012c695804b005201ac34f8ce3087106960208007042202e40d2808283a7146456a41a583e2121423f8479079a15a41f040f995aa2c3c0ce8aac810712140ad815708f2057453d8a5b16462c54014839100960f0c0d281f715a2064c1e683ad121e20b44178083004a00fc554876719c61a4407c8364834b29ec52d8b23162a0f0c0258391005212140ad815708f205740d28ad103260f341d6890f131e20bc012803f03562aa44e380fb00d234cc1b241a580960e4401481619b4e11c205cc0410422092459180b91672178c52d8a7b16460f0c1cc881481730104108824914b62c8c53d815d02b60d6c05c8195004a009c003848502ae11e41e683c30a8a2b4401f8aa9034a01d4070816110a106962c2852b05ce0bb40e981a50b4e2c2c2fb86d5167915161cc873c849302e400382f305ce148c12485850bea33040ea820910010a8e0eb8cc08493001c291815d02b60d6c05c8195004a009c2ac8041090a0bcc23f82ed08f2120c1e6824903ae0a8c6d18daf055a08e433684470e9a34f42a28577164e2c8455b8b2b0852233c32a85750bf62cb22bbc47f0906111c2bb8a790786230a2bbc38305da11fc336857715062d2c55f83c30bc6011c1fa8dd900d115de1c188c3078629fc53585e30852160c46785fb0caa2a122a2c47f0906111c2428479079a291452b8a4b14b2298c1e18429117d092600385230172156412483830b6202e4124847f090a151423c83cd00820b9c176866b06a21abc52b8a5f14a629941ca83c3068a29644fb82ab0aed1abe176847f0cd612141f3855908421784155864519ee033c1cc8b07165a2cac1a28655116917861ce8399164115163b28a44849305740ad835b017206540128041000e0b9c23f82ed08f200241d4883b0a8a17542fd857106a213646d18213049229dc5398a79150a0d1426589668493121423c83cd0bc209245908b3507860d144b2424980e21a7c35087a519c61ba41248345165a2b6c1e1803f188a2aba2f0c47908fe13645838b1116120f0c3574545808220ec00483a9090a11e41e680b905ce11fc176854506a2136444085e1160e2c3c5888b090786178c2658a228bc301c40ab86a10dd21bb45938b2d0bc20d1444546ed8dda178c2f88b4c8ddb1a84374869f19fe055c445834507861bb44b981d515b5222e48589f3010e092a440c47908fe136453b8a7f14e629e454285e3068a132c5004545907600241d4815d02b60d6c05c8195004a009c003854514f201c434f8ce30b9218f454045459076001c29180b90ab2010444080710d3e33fc37685450005220641d80090752121423c83cd02ba056c1ad80b9032a009402082f305ce0f0c4408b330bc625cc0ea8209159e07dc4c948818786009c0208a270bc601c434f8ce31b8e311456a803f155920ee2428479079a001c0208a4514ae297c2f183c3144e294c17382ed0bf6299436ac351068a27d2322c2ed05e20aac14382b48b6317ec2b945778caa298a05cc04105e60bb432286d5149e02e42bb823514be085c5278a57148a1214176847905e20f341ca83c314b20aac1438a630576292c14c89a68aef02e41c186450a960d6c68e857681731b5452b8a450c8a152c003852306b612140ad84790906057441d85850bea02e40c98025079a00fc2bb85a7078629241d481a514b2106c2d840b9800e191441d85f50b0a148c24282f305ce11e410480b890771b545278a570c8a010417982ed046a297c10b85e314ae29142428479079a0f0c4ae89af0ae226ca36ac0410c8a001c291835b090a0bcc0ad82e708f2057436a8a6f009222041e6802f00d61a7465b8413107629fa443c06b1a72104a440c7650dab19142a5835b0daa0e0c24282f308fe0bb423c815d02b20f342bb8235055e0f9a43ec39915c1216e024885b082515de003852305e6056c173815d0b0a17d42d38577041206940c980248dab010432280070a460d6c24282f302b60b9c23c815d079a1b5441dc5850bea169c1048193004a069466046d58052152c1ad815b02ba1b540c98025007e20ec024806b0d3e1a743508ce3196e1cbc2098b27155a0f0c0c58c4516922ccc1d48dd10baa0fd241dcae115d2178c1e188159bb601c236ac0290daa2b84560873d8dda33646e346d580520124035869f0d3a33fc65b84130dda2b52322c211008229ec52d8b2315ca1b5459c804900520f0c1cc806b0d3e1a746718cb706ce139439e86448dab012401484130daa0ae41cc806a886f29bc5748adf086e2a2a409c54d0f4520264c588e7030a24d2403c8071012220c11f88b0901308f4120888a900f220444b824311211e9634f8cff0dd91e8e0eb85748d5b148c2d384fb0ae519161ee8a928bdb00fc70645b5875e10b22aec7a508a21e8a2a2c1d50ae90fe61c1838b1a322c52108c211077b0e7c1cb8a56855f039c06d427b8df62cca117c3bb0c8908462ae804104f6) (ReplayFast.packedGroup 6 0x46602e806100c6010c0d38a7b15722a4c57281a50231069e021806300c2017405b848508fe069c1f340b795222adc53b8ae100e200a40398215016d069e00d80010b0a14ac00e85510a1a01740308063008617bc2158a8b150e299c29b802900d61a7415c8cb70eb6069c2af8a9b0a26182454c442b80c601c434f869d19c632dc3b1877b14dd10a6002805d151a2be45388af5074a202c21943fb886e2b721b9c03d06e50826291820887a30bb423f8cc10cd62c0c57e86bf1566063c2a681950a460bc42418b0107f60f4429c865515e6113457f86150856181c28f862d107a15fc28643fb96060bb423f866907a22c0435f8ab30a4611e4241835b00c636bc003800515ee111c01d8af507f610a426584d9083228aa1e8cb010d7e2acc2a6852308fe120c3d18d810bea2bf42b083a915ee111c2148655147106460c88b2286e714ac10381b0848f091c1b2c3650306061c3e243658f760614411424782ae05640cec7d70f5e06243ef4191870a2c52091c2e708f2169c294864c80030004592411b8a3e09ac3654119805210cc03980b780161a72044c5410e8d021610a828d0d8634e40dc400782b605740ca80630049000600080e5010a001c53e82f305ce082c08c40758a4200e469a819e80032bec0428ad3000e29f4179815b05ce0574105808914ba00b4000805d00ea00940ca8ae707ba216c59f407580020214569800714fa29740ac803b15560e64290842d00e21a7c15c8ce30eb602d459883a9166e0f7437d8b3e80030214569800714fa0bcc173820b14ba00b4044815b02ba056458b8391085a02dc025806b15ce1a740ca805b1a3e009401d83ad155614841498b0d0d7e075c55d8075055a36140004119890a055c23c83cb015902de0428ad314ba00b4091408982ae11e40ae80151c1602ba042c00714fa056c0ae8193007a02145738545011200941ad8b171b562972044c0b700861514042815915f6046455d808914ba0d9421681d90759046605b8b170a8a021457380590ed22a52044c00714fa00f405b80430a8a02140ac811714ba0d9421683ad0a4e02240d940b7808615140428ae7000e29f401e848502ae11e40ae805d00c2297454a8abb079600bc05781f115f608541ea806b166e1a7435085270a9632dc37481b9048e0a342ea8b0d03b215d2042ca5d0732121423f8d1b01090226017819d04ee2aac5a0844b031502160038a7d007a064c242815b08fe0574012835b07c6001c53e815d007a12140ad8193004a0d6c23f8159085a0eb404483e0800f020405b8a950a8a1b2408c8a5d016e2a5404086d5166e001c014804900d61a7468f8cb70d3e06dc0c8848508f202041e8815702b2017402c8b1715760d942a186fd06e6076408e811b125a235c04286908dab29740148049101601aa364cae700b6001208cc11915a515161cc8a5c82332974014854515f502de52e80b3090a020423f80b71a2e001205bc39900e6011457380b7157600a4219869d0016085457d40b795ce00a4022811908661a7c34e8ce30d9232dc05d8289016d1b26272886282330e441d283a3162e2cdc1438b30816f1a7468f815b02b21b5c58b80610ffe04f2005c191159632dc0dc80b70232002a357c3a50a6e3682354c2151125191e1c888028b630ef42b1458382ae05644b388e3030624ba2bbc8d50cea22ca268caf5164e104c57043f980c6368a1facca110ad0f1657a84d116050e3e242847f07cd0d965738abb162e2c345928543072234ea0fdca5105ce0bcc1b2820f148a29740fd848508f20f121b2ca5106ca0e3c52f85e314ad0e3e2c2838f0a8e0d942ea8523000a0fd452380591496016c527805d14aa006c00e82e708f215cc1c182c314c60fe41ac4519803a006c2c2850d001a0b9c23c82f1090606d4310864d0c2a0fe632f80d70ba50d961c7800507ea291c02e8a5500b6293c2a18059149629145288043001a0bb4178851903ee0d9452681d914a60ac414683f9149e294417982ed14be08d410b869513520d142fd8a648a3300141fa8a4700b6293c52880430872297c1fcc38f03a60e0c1fc4439842e191c20943f994ae00141fa8a4700ba2954522804319d50e3e00283f5148e017452a805b149e150c5228a5114b6295c2f7838f10850fd600283f914aa01845258a5100c6293c10a82ed01660bcc11983f487f302cc041436583e20d921fac0b302b203740b9885e86cb07dc6ef8a4c849336f4364421186b60f82104c5fb0ae90696549821515c9058656082151511036e2b483e6817322dc42780871109020e242836d1a85010617982ed02ba056406d83dd046900ce1b68560800b001452b80b91626012c017804114ee0844041848508fe0f841f180330b222b840448161000500ce05c80410422020c003838303a500160038041042202e40418523090a0bcc173847f000a0eec019802f07c20f8c2fa856904120fe404483c314ea16445374033800a0f0c5224005800e010410880b90106121423f8479034a291452a8249149a0f3401983850ac215a40f883e3000a17c4532863d14c214741b387151a3e1b5c527808983aa01d2002c38500660fd4675872d000a1aa404442498172121423f83e105ce0bcc0cd82090082001c10880b90a32020a0e9c523049106960038041042202e40418523034a0e0c1c881d31632))) (q (ReplayFast.packedGroup 6 0x2bcc05a81cf15e235f40d38af7008e0a1c55940b58026087c579800d000a00f4561852100762a84013800b02b22b74024806b0d3e10b467183a9016a2bda0e6c54b05e60bb40e683dd0465087e00680050076004c550803d1586009c000800b0096069c57881cf15ba00cc2a381cd042607ca0e7c54d03ae082415683d0834f34d413d4013834e158400580130a9a069c000848508fe073411883e28027004c0d3800d000a00f4013800100160bcc0ab82ed15822b7c025838b0ac2151c0e68233019e01ac03a869f03e2338c6e680ac802701240d380270002002c0e785610a8e0734109801303e62c742a08dc083e7150c3af40138002069c00581cf0ac2151c0098523002a1614286800d000a00ec0138609009201ac2c8869f1546387458d41cf87160e6458941a7801a0014013800b0002152c0d381cf07520f4c004885b0841073e024854b007a00ec01380010bc2073c54e806b00ea1a7c34e81f119c632dc6e58413077615a455641cf8bc2012401e8027000218a434f869d19c632dc20981cf016a0d9c5678b33077601d40f88568839f00f400084e50a4206f456a8213039b004c00a852305ce11e42c285f50a1a10dc2e941a780160034002803d034e07340e78027043e089c14780710d3e338c67f81f3045a2b120f9c00d000a00ec01e81f3090611e420d8027000209ec207818b15ae18f4173847f05da11e41a884d915b60d1426589f8851f2b3c5848521052509ee2908d90844f120c23c800d000a00ec20d800105e6055c17681d705461b941fc82391a7a21ec42480fb059621ca10fc00b001a00140d3803b039e2a9c0068005007a00ec54e8521154a009c005800100e21a7c3508ce319fe1cbc6e5819f077607c42b48aad0bc630420f9caa500062c1c6be8b20839f0ea400441cd834e002c0068005007a00ec0138159153e2b0429080710d3e338c6c68ae3075210b20d3c87d00160034002803d0076009c0008523073217845528003050e04642908ab7160e1ecc3638d908233075c6d7400b80160ef400583991645002e08c81cd15ca073c58a800b0a86069a005c119039a2b94024800b005e00040df806b15a21a7c2958373040e06d467181e104ea09dc554818b1675073e08c81cd15ca01240058af9005e00040ab815d039e003402e81bf152601ac568869f0d3a081c6718cb7015e170c1dd8bc2839f0d6c08c800b02b605740e78ad1032600f401241cf8016073408c8ae515f20124017806b0d3a32dc2098b390d3e338c0ab80751b9607c41dd8dbb0159073608c800b06de0d6c003803b007a2aa456885210526073458580471572050c0388b2f0d3e338c05a41cd8232002c1b7835b000e00f4568852100762aa4017800102ae01ac03a869f03e2338c67f836706d2062c0d083bb08162cec12e80ad0a521894281863d0b4e36ec30041bf8a4200bc0ab815d033701ac03a869f03e2338c0a8c6a5015d0466017815102320dbc0cd8ae100922bd41ee8a911c4a1cfa0cdc15102322bd459385310bbe2b8402485b082a30dbc1ad8007001600f40df811902ae01c434f8ce319fe0e4c0a883dd00061bdc0f8841682a32c9c37d8af482330dbc005802f033600ec01e811902a217bc0e683dd0a2a06fc37d877f15aa2ab4299829316962c3c2b286fb03160a3c5a481cf04f507362f7803d00760d6c00081570aca34541dd80e5015a07c4038869f057233fc3ad86f70df61dfc54e853303162b5456c8ad70b0a18242948d3e82a3066c28a800b007a2b0c017803b154200040ab847f08f201c434f8ce319fe0da40c581a115fe03ec31e83c509be249208cc0710016066c01e803b002600bc1b7808105721d6c0e681190092054208cc2b90eb61a7c671835b00022b7408c8a9f0bde16142a8818b0efe2bac299852915da182428641518a2e1a7c67f81a10dee0bf415c875b0d3a32dc0a881f30d5e1e0452185dd03ce087c11341cd95862b0428a85ef0a6e157a0cdc02f06de0d6c00381cd0776066c16283bf00d50b160ad815d0086012401281931581066e01781cd07760dbc1ad80070336077421582c500d510ae1dd83bf8d3e338c68a42c582b6055c0ae8159008601240128add0f621f3c2f78d150e321cbc16241cd86de00bc005815702ba02bc0f883bf039a1bda1dfc00102ba055c057820706b6001c5618ac10bde012429b856287270eec215436f82b20efa150c1f1015d01360268af2834f009c6a6400b800a002c0d3805b06de0a841c98a6f15be34b45744393800a069c02d836f00160a841c9802f0a6e0014021806b0d3a32dc3c08447042e353457944478a6e353458c4393800a010c57c8a7b15ca2ce4014888686df00140d3805b00160e4c1b78b1514f62b94014859086df002c0d3839306de14d4026436f801600140218af3162617bc1b743938c8e2c8c1c98b1286df2c5453a8b1300520e941b74437886610a41ac443388fe0bb417884830c2a18f4334442b8a2a0d9a214c5850cbe17dc2e942a185420e4c1c88b2285432c541d28b1284432a241508ad4834f02f4005c00500c6017400581dd01c221fa0d2c53d082606f41108a8c82332b9437d8ae880170014031805d00c2010c214811900162a4c1d28a90801706941d28ab714ee2b840148073042a002a0d2ca7b15722b940d2802900e6002e005869d0f65) (q (ReplayFast.packedGroup 6 0x148c2a58041002615ca020c52303f600340e9803b007a0aac5318a4d14920a1c525848505ce11fc17883e700820464529864504fa0a44132889a8097294c0fd82e705e200ec01e8a4904fa29340f1895e8037006c0258159085a0e5c1c48b128037006c0258159032210b202bc05703e501360c5826b0df1012e1d6801b8002121423f801b0bea0f8200dc00b0096295452883830002148c0268a4f003616142a380bd00d615d40ec8a4d0072303c3628715006608bc6e5406b8a8e00042c2800b14ae29440fd83830a46056c173815705da05740ac8a5300e601ac0c98207007a1464012834f06861f5c234836480e707ec291857503b6064c103803d036a01cc310404d8016012c52b8a5503f60e0c0008523090a11fc0368813009a01ac1f086090b0a34fc039c63d14a6294417382ed06a229942f88345104901ae5298a4d00721484242815b05ce11fc178848304fe29846e486cd0e3a0da40c5840b02ce2922026c0010a46204c0058a630a7e002c00081fb00da293401c85210a9a065452b8523009a18f45298a5105ce0bb41a88a650be20d14503404d94a6298c526818f05ce0bc4241827f14c2185430382671b92206c362871f0a19012e00081d30ac100ce01c8521033d006e52a8a5714be293c1c28d448027055c0ae80a70b3e02a2005c0010016006c1c181d300261582014c08507cd004e00d835b0026001c02682f302b60bb40ae802900ba0f7443e8421004a08d410b88168053006c1c180010016152c29182b3071d006e01480330002002c00d804b00da2b1c00981590a4206fc0238ab50d7e2c14216829307560504551404b809a00cc0148b130036004c000800b0a460b9c0ab82ed02ba2b7c024804b03260dcc10381d9015e00bc58283bb00d61a7c34e8ce3196e0d9c20982a70a3a2c6458e8b1b074e16142fa85470c1218f42f883450a1a0d44412404b805200cc56f80490036004c0df8ac68053006c02680130016056c0ae835b000e02dc012802900ea0d6c003815d02b600940c9804b005e01ac34e8cb708260f7403940758326055c23f847902b201240238ae115620a1c57184db099a1fdc3e187dd03b6060c16c882080530d6c0098007005201240228a8a80530d6c0098007009a05740ad80b7004a064c390801b0016000401485f503260d6c0098007009a00bc035869f0d3a338c65b804b00ea0eec6e5836702c20d1a03ac01306b6001c00580010326012c017806b0d3a32dc2a5804d0a46055c0ae80af03e215cc03a837502c206f40dc8541051218dc56c404b82ae0574560804b016a01d205bc01b001600041ad8013000e01340ab815d00860174042821b0052081c05783bb005e01ac34f869d19c632dc3b0836709a202dc272863d037a2bbc57484e70be216ca05bc02f06ce139428e81bd15d502162a585230bea0de42b9402980e600a4268802f1c4901ce0ab815d15aa00b403a806b03e21a7c0578ce31b9900a60ab815d0bc600a40f880af0776012c2098d9b0da5012e560802d0896372a014c43900ea2b0200dc0010016121423f80051a3a006c02e804b1a82036a00dc04d00660014021801b003a0004005852314ea00a4035869d196e02f402d8adf0826066c58c404b80260134019800500963474021801d00160bcc176800700c2017411980e1005e01ac34f81a500e629bc5358a67010a29ca039c2f105da0ac40ac80b715622a2c1e180730f3e219411488a4816f054405b80f9150d069600081d919820e3a0a8ca8f01f30f0c35440b785da0bc415e828d05620f0c452404b80860074589800700c2017405b4033805e012c019406d83aa0dca025c01301f2000400585f50a8e06940d3804b00d61a7c67f8ce306da01b4291848502ae11fc0ae85d10b223534272853f07c637cc0a880010b0a0b9c0ab82ed03e2081c0cf8ac115b234fc1228429054a0d4412341a7800216141b6848508fe174c06783e2834b055c0ae80a90b4a029a036c5470bea1614284850b00da1c8207cc36d0002002c2918005003a006c07c819b8b0a17d42a3850d00db01b42c282e708f210cc32f835881f3012c03586a31a061a7468f8cb70d3e001402680130002002c291848505e611fc17684790906066c11c81a50a9a017c6a684e509da14ec53f8a97157a11c403982210d22075437580eb0396097407c828905820d142ba85fb1699066e002805b033506961b683fb043618620cdc5911a9a14ec574406d890a11fc0d285d2809b01b4579819b001600bc0268549035d0136036848508fe073c02683e10036007400082e708f216140d38358809b073c017801300da2bcc0cd804b090a11fc390806b0d3a32dc68f874915ba0f8c0ae815b00260654012806d00022bcc0cd800b043e2bf429d804c843f0b9c0ab82ed08f20564660823103ae10a43b98351078a0d943ef41cf80da2bcc0cd802f035f36b458041a7890a11fc21481a581ae0f8a0cdc39115e901b60d7819b00ba2a341ad8013000e2b74005800100da2bdc1d481d315fa00bc6e1406d83360d6c009800700ba2b74024800b0a960004017806d0d3e1a746718cb70b92069457f8afd0bea0de46e8419b86b6004c0038add0092056c0ab815d000a00940178193158614840d7819a816b0eec1504013802606bc00680050076004c550803d1586009c0058001043e) (ReplayFast.packedGroup 6 0x13362ce84370c9511be501846f13d1132e23986b2890b0c8c32e829c885710ac4f442cd86560b3223cc32f199d09c613886b488e30c141aa446f857e2742225c319063e27aa223c4a30b36369221fc67900d90986132826119f207fa21dc2fd0875098e3048e070c65095e13181fe8233095c08c422b880610040cc407d845601f2190c3210b5a12c45a3443b8d721af435a86dd05bb0b7412f81fe85370c8c315829b01f106ce01e8527036510de107820b086700f46c7427d807a00ec13e442b8c5628d2214c32d0169080617c8200884f0c3c311849f0ca1108626380d9076a33c220bc50309f618da11ac197032a08d21c9c5cb0b9e143211cc39304710efe1df818a80fb01f42c442f3880e121a128c4c5198a0bca0e9c25103a508b613f852b045902f619386e101790f4619883d0858b0b145014413865e32c21fdc49d07950fe61978ca687d7131465c43d5865e33321e9c1fb05e90f4634082a0858b0b1451e43c5898e33121dfc2791be10ef66b3800d1aa10e9e2538df104f219421d0c12d12d90e4e2e7876f04650e3e0998d92871b175c6194381854625b21bbc37707c90dce084814686e30e245bf436f9a1e359c10743698812121a161c4c502fa0b0c6584367896207321a9c06d12a50d4602f8860814b0294252862e868f155c35b81c900be112213dc4c7067a09ea177c2ef05090d1617d82f911d50bce1518cb0858b19cc51d42c3824e0a8a160c37507550ad631f8cc50c410ace66283588543170415042238166088a158c59b1a110ab60a1817c855704d41bd844881df04c407740bd817a0892153c12d0b5d0a960938cbc854703546b842a1898619aa069c0d701a50a56231814c850706ac086828285271b7435e428f83563542146c4c7197109ee3a0805b181909c60f282f4848f0404012423186ba0faa117c2550c2908b613f8281007e06c2114c2530049089e0b78c9b0076358a110c4f509e218da108c35d0421087e02f87408437183c2864209898619920fdc07d03dd07ce0d5820c83ab131c19e866c8217119c08541d3866a0bd20d4c1a903c507462dd85bf0a19068e0d181e2839f0c9c5fc416582c205920e6c3271a95020e2558082837f0c3464841bb809e170a092c4b5024903e619180f8835f0c241a941a7873a36d20d2c32f0eed06860ab873a83370c1c0b640ef898a03ba021c52b008500a6138802883230c246eb418b894e302a0c0c0630e9d059626380b100e632e42a7863682c30cbc700415d8976119426e415182de383c055412586521962091c30f0222188c1404119838635aa07cc4b1128103be19c80d9030103862aa843f04b5036e1888380817b32b432d865708de0a5435a40b7861a05b205ac68519d1029e2628085819a32c2041c451198501d6199870880e7131c19e866880db1704058406b846a08e403b8bfc80a30c2c5b5827e809b12940b7404b867a2b32021c03d040e06d2020c03b02ca0744302402981de1832013c49d076a359200dc43b0c69002603085810011002e0308009887a0492003c001090a0bcc0ad847f05da0574005800914a2296400d8a4714ae009c0208a5506b60e540038a4f04660854021804b101e00a4012404b8016010452a80270002006c0038a51148e293c10a804306b60de417682f30466056c0ae802501ca1e5a021c48508fe07341f340078012002c52c8a57004e07ec000804114aa0e541ad800700da00ec5268a491afa089c52940418036020a013c00b14ae006c523800914b2294452d85ef0742009c52a80510a6a1fbc1b840278012002c52c8a5714b60e84528801b148e0d6c013800707aa293a013ca5914ae296c1d08a510bde07ec23c8483001a00ec1d88a4908360f54025840f149e283c3f885330a62298c52f85c5054a357a00dc00b0036017452a800914b20164525842700b6293c2a1847f090611140218a51000211e452b838d1a8a35b41618a5f0e4e298c333854f0c32084c21484d914ca132c51a401b8012002c52c81fb000211fc23c815914ae136c2668395085a0eac1d8835b0a96009c00d800703aa075c01d8a4d14a635f4524402780020b9c176858304120d5200dc35b02b229641ca842d099a056c0ab815d0ae2009c01287c30fba060c00d402794b229440fd8479090600ec0e68a490836297c20785e31459006e0c9882100270b640ed400980360d6c005800102ae07ec528800907060ea452b8a5b0bde14540098007004e00ec01e8a49149a01345308529008201ac3ab86fb0abe297c29985851a7e1824531406b99c633fc68a8033077607c405640418002002c004838300360ea452d851506b6004c003802703f600ec524803d149a0134530852900c606545288a570bde056c69480990082297c29886fb0fe21d5c2058cff03420974312863d0a06180409140419b76006a009c3a914b614545288a570bde0e0c527853707aa1dfc5238755196e0f7402e8a4f0a6e0e0c528815b02b2297c305821700a606ec1ba8a4b051204f2004c01b0016002452d82870a960004291801314a20bb4178804100ba0f741558a5f1aee033c0358119056a1ada035ca630a72292c0ab82ed05e2056452782bb00a6085c14c86951276060c4774041801600040048a5b090a11fc0e983e680130ef400440138012002c000801b00260ef452d401383f6))))) (q (q (q (ReplayFast.packedGroup 6 0xec2082c38b187902de2b580b6814b00c405283e4816f06fc5cc40a580c6167401884c502b20f9c23b83b7045a167418585fd03a6152c15a406f96ee0e245b8406380c600c426284270c46127c2fb83e70902044420f4063806219e4264806f0352041405b83f90cf200c403781a90bee13141f3848104620f9431e80a5032a156403184e91c12160411740a5816e19e4018806f035217ec0f080a4816f00c4262841300de17dc275867903520f942fd8de119da173c05b82d70b2106a62fb85fb06ee08641d885f707ca381400d84c507ce1204118863d045e38246588193035108662fd8218848b16040bd422d861e19420d4c2e905c209fa05cc25503a102de0568baf18922dd41cf80b8814b378467685910b5e31245ba839f12dd01be0528031016e186411685f90b8a16fc2dd81e1035213140ac82b5035611d4355835b00c634fc274806f045d08b605280b70c3213140ac803107ce0f942fe8477076e152c0d5c30f035502de05283f9016e16ec2df84c5041a129c2f8420d861e056432887fb0569029616b8031098a104c10685f9014a33b42c882190ae208a61da8368843325b40a183b0841b0b5c05b41ab856a1942082ce0308d502de1878031098a05641f383e50bfa11dc1db854b0ca21e5415a40a5861a0e9a018c0b7061600c42fb8105014a0b54116834e814b0c2c05282d5069e0cbc1b74105806206ac2fc80b7034617dc18581d307be16ec2df83d9020a17c20e9c193079506ae05b830b00620f7c2dd85bf07b217dc1d383690ba20c2c1d381d305d606aa0e9c30b04160a3c10741ab82b20c2c1d38cc9056a05dc0d587ab058505de185820c8227129c32840b7816e00c42fc81130432091430e4113816e00c42fc81130ba20c3c22383da82270c3c03e83df07b2074c12281e10be20c3c1ed86551be2383c0d0835f01e205dc3fd8380820b1954253835f0b3102de16a803107ba17e42fb830f074e111c1d6857105ae195a018c685006202dc2e8822907f200c405b80d9098a0564114830f084e188c24f83730b2a33140fd85f10c32044c0824229806202dc16a82d70be1041606a80d102b20a8c114840302ee04120e9c15903a50dce2ce842686df0c2c16a86d11ac20dbc1de805906e518760f0887e8ad70e7c1c58c6c8797065c10541bf87122e02018c3cb006213243428de10ba20b5c30c84c5042215ac0df8147026211aa302c4070c8916be2d7862d0312115c42945d78916122445e43cb8d0a0f2a2b8c0ad0c5a15c41f685d7188515c64288189115915ae26282110c09159e0fc81f7176d0f6e2538226853b0c8c14e42d38c5627f214ecca30539094e0c48856837f18140a74031806215c41d680310ae206fc16981e1060608646f586b6837f00c42b885fd07ae0f6c1ba835b0b1a001c18786430c7a094c16b8619037e0a0430285d084eb122c2448836806300c41d68659006217ec2b3856b04ea138c18786510c3a215c2e884c50422326428681890f31196601884e3197d17265a883c7171d16663108650850b061443540319bc200c413acccd045b0cbc0d8c86b027b061442b4031827a37841ba83db07ae0c3c01885fd0b1a16742cc86430c7a001c0d88253045a0a140a283b0806319e4187837500ba0f5c1ad85fb07520da46a88005006205342e880d10cb100c602e83d706d23544002830f06b60b2c37286350ba2354406c80d10cb209d46aa85910b9200c232cc2a702ee332209ec37500ba004408683cb06060b542c38ccd028e0cbc09e46578b2203642e843cb9bc217c21b4c4a30795094e129825506d100c65d78bff00622dd46258c2101122fa232ac157094e121a30cc1930c3109f613e80ae8c8f0264012410584a60412322c2531b1518fe0c28187121918b64558189109d16ce26181d5067a16040be424785ae16cc0ed8193048d18a631487d5030a1ee2314c1870c21091e01d82468c3306540ed46118c22251a30ac615128e06144864615830e18460c488de8c1f03c42db460b84a60a1213ac14904ea0532302c10d02020a8a177c25b09fa1022106cd55041a082c01d82ee8be325a40c488488bc304c423184448baf0f1c5d645d58a4e30222e8c84d0312061c42345918b2221d2114ccc904520bd22e7c5c906ea172e70888c68b93132469845c3929e11444a6404d813a01322d9c2d7029e078414381468b63061c43545af93f6115c4f8459f88ea03d22c8c871047a21ba2c4c0cd1c05160e28484f70c4915fe6d986db039915a624f84c30d261924327861b05c217343354565863612d4339863b04860bdc0f381cd0f0e1e3c66f84e50d36080412f83488ac70cd40534561819a1d422a2c2cf06ad0216262832f0109150e12784e4838f04cc0e382b6853f0bd414f82328567055c159453f82da1892159c4a7056514f6050853b820e05a210dccc50436121a29cc2e10c9914de1848cd08a6b18440cc4533893e193a248c2ff0922209a289c4a5020e144a08cc129023114a638880f88a430d5c16c89788643079c190443b823a0a6a130c153087609840b145198e4a373c325451781021daa136c2f704d9144e051816a89db0dfc03244e78a3e067a1d0c2a307420092272c1e705fa1a32128c307199506862628157199212940d083b5198e094226cc31305e90e3661a838d186d134630984070331) (q (ReplayFast.packedGroup 6 0x5dc0d4809d095a06742d483bf031a1aa42628cb904ea196c3c6872909a6113c30e86550f390efe082800484eb0c9c191880c841b0cbc05a4177813a06740bb8675041a06346cf827482ef00140ce825102ee02cc1df820d07c619bc00a80210cba038c27084a8877f063408283be82ef165c0d4800502ee0f7c5e5820d0d0a0efa1efc7e509c218820bbc3df0b2e05da106c597000a17140d4809d095a16a4106878d0e52134c2828532841b317c106865a8a67134c2d7842c87bf0f7c32b4509859e1b420d4c7ab0b2e1f942d481850a120fb421687ab000a09441ad865508c60eb42fc85f501ca02cc6d481a90a8a1912284c19d000a1f6c34e8185020a1efa282c44f0ca91386128810507c512a629980ae88ff0c145ad847087c720ac33a8844878b1e6c33a87ac86ef0c1423c401b8036197214fc0cb0c0906762708004813b001412888448047382c2c684a9000e3312002c0051be6027400286230a0a13dc011829f0d261a040ce429f878a190c284419d90821a840d44023908213fc1ae83690d3e008c2618561085a195c0d483310cfa0c241bb86ff08c61b3c33440d9810a1eaa04ec0050a6e027414f83e301b236a40ce40d989320364173864e87c70014284829f8a6e0014311866107c6135c42086b3033a11fc3dd8561053d11fe0c4863687c70f1466281570cf6067204ec00508fe141427b8571078a169c29b835d07c621042c183cd013a06a22c1c537000a11fc2b883c507c61a4442045718a0a13dc25185a68a6f001429b867d000911fe002847f0986195a284c4c70b2111fe3d58597000a0f8c27f84f708fe15cc1c4842c88ff0674198830509fe13dc1a782d90aea1a921f1cdf300090a7e0c4879a81b312642b84005800a13fc28285d30f5603641ad835d019e1aac1f183cd096e02740bb884080470fcc1f68838800b001401183df01c909be28284f7062a026c2d385830ca1008e27f85050ba6001423984b710820f7c23f80d90046142401086af062a37c40a881e90d6a1a2c19686d1053e0bd413781988d6b321c348400589fe14142e9835b06ba0f8c32b80cf000a331424c86af10811ace330865681b30d6c1ae84c501b20f8a348c6910f35188e32a86228d5f141427f85d319da1aa234fc69f0f4d1aa63c881850f251a961ad83ac8d430cc433e8ce88d3f0fc43d0469d903e061c3ed46958fc206143e3469389860d6c00e835d004234941f043bd8f4e0fcc3ce43b7877a0fc41db438986b61a4c1c48dfa8d270d6c1b88c628b0732fc0b685828d23061c3c946378ac21e42299c3130c96167429985828b2301cc65c8636878b05641e243bf8916138440f42738b3636a2128c35b06ba130c2c8418d891a122c3df41058d0a062c30b8da90b3a0c5427b85091be2041407b80b506ae0944391831706560af41df82730c3a19544028811106a207440c87d905fa079c31d824f02aa0632333c04d0136199a325c3130b3a192a270c4a309c11a0604d8df50b4d19b6342859d1bc9199e2d38da88c6f13fc28486370c66197e19e8e008cbb0b541ab45e18982178232cc49f0835195e0ab84a7198918b63de882f010e20122f8c77109a513861ae8a1082bf18b40af85f109c119561ad83aa8c8b1f343d787c1195e1eda316c15f09fe13dc1ad83ab0ae5001600e80151a9e00120afc61d02bd188e30e88328c4306143e5451b865a349a0cfc51b033d15ae1ce856a8c3b16bc30e461f87362e0a30ec35b0c3a2e041c28b8a8c3b0e641ad838b18c1181619c8cb08be317e410845cf892e382a108c4b7042116fe25b84868b7713fc27b85728b5f0e741ad85ae86e30e7c1b845af872a0e1c5bf459989ae1354662459786b60d7426280cd07c516462e083e08ae312e46624569882a0daa27dc4f109f6169a082c307168901be082806e8ab3061449344e98e8a134a250c49509b50d96184834e833b0d940ce437389320dca235c217136d10e60248438888b010c07344398bb610e2219c8b30306215a1b9c30906e5067e0fc819e84971b9c125441f860e05a2209c4970ee50fe625d832f02f90f961da8d0087b309dc21943cb84d62f521dec8b907da23021dbc3f3116d0dde184864a86e71a1c326436f860a161a186c2430691086e1da84c702b215a405880730b42165c2e6821a856b166c33c8648854b0c2434282b0851f0afc1a442558b42187c32842458c76079c38981cc846b0ca40ba4105873e0412085c4a10215046616881188207040c152415d892a0572035c23500d508c61858c8a845f0c8c4d24219819a0392106c3270fa5074e21e803083a30e5c5cc41a9899206a20dfc017001a02ba0d6c1010c09006e342801b01ca03340d5cde10c2906a61b287d703121eba0d1c189128d05de3e581850fc9044649980b9830a2392052c4ad095e12ac4a8401b9bc2006a031c4ad095e21b2028c4bd0889006e00d81b08063018412d401b814a17e403186790062044400d81a30b7616fc2fb84c500a21aac1064051861617dc0e985bb0b7e0d6c0bb86210616074c0288281035a02e20bbc14112d9006e18585f703a616ec2df84c502b206ac15a8475094e128c355817706b606b40e882cb003608ba088c111014a018c18585f703a616ec2df84c502b200c411481ab056a11d425386ab02ee0d6c0d681d1048a08ba088c0a50bf2) (ReplayFast.packedGroup 6 0x6e62e0859d0bfd004e19883090946004a0b7c31102dd01c625b82e2809f085402781b880470e9403840138026008a22ec0130a090f8e00983e287cf004c1f343f980260fe21dfc013077d10960098424877b004c22e41a580260692128c01304a109be009826e800b004c002421b8026086a159c01305650e8600983a0854f004c153438180260e021c9c01307250b0e00982c281a7004c06942a380260a8a1c4c01307790d7e009838886bb004c1af40db8026036a1adc01306b9065e009835a804b004c012419580a636c20b5c8ad10a2060c432411b82d205ac170847302f900d601a811a83270c9c65a40138ff6004c0c98013032e12e20c9c4f9032a142c0c98d9f1bc21894089818b0bf60772009c4db0025128623284a089b71f240c187fb0fc6143424c84db0a6f12ec3b64533985218f461544018a06169a124c19f03f2092208dc0eb02350f9620083e482270c54089427784ee363a283c96911ca060c499409d813a2eb224ac0370ad10dc61cb8370821719c4085447d8cf211f21e2c4b90789057e195815e84eb125413a42558946095211ac4b5046909861808260817b18ec05e432182aa159216ec2fd06410b6e16d82dc8a0b0c24198802286b3045c1ba40238cfa0d6401145018cf20ac222ec67b08b9133e18985a517c5004e009882889830b8405343a788d2354a1c6c4691a25065e0098533032e1fb42608013032e1fb417087a90a0e13e404d804d074d065e17087a90a0e13e41c681970136013429b83a78b4e0e9a0cbc38d00261ea40cb853300261306260833d0a7e37fa260c013099e13021c6c38d0a89133e24c8504874f0e9c30c438d8a660b8400987a90a0e140427c833d0cf6198c26784c1094e026c02685a70ca2185c1d386190ff215d41c643a7894e194427c850b074d15162a287fa8a7f126429f45458a66004c2a284990d15151629980130a7f1a2c282c5051a25136e25d84db0a0b140427c8195032611a428245378ff2090c3f441978fda1fe43d8824103061fac0cb87ce8a670b8429980130f5203940668c2f09810e9e1d3853e8a671ea428384f90ccd09b615f824f04d914360c4883e899f0af426742b5892a11946a9423389460ad20cbc195032e0ce411945058ae6077227fc4a702d513de127801489c31a3c49844cf8c321fea009c0130ff508ce0658232802706540c98012898318a43f987c28537045c14d44b982ae0c54664447d8b2a12e4335847308fa193c172858a89730b84175864f08ee162a254c05900c21aaa082c6e502090fe600b800d07f1047e25d811e88ff03344b644718672032c0bc43fb847a34821fcc4bb054e03140bd435986b219a20d2c30709361c0464d83f907c606921f3c4a304aa056426283e508020ed41f38d79077e0fea0d0c32f03410dd61ba805088bb12e424c866906b219aa212c5cd0b8e0d6a1f1c077007600121efccb105c205ba1e2c49909760c5464d87011c1e1ddc0be807700090d662a7864f0b0a0d621dfc5850aa20d6a08fc49709bd0016002811e8437001410d4247800a091a1d0c00507410a9e00282a6870300141c04393800a0e4a161c0050585034e00280d285470014151406b800a01aa06dc00501b50ef60028cf487130014704435f800a34a21aec0050c350d66002835886b700142864025800a0092164c1d90ba900b60168088855f33b4216429f8a9218c2078c0f1198e0b8464d427587fe117420c401d803a20244758183126d09be002808f0c8d094600280950ef1091612283c707822ed2122cc7307862ef2108c8eb0b26248a00ec01d030a061c473401d91b2062449a4005803a21041088005030e1f92108c5970f550016002882a83ef12b40d4c3f30be207320cec4c1053d036625c8664800b007442080d9030a1f2c3d5809b0009036606c87e4831b131c011415f85923412085c4ad039904161968cd281570c146f540238cfa342a00ac3270489001600a82a5000a1eac1ad83ab09fe13dc1d6857501ca02cc399866f002a02ac040846319ba0074420835d09460c241b4867d1bd6161c23c858d00461a540858105030a1f42085c695020a0c040c287e70afe1f4a082c7cd0f6a16b432240a981960392002c833002a02a42dd8005071102ae1ae83cd0ae20f3a002c01d108200141ad83bd07e63374212869481530a9400a409d83fa07dc62140218b26073a00ac35b000a138c00a809d020a09ba00ac09d002a008405780e6813b0d6c002835d07c213142718015004202ac00e884119b61aa200ec211000b0074002809d1082055c2cc815e803b0274420846d000b0274420801d092e00142e785f70ee50076002809d108202a434484ff003a06346438471065633dc085819d0c06081c0ee87fc833b0634054809d10820014344835702be13fc27b85f508fe07642348578821700740108005013a21043448c8708e20cbc157810a831b005401080af01ce1eaa054c0a9105505de3378c2e82170d6c1ae8d3681531eac2cb87cb03061f9204ec0050b5209440ce809d035205dc05484ad06b60d7c3d083c50f36122c18f865b0d2206243c687910e52134c227861d0f3a042c2f0855c815300142e28005031a13840bb86a9033a05dc01080150152063433781a9065e1314238817d099e0efc32a8274877f19bc0a1835684eb18743168bb4831b))) (q (ReplayFast.packedGroup 6 0x46e11e82f704ba249423789e912a60d1408d8a3486a728f431d81e7047a0bdc18d815506a619bc49289e90ed636a412780810b1a07d21a9c15505c7097423789e9077e13fc387420383ce08f437986ef0dba1c3c10182e3077d05c61a9818302e1095e11e82fb02a61aec12b816286a70d4c268c9251bc227421a9c92504ba129c18a8c9b0ed6134425c823b12f10a861508925030619e41a9401d803a2892294c0c9004910ee04680a10299007600e8a02869316944924345863e14a2172c24f057e10ea00ec5a91b720074162c09b042216e44a942118306249205ec5ad096a0b940c9401d803a171451d834512a605c41088343124a26f433985ad0692266c0f380bd05890d2633989870b26021c2bf84b10b122792108c673068a0c7c1a489bd0e1e337c3868cad0ce60d9c108899b058b164c2c542118b1224720b8c56312a5007632982c50306194c00e85c1124500760c184b502e217141a288f5003a084412085ad03ce171e2bf8193010237e22e2c6530b83367c6f081eb8d1607aa2dcc47f019a16e22ddc5ad048231522d4c5a7140511c60f185a903b5032e23880cb0b73049c096835d01bd16ce01280c901b90d261868349048225fa2d7c56112a516a62a68d4719ed13b606484ec8b4f169c2b08a3c8b4f132c2d2c18312a5132e2548924821b0404086802489531dac6f88d47097110462538cbf1b3e07ae6d484110315030e0f580c284630bac17482d7046103ee4e880fb145d10de23f80cd0952132c3be86aa85cb02cc07241ed85ca07b40a840e3819a038a213c3130ca2109c21b459f8626168c29286508a9331c41ce8b8c899b2164338885487b30f64495435f85d61332150c315094e19e42e082a10c9e35ec304835f0a9218022a2c4c30a891666676889089cb0b6c272459193da042c44742d385a627622bec0f91285155e04289fe8aa702144fe4543810a243229dc0851411077e436867110d1070e0e181de8183030406380248a5b164c28ec3f107921b7c6d943c989161ca438583c887b319c4493420b8d0a0c24325859d041e082c1ec81d90c05142604d891689ff0c9c31d854289e70bac05a44e189e62f8226fc0110a75137608384de84d300dc13441059b2e04121a8c5eb06a1134601e852c86170c2c6c441a1810a06820dcc679037101d60f48074892b147424a421b893e086a159c31505650fce50683f3144d0c7618d831d12790fee31d83df83ce08e21dfc2f907f508e61808153049e138203fccb105d601fc1ef403f836a00fc01e84fe820b13cc1df4051865a07a42b28051020a08e2241c8d50ce2234a23ac9550ce2255a239c29913510dd605083748797099c1e5444987fe1962220c4731b31107e27a857c880b07840ed852717c10dee241837a820b0f7408243b798820d4463e85df19050d462ed85e718fd072635b8de30aa607242ab835086f7134417a437588c60dd21acc8b30cee234a179c319063626aa117c15b05e504d61b88dfa82570c7c193822e80ff11dc03f40a1826a04aa048c09101410aae244848b1439052e155818510ae052c2cc85091bba1b4419684a503d2055c6f8876b09b203fc09f81451ab20244012837f08910aae26e886a825704ac012414b829619bc2cc8ca5062213740cd84410e661bfc2538df10ed6378464a864d01fe02441318357004a0514155842d10f20d8443d414b913216640cd88c70b32325446a8ca50b3216146f880ff0ed60244220802502960edc0bac46306f5052e26e859910d60c942208df101fe1dac0488025026a066c6528c950b0a12bc2eb88d302161e341bf872909a6113c2e5814b00a2112416784050b2218ca0b7cc171185052e0a585990882137436087291a1a10b40b780910b3d052e09580ff029505be220841f02de03fc23a84770b3e07ac03f80b306b205d22cfc4631bfa00922ccc4dd0b2f16c445944dd89ba129470082e91c0604c406883a109be37b226ec1610803094c459429f9be20d5c25b814509b9096612c829e852f00a414b811309ea1002296c52d0086044a2cac6490c2e09b21e2c14116d10ce619c83c484af337c17b831b03ce095c27240a1814200922c8c549075d14f616c89768a27126c252831101b6326c00b84de894b0c4429e40f58b5a064a078c09108ea0e8415380f48127131428984a501e225b404983de8883041c050841e831b0cf40ac8309031a19f40b2807d088201ca2c5c08719f91616253866c8b07169431741a1865e13140d083a51961024e04982a68a77094429d404b83aa0f74025435b893e0d6c32445398102163431742a18cf214e4150447d8b7211f22bac5690ae90dee1bd83aa8147024c05180248ae309443b545698a4a148c089456586fe01420b6c4c102d9046e08d8e03020e03fc2b2411b82623804701811b05d20b840628c9b0b3e094222ec4a7098611722b3c129026609422b2c0c5017e00922aec32f058504e606281388a8b127c22e453f9b3a1dac6f883e30ea1137624c868709b914363a883dd0b65142e24c868309b9141608b847e89bf03fc1d040bd817a1b621dec4bb0936137a19bc337077913e602e874c89b71264328409d8ace027225cc0ff04a10c3617c830c87b704bc7028147017e03141c440f1898a0ed425282a302ae03c424341a1860e06821d2c31507b50b8e2c6866f1b51) (q (ReplayFast.packedGroup 6 0x128c1fe8083039a1662007c161065e056400d84a3061233b4262855d076a331c243800f081206642818d72818f05c442b40838f0e1aec3818491076602041e6401b84ba05246f080830036184205fc8dd0312251205bc859031222d200dcde104ba052405f8d7f01060b54063825d1bba006c0848105016d0426211844f1976170a082c25d1bba006c25581fb0106237c4ab89550602021c2d6894b045e163411440c7810621aa05bc25d0292020c49c40a981ca031c0fa40a19256027c48340839bc2020c6bf863e813f047408140839bc218fc16a808302460ba41b240839bc2061448d825d1bba07ec05f80a11bc2027c0c280a902161e243c586990dc6249c0f38325030a12bc11f85ad032605cc1128083036e189c315815f120d02a66f081851255028612e8ddd0035027e0c28de111d9025624a8ce704d101ce05b856b070e187a031c4a70242044a010c4c307d1006e00d8149129e06146f08920803706ac10581490142006c03182d5060601cc010818500c635fc16a809507b2249c0c288ed030a0c940e4892a80c700840c28325029635fc6f084cd10aa212c0e488588043008416a830300c601ce2c3835700e60d3a031c93905aa06bc23a8957064e07244aa402185aa052c0d781df10d20fc4031885d004221b2039c2e905d608c4039809f0152083a050c1ab035a006c0c280a11bc2245a050c105182604f204ac1091ab6022c04a80a1028d06b60d5814910d6252c00d8105876a06b42518105019209bc1e6422387c6053210ec46305810846246848911b506ae0a481aa810f0c042c980870a39041625e84a304220412105c9a303f705246f0893d030a23da0fac26f01cd05260fa8085029107d60fa88a08333184c0cc414983ea05244e2407d8ea2131c19e81fb00fa32740ea41f5843207d2102c9fd08aa27c20e4c23f039107d60a483d5116507ce0b784d283cb18ac454410b8216249a0e8c0cd098a029c23f82e1024e04b412884df00fe0e820e4c4ad0b5a164c2f941b982e228a20cbc675031224aa0a4c219029105c6066847f024e04b406fc26f01bd05264508de104a504e64cb84571321046e24684891235040e31580f90e62020a080c8c901f2229a07dc4b5023a18ac14e40c5818a0e541cd8548818b07445c5409f812e07ca026c0cf072608da00ec04d003a167404f804d003a0c4c0b88685017e1ccc1af8354803b01343c281f50a4207d400e804d199a08c44bc40a9811a06b405081c909da0d72039c3130c7a0a0c13f8281040e040406185b2803b36e40fa80e7010219bc03980a9147607d4042804d0626161c00e84cb13a226f44a982ff0b5a31bc130878703ca1aec0628491145d031624f8426815328ec026801d03ea039c16c8085010219bc189858713d2132c51289d1137a254c17f8493049e16b425a8c6f04c21e1c3c686bb0d8212440b18a2f01ee053c0a3845f022e10ac11a821d090901ce02683130b0e081c4bc82d908e1007603985a7009a00740548a05017b1a14058c35709e6082a054c1b900990076150801c813f027c1e740738946013404f8582809b266c05e80c5054a280c0818589017a0314039830f020602a405880fb063e0be431d82b10cde01340a989e9146a26f407c81e7047a1e1c3c583450d1a1b8c145822301c9040e06280bd054a0d22026c073061e0314026892481f702f4039830f018a140451e40c580e60efc05e80bf8d0a1972058ce05025e04e416580bf021a051a014c029040901ce4cd80bd06fe280c1a48073017a046c2cd80e501ce02fc062809907120b1415381030292051c1748441055901ce05e835b00e61a1418482a5016a2d1435085870e660c5c4e8892512f626f431d81e713d228bc11c8a2480e72744501834900e633b44de407387ce0d6c1a4807308960bf405e81e7124a054c4f48a3d05c603ec127863b0cde046c16f84a30b361bc42ca4073817a19e423e865f00e602c411085bd032e1824119811a87cf02f41a48cb9077e166c22043bf9406046e08d8a2486930d6c1a48a0286b702f41ad837f9bde25e21adcdf502e328940b88a02858b166c16243538cf211f403980b10a9e0d6a162c26f079d02f605e8a3a85431a8451e40bd83ea02f41848deb12f102f605e897884db119c0a740bd83ea0b6418487330cde11e40d78a3d133626f405e895284c318ec4a989e902aa317c1948dd284af13fc3c3422f83ce08fc2e342018602324a0c6c18d0ea107be0738d4704dd02f611f81e7017901e60f78079193d07d650181f519da08ba0ffc2010a7207fa0fac25703ea0d0400e895302b2128c1da80a7019a13142c4847f09d60b8424381271b2e0f9c2044105876a041212bc1f50b5d08be0fa8952820b08bc25e8d5d1af204141bf8256842312fc25183b51af208bc1bf826f19f507d60fa821080d30e0c034425784de18ba0fac315009a28941a083bb003900fe18a84a71b6e00fa0b8c2c50237046c0b88ced0b4905c649284a7062a326c3b584b9018e039208dc9bd023613440c1821912a5046e4cd82f702e20c6c00e82a1047a079c08d8493010e060c51e863b04ae098438783bf0cde18ec043815303ce27a44a9824f047207d4517858d093e130432742038712052208dca3d06a6046c33782f704ba249423789e9094e0c5464d818b0a2e03dc30b820304d9) (ReplayFast.packedGroup 6 0x113c00780e501ce019416c811080cb088c0a74061860e33740ab8df11c1e1dac20880ff0116094403082cf05b204fc1a5829705ea01e40608379075e01942a6857480c337c407f876b04a2053403083aa81070b644ba402d801e24ca009c0830042003c00d830900260a9421486850e4602d42c383570e66146418b80a11be236a40c58145027e185c1318bf3068e14cc60d8b9d005a3232050c0a1017203544a540a1822e24fa009c0210d42006c0108309002602840418cdd020604142578155001e0aac08483290236042c5188361142d042e66e81090556042c091836112ea37ac4dc412392de37ac4d8411b8c760bf40108df1003633740ab8309001e289c6f483f30216278414b84d3136a093c3a1832d04e104265198a2906c22862082ccdd0212272a050c0130ab2020c009811b030a24ac010800f014223dc10e810a81430c246f588e480270084041800f002633740818087820a252a009c0830042003c05084bf0cfa004c5df894b11be2554043893c8143003c01083090106028410882cf026e352414a80a4821712b40d4842c814b255c4aa893d03ee2522050c01b001e008449f82fd0612255c46f8955128612b40a9824f002a24f404fcdeb126502264ab857d129d020e0418021001e006c184809f08521a1439180b50b0e0d5c3998519062e18d40508df11b52062c0a2813f0c2e381c60d8c8d173a2fcc0e58039011214ca050c01b014a03540c280a081ab237c4a68957127a0fec4a140a5927e0614085409f8036003c0108083024600fc06a845d014a04940958a370042117451f8a31013e37a44f6412b85fa1dac04083090b260fc429683c90f1a37a409589771bd626ea095c12b13c603e4519412b861204ac16c8deb08e104ae4be809f12c504964e98df10ed612e4040845d0b260fc41e4878d139e27544e6809f024a073c4e1862704160b3c0e340d592aa253c6f8876b0972020422e859307e20f243c6895701f20352091c1230ab2020c0c28021061204ac0d782d911c904ae050892b059e0ca40e48d4911ed048e041800f003624fc4a784ab0916255446f894d07e213a449840838106003c0108cdd024637a4096812b143904b666e8a208257008422e8cdd1452027c4f0412399ba252a041c021001e020c1528917030a252a041c0210612020c09181af05b202e2091c1850b0e028648d80a11241045e0c2890081070084184800f0036252c49f894d129e255446f84a30106255c0d782d91265020e1fe808306ce03e449e8c391285045648a89051232244c16e88f08217240c47e88ff013e23e2063c9fb06c227c2010c0c7004222ca084c9cd06c22722082c94d06c22522081cdf10ed605d425c40d5926608ec4a140d186320a3a063c021001e16c2010c4a9004102a616881c281270464054407d829a051c233811480df24c41498200804f003c00d893e80431854007c00f031a031a007c0c7087e0084049816f001e367c0108093015a33b440383f517590086063833d098e003c0ac801b093a009c146842100420f942ae807d0456043c0b282f5069a053c01380c702b2131c00783e5012610840b2833d00360a3424e8021045601f417a834d04f60ed4233850d07c2101443f4027801e056401380c7001e006c0378d9d01aa075410d8159093a00842018421067a131c097812d09d6041406886410712107206ac159098e0f94084406f818e1084049800f0206201c0ac849d0042131c1f2833d0ea2119c15680d5021207540708d9d067a131c097821f04421e0c0f0806f10ed04261da84250b420da2082c4170a6a0f4a081c59b06a5031e00780c70126233422f83ff0262159470180d10405031e0638d9f001d03be1f589dc818f031c049888c818f024c46a81490126215c0638153012603e43c384ff19da2262063c3eb115102de62d81f91861024e2b0809302e202dc0638ced0ac6040c4ec898901de26aa081c08513ad03be19381c9041a27b2063c0930312003c0b68563120d02de049800f016e27bc16783da816f024c05b856313b5024e0b8800f0b1205b40638103012606242a94093864603bc474891311e6024c0e48909041a247a081c0c70b1202dc2ab40ef833a2482063c0c701de18ec19180f90f0e040c0a98ced0292093c17f868d010a26b40f3898c8207031c007816d0a8503be29d80c7816e18ac07c87890dea05242828738816f0624007816d1255024e0c4892080c70bdc063400f801e14fc00780b701260e94701876b062a129c0a8807b1be203fc70781590036132426281a107020484031816703d6062c2fb847a8127024c00740b783a2003e10c80b7001e04140c4818d115d003e05b865f0432003c6768105031223340c68451110622b4448843f010e22c205bc219003602dc444885302a6062444f88af02c2233467680ee816f0864007810507d602dc0b088cd065e2354262817d022e040c45440b78312006c05b8883113a22b431d84c519da32e444888a302560f7a082c21910ad040611e80c7857e0d12007c171018e003c0c4818d116503be44a83eb1192229c12b8100801f111c063818902a605c400d800f1112227c46488af118a05844668ced07d6225416e88a6801f0fac0b880c7001e06240a9801b016e220c44e88b1095a0c0408288cd027603bc45184f711210416256801b113a)))) (q (q (ReplayFast.packedGroup 6 0x464168805f01460e3c0e382590151017e0138119062a0ccc24d842302ae07b40a88d0700f610242df405181ae01d2014cdf300c9009e0328df71142009c03284bb093600a418a8df100be2fd42858227078900a60328027005219bc1de402980520194013853f0a26009c5ee807d084618d40d2880718ae01fc0394029804e01940d288b2804f01946ca889900d601944358d9f005201440c58da90ca609747038d75004e234a028c63b096605546f880ff062a1c040408d9f06360bdc33788d3048207343c3878f0d363484028888d194a036c036807f80c622a2036c1330c7612cc0aa82f704ba108c12081cd0f1a1e3c46188c70d36123c1fe8d210e0a21fc15e84b7076607144188166805337c418a87010682055c0368073031636a46f9802880e719ec46a406d862a0cdc46a406b91660194343829e80cb003c468405f8d0609ca028ccdf09c9003e007805f00a2062442b807f001e017c02885b0801f003c04d806d00be0144142400f80ca017c03586850162003a035c065121a017c04d8585001d01960468089013601fc02f800f0ed637c407f80910336378470781571bd2019419680ab03d21b4426c806b028a18340898cc101a6146c37280730b690196032805f001e052c4668d2f0bae12b404e878d0e5207ca04ec05f01f21642046c05f00a2023446a407f80be01fc007409180be3294007408d8122023204dc05f00a222ca048c6a10a7e01942cb408d80be1a84028840080db01b41bb805f00a221fa044c05f00a2215a036c05f001d0196028805f80be01940a4806c80bf017c6f081850111017e032805f1141022e03d812080f3153415b406580f2019402f848280ff022c07f84dd00fe005c048408b894a0b0c174831102d203c464d407f898a041c07f84dd054601fa03cc07900ca022a03cc05f00f1022e02f85768113017c42b407d83ca2352036c05f10d5019603286a100be0d62032c3d10cde01b423e825d00be19bc2618d7b0ba2062c1598d9f1c0d00a619f802880bf0224032805f09520f64042807c81131a84032407d830a11d2032c05f0952019433b86750312061c05f85611251017e02f820d0cde1ccc254811080bf017c254819700c900860108a0880cb12a4486821901390186153817a80bf017c0c3805f030a12a4486405f895210fc308401f803e022a028c065030a003c00985b900c2351c028808b12650146028800f0026017c030801100fa039c04085b91a8e0dbc032848d013e02241988cef126502264a1824f05fe253c4ab80890f0e1aec2488163129a03dc136808d057a0a6a028c065030a014404d800f066233bc04289328137026c028409f829224fa04dc0650ac20272028c09b001e0144216830508f225ba04dc05100ca06244f8405180ca003c04f80cb014a003c04f80cb03d2026c03280b5060a0dbc3688ddd065a02ac26780a1030a250c05c844f08aa115c4a7894d06f6112409f805081730c8c032800f095a12342698743019e32b41dc8cf2816b003c04f80cb013a0192052c18512ad027e032818500ca026c04f800f010a1234052844f08aa115c4a7894d07fe127c499841b08320b64399810f0c7a10ec6b0409f80ca027c0c48a08813f019404f809c81430fb41f9409f813601940c484ad00ca12344d68a0703521624102409d830a068a04dc065030a062400785b9017a251a032c00f01360192046c4670405022e16b810d0615019600780650b72239446f81871bde2432041c0130a510196007809b124e019402f8db90106122c1f884af001e026c35088f7125631bc3c6872909a6113c47282d9029e053407680608107003c3c2850880fb101c1ba4065801e026c2dc88de80bf017c04d800e80c3039c6a3835c80bf18542dc800e80b7090403140278ce616ea010c42305a5006e17b80d080270234061400f8026006c00781851271004e00d80210026066c476401b804e061400d402d813a000a00dc01b0042004c0cd88568037009c0c2801b004237bc016401b8042017c032802105b2009c009819b00360c2424f8365059a352418b805b00c2022c0c2892700fa020c495408b88be0ffc0a785ed0831020e0aa8115039223da03ec9030416072447d4065804e0614016c0210026066c47240278042009c00786850e6624ca013c02d0042009c33e873280bf1514009405b83c6076c2a68cf70032003402f805b00fa03742b98255037d01861848255036a00440f7402780c200841848013004e0bf40cd800f12aa255c46f893d095a054c00a824f12860b34499406180420c24007809e8027004c4cb806100260084342873312b50186030801311190186009899d00360084009808300ca113c030813880cb022c04180211be233741838065095e1224009801b132a0fc41b084d313221d0c0308cad028a07346a489808117020c010845d0026267a041c065030a004c4764065801e24e4009c0130042019403ccdef10fd019600988d3003600840098065001e37c43b5886b114203fc03c808305b206bc16c82fd095e055446a88990652072400a88c3049a093c05188a902660cac6914083802621fa03cc02100260c246f5887e80cb004c00781b080270084009844f0106008403c8013089e114404580e50206039c29e80648117004c22b800f0859020e07280e70106019203cc0210026) (q (ReplayFast.packedGroup 6 0x15bc077801500be03d451388d301420f0405f800101da2e6c5d3808789ae03946a3808681ef09d451840f58ada005402f852300dd0056292801501ea0dcc03240f5803600542928372802b02142b7801d0a46005403788c2802b148c037856f003a27d42918525093202942b480151a2503c607685eb0bb202fc5bc40ef810a148c292866f182903b605480bf1709038e05880bf18cd037e0588bec808b011463480b1172503765e481730185036e0a085670ee9036663e80bf173d035e05e80c1171d035605f8c8081a705cc5f540cb8072000a022c0bf008900ae0158976818731cc63281d317dd02d605a8c7b017e2e7205ac0a1007e2e5a059c023187e02fc5ba409180ba021a03ac2e10c7101ae0548b8880d331ac0588b94808b2e1c0548b92805f07840c0807a8057258c315897c8047028401f8b72801f003c01180450299003e5b2802317fe02d40228bdf001e2f3c5b2802b008e008c5ff840f00d1003e011801f00462ffc5b280b516ca01145ef804700462ffc0178091180a1494007840b00d301a4035400f84f22d940228bdf008e008c5ff86250c12301c00780698e6e1a9c03440458046000c0228ba90786039c032807519ca230a022c0b31802030c5b2802f00462ffc01f8069008a01245e08bf707c61afc0a740c380462ffc5b2803f0d461cd4035840f179e0f8c07282a900c902d605a80028167156c011801e812310340d3871b0e6a01aa011c0cb08d22d940598c01000602443ad82b90045024604880d317f602cc60085150006032c1ee8ce1180614c406140d381660db403d40cb8166300405e800281672d9400180cb17f602cc068c4690109033665b81c081970ea400180bf16c9031e2a88030802b118400a4097812e219a062c16b00e6219a061c3830abd003e1c1800e80d70e0c035403f873a00fa060c39f007d02fe1cc803e817b0e5c01f40b986c600fa05ac3a3007d02ce1c8803e81630e2c01f40ab870e00fa054c385007d029e2fc84e0814b027c11640a38cfe0362050c395007d025e4298183115d0246072806480db01b41db8091076e17742f28c50811b01ec1ee8600810f152c02bc05704b5020e043803e80a3006c3438356803f01441d8803e8027004c04b80e6803b0fbc01f401381ce006c046838d0036023407280c90626004c26d84b717ea3074250801d003e381c12d8dd100f5007600d80cd18a61c5c2834013840e163400385a3003612dc62980130f0a1c5c5fa808d06260e3460e84a1010630bc6a3863d004a182c00e80c713e9020e689838d028a024c072857b0106183c03d409f811a1264032407d80fa2332043cc97010d01ee1d6807b007d01ce1b0803f807e22ec21680730a6e285a04ec43310d5026e51f8ba513d9024e0f18d8703b5024662685d9189d023624c801a8117125c1da85be8113138c3b9408798b20e2c5be408580360192040c4990b3d01ee1b8807a80ff286c4ef862b143d01ee09a8399070a2e0a03ac47717550086169802113fd01ce2b080ef007e162403a847f024e0fe42b8801d061e126450c867300e6090425d81591222284c17d8345057a029c0b88d130b72038c25082e9028201ea03ac08513e101ce3ac84bb02b201d42058085014e11fc0b885890b72038c0e882e905c201cc21b8d130282050c03d8015135901ee13e808b050101d63ac82b5137101ce24c83a680df125c6d24027804e233200fc0e51a8e007c041406d86a20edc2f185ef191d003e007845880d7003c22d4063801e0fda02fc00f1475016e337875280af0f5c19d401d802a006e007801c802b37cc02b8015147224844e781530306253c5ee875913ce26ec27f823d0e1e006c3398537146d005602b805b17ba1d6429b805f002a27544e089ef147e08f4031801b0cde057408f8a3300de28a2031c9c1147e1c3c66f8201037100560a985370eb22f7400a817709621d6417c806b0202018c12189be80d71d645ee83f913da26ac12185ad039a079c0c987870166337c5b48201024e037c4f0401589620bcc17c89a313a6270c11e81e70ce616b40e68015068a1e2c1458bcc80bf0be44958901120e23dc49386730201016e02b849900b6017c0c1893f12ae36544aa82430ce6018c4a1806b1296024c499406b896e0e3415784a106c2253202fc05700b6054c17c831d00be24fc4ab893d096208f40f38d9512aa19cc0e6801501ea1e1c3c780b319be1a6c1868cb305b5017e02b818300b724ac48088df00b60554258831f09320be411e81e71b2a249c1908673039a00542c987870f1e245c66f869b03fe097c186405b9b7223da02bc057001e007424c85b91832003c00e84990f0a0e3402d842d0306246c1b0891680b71e140434057930a003c02b801d00be016c2b0899e80b71d645ee806b133226744c4805b1301017e02f893880d719cc4ce405f830623b202bc00f1b2a0072028c0c5073e0e642a4403f801e2852014c0650936009c60e88cc804f009c6fb8064804f2284013866f08da0192013c065004e00a45a1832d0d0e379c6e24029805200fc0328051004e0ce443588a905ca2352028c029007e019401382130042276450483391b3e093c25880f9128e27ec07d8789023a0ff434c8431085e114c02b403f9b3e0194028876b0052019401f805f10fd014601380db00a221fa02fc0270846) (ReplayFast.packedGroup 6 0x2fc054801506862d7403d8523017202842fd805700660a444ec4065800618f405c400381a2000c05880e500ca03d402e825b011a01ba032c0d100f6033c068800300f617d40444015815202fc5b84001802a000406b80d88003027c0328287000202440348b6316aa25b40b980e510d501a600080650122017c05f8287089e08a4056854b06da25b406e805b014a02c406180e5004e0312030c06900af02fc03540558a4e01ea024cb71170a07e45b3403b8a96016a008c54700b5002605980e701ca01dc05b8013013e01ec02e803b1be202bc008803d0162096c0c082ef0aaa07742db806705e20bb400482bb005500ee02e8077002600ec25c80ae803f0f0405e8c4c803b03c401f801501e20122001c0810156000c00f80b100aa0074030807b0a461e0c02b806880c302c4143858100ce015e05b801680ab02ac001801f00de034c0e9807a802f009c00b807c803718d402b401787d60272001c0ab000500365af80bd16c1000e006800301a601ea001c00d00061ab403d4003801a000c2bd807a80070074006801f016a000c29580b700f61e0c00d805b0a9a076403482b707c2110c03e400383e2007c00e8003031e003405a807b0a461e0c00d805b0a9a01a41f0803f0a5e015401180b70c7a1204022844d0c0e005c28f86c50d2e13bc65b81bd017616ac144809a802f032c2738002801b007c05a800d00de15542a5837d016e005c0be833500af01f40334017801a01bc0408096801b007c05a808100ae02c4014825b002e003402e806080af007c03c858d000e03940648056803f035400f805b0a96021a06ac5fb003d0186030809c81a717ec067c06f00b502862fd8782810f021c0508087019e02a45c040cf817e021a04bc029013900e601c8096810b036c04240a381460212045c08b01090226044808481871284042407180e20212060cd95010902e62098084816f37cc04240b589aa0212059c465010902c62308084815b12dc04240ab8d060212053c67b01090296344808481031a1c042407989ae021203ac497010901be00984fa80cf019c5ca80bd1745019e06080d480cb344c042405f8ee6021200ec01d1185016e2bd800f0ae5013e1958cab0b0d011e22281dc808302a45ae401d803a234a01cc073118500ce2bd82d1001e00b403c8572805b15ec007878280371d740078be0802b03b407c400f810a148c00785251829003e00780850a4a03ba007c523002a006c0168341001e316c29380030a4a32141338039058e3722016c01b001e005429385230a4a15b434580a50ad202040018c5b190a01bc13389d3005a02b46218343130608fc6dc89a0805b00b462183431305006e00780150a4e148c292801b006a000c042806f014a15a40408041009e00cc1338046806700cc5d84041814a02b4023805b04ce09940208bda80b702b40528c5d079601062328040809f00cc5dc40498bb600c2023c9850b26272a01ac2a9010900ce1e381fd1329006e019856d00be15bc00780150a46149402384d700de2c1c5138073006a0244143801b178a034c232894c808f15b4154805e806715b429285230a4e00540078003014a274c1338c47006607e41a1824a807f038c5c8402380462db2019c039006602dc6e48c4703f2321201acc5901622df200dc17f09b5003e01f800f0286013a007c56f002a003c2938003007e051401a8525008a032c29180f9033e1b3438e80b117ae006c24a4035807e0db40a2844f0a4e005400185230a4a15bc2788047190a030c01a8bd8808f00540eb803f050e013c02385270196000c0078067033d011e024804717c9013e01f81450a4e0054001852517262d6401a8b5e807f149c00a80cb0006003c0eb85230a4a15bc27a850f00ea00fc5c78b8b033e1034366871d06d6006e00d805b00c900fe043803f184a31cc0cf86c5196e144463a83dd178e013c0dd80b3051215042f48c791aae02d2043c087007e02c4630408796fe02ac5c540238162308a007c0150a4e14942b7800f188e008c61f8031050e2f9c01a814517a500d620a803480b7006c2b7801500b60eec29385230a4a06442b484db0932020417082e7015a00b42e488ed007e0914143809102f221740c1888280eb2e4c01f8c7680b7005400d856f0776148c07c83c701ee02042b480ac80632dcc0588c3a803700c400d40418026010426d40318062126460e403180b6075c00a85230a4a15bc00d8c150cde00c45c780f9007e021a018c4f109ea1494291801b017218c42b4801307760f1c2c9858f006201a45dd81bf0e9900c62928523003602e426d8c150a4e03ec2ed807500061504278850f031e00cc3628cb7032a1d2c3038bf10062011203acc27014e033c03a40fb801e063c01986c5183e143c2a0874b0c0e311a07ccc6501622e3a07bcb5101622eca07acd470e99016e168805b0ada017c2b78073002a149407a841f00d203dc04d40f58a4a15b402f80ef8a4602e633d8c1480b715b42b78073017228c42b6805b00bd02e62b6856f0172075c00a852701de03d400180b301ca017c23084f8816702cc5c58c2503f2092421c821518ea0f745e340f581de15bc05c81d7002a149c01f802300062db41248215042e2d4c1ee8b9081df15bc00a852301de00fc5c740ef8a4615bc2b6805f002a021e0008c89010e31ca00ac5230ada))) (q (ReplayFast.packedGroup 4 0x5640ab815b03de027200dc0170096006a00cc0e10032375200dc00d012d005601680110411004e04f805e801b027c040805e8017009c04e83eb0a1a006a003c00701be2d7a003c0bf0081001603d843d000a06042c0887f0432050c042804f0a0d0016059807b0e0e10d421e81810b02002c033887f015a031c07285b7005601e43324003802a00c2000c0030452034405880b30006001403d800701a202c40598003000a02fc054800101ce00542f58a27001a05145ab801300aa00f40ec82c904ee06cc2bc8057008a0b2c2a38415014601fa009c0d10152000c05880b3000a001c05f804900262652006c00701a202a400180b10166001400080150bd6289c6df80bf001a2dea000c0d1000100361a189f4800f034400183c10001001605e80f50302351c114877d04b617f403684fd09e2289c026801f078201cc616846b191d000e06880bd017e02c42c6800700060eec03a80e701ca001407a818100ba1df412d85b716ee2dbc1378ba10a5e155410b80f30bc6019c00680630532014c066872a800b039c00183bb01a202fc0548065008a00145ab8037092a105438d86b100a2050c5ae80eb01fa0974135804316cd01465ab80e501ce0eec0a38b7b00b20254074826e800b034400180e70132023c07280bf015200140a28b7b00a2) (q (ReplayFast.packedGroup 3 0x1dc02c80050af600b4007803b012601840018083007a0d0c01281290041001e06880b1001a001c00980a7002e00241f5863500cd00260068001028237c404e40078182034400580a70029001601780048003034406080090af600cc02d8011005a003c01d84fd0a9a01c400c800100de000c026801d00c2001c011803f042e11ca00cc0d1016600240608011007601c400680290032367401c401981a20024060800b807600b4030800d0162005a004c07b01a202c4006800b00320344004401981a2003405980b1003e022c00c8067003601d4068800d016233ec114818108fe37d40478d470a0e091c023401f801a) (ReplayFast.packedGroup 0 0x1a800d018202c406880010286001c07380e5016e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23355 : (runProg 6 (evenMask 217) (s23355,get4 s23355 0) p23355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h34 h60 h68 h76 h80 h88 h98 h103 h104 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s23355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4316,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1117,Z5743,Z1117,Z1117⟩,⟨(R u109 Z2115 109),(R Z7506 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z247,(R Z4799 u8 8),Z247,Z247⟩,⟨Z1356,Z6090,Z1356,Z1356⟩,⟨(R u109 Z2322 109),(R Z7806 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3299⟩,⟨⟨(R u76 Z488 76),(R (R Z5124 u60 60) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1508 29),(R Z6486 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2514 113),Z3591⟩,⟨⟨Z776,(R (R Z5428 u60 60) u124 124),Z776,Z776⟩,⟨Z1815,(R Z6849 u68 68),Z1815,Z1815⟩,(R u49 Z2682 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4534,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,(R (R Z5804 u60 60) u124 124),Z1167,Z1167⟩,⟨(R Z2188 u98 98),(R Z7571 u88 88),(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R u126 Z2990 126)⟩,⟨⟨Z290,(R (R (R Z4835 u8 8) u60 60) u124 124),Z290,Z290⟩,⟨Z1391,(R Z6186 u88 88),Z1391,Z1391⟩,(R u109 Z2362 109),Z3353⟩,⟨⟨(R Z534 u12 12),(R (R Z5180 u60 60) u124 124),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1564 29),(R Z6602 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 (R u34 Z2532 34) 49),Z3642⟩,⟨⟨(R Z907 u20 20),Z5510,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1835,(R Z6870 u68 68),Z1835,Z1835⟩,(R u126 Z2777 126),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z4700 u60 60) u124 124),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1210,Z5879,Z1210,Z1210⟩,⟨Z2232,(R (R Z7661 u88 88) u104 104),Z2232,Z2232⟩,(R u126 Z3197 126)⟩,⟨⟨Z329,(R Z4872 u8 8),Z329,Z329⟩,⟨(R (R Z1434 u12 12) u20 20),Z6350,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,(R u109 Z2421 109),Z3465⟩,⟨⟨(R u76 Z595 76),Z5248,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1606,Z6678,Z1606,Z1606⟩,(R u49 Z2590 49),Z3756⟩,⟨⟨Z962,(R (R Z5585 u60 60) u124 124),Z962,Z962⟩,⟨(R u34 Z1936 34),(R Z7083 u88 88),(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R u103 Z2821 103),Z4168⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4773 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1310,(R Z6018 u68 68),Z1310,Z1310⟩,⟨(R u76 Z2275 76),(R Z7769 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3245⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z5079 u20 20),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u93 Z1484 93),(R Z6418 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2486 u80 80) u104 104),Z3536⟩,⟨⟨(R u16 Z682 16),(R Z5343 u20 20),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u34 Z1723 34),(R Z6773 u68 68),(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R (R Z2652 u20 20) u60 60),Z3818⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R (R Z5677 u60 60) u124 124),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7312 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2849,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4336,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1142 u88 88),(R (R Z5751 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2133,(R Z7514 u104 104),Z2133,Z2133⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z270 u8 8),(R Z4806 u8 8),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1360,Z6114,Z1360,Z1360⟩,⟨(R u45 Z2330 45),(R Z7811 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3310⟩,⟨⟨(R u76 Z497 76),Z5142,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6506,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u113 Z2518 113),Z3596⟩,⟨⟨(R u16 Z793 16),(R (R Z5451 u60 60) u124 124),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u34 Z1821 34),(R Z6854 u68 68),(R u34 Z1821 34),(R u34 Z1821 34)⟩,(R u113 Z2720 113),Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4542 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1187,(R (R Z5815 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2199,Z7615,Z2199,Z2199⟩,Z3015⟩,⟨⟨Z295,(R (R (R Z4846 u8 8) u60 60) u124 124),Z295,Z295⟩,⟨Z1401,Z6210,Z1401,Z1401⟩,Z2382,Z3373⟩,⟨⟨(R u76 Z541 76),Z5189,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1569 29),(R Z6618 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2553 113),Z3677⟩,⟨⟨Z924,Z5528,Z924,Z924⟩,⟨Z1852,(R Z6947 u88 88),Z1852,Z1852⟩,Z2787,(R (R (R Z4038 u8 8) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4752 u8 8) u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5962 u68 68),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2239,(R Z7667 u88 88),Z2239,Z2239⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u103 Z333 103),(R Z4888 u8 8),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1440,(R Z6369 u104 104),Z1440,Z1440⟩,Z2435,Z3491⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R Z5274 u60 60) u124 124),(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨Z1628,Z6690,Z1628,Z1628⟩,(R u113 Z2603 113),Z3763⟩,⟨⟨Z983,(R (R Z5614 u60 60) u124 124),Z983,Z983⟩,⟨Z1948,(R Z7147 u104 104),Z1948,Z1948⟩,Z2828,(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4780 u8 8),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1323,Z6034,Z1323,Z1323⟩,⟨(R u76 Z2286 76),(R Z7773 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R Z3260 u125 125)⟩,⟨⟨Z406,Z5096,Z406,Z406⟩,⟨(R u93 Z1489 93),Z6434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2492 49),Z3547⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5370 u20 20) u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z6798 u68 68) u104 104),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,Z2664,Z3825⟩,⟨⟨(R u93 Z1070 93),(R (R Z5699 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7336 u88 88),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2855,(R Z4254 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),(R (R Z5771 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2152,(R Z7541 u104 104),Z2152,Z2152⟩,(R u113 Z2934 113)⟩,⟨⟨Z281,(R Z4815 u8 8),Z281,Z281⟩,⟨Z1370,(R Z6138 u104 104),Z1370,Z1370⟩,⟨(R u45 Z2336 45),Z7835,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3319⟩,⟨⟨(R u76 Z501 76),(R (R Z5154 u60 60) u124 124),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1534 93),Z6530,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2523 49),Z3619⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5470 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,(R (R Z6859 u68 68) u104 104),Z1825,Z1825⟩,Z2738,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4578 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,(R (R Z5847 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2215,(R (R Z7635 u88 88) u104 104),Z2215,Z2215⟩,(R Z3046 u124 124)⟩,⟨⟨Z299,(R Z4855 u8 8),Z299,Z299⟩,⟨Z1407,Z6242,Z1407,Z1407⟩,(R u45 Z2394 45),Z3417⟩,⟨⟨(R u76 Z545 76),(R Z5204 u20 20),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1583 93),Z6634,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2576 49),Z3719⟩,⟨⟨Z932,(R (R Z5548 u60 60) u124 124),Z932,Z932⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),(R Z6984 u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104)⟩,Z2809,(R Z4126 u20 20)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4759 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),(R (R Z5982 u68 68) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2243,(R Z7678 u88 88),Z2243,Z2243⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u76 Z1447 76),Z6378,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u16 Z2455 16),Z3498⟩,⟨⟨Z618,Z5302,Z618,Z618⟩,⟨(R Z1654 u88 88),(R (R Z6723 u68 68) u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2613 113),Z3774⟩,⟨⟨Z988,(R (R Z5644 u60 60) u124 124),Z988,Z988⟩,⟨(R Z1974 u104 104),(R Z7207 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u103 Z2833 103),Z4196⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z4785 u8 8) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1343,(R Z6054 u88 88),Z1343,Z1343⟩,⟨(R u45 Z2312 45),(R Z7797 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3272⟩,⟨⟨(R u65 Z441 65),Z5106,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1494 93),(R Z6450 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2506 113),Z3566⟩,⟨⟨Z724,(R Z5383 u20 20),Z724,Z724⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6820 u68 68) u88 88),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2673,Z3850⟩,⟨⟨Z1095,(R (R Z5714 u60 60) u124 124),Z1095,Z1095⟩,⟨Z2044,(R Z7374 u104 104),Z2044,Z2044⟩,Z2860,(R Z4276 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1156,(R (R Z5787 u60 60) u124 124),Z1156,Z1156⟩,⟨(R Z2183 u98 98),(R Z7545 u104 104),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z286,(R (R (R Z4823 u8 8) u60 60) u124 124),Z286,Z286⟩,⟨Z1380,Z6158,Z1380,Z1380⟩,(R u126 (R u109 Z2358 109) 126),Z3333⟩,⟨⟨Z524,Z5164,Z524,Z524⟩,⟨(R u29 Z1554 29),Z6586,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 (R u34 Z2528 34) 49),Z3635⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5496 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u34 Z1831 34),(R Z6863 u68 68),(R u34 Z1831 34),(R u34 Z1831 34)⟩,(R u126 Z2771 126),(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4608,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1198 u88 88),(R (R Z5861 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2221,(R Z7640 u88 88),Z2221,Z2221⟩,(R Z3050 u124 124)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4864 u8 8),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1411,Z6270,Z1411,Z1411⟩,(R u109 Z2411 109),Z3451⟩,⟨⟨Z555,(R (R Z5219 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1593 93),Z6658,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2586 49),Z3735⟩,⟨⟨(R Z957 u20 20),(R (R Z5569 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7013 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2815,Z4146⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4767 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1293 93),(R Z6002 u68 68),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z7697 u104 104),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3234⟩,⟨⟨(R u103 Z346 103),Z5058,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u76 Z1456 76),Z6394,(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R Z2482 u104 104),Z3527⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5318 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6756 u68 68) u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2617 113),Z3797⟩,⟨⟨Z1030,(R (R Z5660 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u103 Z2019 103),(R Z7267 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2843,Z4216⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4790 u8 8) u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1349,Z6074,Z1349,Z1349⟩,⟨(R u109 Z2317 109),(R Z7801 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u126 Z3292 126)⟩,⟨⟨Z466,Z5115,Z466,Z466⟩,⟨(R u29 Z1502 29),(R Z6470 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2510 113),Z3582⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5409 u20 20) u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z1798 103),(R (R Z6825 u68 68) u88 88),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R Z2678 u124 124),Z3857⟩,⟨⟨Z1108,Z5733,Z1108,Z1108⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z7493 u104 104),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z2871,(R Z4298 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4328,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1119,(R (R Z5744 u60 60) u124 124),Z1119,Z1119⟩,⟨(R u109 Z2116 109),(R Z7508 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z255,(R Z4802 u8 8),Z255,Z255⟩,⟨Z1357,Z6094,Z1357,Z1357⟩,⟨(R u109 Z2324 109),(R Z7808 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z489 76),Z5126,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1527 93),(R Z6490 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2515 113),Z3593⟩,⟨⟨(R u16 Z780 16),Z5432,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1818,(R Z6850 u68 68),Z1818,Z1818⟩,Z2705,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1169,Z5807,Z1169,Z1169⟩,⟨Z2189,(R Z7597 u104 104),Z2189,Z2189⟩,(R u126 Z2991 126)⟩,⟨⟨Z291,(R Z4838 u8 8),Z291,Z291⟩,⟨Z1394,Z6198,Z1394,Z1394⟩,(R u126 (R u109 Z2363 109) 126),Z3355⟩,⟨⟨(R Z536 u12 12),Z5183,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1566 29),(R Z6606 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2549 113),Z3645⟩,⟨⟨Z920,(R (R Z5518 u60 60) u124 124),Z920,Z920⟩,⟨Z1836,(R Z6872 u68 68),Z1836,Z1836⟩,(R u126 Z2778 126),(R Z4024 u8 8)⟩⟩,⟨⟨⟨Z88,(R (R Z4725 u60 60) u124 124),Z88,Z88⟩,⟨Z1216,(R Z5907 u88 88),Z1216,Z1216⟩,⟨Z2235,(R (R Z7662 u88 88) u104 104),Z2235,Z2235⟩,(R u126 Z3198 126)⟩,⟨⟨(R u103 Z330 103),(R (R (R Z4873 u8 8) u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z6354 u88 88),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,(R u109 (R u103 Z2422 103) 109),Z3471⟩,⟨⟨(R u76 Z601 76),(R (R Z5255 u60 60) u124 124),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u16 Z1623 16),Z6681,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u49 Z2591 49),Z3758⟩,⟨⟨Z967,(R (R Z5595 u60 60) u124 124),Z967,Z967⟩,⟨(R u34 Z1937 34),(R Z7087 u104 104),(R u34 Z1937 34),(R u34 Z1937 34)⟩,Z2822,Z4170⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4774 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1315,(R Z6022 u68 68),Z1315,Z1315⟩,⟨(R u76 Z2277 76),(R Z7770 u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3246⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5083 u20 20),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1485 93),Z6422,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2487 u80 80) u104 104),Z3540⟩,⟨⟨Z696,(R (R (R Z5360 u20 20) u60 60) u124 124),Z696,Z696⟩,⟨(R u34 Z1725 34),(R Z6774 u68 68),(R u34 Z1725 34),(R u34 Z1725 34)⟩,(R (R Z2653 u20 20) u60 60),Z3821⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R (R Z5690 u60 60) u124 124),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z7323,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2850,(R (R Z4242 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z4360 u60 60) u124 124),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z1143 u88 88),Z5757,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2136,(R Z7531 u104 104),Z2136,Z2136⟩,(R u113 Z2927 113)⟩,⟨⟨Z275,(R Z4809 u8 8),Z275,Z275⟩,⟨Z1362,Z6118,Z1362,Z1362⟩,⟨(R u45 Z2331 45),Z7825,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u76 Z498 76),Z5144,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1531 93),Z6510,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2519 113),Z3613⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z5459,(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u34 Z1822 34),(R (R Z6856 u68 68) u104 104),(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R Z2731 u125 125),Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4544 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1190,Z5838,Z1190,Z1190⟩,⟨Z2209,Z7617,Z2209,Z2209⟩,Z3018⟩,⟨⟨Z296,(R Z4849 u8 8),Z296,Z296⟩,⟨Z1403,Z6214,Z1403,Z1403⟩,(R u45 Z2383 45),Z3382⟩,⟨⟨(R u76 Z542 76),(R (R Z5191 u60 60) u124 124),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1580 93),(R Z6622 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2555 113),Z3689⟩,⟨⟨Z926,(R (R Z5529 u60 60) u124 124),Z926,Z926⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R Z6951 u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,Z2791,(R (R (R Z4040 u8 8) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4753 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5966 u68 68),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2240,(R Z7671 u88 88),Z2240,Z2240⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z334,(R Z4890 u8 8),Z334,Z334⟩,⟨(R u76 Z1442 76),(R Z6370 u104 104),(R u76 Z1442 76),(R u76 Z1442 76)⟩,Z2452,Z3493⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5282 u60 60) u124 124),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1639,Z6694,Z1639,Z1639⟩,(R u113 Z2604 113),Z3765⟩,⟨⟨Z984,(R (R Z5622 u60 60) u124 124),Z984,Z984⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z7151 u104 104),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,(R u103 Z2829 103),(R (R Z4180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z4781 u8 8) u60 60) u124 124),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1327,Z6038,Z1327,Z1327⟩,⟨(R Z2289 u124 124),(R Z7774 u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u1 Z408 1),Z5097,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),Z6438,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2494 49),Z3550⟩,⟨⟨(R Z719 u80 80),(R Z5373 u20 20),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z6809 u68 68),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,Z2666,Z3826⟩,⟨⟨(R u93 Z1076 93),Z5701,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2029 103),(R Z7345 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2856,(R Z4258 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4388,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,(R (R Z5776 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u34 Z2154 34),(R Z7542 u104 104),(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R u113 Z2939 113)⟩,⟨⟨Z282,(R Z4817 u8 8),Z282,Z282⟩,⟨Z1374,Z6146,Z1374,Z1374⟩,⟨(R u45 Z2338 45),Z7844,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3320⟩,⟨⟨Z505,Z5159,Z505,Z505⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6570 u104 104),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u49 Z2524 49),Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5477,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,(R (R Z6860 u68 68) u104 104),Z1828,Z1828⟩,Z2750,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4580 u60 60) u124 124),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1195 u88 88),(R (R Z5851 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2217,(R Z7637 u88 88),Z2217,Z2217⟩,(R Z3047 u124 124)⟩,⟨⟨Z300,(R (R (R Z4856 u8 8) u60 60) u124 124),Z300,Z300⟩,⟨Z1408,(R Z6246 u88 88),Z1408,Z1408⟩,(R u45 Z2395 45),Z3422⟩,⟨⟨(R u76 Z546 76),(R (R (R Z5205 u20 20) u60 60) u124 124),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1590 93),Z6638,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2577 49),Z3722⟩,⟨⟨Z933,Z5555,Z933,Z933⟩,⟨Z1871,(R Z7001 u104 104),Z1871,Z1871⟩,(R Z2810 u39 39),Z4132⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4761 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),(R Z5986 u68 68),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2244,(R Z7680 u88 88),Z2244,Z2244⟩,Z3211⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4898 u8 8) u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1450,Z6382,Z1450,Z1450⟩,Z2456,Z3501⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5304 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1655 u80 80),(R (R Z6740 u68 68) u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2614 113),Z3792⟩,⟨⟨Z1017,(R (R Z5647 u60 60) u124 124),Z1017,Z1017⟩,⟨(R Z1975 u98 98),(R (R Z7230 u88 88) u104 104),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2835,Z4200⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4786 u8 8) u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1345,Z6058,Z1345,Z1345⟩,⟨(R u109 Z2313 109),(R Z7798 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3273⟩,⟨⟨(R u65 Z447 65),Z5109,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1496 93),(R Z6458 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2507 113),Z3568⟩,⟨⟨(R u16 Z729 16),(R Z5386 u20 20),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1789 u33 33),(R (R (R Z6821 u68 68) u88 88) u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R Z2675 u124 124),Z3852⟩,⟨⟨Z1096,Z5721,Z1096,Z1096⟩,⟨Z2047,Z7382,Z2047,Z2047⟩,Z2864,(R Z4278 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4460 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1158,Z5796,Z1158,Z1158⟩,⟨(R Z2184 u98 98),Z7551,(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R u126 Z2978 126)⟩,⟨⟨Z287,(R Z4826 u8 8),Z287,Z287⟩,⟨Z1383,Z6162,Z1383,Z1383⟩,(R u109 Z2359 109),Z3339⟩,⟨⟨Z528,(R (R Z5175 u60 60) u124 124),Z528,Z528⟩,⟨(R u29 Z1555 29),Z6590,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2529 49),Z3637⟩,⟨⟨Z883,(R (R Z5500 u60 60) u124 124),Z883,Z883⟩,⟨(R u34 Z1832 34),(R Z6864 u68 68),(R u34 Z1832 34),(R u34 Z1832 34)⟩,(R u126 Z2774 126),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4618,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1199 u88 88),(R (R Z5863 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2223,(R (R Z7652 u88 88) u104 104),Z2223,Z2223⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R (R Z4865 u8 8) u60 60) u124 124),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1412,Z6274,Z1412,Z1412⟩,(R u109 Z2412 109),Z3452⟩,⟨⟨Z557,Z5223,Z557,Z557⟩,⟨(R u93 Z1594 93),Z6662,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2587 49),Z3737⟩,⟨⟨(R Z958 u20 20),(R (R Z5574 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1924,(R Z7014 u104 104),Z1924,Z1924⟩,(R u103 Z2816 103),Z4148⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4768 u8 8) u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,(R Z6006 u68 68),Z1304,Z1304⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z7707 u104 104),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3235⟩,⟨⟨Z347,Z5066,Z347,Z347⟩,⟨(R u29 Z1469 29),Z6398,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2483 u80 80) u104 104),Z3528⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5324 u20 20) u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6766 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2628,Z3799⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5662,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u103 Z2021 103),(R Z7269 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2844,Z4220⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4792 u8 8) u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1353,Z6078,Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R Z7802 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u126 Z3293 126)⟩,⟨⟨Z478,Z5118,Z478,Z478⟩,⟨(R u29 Z1503 29),(R Z6474 u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2511 113),Z3585⟩,⟨⟨(R Z772 u80 80),(R Z5411 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1800,(R Z6830 u68 68),Z1800,Z1800⟩,(R Z2679 u124 124),Z3861⟩,⟨⟨Z1111,(R (R Z5735 u60 60) u124 124),Z1111,Z1111⟩,⟨(R Z2056 u8 8),(R Z7503 u88 88),(R Z2056 u8 8),(R Z2056 u8 8)⟩,Z2877,(R (R (R Z4302 u20 20) u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4332,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1131,Z5746,Z1131,Z1131⟩,⟨(R u109 Z2121 109),(R Z7509 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2893⟩,⟨⟨Z256,(R Z4803 u8 8),Z256,Z256⟩,⟨Z1358,Z6098,Z1358,Z1358⟩,⟨(R u109 Z2326 109),(R Z7809 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u126 Z3305 126)⟩,⟨⟨Z495,Z5129,Z495,Z495⟩,⟨(R u93 Z1528 93),Z6498,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2516 113),Z3594⟩,⟨⟨(R u16 Z781 16),(R (R Z5440 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u34 Z1819 34),(R Z6851 u68 68),(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R u113 Z2708 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4540,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1170,(R (R Z5808 u60 60) u124 124),Z1170,Z1170⟩,⟨Z2197,(R Z7605 u104 104),Z2197,Z2197⟩,(R Z2996 u124 124)⟩,⟨⟨Z293,(R Z4840 u8 8),Z293,Z293⟩,⟨Z1395,(R Z6202 u104 104),Z1395,Z1395⟩,(R u109 Z2364 109),Z3357⟩,⟨⟨(R Z537 u12 12),(R (R Z5184 u60 60) u124 124),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1567 29),(R Z6610 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2550 113),Z3649⟩,⟨⟨Z921,Z5521,Z921,Z921⟩,⟨Z1837,(R Z6876 u68 68),Z1837,Z1837⟩,(R u126 Z2780 126),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4728 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5954 u68 68),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2237,(R (R Z7663 u88 88) u104 104),Z2237,Z2237⟩,(R u126 Z3201 126)⟩,⟨⟨Z331,(R Z4885 u8 8),Z331,Z331⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z6358,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,(R u109 (R u103 Z2423 103) 109),Z3488⟩,⟨⟨(R u76 Z607 76),Z5264,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1624,Z6682,Z1624,Z1624⟩,Z2600,Z3759⟩,⟨⟨Z970,(R (R Z5605 u60 60) u124 124),Z970,Z970⟩,⟨Z1940,(R Z7120 u104 104),Z1940,Z1940⟩,(R u103 Z2823 103),Z4172⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4775 u8 8),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1321,(R Z6026 u68 68),Z1321,Z1321⟩,⟨(R u76 Z2281 76),(R Z7771 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R Z3258 u125 125)⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R Z5085 u20 20) u60 60) u124 124),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1486 93),Z6426,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2490 49),Z3545⟩,⟨⟨Z714,(R Z5364 u20 20),Z714,Z714⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z6794 u68 68) u88 88),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R (R Z2654 u20 20) u60 60),Z3823⟩,⟨⟨Z1042,Z5693,Z1042,Z1042⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z7324 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2852,(R (R Z4244 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4376,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1144 u88 88),(R (R Z5758 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u34 Z2150 34),(R Z7539 u104 104),(R u34 Z2150 34),(R u34 Z2150 34)⟩,(R u113 Z2928 113)⟩,⟨⟨Z276,(R (R (R Z4810 u8 8) u60 60) u124 124),Z276,Z276⟩,⟨Z1368,(R Z6122 u88 88),Z1368,Z1368⟩,⟨(R u45 Z2333 45),Z7832,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3317⟩,⟨⟨(R u76 Z499 76),(R (R Z5145 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1532 93),Z6514,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2521 113),Z3614⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R (R Z5461 u60 60) u124 124),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨Z1823,(R (R Z6857 u68 68) u104 104),Z1823,Z1823⟩,Z2734,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4553,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1191,Z5843,Z1191,Z1191⟩,⟨Z2210,Z7618,Z2210,Z2210⟩,(R Z3020 u60 60)⟩,⟨⟨Z297,(R Z4850 u8 8),Z297,Z297⟩,⟨Z1404,Z6218,Z1404,Z1404⟩,(R u45 Z2385 45),Z3385⟩,⟨⟨(R u76 Z543 76),(R Z5199 u20 20),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1581 93),(R Z6626 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2557 113),Z3690⟩,⟨⟨Z927,(R (R Z5539 u60 60) u124 124),Z927,Z927⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R Z6974 u88 88) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,Z2796,(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4757 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,(R Z5974 u68 68),Z1254,Z1254⟩,⟨Z2241,(R Z7673 u88 88),Z2241,Z2241⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R u103 Z335 103),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1444,(R Z6371 u104 104),Z1444,Z1444⟩,(R u16 Z2453 16),Z3495⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R Z5295 u60 60) u124 124),(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨Z1645,Z6698,Z1645,Z1645⟩,(R u113 Z2605 113),Z3767⟩,⟨⟨Z985,(R (R Z5635 u60 60) u124 124),Z985,Z985⟩,⟨(R (R Z1972 u98 98) u104 104),Z7165,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,(R u103 Z2830 103),Z4188⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4783 u8 8),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1330,Z6046,Z1330,Z1330⟩,⟨(R u45 Z2303 45),Z7776,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z434 65),(R (R Z5099 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1491 93),Z6442,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2498 49),Z3563⟩,⟨⟨(R Z720 u80 80),(R Z5376 u20 20),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1765,(R (R Z6810 u68 68) u104 104),Z1765,Z1765⟩,Z2667,Z3830⟩,⟨⟨(R u93 Z1082 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2041,(R Z7362 u104 104),Z2041,Z2041⟩,Z2858,(R Z4270 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4408,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1154,(R (R Z5780 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u34 Z2156 34),(R Z7543 u104 104),(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R Z2942 u125 125)⟩,⟨⟨Z284,(R Z4819 u8 8),Z284,Z284⟩,⟨Z1375,Z6150,Z1375,Z1375⟩,⟨(R u109 Z2356 109),Z7846,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3324⟩,⟨⟨Z510,Z5161,Z510,Z510⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6578,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u49 (R u34 Z2525 34) 49),Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5478 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u34 Z1829 34),(R (R Z6861 u68 68) u104 104),(R u34 Z1829 34),(R u34 Z1829 34)⟩,(R u126 Z2762 126),(R (R Z3986 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4588,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1196 u88 88),(R (R Z5854 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2219,(R Z7638 u88 88),Z2219,Z2219⟩,(R Z3048 u124 124)⟩,⟨⟨Z314,(R Z4858 u8 8),Z314,Z314⟩,⟨Z1409,Z6258,Z1409,Z1409⟩,(R u45 Z2398 45),Z3427⟩,⟨⟨(R u76 Z547 76),Z5211,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1591 93),Z6650,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2578 49),Z3729⟩,⟨⟨Z934,(R (R Z5556 u60 60) u124 124),Z934,Z934⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7009 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z2812 u39 39),Z4136⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4764 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),(R Z5994 u68 68),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2247,(R Z7684 u88 88),Z2247,Z2247⟩,Z3216⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u76 Z1451 76),Z6386,(R u76 Z1451 76),(R u76 Z1451 76)⟩,Z2467,Z3505⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5307 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6743 u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2615 113),Z3793⟩,⟨⟨Z1019,(R (R Z5651 u60 60) u124 124),Z1019,Z1019⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z7240 u104 104),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,Z2840,Z4210⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4788 u8 8) u20 20),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1347,Z6066,Z1347,Z1347⟩,⟨(R u109 Z2314 109),(R Z7799 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3274⟩,⟨⟨Z455,Z5110,Z455,Z455⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6462 u88 88) u104 104),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2508 113),Z3575⟩,⟨⟨Z750,(R (R (R Z5400 u20 20) u60 60) u124 124),Z750,Z750⟩,⟨(R u103 Z1796 103),(R (R Z6822 u68 68) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2676 u124 124),Z3853⟩,⟨⟨Z1106,(R (R Z5722 u60 60) u124 124),Z1106,Z1106⟩,⟨(R (R Z2053 u8 8) u39 39),Z7390,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z2867,(R Z4280 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4476,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1160,(R (R Z5799 u60 60) u124 124),Z1160,Z1160⟩,⟨(R Z2186 u98 98),Z7559,(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u126 Z2979 126)⟩,⟨⟨Z288,(R Z4827 u8 8),Z288,Z288⟩,⟨Z1386,Z6178,Z1386,Z1386⟩,(R u109 Z2360 109),Z3351⟩,⟨⟨Z531,Z5178,Z531,Z531⟩,⟨(R u29 Z1556 29),Z6594,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 (R u34 Z2530 34) 49),Z3639⟩,⟨⟨Z901,(R (R Z5503 u60 60) u124 124),Z901,Z901⟩,⟨(R u34 Z1833 34),(R Z6868 u68 68),(R u34 Z1833 34),(R u34 Z1833 34)⟩,(R u126 Z2775 126),(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4692,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1203,(R (R Z5867 u60 60) u124 124),Z1203,Z1203⟩,⟨Z2224,(R Z7654 u88 88),Z2224,Z2224⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4869 u8 8),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1413,Z6278,Z1413,Z1413⟩,(R u109 (R u103 Z2419 103) 109),Z3455⟩,⟨⟨Z564,(R (R Z5232 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1595 93),Z6670,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2588 49),Z3739⟩,⟨⟨(R Z959 u20 20),(R (R Z5578 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u34 Z1925 34),Z7017,(R u34 Z1925 34),(R u34 Z1925 34)⟩,Z2818,Z4152⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4769 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,(R Z6010 u68 68),Z1307,Z1307⟩,⟨Z2269,(R Z7709 u104 104),Z2269,Z2269⟩,Z3237⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z5069,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u29 Z1477 29),(R Z6402 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2484 u80 80),Z3531⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5331 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6770 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2649 u60 60),Z3800⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z5669 u60 60) u124 124),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u103 Z2022 103),Z7285,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2846,Z4234⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4795 u8 8) u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1354,Z6082,Z1354,Z1354⟩,⟨(R u109 Z2319 109),(R Z7803 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z483 u12 12),Z5120,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1505 29),(R Z6478 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2512 113),Z3586⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5416 u20 20) u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z1808 103),(R (R Z6831 u68 68) u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2680 u124 124),Z3866⟩,⟨⟨Z1114,(R (R Z5740 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u45 Z2084 45),(R (R Z7504 u88 88) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z2889 u88 88) u104 104),(R (R (R Z4304 u20 20) u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4334,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1140,(R (R Z5747 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u109 Z2122 109),(R Z7510 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z267,(R Z4804 u8 8),Z267,Z267⟩,⟨Z1359,Z6106,Z1359,Z1359⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7810 u104 104),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z496 76),(R (R Z5135 u60 60) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1529 93),(R Z6502 u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2517 113),Z3595⟩,⟨⟨(R u16 Z787 16),Z5449,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u34 Z1820 34),(R Z6853 u68 68),(R u34 Z1820 34),(R u34 Z1820 34)⟩,(R u113 Z2714 113),Z3882⟩⟩,⟨⟨⟨Z35,(R (R Z4541 u60 60) u124 124),Z35,Z35⟩,⟨Z1172,(R (R Z5811 u60 60) u124 124),Z1172,Z1172⟩,⟨Z2198,(R Z7608 u104 104),Z2198,Z2198⟩,Z2999⟩,⟨⟨Z294,(R Z4842 u8 8),Z294,Z294⟩,⟨Z1400,Z6206,Z1400,Z1400⟩,(R u126 (R u109 Z2365 109) 126),Z3359⟩,⟨⟨(R u76 Z539 76),(R (R Z5187 u60 60) u124 124),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1568 29),(R Z6614 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2552 113),Z3651⟩,⟨⟨Z923,Z5523,Z923,Z923⟩,⟨Z1838,(R Z6877 u68 68),Z1838,Z1838⟩,Z2783,(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4751 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5958 u68 68),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2238,(R (R Z7664 u88 88) u104 104),Z2238,Z2238⟩,(R u126 Z3202 126)⟩,⟨⟨Z332,(R (R (R Z4886 u8 8) u60 60) u124 124),Z332,Z332⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z6366,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,(R u109 Z2424 109),Z3489⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R Z5265 u60 60) u124 124),(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u16 Z1626 16),Z6683,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u113 Z2602 113),Z3762⟩,⟨⟨Z979,Z5608,Z979,Z979⟩,⟨(R u34 Z1943 34),(R Z7145 u104 104),(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R u103 Z2827 103),Z4176⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4777 u8 8),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1322,Z6030,Z1322,Z1322⟩,⟨(R u76 Z2283 76),(R Z7772 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R Z3259 u125 125)⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),Z5091,(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1487 93),Z6430,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2491 49),Z3546⟩,⟨⟨Z715,(R Z5368 u20 20),Z715,Z715⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z6797 u68 68),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,Z2660,Z3824⟩,⟨⟨(R u29 Z1044 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z7335 u88 88) u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2853,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4382,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1145 u88 88),Z5770,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u34 Z2151 34),(R Z7540 u104 104),(R u34 Z2151 34),(R u34 Z2151 34)⟩,(R u113 Z2933 113)⟩,⟨⟨Z277,(R Z4814 u8 8),Z277,Z277⟩,⟨Z1369,Z6126,Z1369,Z1369⟩,⟨(R u45 Z2334 45),Z7833,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3318⟩,⟨⟨(R u76 Z500 76),Z5148,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6518,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,Z2522,Z3615⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5464,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,(R (R Z6858 u68 68) u104 104),Z1824,Z1824⟩,Z2737,Z3886⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4556,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1192,(R (R Z5844 u60 60) u124 124),Z1192,Z1192⟩,⟨Z2212,Z7625,Z2212,Z2212⟩,(R Z3023 u60 60)⟩,⟨⟨Z298,(R Z4852 u8 8),Z298,Z298⟩,⟨Z1406,Z6230,Z1406,Z1406⟩,(R u45 Z2386 45),Z3413⟩,⟨⟨(R u76 Z544 76),(R Z5203 u20 20),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1582 93),Z6630,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2575,Z3691⟩,⟨⟨Z931,Z5542,Z931,Z931⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z6975 u88 88),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,(R Z2808 u39 39),Z4124⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4758 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),(R Z5978 u68 68),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2242,(R Z7674 u88 88),Z2242,Z2242⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R u103 Z336 103),(R Z4893 u8 8),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u76 Z1445 76),Z6374,(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u16 Z2454 16),Z3496⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R Z5300 u60 60) u124 124),(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6710,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2612 113),Z3773⟩,⟨⟨Z986,(R (R Z5640 u60 60) u124 124),Z986,Z986⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z7203 u88 88),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,(R u103 Z2832 103),(R Z4190 u20 20)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4784 u8 8) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1336,Z6050,Z1336,Z1336⟩,⟨(R u45 Z2305 45),Z7789,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3264⟩,⟨⟨(R u65 Z440 65),Z5103,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),Z6446,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 (R Z2505 u33 33) 49),Z3564⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5379 u20 20) u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6812 u68 68),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z2670,Z3843⟩,⟨⟨Z1091,(R (R Z5706 u60 60) u124 124),Z1091,Z1091⟩,⟨Z2042,(R Z7372 u104 104),Z2042,Z2042⟩,Z2859,(R Z4274 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4410 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,(R (R Z5783 u60 60) u124 124),Z1155,Z1155⟩,⟨Z2178,(R Z7544 u104 104),Z2178,Z2178⟩,Z2946⟩,⟨⟨Z285,(R Z4822 u8 8),Z285,Z285⟩,⟨Z1377,Z6154,Z1377,Z1377⟩,⟨(R u109 Z2357 109),Z7848,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3328⟩,⟨⟨Z512,(R (R Z5162 u60 60) u124 124),Z512,Z512⟩,⟨Z1553,Z6582,Z1553,Z1553⟩,(R u49 Z2526 49),Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5491 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u34 Z1830 34),(R (R Z6862 u68 68) u104 104),(R u34 Z1830 34),(R u34 Z1830 34)⟩,(R u126 Z2768 126),(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4596,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1197 u88 88),(R (R Z5857 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2220,(R Z7639 u88 88),Z2220,Z2220⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z321 u8 8),(R Z4859 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1410,(R Z6262 u104 104),Z1410,Z1410⟩,(R u109 (R u103 Z2410 103) 109),Z3430⟩,⟨⟨(R u76 Z548 76),Z5217,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1592 93),Z6654,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2579 49),Z3732⟩,⟨⟨Z936,Z5568,Z936,Z936⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7011 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2813 u39 39),Z4144⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4765 u8 8) u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),(R (R Z5998 u68 68) u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2253,(R Z7687 u88 88),Z2253,Z2253⟩,Z3233⟩,⟨⟨(R u103 Z345 103),(R Z5057 u20 20),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u76 Z1453 76),Z6390,(R u76 Z1453 76),(R u76 Z1453 76)⟩,Z2473,Z3506⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5311 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6755 u68 68),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2616 113),Z3794⟩,⟨⟨Z1024,Z5654,Z1024,Z1024⟩,⟨(R u103 Z2016 103),(R Z7257 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2841,Z4212⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4789 u8 8) u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,(R Z6070 u104 104),Z1348,Z1348⟩,⟨(R u109 Z2315 109),(R Z7800 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3284⟩,⟨⟨Z459,(R (R Z5112 u60 60) u124 124),Z459,Z459⟩,⟨(R u29 Z1501 29),(R Z6466 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2509 113),Z3581⟩,⟨⟨Z767,(R (R (R Z5405 u20 20) u60 60) u124 124),Z767,Z767⟩,⟨(R u103 Z1797 103),(R (R Z6823 u68 68) u88 88),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2677,Z3854⟩,⟨⟨Z1107,Z5724,Z1107,Z1107⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z7489 u88 88),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,Z2868,(R Z4294 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4520,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1165,Z5801,Z1165,Z1165⟩,⟨(R Z2187 u98 98),(R (R Z7570 u88 88) u104 104),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u126 Z2989 126)⟩,⟨⟨Z289,(R Z4831 u8 8),Z289,Z289⟩,⟨Z1388,Z6182,Z1388,Z1388⟩,(R u126 (R u109 Z2361 109) 126),Z3352⟩,⟨⟨(R Z533 u12 12),Z5179,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1557 29),Z6598,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2531 49),Z3641⟩,⟨⟨(R Z906 u20 20),(R (R Z5507 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u34 Z1834 34),(R Z6869 u68 68),(R u34 Z1834 34),(R u34 Z1834 34)⟩,Z2776,(R Z4013 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4698 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1205,(R (R Z5870 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2229,(R (R Z7660 u88 88) u104 104),Z2229,Z2229⟩,(R u126 Z3196 126)⟩,⟨⟨Z328,(R Z4870 u8 8),Z328,Z328⟩,⟨Z1414,Z6286,Z1414,Z1414⟩,(R u109 Z2420 109),Z3456⟩,⟨⟨(R u76 Z594 76),(R (R Z5244 u60 60) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1604,Z6674,Z1604,Z1604⟩,(R u49 Z2589 49),Z3741⟩,⟨⟨(R Z960 u20 20),(R (R Z5581 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u34 Z1935 34),Z7029,(R u34 Z1935 34),(R u34 Z1935 34)⟩,(R u103 Z2819 103),Z4156⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4770 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1309,(R Z6014 u68 68),Z1309,Z1309⟩,⟨(R u76 Z2272 76),Z7725,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3242⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z5070 u60 60) u124 124),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨(R u29 Z1483 29),Z6414,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R (R Z2485 u80 80) u104 104),Z3533⟩,⟨⟨Z671,(R Z5342 u20 20),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6771 u68 68) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2651 u20 20),Z3809⟩,⟨⟨(R Z1039 u68 68),Z5673,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u103 Z2023 103),(R Z7308 u88 88),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2847,Z4236⟩⟩,⟨⟨⟨Z244,(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),Z244,Z244⟩,⟨Z1355,Z6086,Z1355,Z1355⟩,⟨(R u109 Z2321 109),(R Z7804 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3298⟩,⟨⟨(R u76 Z486 76),Z5121,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1506 29),(R Z6482 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2513 113),Z3589⟩,⟨⟨(R Z774 u80 80),Z5426,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z1809 103),(R (R Z6848 u68 68) u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2681,Z3868⟩,⟨⟨Z1116,Z5742,Z1116,Z1116⟩,⟨(R u109 Z2110 109),(R Z7505 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z2890 u88 88) u104 104),Z4314⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23355 ok23355)
