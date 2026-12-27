import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s23702 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150368779262130241576) (lf 57349) (lf 57349)) (node (lf 104465887019174) (lf 136355548954736) (lf 104465887019174) (lf 104465887019174)) (node (lf 17114603743) (lf 1108013059601661974) (lf 17114603743) (lf 17114603743)) (lf 1157564758855778496)) (node (node (lf 3020005381) (lf 112161729380396) (lf 3020005381) (lf 3020005381)) (node (lf 17114325151) (lf 16846340214) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 1153030367398641702) (lf 1908841) (lf 1908841)) (lf 3375425)) (node (node (lf 14966579343) (lf 9371846808334429126708) (lf 14966579343) (lf 14966579343)) (node (lf 15772246155) (lf 1062927584632930318) (lf 15772246155) (lf 15772246155)) (node (lf 140203907735727) (lf 1099008059235991608) (lf 140203907735727) (lf 140203907735727)) (lf 92368640737296)) (node (node (lf 15771984011) (lf 123158187999296) (lf 15771984011) (lf 15771984011)) (node (lf 134154714497220) (lf 114354578456596) (lf 134154714497220) (lf 134154714497220)) (lf 136905775538359) (lf 136349106503696))) (node (node (node (lf 4630683653) (lf 7822284270745919422504) (lf 4630683653) (lf 4630683653)) (node (lf 516157) (lf 16844783636) (lf 516157) (lf 516157)) (node (lf 942183) (lf 134151425392676) (lf 942183) (lf 942183)) (lf 3547567)) (node (node (lf 25840603750411) (lf 9150666019036560490540) (lf 25840603750411) (lf 25840603750411)) (node (lf 11953940565910847266820) (lf 1130531062973005892) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 132506789388489) (lf 127556503011396) (lf 132506789388489) (lf 132506789388489)) (lf 3293511)) (node (node (lf 10773348927599370608644) (lf 9372062981116543303732) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 130305886822541) (lf 108861181181966) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363561) (lf 9003074065242245660740) (lf 141303419363561) (lf 141303419363561)) (lf 7822203192758487072784)) (node (node (lf 8707709974640019669132) (lf 7896161336625625464904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510272597) (lf 1099008059235991572) (lf 6510272597) (lf 6510272597)) (lf 9372063017957968232630) (lf 98966650126366))) (node (node (node (lf 1368199) (lf 136350717116456) (lf 1368199) (lf 1368199)) (node (lf 1400987) (lf 130852286480406) (lf 1400987) (lf 1400987)) (node (lf 7852564549) (lf 1153029267752779812) (lf 7852564549) (lf 7852564549)) (lf 3326231)) (node (node (lf 149538950225934) (lf 8855301942174068244526) (lf 149538950225934) (lf 149538950225934)) (node (lf 1468229558448218118) (lf 1062926485121302540) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040960235) (lf 17181573200) (lf 16040960235) (lf 16040960235)) (lf 3490145)) (node (node (lf 10847144907794660253702) (lf 117659958689846) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 62127843385361) (lf 180244) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 8707908152260916215888) (lf 16443662515) (lf 16443662515)) (lf 9150404794865009737744)) (node (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 1827037) (lf 936839987327189014) (lf 1827037) (lf 1827037)) (lf 141303956300009) (lf 109961766567966))) (node (node (node (lf 900812294115606660) (lf 7379508371979579588652) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 4362592303) (lf 1269816) (lf 4362592303) (lf 4362592303)) (node (lf 7047274535) (lf 135251071254566) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 5704687637) (lf 139649654702126) (lf 5704687637) (lf 5704687637)) (node (lf 57729796874309) (lf 129751768203276) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080994218402152652) (lf 1098986069003108408) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3277173)) (node (node (lf 57727112241189) (lf 109964048269376) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430150867) (lf 11140382740) (lf 14430150867) (lf 14430150867)) (lf 136905641205941) (lf 116557896908816)) (node (node (lf 134702322573477) (lf 131956428636256) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321741) (lf 127550328602646) (lf 6510321741) (lf 6510321741)) (lf 141304358953183) (lf 9371909846634584522782)))) (node (node (node (node (lf 1161938600137375748) (lf 98967321215016) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 135252682399910) (lf 10403020812) (lf 135252682399910) (lf 135252682399910)) (node (lf 17114587295) (lf 7231871364596804927524) (lf 17114587295) (lf 17114587295)) (lf 3162371)) (node (node (lf 112709673787531) (lf 112161729380396) (lf 112709673787531) (lf 112709673787531)) (node (lf 1441187619047702584) (lf 108862053597240) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 66527500509225) (lf 8781695105466144456742) (lf 66527500509225) (lf 66527500509225)) (lf 3506497)) (node (node (lf 1843359) (lf 9371864822732938641460) (lf 1843359) (lf 1843359)) (node (lf 44535388872717) (lf 6125057700878335901710) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317913796782) (lf 8707755023276515573828) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 9371702673355143708688)) (node (node (lf 11068316684945203691532) (lf 112163608428616) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7986667591) (lf 936856480001851412) (lf 7986667591) (lf 7986667591)) (lf 136905775440087) (lf 6715371534432717832222))) (node (node (node (lf 1613957) (lf 105564391079976) (lf 1613957) (lf 1613957)) (node (lf 1564861) (lf 138004547862548) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 891802890870915108) (lf 1990885) (lf 1990885)) (lf 3244303)) (node (node (lf 96217938911371) (lf 139649520484396) (lf 96217938911371) (lf 96217938911371)) (node (lf 125908377215173) (lf 1130531063107223622) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474212521) (lf 114362497499206) (lf 128108474212521) (lf 128108474212521)) (lf 3244369)) (node (node (lf 99517145063557) (lf 8265006136212335362102) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707854109071898132620) (lf 936826793187803150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856721) (lf 8560226107782356140102) (lf 132507057856721) (lf 132507057856721)) (lf 9371729694952907980816)) (node (node (lf 61026049777679) (lf 9150548940839411433544) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120967255) (lf 90163711868950) (lf 8120967255) (lf 8120967255)) (lf 2039929) (lf 7527091324072197799966))) (node (node (node (lf 13356032135) (lf 116559507521576) (lf 13356032135) (lf 13356032135)) (node (lf 4362575925) (lf 16845668388) (lf 4362575925) (lf 4362575925)) (node (lf 16443580645) (lf 9076689887159191650340) (lf 16443580645) (lf 16443580645)) (lf 3473693)) (node (node (lf 14026940559) (lf 116559910174766) (lf 14026940559) (lf 14026940559)) (node (lf 127008023044231) (lf 936825693675896844) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943787) (lf 135255500439656) (lf 16040943787) (lf 16040943787)) (lf 3342691)) (node (node (lf 96218610196615) (lf 139650191573046) (lf 96218610196615) (lf 96218610196615)) (node (lf 12396716473473078722576) (lf 114354578178068) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9224480056519836713138) (lf 1153049061915164752) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 7822284257551779889168)) (node (node (lf 12148170899) (lf 131955086458956) (lf 12148170899) (lf 12148170899)) (node (lf 1810587) (lf 13153894422) (lf 1810587) (lf 1810587)) (lf 136905708437736) (lf 9371846796239801221150))) (node (node (node (lf 11476770955) (lf 98967589650476) (lf 11476770955) (lf 11476770955)) (node (lf 8523341879) (lf 13288824902) (lf 8523341879) (lf 8523341879)) (node (lf 7986798631) (lf 936839987327336486) (lf 7986798631) (lf 7986798631)) (lf 3326247)) (node (node (lf 47832447049751) (lf 7896026217641687826484) (lf 47832447049751) (lf 47832447049751)) (node (lf 128106595147973) (lf 936825693676175372) (lf 128106595147973) (lf 128106595147973)) (node (lf 1067481769849749676) (lf 1044943972181000248) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3187075)) (node (node (lf 1333122668064743462) (lf 9371864829330008408128) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 14430134419) (lf 1044926379994693652) (lf 14430134419) (lf 14430134419)) (lf 1117027414004498612) (lf 136349106503696)) (node (node (lf 134152566751396) (lf 139654083887216) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101305045) (lf 891820483057057814) (lf 15101305045) (lf 15101305045)) (lf 9445881521099733975230) (lf 139648580960286)))) (node (node (node (node (lf 1138823) (lf 98967321215016) (lf 1138823) (lf 1138823)) (node (lf 66524279136309) (lf 85221680791566) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248821471) (lf 9076545771971115532324) (lf 17248821471) (lf 17248821471)) (lf 3260675)) (node (node (lf 774698310208405636) (lf 1409068) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 17248559295) (lf 138004547862584) (lf 17248559295) (lf 17248559295)) (node (lf 108807751456828358694338600) (lf 13959299128) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195205)) (node (node (lf 123158188507280) (lf 136351522422836) (lf 123158188507280) (lf 123158188507280)) (node (lf 130305886871749) (lf 7305649321597894688782) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 8560226106682844512324) (lf 1974385) (lf 1974385)) (lf 7084324422609508073488)) (node (node (lf 130303739125925) (lf 112163608428616) (lf 130303739125925) (lf 130303739125925)) (node (lf 135804116164807) (lf 1098987168514752532) (lf 135804116164807) (lf 135804116164807)) (lf 140204310421687) (lf 8855193846986918133790))) (node (node (node (lf 1105927) (lf 109962437656616) (lf 1105927) (lf 1105927)) (node (lf 2056381) (lf 91269867290646) (lf 2056381) (lf 2056381)) (node (lf 133056612319460) (lf 1107975676205924388) (lf 133056612319460) (lf 133056612319460)) (lf 3522833)) (node (node (lf 783705509597364358) (lf 100067235512366) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1026937276964864197) (lf 140754334384208) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 136904835670185) (lf 134153707094086) (lf 136904835670185) (lf 136904835670185)) (lf 3293529)) (node (node (lf 125906229436549) (lf 109963377180726) (lf 125906229436549) (lf 125906229436549)) (node (lf 53331750395977) (lf 7674737325460087685134) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153054011731837160) (lf 1153035867104346182) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 9150395787665754980368)) (node (node (lf 131403384971407) (lf 139651399532616) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120868937) (lf 1062939679260966934) (lf 8120868937) (lf 8120868937)) (lf 66528440295481) (lf 9150404802561591132190))) (node (node (node (lf 1187973) (lf 131952670539816) (lf 1187973) (lf 1187973)) (node (lf 499765) (lf 1130512369127571492) (lf 499765) (lf 499765)) (node (lf 15906676933) (lf 9076843009546522525732) (lf 15906676933) (lf 15906676933)) (lf 3440927)) (node (node (lf 1712273) (lf 1425454) (lf 1712273) (lf 1712273)) (node (lf 1035945575462789254) (lf 7231862344203410636812) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 110016382146554406048989228) (lf 17181802604) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3309929)) (node (node (lf 127005875364007) (lf 9150666024534118629430) (lf 127005875364007) (lf 127005875364007)) (node (lf 132505178579089) (lf 747687700647411732) (lf 132505178579089) (lf 132505178579089)) (node (lf 66528305913909) (lf 1153056758496673872) (lf 66528305913909) (lf 66528305913909)) (lf 7896107262643771342864)) (node (node (lf 16308920467) (lf 131955623329876) (lf 16308920467) (lf 16308920467)) (node (lf 1826971) (lf 15838576662) (lf 1826971) (lf 1826971)) (lf 2089211) (lf 131951999451166))) (node (node (node (lf 7453250302387237781643) (lf 9150404810258172526636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953575607) (lf 15570526312) (lf 12953575607) (lf 12953575607)) (node (lf 15638257863) (lf 7674728331454972461094) (lf 15638257863) (lf 15638257863)) (lf 3277107)) (node (node (lf 1269907) (lf 105565196386356) (lf 1269907) (lf 1269907)) (node (lf 14027399365) (lf 7674728317161321299980) (lf 14027399365) (lf 14027399365)) (node (lf 69826572574767) (lf 1044949469739221048) (lf 69826572574767) (lf 69826572574767)) (lf 3383707)) (node (node (lf 15637749925) (lf 1572928) (lf 15637749925) (lf 15637749925)) (node (lf 7852433477) (lf 13153894420) (lf 7852433477) (lf 7852433477)) (lf 1117027413064843444) (lf 9150539902853831098384)) (node (node (lf 31339772698647) (lf 117661971955796) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 140750642249750) (lf 1826911) (lf 1826911)) (lf 141304358969569) (lf 7527046293573482151976)))) (node (node (node (node (lf 1089541) (lf 8264961092519480180776) (lf 1089541) (lf 1089541)) (node (lf 35737953542185) (lf 137999715434516) (lf 35737953542185) (lf 35737953542185)) (node (lf 1153045214564942032) (lf 114360215797796) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3350935)) (node (node (lf 1171471) (lf 116559775957036) (lf 1171471) (lf 1171471)) (node (lf 42336097181701) (lf 891820488761327684) (lf 42336097181701) (lf 42336097181701)) (node (lf 132506789404873) (lf 16509747256) (lf 132506789404873) (lf 132506789404873)) (lf 3162439)) (node (node (lf 55528894308389) (lf 116560312827956) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306960662733) (lf 91268994875406) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129722695761) (lf 9076734940747651481668) (lf 62129722695761) (lf 62129722695761)) (lf 94567664025616)) (node (node (lf 846771849111306380) (lf 131954818023496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135254830145746) (lf 1098992666072973332) (lf 135254830145746) (lf 135254830145746)) (lf 140204310192311) (lf 94568603549726))) (node (node (node (lf 2617434119) (lf 8855355982071061905448) (lf 2617434119) (lf 2617434119)) (node (lf 2056383) (lf 16844783638) (lf 2056383) (lf 2056383)) (node (lf 7047258181) (lf 8707745998485074772004) (lf 7047258181) (lf 7047258181)) (lf 3162391)) (node (node (lf 44531361898509) (lf 9150404811357684154414) (lf 44531361898509) (lf 44531361898509)) (node (lf 1026937276964839556) (lf 1130537662727225452) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9150634525732254580904) (lf 129756331606096) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3318163)) (node (node (lf 1026919682631049348) (lf 112162400469046) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 53331750395921) (lf 9003056021156922195982) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153054011597586640) (lf 1153049061244076102) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 7527091316375616405520)) (node (node (lf 1071952929991475342) (lf 1671244) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1549304248285167688) (lf 11140382742) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 8121131065) (lf 105563719991326))) (node (node (node (lf 1646725) (lf 139649252048936) (lf 1646725) (lf 1646725)) (node (lf 12685058221) (lf 16845684774) (lf 12685058221) (lf 12685058221)) (node (lf 15369543845) (lf 114360350015526) (lf 15369543845) (lf 15369543845)) (lf 3195173)) (node (node (lf 3556941843) (lf 116559910174766) (lf 3556941843) (lf 3556941843)) (node (lf 5436416071) (lf 7674593209172499939340) (lf 5436416071) (lf 5436416071)) (node (lf 132507057823949) (lf 891820483057057848) (lf 132507057823949) (lf 132507057823949)) (lf 3285391)) (node (node (lf 1035927981128999046) (lf 139650191573046) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1080978823225868432) (lf 891802890870751252) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 136905641320661) (lf 1153056760107286632) (lf 136905641320661) (lf 136905641320661)) (lf 7822338300747308433424)) (node (node (lf 64325255864357) (lf 131955757547606) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056395) (lf 2097174) (lf 2056395) (lf 2056395)) (lf 14093884496544902529118) (lf 8855392005370522796062))) (node (node (node (lf 5167489035) (lf 105564659515436) (lf 5167489035) (lf 5167489035)) (node (lf 12819292319) (lf 15973179502) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 9076680881059448520742) (lf 16040911015) (lf 16040911015)) (lf 3211577)) (node (node (lf 1302559) (lf 109963242962996) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 9076689873965052117004) (lf 1663051) (lf 1663051)) (node (lf 140203907735787) (lf 140751447654456) (lf 140203907735787) (lf 140203907735787)) (lf 86871082516496)) (node (node (lf 11611234443) (lf 116561118134336) (lf 11611234443) (lf 11611234443)) (node (lf 134705007206597) (lf 16375513108) (lf 134705007206597) (lf 134705007206597)) (lf 66528440148023) (lf 9371909838938003128336)) (node (node (lf 65424633159703) (lf 9372062998708729348180) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604055) (lf 1044949469739221014) (lf 8523604055) (lf 8523604055)) (lf 141303956250849) (lf 9371720700947792756776))))) (node (node (node (node (node (lf 155653) (lf 95668786282536) (lf 155653) (lf 155653)) (node (lf 1107989974220161190) (lf 139654083887216) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321375) (lf 1108019656671526934) (lf 15101321375) (lf 15101321375)) (lf 1157564758318907584)) (node (node (lf 5167489029) (lf 7822338316140471222316) (lf 5167489029) (lf 5167489029)) (node (lf 1581121) (lf 2097403) (lf 1581121) (lf 1581121)) (node (lf 66528037642313) (lf 8560226090190170095654) (lf 66528037642313) (lf 66528037642313)) (lf 3408193)) (node (node (lf 999903581552459918) (lf 112162266251316) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128656552321162) (lf 1098956382188765198) (lf 128656552321162) (lf 128656552321162)) (node (lf 140203773485231) (lf 1108019656671526968) (lf 140203773485231) (lf 140203773485231)) (lf 7822176171160722800656)) (node (node (lf 1053937981860438154) (lf 131954281152576) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 134155184283844) (lf 127550328602644) (lf 134155184283844) (lf 134155184283844)) (lf 140204444672231) (lf 9372062961325334003728))) (node (node (node (lf 4630814725) (lf 7896071247040891846696) (lf 4630814725) (lf 4630814725)) (node (lf 516147) (lf 138001863180308) (lf 516147) (lf 516147)) (node (lf 1594336947366314084) (lf 135250937036836) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3383707)) (node (node (lf 25840603750407) (lf 9372026947921477763116) (lf 25840603750407) (lf 25840603750407)) (node (lf 11953940565911115702276) (lf 1130537660042870852) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 132506789388457) (lf 129755526299716) (lf 132506789388457) (lf 132506789388457)) (lf 3244363)) (node (node (lf 99517413531813) (lf 139650057355316) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898132676) (lf 114358739402766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192074449) (lf 1153051260133146692) (lf 132507192074449) (lf 132507192074449)) (lf 8855220860888101011472)) (node (node (lf 1062952877763625100) (lf 116561655005256) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167561) (lf 140753863868436) (lf 5839167561) (lf 5839167561)) (lf 9150697582724241866934) (lf 9150395795362336374814))) (node (node (node (lf 1630343) (lf 1376296) (lf 1630343) (lf 1630343)) (node (lf 2056363) (lf 135250333057046) (lf 2056363) (lf 2056363)) (node (lf 7852564517) (lf 8560181053094384680996) (lf 7852564517) (lf 7852564517)) (lf 3375389)) (node (node (lf 149538950225932) (lf 109962840309806) (lf 149538950225932) (lf 149538950225932)) (node (lf 12027736550504451858438) (lf 738667307118805004) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906726091) (lf 129757942218856) (lf 15906726091) (lf 15906726091)) (lf 3514795)) (node (node (lf 10847144912192706764806) (lf 131953610063926) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 62128917192721) (lf 3758276628) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 8781695128555888640080) (lf 16577880275) (lf 16577880275)) (lf 100065222246416)) (node (node (lf 3691421747) (lf 9371900864724097204300) (lf 3691421747) (lf 3691421747)) (node (lf 1810643) (lf 1044926379994693654) (lf 1810643) (lf 1810643)) (lf 141303956283625) (lf 7896107270340352737310))) (node (node (node (lf 1138699) (lf 7527082324569524437036) (lf 1138699) (lf 1138699)) (node (lf 4362592287) (lf 2056248) (lf 4362592287) (lf 4362592287)) (node (lf 7449927751) (lf 17181229094) (lf 7449927751) (lf 7449927751)) (lf 3211559)) (node (node (lf 10182981059645083369476) (lf 7379517383576880857140) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7047028805) (lf 134149814779916) (lf 7047028805) (lf 7047028805)) (node (lf 1080994218402152620) (lf 1107993268392067128) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3309941)) (node (node (lf 57728185999399) (lf 112163071557696) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309199059) (lf 882796790993436692) (lf 16309199059) (lf 16309199059)) (lf 136905641074869) (lf 117657408552976)) (node (node (lf 103366241173668) (lf 1835104) (lf 103366241173668) (lf 103366241173668)) (node (lf 794717) (lf 129749620293654) (lf 794717) (lf 794717)) (lf 141304358953151) (lf 131951999451166)))) (node (node (node (node (lf 1106053) (lf 7822230227550390878248) (lf 1106053) (lf 1106053)) (node (lf 1107989974220161190) (lf 16845471756) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843297) (lf 7305658340891777351716) (lf 1843297) (lf 1843297)) (lf 3195139)) (node (node (lf 112711552835723) (lf 9371864818334892130348) (lf 112711552835723) (lf 112711552835723)) (node (lf 175926223028284) (lf 138001997414456) (lf 175926223028284) (lf 175926223028284)) (node (lf 108807751488355205487820872) (lf 9003056034351061729318) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522881)) (node (node (lf 1581201) (lf 116560312827956) (lf 1581201) (lf 1581201)) (node (lf 59928820162573) (lf 90169483231246) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144046262788374702) (lf 9002902928456405270596) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 6420241635954756255760)) (node (node (lf 11068532865973856059428) (lf 7822338331533634011208) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5839052823) (lf 140750642249748) (lf 5839052823) (lf 5839052823)) (lf 136905775440055) (lf 7084306415907579953182))) (node (node (node (lf 11074117765) (lf 109962437656616) (lf 11074117765) (lf 11074117765)) (node (lf 1548467) (lf 138005084798996) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 1044925280483213348) (lf 1925351) (lf 1925351)) (lf 3408145)) (node (node (lf 96217938911367) (lf 6715425586424339398702) (lf 96217938911367) (lf 96217938911367)) (node (lf 125907571875973) (lf 1130538759688732742) (lf 125907571875973) (lf 125907571875973)) (node (lf 136905372803273) (lf 127556637229126) (lf 136905372803273) (lf 136905372803273)) (lf 3178841)) (node (node (lf 125906229469349) (lf 8855301946572114755638) (lf 125906229469349) (lf 125906229469349)) (node (lf 8707854107422429315212) (lf 140747018272782) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419347153) (lf 8707800060372300988486) (lf 141303419347153) (lf 141303419347153)) (lf 7379508356586416799760)) (node (node (lf 11142112669538808283150) (lf 117661166649416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8120885321) (lf 882795691481792534) (lf 8120885321) (lf 8120885321)) (lf 66528440393833) (lf 100066161770526))) (node (node (node (lf 1187975) (lf 9371900844932887904296) (lf 1187975) (lf 1187975)) (node (lf 4362575917) (lf 137999715598372) (lf 4362575917) (lf 4362575917)) (node (lf 15638241477) (lf 1153030367264423972) (lf 15638241477) (lf 15638241477)) (lf 3490077)) (node (node (lf 1187981) (lf 117659421818926) (lf 1187981) (lf 1187981)) (node (lf 126458200129735) (lf 6125057699778824273932) (lf 126458200129735) (lf 126458200129735)) (node (lf 9224444023324234301610) (lf 17181769832) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178857)) (node (node (lf 127005338443943) (lf 8855392018564662329398) (lf 127005338443943) (lf 127005338443943)) (node (lf 123709085556937) (lf 127550328324116) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 1153052360450097232) (lf 2007157) (lf 2007157)) (lf 105562780467216)) (node (node (lf 16308936883) (lf 9372026965513663807564) (lf 16308936883) (lf 16308936883)) (node (lf 1827027) (lf 13288128534) (lf 1827027) (lf 1827027)) (lf 140754200477928) (lf 112160789856286))) (node (node (node (lf 13624254603) (lf 9371756731943835041836) (lf 13624254603) (lf 13624254603)) (node (lf 4228243487) (lf 16845946950) (lf 4228243487) (lf 4228243487)) (node (lf 6912794663) (lf 1044926379994841126) (lf 6912794663) (lf 6912794663)) (lf 3457321)) (node (node (lf 10256777031044682629126) (lf 8264961099116549947444) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13490512069) (lf 1062926485121597452) (lf 13490512069) (lf 13490512069)) (node (lf 1080994217999302828) (lf 1098987168514752568) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3219847)) (node (node (lf 11342766245) (lf 116561118134336) (lf 11342766245) (lf 11342766245)) (node (lf 16309182611) (lf 1062940778772611092) (lf 16309182611) (lf 16309182611)) (lf 1117027414004367540) (lf 1179664)) (node (node (lf 1098981675319574692) (lf 2031736) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101305037) (lf 936856480001851414) (lf 15101305037) (lf 15101305037)) (lf 9445881521099197104318) (lf 6641602578033813061672)))) (node (node (node (node (lf 1204359) (lf 7379517376979811090472) (lf 1204359) (lf 1204359)) (node (lf 35737953558569) (lf 10403037198) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101305041) (lf 11006312484) (lf 15101305041) (lf 15101305041)) (lf 3285391)) (node (node (lf 918813498284261508) (lf 139649520484396) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 140750441922748) (lf 138004682096696) (lf 140750441922748) (lf 140750441922748)) (node (lf 108807751488355205487591464) (lf 15570108472) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260741)) (node (node (lf 1351717) (lf 1474612) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 8560027918612425900046) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 8707800059272789360708) (lf 62129856946281) (lf 62129856946281)) (lf 94567664025616)) (node (node (lf 103915460010125) (lf 116561655005256) (lf 103915460010125) (lf 103915460010125)) (node (lf 135804653068487) (lf 140750776483860) (lf 135804653068487) (lf 135804653068487)) (lf 135805995245751) (lf 9150341752166807830558))) (node (node (node (lf 1543626759) (lf 9371846801737359360040) (lf 1543626759) (lf 1543626759)) (node (lf 1564851) (lf 1269782) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 140748494667812) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 783713206245908618) (lf 7822239238048180518958) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 954875284611965060) (lf 1130533264412213352) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9150666052579048063176) (lf 135253218738246) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342681)) (node (node (lf 810742502202318980) (lf 7896107283534492270646) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 62127843418185) (lf 8560181040999756775438) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919587536) (lf 8781695123058330501190) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 98965710602256)) (node (node (lf 131403384938639) (lf 116561923440716) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967241) (lf 1098968476816801814) (lf 8120967241) (lf 8120967241)) (lf 8121147449) (lf 100066161770526))) (node (node (node (lf 11342585989) (lf 9372026945722454507560) (lf 11342585989) (lf 11342585989)) (node (lf 499757) (lf 1130537657895387172) (lf 499757) (lf 499757)) (node (lf 15906676901) (lf 11140530214) (lf 15906676901) (lf 15906676901)) (lf 3473695)) (node (node (lf 1543675923) (lf 139649654702126) (lf 1543675923) (lf 1543675923)) (node (lf 126458200121478) (lf 7305649320498383061004) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507057873101) (lf 134156391448686) (lf 132507057873101) (lf 132507057873101)) (lf 3342697)) (node (node (lf 819750800968704134) (lf 131953610063926) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 132506252353737) (lf 11006148628) (lf 132506252353737) (lf 132506252353737)) (node (lf 13724918087124272185396) (lf 1153051262549065832) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 9150485859658302554128)) (node (node (lf 1089971177462849682) (lf 136353669906516) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1728715) (lf 15972810774) (lf 1728715) (lf 1728715)) (lf 2056435) (lf 136350046027806))) (node (node (node (lf 1155085) (lf 100067101294636) (lf 1155085) (lf 1155085)) (node (lf 12953575599) (lf 16846225512) (lf 12953575599) (lf 12953575599)) (node (lf 15638257831) (lf 8560172046994641551398) (lf 15638257831) (lf 15638257831)) (lf 3424565)) (node (node (lf 1269899) (lf 8265006135112823734324) (lf 1269899) (lf 1269899)) (node (lf 15638012101) (lf 8560172032700990390284) (lf 15638012101) (lf 15638012101)) (node (lf 69826438324271) (lf 1062963868517138488) (lf 69826438324271) (lf 69826438324271)) (lf 3408255)) (node (node (lf 127554691580068) (lf 139650862661696) (lf 127554691580068) (lf 127554691580068)) (node (lf 5704818709) (lf 13288128532) (lf 5704818709) (lf 5704818709)) (lf 2023543) (lf 116557896908816)) (node (node (lf 65424767508519) (lf 9371909876321398472788) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338135) (lf 1044943972181000214) (lf 6510338135) (lf 6510338135)) (lf 141304358969537) (lf 7895981175048344272936)))) (node (node (node (node (lf 1409392645) (lf 8855256902879259574312) (lf 1409392645) (lf 1409392645)) (node (lf 66524816023605) (lf 1269780) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 127554355527716) (lf 843877) (lf 843877)) (lf 3416479)) (node (node (lf 17043571204107) (lf 9371900847131911159852) (lf 17043571204107) (lf 17043571204107)) (node (lf 11953940565911115726917) (lf 1130512371275055172) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 132506789404841) (lf 2097208) (lf 132506789404841) (lf 132506789404841)) (lf 3211591)) (node (node (lf 10773132750418941878276) (lf 117659824472116) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 121510062301325) (lf 1153012773601722382) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657386792662138960) (lf 1153035866970128452) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 9371720687753653223440)) (node (node (lf 1062952877763674276) (lf 136352864600136) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 135254360342726) (lf 140751447654420) (lf 135254360342726) (lf 135254360342726)) (lf 135805189939383) (lf 95668115193886))) (node (node (node (lf 4764917767) (lf 9150503887250951602216) (lf 4764917767) (lf 4764917767)) (node (lf 1466539) (lf 108862053597206) (lf 1466539) (lf 1466539)) (node (lf 7047258149) (lf 8781532974780047196196) (lf 7047258149) (lf 7047258149)) (lf 3211543)) (node (node (lf 149534722342924) (lf 100067235512366) (lf 149534722342924) (lf 149534722342924)) (node (lf 1630279) (lf 1130538762775740532) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 130855843250256) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375457)) (node (node (lf 1368103) (lf 7822338321638029361206) (lf 1368103) (lf 1368103)) (node (lf 62127843418129) (lf 1153049057485979662) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986896947) (lf 9076897071433748742214) (lf 7986896947) (lf 7986896947)) (lf 100065222246416)) (node (node (lf 1071961176664260750) (lf 139651667968076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549304248956272712) (lf 91263223513110) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 8121032761) (lf 8855301933377975222302))) (node (node (node (lf 1384593) (lf 7822203208151649861676) (lf 1384593) (lf 1384593)) (node (lf 105565801316524) (lf 91269867438118) (lf 105565801316524) (lf 105565801316524)) (node (lf 1892455) (lf 127554489745446) (lf 1892455) (lf 1892455)) (lf 3260709)) (node (node (lf 5704425491) (lf 9371900848231422787630) (lf 5704425491) (lf 5704425491)) (node (lf 57729796874311) (lf 107761535320076) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057823917) (lf 936856480001851448) (lf 132507057823917) (lf 132507057823917)) (lf 3457393)) (node (node (lf 1035927981531652230) (lf 7527172407557188288576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1080987069898653840) (lf 1044925280483049492) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 136905641320629) (lf 1153056760912593012) (lf 136905641320629) (lf 136905641320629)) (lf 9150503874056812068880)) (node (node (lf 64325255864341) (lf 136353804124246) (lf 64325255864341) (lf 64325255864341)) (node (lf 1663131) (lf 107756703383574) (lf 1663131) (lf 1663131)) (lf 14093884496544902398014) (lf 116558836432926))) (node (node (node (lf 1140957189) (lf 105564659515436) (lf 1140957189) (lf 1140957189)) (node (lf 17114325175) (lf 16846274670) (lf 17114325175) (lf 17114325175)) (node (lf 16577781959) (lf 1153029267886997542) (lf 16577781959) (lf 16577781959)) (lf 3359035)) (node (node (lf 1288081174635470870) (lf 7896107282434980642868) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1486246156249423882) (lf 8560226075896518934540) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 132507192090799) (lf 1099005860212703288) (lf 132507192090799) (lf 132507192090799)) (lf 86871082516496)) (node (node (lf 15772000427) (lf 9371900858127027437632) (lf 15772000427) (lf 15772000427)) (node (lf 1098999269653364932) (lf 2097172) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 69826975031351) (lf 9150593946049359642640)) (node (node (lf 93696104730989123407855638) (lf 139652204838996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376054815) (lf 140751447654422) (lf 6376054815) (lf 6376054815)) (lf 141303956250817) (lf 7379481348182792060968))))) (node (node (node (node (node (lf 155655) (lf 9371729708147047514152) (lf 155655) (lf 155655)) (node (lf 135252682399922) (lf 139654620758136) (lf 135252682399922) (lf 135252682399922)) (node (lf 17114587351) (lf 91270471270436) (lf 17114587351) (lf 17114587351)) (lf 9482770504547611443392)) (node (node (lf 5167751181) (lf 8855355984270085161004) (lf 5167751181) (lf 5167751181)) (node (lf 1441187619047702584) (lf 107762541953080) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 66528037642281) (lf 8707800042780114944038) (lf 66528037642281) (lf 66528037642281)) (lf 3440961)) (node (node (lf 1302673) (lf 7822338320538517733428) (lf 1302673) (lf 1302673)) (node (lf 1679437) (lf 738668406630432782) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 7674737355146901635140) (lf 140203773452463) (lf 140203773452463)) (lf 9150341744470226436112)) (node (node (lf 1417261) (lf 136352327729216) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 134148203675668) (lf 1761367) (lf 1761367)) (lf 140204444672215) (lf 139647641436176))) (node (node (node (lf 1155205) (lf 8265006128515753967656) (lf 1155205) (lf 1155205)) (node (lf 516139) (lf 138001997414420) (lf 516139) (lf 516139)) (node (lf 1892581) (lf 17181212708) (lf 1892581) (lf 1892581)) (lf 3178765)) (node (node (lf 9961448974183116652550) (lf 136350985551916) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 117111747322053) (lf 1130517868967493702) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835899593) (lf 130855037943876) (lf 136904835899593) (lf 136904835899593)) (lf 3178833)) (node (node (lf 95119098552453) (lf 7379562420672666271798) (lf 95119098552453) (lf 95119098552453)) (node (lf 8117504253868195217548) (lf 17181032462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419363537) (lf 1153055658179723332) (lf 141303419363537) (lf 141303419363537)) (lf 9150368766067990708240)) (node (node (lf 1433647) (lf 9371900862525073948744) (lf 1433647) (lf 1433647)) (node (lf 8120885333) (lf 747687700647411734) (lf 8120885333) (lf 8120885333)) (lf 9372063017957162926262) (lf 98966650126366))) (node (node (node (lf 11208351879) (lf 139649252048936) (lf 11208351879) (lf 11208351879)) (node (lf 9224227824150015983770) (lf 138005219033110) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6778560549) (lf 8707755005684329529380) (lf 6778560549) (lf 6778560549)) (lf 3391773)) (node (node (lf 9731956877) (lf 112161863598126) (lf 9731956877) (lf 9731956877)) (node (lf 127008023060679) (lf 882782497342144524) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 130857453863016) (lf 15906726059) (lf 15906726059)) (lf 3539297)) (node (node (lf 10847144912193109417990) (lf 136351656640566) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12396716473473078755400) (lf 107756703105044) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577880243) (lf 9003056057440805912656) (lf 16577880243) (lf 16577880243)) (lf 7527136352371890192400)) (node (node (lf 11289920813158069854226) (lf 117661435084876) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1810635) (lf 1062940778772611094) (lf 1810635) (lf 1810635)) (lf 1153058410315284712) (lf 8855337962174994251806))) (node (node (node (lf 1006739467) (lf 98967589650476) (lf 1006739467) (lf 1006739467)) (node (lf 8523358271) (lf 13154607172) (lf 8523358271) (lf 8523358271)) (node (lf 7449927719) (lf 882796790993584166) (lf 7449927719) (lf 7449927719)) (lf 3260711)) (node (node (lf 30238650327059) (lf 100067638165556) (lf 30238650327059) (lf 30238650327059)) (node (lf 7047094345) (lf 17181016076) (lf 7047094345) (lf 7047094345)) (node (lf 8855504637150434525356) (lf 140750642249784) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3252619)) (node (node (lf 57728185999397) (lf 7822338327135587500096) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295916691) (lf 891803990382395412) (lf 14295916691) (lf 14295916691)) (lf 134705544077493) (lf 123154966773776)) (node (node (lf 1098981675319574692) (lf 136355548954736) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761941) (lf 134148203675670) (lf 761941) (lf 761941)) (lf 9445881521099734106334) (lf 136350046027806)))) (node (node (node (node (lf 1138821) (lf 8264952085320225423400) (lf 1138821) (lf 1138821)) (node (lf 35737953558581) (lf 85221546852364) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321745) (lf 8560036937906308562980) (lf 6510321745) (lf 6510321745)) (lf 3219847)) (node (node (lf 112711552868493) (lf 116559775957036) (lf 112711552868493) (lf 112711552868493)) (node (lf 175926223028280) (lf 114359611818040) (lf 175926223028280) (lf 175926223028280)) (node (lf 108807751488355205487820840) (lf 13153894456) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3547567)) (node (node (lf 1843345) (lf 117659824472116) (lf 1843345) (lf 1843345)) (node (lf 59928551661581) (lf 738668407972724750) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144046262788341934) (lf 9076689904751377694788) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 6641602564839673528336)) (node (node (lf 11068532865973856059404) (lf 7896125307828606435400) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7986667543) (lf 936857579513495572) (lf 7986667543) (lf 7986667543)) (lf 136905775308983) (lf 7379454321087469649950))) (node (node (node (lf 13221601413) (lf 7896107275837910876200) (lf 13221601413) (lf 13221601413)) (node (lf 1548459) (lf 138005219033108) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 1071946878650089508) (lf 1990887) (lf 1990887)) (lf 3457297)) (node (node (lf 6420178585566483398790) (lf 98967723868206) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 125908377247941) (lf 1130531063778312272) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803241) (lf 129755660517446) (lf 136905372803241) (lf 136905372803241)) (lf 3211609)) (node (node (lf 99517413499013) (lf 9150449851752004452406) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854109071898083468) (lf 7674728318260832927758) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419314385) (lf 8781587036667273412678) (lf 141303419314385) (lf 141303419314385)) (lf 7527082309176361648144)) (node (node (lf 11142328850567594852366) (lf 131954818023496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510256201) (lf 891802890870751254) (lf 6510256201) (lf 6510256201)) (lf 8121147509) (lf 7896026205547059920926))) (node (node (node (lf 1384583) (lf 8855401018067335692328) (lf 1384583) (lf 1384583)) (node (lf 532541) (lf 1130511269615927332) (lf 532541) (lf 532541)) (node (lf 15638241445) (lf 8707908128071660404772) (lf 15638241445) (lf 15638241445)) (lf 3359007)) (node (node (lf 14026940557) (lf 131953073193006) (lf 14026940557) (lf 14026940557)) (node (lf 117661167575174) (lf 90169349013516) (lf 117661167575174) (lf 117661167575174)) (node (lf 1941613) (lf 130857722298476) (lf 1941613) (lf 1941613)) (lf 3211625)) (node (node (lf 127005875314855) (lf 9150539923744552026166) (lf 127005875314855) (lf 127005875314855)) (node (lf 132505178579145) (lf 129749620015124) (lf 132505178579145) (lf 132505178579145)) (node (lf 66528306159669) (lf 9076897076931306881104) (lf 66528306159669) (lf 66528306159669)) (lf 9371810759746200797200)) (node (node (lf 12282388627) (lf 136353133035596) (lf 12282388627) (lf 12282388627)) (node (lf 1827019) (lf 13959299094) (lf 1827019) (lf 1827019)) (lf 140754200461544) (lf 116558836432926))) (node (node (node (lf 11476787339) (lf 7822239236948668891180) (lf 11476787339) (lf 11476787339)) (node (lf 8523341871) (lf 13959913552) (lf 8523341871) (lf 8523341871)) (node (lf 16040927463) (lf 1062940778772758566) (lf 16040927463) (lf 16040927463)) (lf 3457325)) (node (node (lf 10256777044238822162438) (lf 100067638165556) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 14027399367) (lf 140746884055052) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 1107994367903711288) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 128104447402149) (lf 131954281152576) (lf 128104447402149) (lf 128104447402149)) (node (lf 1089988771796639890) (lf 1098969576328445972) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9150688575524852891828) (lf 139647641436176)) (node (node (lf 134153036538020) (lf 139654620758136) (lf 134153036538020) (lf 134153036538020)) (node (lf 14832804045) (lf 1062957271447273494) (lf 14832804045) (lf 14832804045)) (lf 9408965512754617893054) (lf 6715389554328785485864)))) (node (node (node (node (lf 1204363) (lf 100066832859176) (lf 1204363) (lf 1204363)) (node (lf 66524816023607) (lf 16845488142) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248821469) (lf 107763145932836) (lf 17248821469) (lf 17248821469)) (lf 3293443)) (node (node (lf 918828891648401546) (lf 8855392013067104190508) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1613893) (lf 138005084799032) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205353373736) (lf 15838576696) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3293509)) (node (node (lf 29140078370853) (lf 139650057355316) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323589) (lf 8781388847497343172622) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946257) (lf 8781587035567761784900) (lf 62129856946257) (lf 62129856946257)) (lf 7822194185559232315408)) (node (node (lf 130304812884133) (lf 117661166649416) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553951430) (lf 1044949469739221012) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140204310323415) (lf 92369580261406))) (node (node (node (lf 2617368583) (lf 112161460944936) (lf 2617368583) (lf 2617368583)) (node (lf 1564843) (lf 2056214) (lf 1564843) (lf 1564843)) (node (lf 7315726437) (lf 7305793448880598712356) (lf 7315726437) (lf 7315726437)) (lf 3195157)) (node (node (lf 783713206245908614) (lf 7896026214343152943150) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1026932878649892996) (lf 1130534363923857512) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9150666052579048063144) (lf 17181491270) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359067)) (node (node (lf 1026915284316102788) (lf 8855337975369133785142) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 44535388905489) (lf 8560226076996030562318) (lf 44535388905489) (lf 44535388905489)) (node (lf 1153054011731837136) (lf 9003056051943247773766) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 9371756716550672252944)) (node (node (lf 855780147877691534) (lf 131955086458956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1549291054145634376) (lf 1107975676205760534) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 8121131113) (lf 9371765731446508404766))) (node (node (node (lf 13490069637) (lf 136350717116456) (lf 13490069637) (lf 13490069637)) (node (lf 12953559221) (lf 1130538757407031332) (lf 12953559221) (lf 12953559221)) (node (lf 16443547845) (lf 107763280150566) (lf 16443547845) (lf 16443547845)) (lf 3490079)) (node (node (lf 14161436819) (lf 8855392014166615818286) (lf 14161436819) (lf 14161436819)) (node (lf 1646665) (lf 9076536751577721241612) (lf 1646665) (lf 1646665)) (node (lf 132507057873069) (lf 17181818990) (lf 132507057873069) (lf 132507057873069)) (lf 3195245)) (node (node (lf 1035927981531660455) (lf 136351656640566) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 132506252353681) (lf 90163711868948) (lf 132506252353681) (lf 132506252353681)) (node (lf 112434528969722038816768052) (lf 9076897090125446414440) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 109960827043856)) (node (node (lf 1482805) (lf 1736788) (lf 1482805) (lf 1482805)) (node (lf 2056403) (lf 16375513110) (lf 2056403) (lf 2056403)) (lf 2056427) (lf 1294366))) (node (node (node (lf 1140957195) (lf 7379562415175108132908) (lf 1140957195) (lf 1140957195)) (node (lf 17114341567) (lf 15838961772) (lf 17114341567) (lf 17114341567)) (node (lf 16577847527) (lf 8707745999584586399782) (lf 16577847527) (lf 16577847527)) (lf 3424567)) (node (node (lf 156136825651220) (lf 105565196386356) (lf 156136825651220) (lf 156136825651220)) (node (lf 15638077641) (lf 7674737324360576057356) (lf 15638077641) (lf 15638077641)) (node (lf 69826438291503) (lf 1098992666072973368) (lf 69826438291503) (lf 69826438291503)) (lf 3506559)) (node (node (lf 3154485291) (lf 7896161332227578953792) (lf 3154485291) (lf 3154485291)) (node (lf 7852433429) (lf 13959299092) (lf 7852433429) (lf 7852433429)) (lf 69827109511255) (lf 9371900831738748370960)) (node (node (lf 65424767508503) (lf 131955623329876) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523620447) (lf 1062958370958917654) (lf 8523620447) (lf 8523620447)) (lf 141304358904033) (lf 9150359772062875484200)))) (node (node (node (node (lf 4630618117) (lf 9150404808059149271080) (lf 4630618117) (lf 4630618117)) (node (lf 66524816023593) (lf 2056212) (lf 66524816023593) (lf 66524816023593)) (node (lf 942181) (lf 129753378816036) (lf 942181) (lf 942181)) (lf 3482023)) (node (node (lf 17043571204103) (lf 117659287601196) (lf 17043571204103) (lf 17043571204103)) (node (lf 11953868503918762827780) (lf 1130517868833275972) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 136904835915977) (lf 108864805060676) (lf 136904835915977) (lf 136904835915977)) (lf 3227975)) (node (node (lf 10773348923201055662084) (lf 131953475846196) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 130306960629957) (lf 9529917454) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192107241) (lf 8707908145663846449220) (lf 132507192107241) (lf 132507192107241)) (lf 6715398548333900709904)) (node (node (lf 1062944631225090188) (lf 1638472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135254830145734) (lf 1099005860212703252) (lf 135254830145734) (lf 135254830145734)) (lf 9372063017957968363734) (lf 95668115193886))) (node (node (node (lf 4765048839) (lf 112161460944936) (lf 4765048839) (lf 4765048839)) (node (lf 1466523) (lf 138001997414422) (lf 1466523) (lf 1466523)) (node (lf 7852630117) (lf 9002893903664964468772) (lf 7852630117) (lf 7852630117)) (lf 3277079)) (node (node (lf 1225023080250851340) (lf 9371765740242601426990) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1468229559387750471) (lf 6051171644292049518604) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 9150666052578913616040) (lf 134154378182736) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408225)) (node (node (lf 30239724216359) (lf 8855355989767643299894) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192777) (lf 90162369576980) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 1153055658313941062) (lf 16577896691) (lf 16577896691)) (lf 7822239221555506102288)) (node (node (lf 1071961176664227982) (lf 8855392030659290234956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248956256328) (lf 882796790993436694) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 141303956300021) (lf 9150449838557864919070))) (node (node (node (lf 1646737) (lf 95669054717996) (lf 1646737) (lf 1646737)) (node (lf 1564735) (lf 1130512369261789222) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 129753513033766) (lf 7449944167) (lf 7449944167)) (lf 3309861)) (node (node (lf 3556941829) (lf 117659421818926) (lf 3556941829) (lf 3556941829)) (node (lf 7047028807) (lf 114358605185036) (lf 7047028807) (lf 7047028807)) (node (lf 132507057627309) (lf 1062957271447273528) (lf 132507057627309) (lf 132507057627309)) (lf 3482023)) (node (node (lf 1384489) (lf 7822320312737077985344) (lf 1384489) (lf 1384489)) (node (lf 1080987069898621072) (lf 1062939679260966932) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 134706483601589) (lf 112159850332176)) (node (node (lf 64324987297813) (lf 1753174) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956932425629850) (lf 108856349229078) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544365527102) (lf 9371900839435329765406))) (node (node (node (lf 3020038157) (lf 9371810775139363586092) (lf 3020038157) (lf 3020038157)) (node (lf 12819226783) (lf 16846323828) (lf 12819226783) (lf 12819226783)) (node (lf 16577781927) (lf 8560181054193896308774) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 1288081174635470862) (lf 9150485879449511854132) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 15772262603) (lf 1153049057351761932) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735783) (lf 1108013059601662008) (lf 140203907735783) (lf 140203907735783)) (lf 6715371526736136437776)) (node (node (lf 11745452171) (lf 9150548936441364922432) (lf 11745452171) (lf 11745452171)) (node (lf 120960574963908) (lf 107756703383572) (lf 120960574963908) (lf 120960574963908)) (lf 140204444672243) (lf 9150666003643397701648)) (node (node (lf 135801968418983) (lf 131955757547606) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523603999) (lf 1062977062656868374) (lf 8523603999) (lf 8523603999)) (lf 1157564758855909600) (lf 95668786282536))))) (node (node (node (node (node (lf 155659) (lf 7379508369780556333096) (lf 155659) (lf 155659)) (node (lf 135252212596902) (lf 137998104690700) (lf 135252212596902) (lf 135252212596902)) (node (lf 14967038111) (lf 747687701855387684) (lf 14967038111) (lf 14967038111)) (lf 1157561459784024256)) (node (node (lf 81000834017446539126980612) (lf 9150503889449974857772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1441187619047702584) (lf 138001863180344) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 62129453998121) (lf 1153035864956862502) (lf 62129453998121) (lf 62129453998121)) (lf 3473729)) (node (node (lf 1581215) (lf 112162266251316) (lf 1581215) (lf 1581215)) (node (lf 59928820162629) (lf 936826793187524622) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144046262788374758) (lf 8560181070686570725444) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 92368640737296)) (node (node (lf 59926403915789) (lf 139650862661696) (lf 59926403915789) (lf 59926403915789)) (node (lf 7986667603) (lf 17180327956) (lf 7986667603) (lf 7986667603)) (lf 140204444672183) (lf 6420223629252828135454))) (node (node (node (lf 1351813) (lf 8855301938875533361192) (lf 1351813) (lf 1351813)) (node (lf 11585104751533025017898) (lf 138004279394324) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1925349) (lf 882795691481956388) (lf 1925349) (lf 1925349)) (lf 3162383)) (node (node (lf 96216999387275) (lf 9372062976718496792620) (lf 96216999387275) (lf 96216999387275)) (node (lf 125907840344261) (lf 1044943975603830854) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835899561) (lf 17181474884) (lf 136904835899561) (lf 136904835899561)) (lf 3211601)) (node (node (lf 125905692598437) (lf 7822284278442500816950) (lf 125905692598437) (lf 125905692598437)) (node (lf 8707800064226900869260) (lf 882783596854050830) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419347177) (lf 1153056757691367492) (lf 141303419347177) (lf 141303419347177)) (lf 95667175669776)) (node (node (lf 61026049810447) (lf 8855401035659521736776) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510272585) (lf 11006148630) (lf 6510272585) (lf 6510272585)) (lf 9372058511608756486326) (lf 7084369466302363254814))) (node (node (node (lf 13355835527) (lf 9150539916047970631720) (lf 13355835527) (lf 13355835527)) (node (lf 1548349) (lf 11007123492) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 9002902910864219226148) (lf 15906709733) (lf 15906709733)) (lf 3440925)) (node (node (lf 9731956877) (lf 112161863598126) (lf 9731956877) (lf 9731956877)) (node (lf 118210990497927) (lf 891789696731103244) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 134155988795496) (lf 16040943819) (lf 16040943819)) (lf 3309923)) (node (node (lf 100617059377319) (lf 1490998) (lf 100617059377319) (lf 100617059377319)) (node (lf 12396716465226405969936) (lf 108856348950548) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16309182643) (lf 9076843033735778336848) (lf 16309182643) (lf 16309182643)) (lf 105562780467216)) (node (node (lf 12282405043) (lf 9150666036628746534988) (lf 12282405043) (lf 12282405043)) (node (lf 2056413) (lf 458774) (lf 2056413) (lf 2056413)) (lf 140754200477940) (lf 109961766567966))) (node (node (node (lf 9597722763) (lf 7822230229749414133804) (lf 9597722763) (lf 9597722763)) (node (lf 4228309023) (lf 16845930564) (lf 4228309023) (lf 4228309023)) (node (lf 7986798663) (lf 891803990382542886) (lf 7986798663) (lf 7986798663)) (lf 3309863)) (node (node (lf 30238650327047) (lf 7822239241346715402292) (lf 30238650327047) (lf 30238650327047)) (node (lf 114912455614661) (lf 882782497342423052) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080994218401956012) (lf 936857579513495608) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3449251)) (node (node (lf 1333096278779019300) (lf 112163071557696) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 16309215443) (lf 936839987327189012) (lf 16309215443) (lf 16309215443)) (lf 1117027414004498644) (lf 131951059927056)) (node (node (lf 134153036538034) (lf 1966192) (lf 134153036538034) (lf 134153036538034)) (node (lf 761933) (lf 135247849521174) (lf 761933) (lf 761933)) (lf 9445881521099734106302) (lf 9372062969021915398174)))) (node (node (node (node (lf 1204357) (lf 9150395800859894513704) (lf 1204357) (lf 1204357)) (node (lf 31339772813353) (lf 140754333827084) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401457348688) (lf 9002758795676143108132) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227907)) (node (node (lf 112711552835717) (lf 131952938975276) (lf 112711552835717) (lf 112711552835717)) (node (lf 175926223011896) (lf 138004279394360) (lf 175926223011896) (lf 175926223011896)) (node (lf 108807456308923179341512744) (lf 13288128568) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178821)) (node (node (lf 1843393) (lf 131953475846196) (lf 1843393) (lf 1843393)) (node (lf 114912724082885) (lf 7231862345302922264590) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696983726) (lf 1153030369411907652) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 6715389541134645952528)) (node (node (lf 95119232770189) (lf 8855355999663247949896) (lf 95119232770189) (lf 95119232770189)) (node (lf 65426780905495) (lf 1044943972181000212) (lf 65426780905495) (lf 65426780905495)) (lf 140204310421719) (lf 92369580261406))) (node (node (node (lf 13221798021) (lf 9150485872852442087464) (lf 13221798021) (lf 13221798021)) (node (lf 1548443) (lf 137999715434518) (lf 1548443) (lf 1548443)) (node (lf 1990891) (lf 1098968476816965668) (lf 1990891) (lf 1990891)) (lf 3490065)) (node (node (lf 711647915559436422) (lf 7379517380278345973806) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 117111747289221) (lf 1130538760359821392) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789159081) (lf 130855172161606) (lf 132506789159081) (lf 132506789159081)) (lf 3277145)) (node (node (lf 125906229502117) (lf 105565330604086) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712209) (lf 9002893891570336563214) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014928) (lf 9002947965552190685254) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 98965710602256)) (node (node (lf 96218744414351) (lf 136352864600136) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120967253) (lf 1044925280483049494) (lf 8120967253) (lf 8120967253)) (lf 8121147497) (lf 8855256897381701435422))) (node (node (node (lf 1646727) (lf 9150548923247225389096) (lf 1646727) (lf 1646727)) (node (lf 4094074925) (lf 891802896575283236) (lf 4094074925) (lf 4094074925)) (node (lf 16443613413) (lf 9003056033251550101540) (lf 16443613413) (lf 16443613413)) (lf 3408159)) (node (node (lf 14026940557) (lf 136351119769646) (lf 14026940557) (lf 14026940557)) (node (lf 126457260597382) (lf 738667308461096972) (lf 126457260597382) (lf 126457260597382)) (node (lf 62129722466349) (lf 135255768875116) (lf 62129722466349) (lf 62129722466349)) (lf 3260777)) (node (node (lf 100617059360903) (lf 116560447045686) (lf 100617059360903) (lf 100617059360903)) (node (lf 132506252353741) (lf 134148203397140) (lf 132506252353741) (lf 132506252353741)) (node (lf 66528306044981) (lf 1153055658985029712) (lf 66528306044981) (lf 66528306044981)) (lf 109960827043856)) (node (node (lf 16308953267) (lf 139651667968076) (lf 16308953267) (lf 16308953267)) (node (lf 2056415) (lf 15570108438) (lf 2056415) (lf 2056415)) (lf 1040507) (lf 117658348077086))) (node (node (node (lf 13624270987) (lf 8855256905078282829868) (lf 13624270987) (lf 13624270987)) (node (lf 8523341855) (lf 16846028880) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 1098969576328593446) (lf 16577798375) (lf 16577798375)) (lf 3359023)) (node (node (lf 1302683) (lf 7379562419573154644020) (lf 1302683) (lf 1302683)) (node (lf 15638012103) (lf 7305793435686459179020) (lf 15638012103) (lf 15638012103)) (node (lf 69826572574827) (lf 140750776483896) (lf 69826572574827) (lf 69826572574827)) (lf 3359103)) (node (node (lf 15637749927) (lf 136352327729216) (lf 15637749927) (lf 15637749927)) (node (lf 1744981) (lf 458772) (lf 1744981) (lf 1744981)) (lf 1103514964915290292) (lf 8855391997673941401616)) (node (node (lf 1499191) (lf 2080894) (lf 1499191) (lf 1499191)) (node (lf 123160135106764) (lf 1107993268392067094) (lf 123160135106764) (lf 123160135106764)) (lf 141304358969585) (lf 7084324435803647606824)))) (node (node (node (node (lf 80273610948740) (lf 7822239234749645635624) (lf 80273610948740) (lf 80273610948740)) (node (lf 66524279136297) (lf 85221681070094) (lf 66524279136297) (lf 66524279136297)) (node (lf 17248821457) (lf 108862657576996) (lf 17248821457) (lf 17248821457)) (lf 3318163)) (node (node (lf 918828891648401540) (lf 9150539918246993887276) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 46734412161093) (lf 138005219033144) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803303) (lf 16375513144) (lf 136905372803303) (lf 136905372803303)) (lf 3342661)) (node (node (lf 24741763391493) (lf 9150539922645040398388) (lf 24741763391493) (lf 24741763391493)) (node (lf 114912724033677) (lf 9076536752677232869390) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 9002947964452679057476) (lf 62129856913489) (lf 62129856913489)) (lf 9150359758868735950864)) (node (node (lf 130303739076749) (lf 123158724870216) (lf 130303739076749) (lf 130303739076749)) (node (lf 122060220809414) (lf 1062963868517138452) (lf 122060220809414) (lf 122060220809414)) (lf 140204310323383) (lf 9371702681051725103134))) (node (node (node (lf 4764852231) (lf 7822338313941447966760) (lf 4764852231) (lf 4764852231)) (node (lf 1564827) (lf 10402332694) (lf 1564827) (lf 1564827)) (node (lf 7852597349) (lf 8560172045895129923620) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 1187857) (lf 8855256906177794457646) (lf 1187857) (lf 1187857)) (node (lf 1026937276696404100) (lf 1130537662458789992) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8855486620552901755048) (lf 127557308317776) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391835)) (node (node (lf 1026919682362613892) (lf 9150485880549023481910) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 62128917192781) (lf 1153035863346249742) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731804368) (lf 9076843028238220197958) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 7379517363785671557136)) (node (node (lf 1071961176664260774) (lf 136353133035596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1549304248956272724) (lf 140748494503958) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 66528306077753) (lf 7527136360068471586846))) (node (node (node (lf 1384581) (lf 9372062974519473537064) (lf 1384581) (lf 1384581)) (node (lf 12953559213) (lf 11141341222) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 108862791794726) (lf 16443547813) (lf 16443547813)) (lf 3178789)) (node (node (lf 115460667555987) (lf 9150539919346505515054) (lf 115460667555987) (lf 115460667555987)) (node (lf 4899528773) (lf 7231871351402665394188) (lf 4899528773) (lf 4899528773)) (node (lf 130307900154029) (lf 17181868148) (lf 130307900154029) (lf 130307900154029)) (lf 3162479)) (node (node (lf 1035923583082487942) (lf 9372062982216054931510) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1008921229187940496) (lf 882795691481792532) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13724918087123332661300) (lf 1153055660595642472) (lf 13724918087123332661300) (lf 13724918087123332661300)) (lf 112159850332176)) (node (node (lf 31339638464533) (lf 139652204838996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728667) (lf 16509747222) (lf 1728667) (lf 1728667)) (lf 2089087) (lf 139648580960286))) (node (node (node (lf 3020005387) (lf 7527136367765052981292) (lf 3020005387) (lf 3020005387)) (node (lf 12819292335) (lf 16846258284) (lf 12819292335) (lf 12819292335)) (node (lf 16040911047) (lf 9002893904764476096550) (lf 16040911047) (lf 16040911047)) (lf 3178809)) (node (node (lf 156136825651212) (lf 7527172400960118521908) (lf 156136825651212) (lf 156136825651212)) (node (lf 1044949476249747652) (lf 8560181039900245147660) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13503584177088541540398) (lf 1107999865461932088) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3539327)) (node (node (lf 11745468587) (lf 9150539929242110165056) (lf 11745468587) (lf 11745468587)) (node (lf 134704470319301) (lf 15570108436) (lf 134704470319301) (lf 134704470319301)) (lf 69827109511223) (lf 9150548910053085855760)) (node (node (lf 65424633258007) (lf 136353669906516) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338079) (lf 1098987168514752534) (lf 6510338079) (lf 6510338079)) (lf 141304358904001) (lf 94569274638376)))) (node (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (node (lf 11511308765289750364200) (lf 10402332692) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 876647) (lf 130852890460196) (lf 876647) (lf 876647)) (lf 3514795)) (node (node (lf 25840603766799) (lf 9371909854331165917228) (lf 25840603766799) (lf 25840603766799)) (node (lf 11953940561512800755716) (lf 1044942876092203076) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136905372803301) (lf 114362363281476) (lf 136905372803301) (lf 136905372803301)) (lf 3260743)) (node (node (lf 10773348927599102173188) (lf 136351522422836) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 121509793800333) (lf 107761669537806) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419363565) (lf 1153049061109858372) (lf 141303419363565) (lf 141303419363565)) (lf 7527055287578597376016)) (node (node (lf 1062952877763674252) (lf 139651399532616) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1108007568553951430) (lf 140753058463764) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9372063017957968363702) (lf 7527082316872943042590))) (node (node (node (lf 1171591) (lf 131952670539816) (lf 1171591) (lf 1171591)) (node (lf 2056371) (lf 138004279394326) (lf 2056371) (lf 2056371)) (node (lf 7315693637) (lf 9076680879959936892964) (lf 7315693637) (lf 7315693637)) (lf 3293463)) (node (node (lf 1225023080250851340) (lf 105564793733166) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1468220762355195910) (lf 9395404812) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7449976939) (lf 135253889826896) (lf 7449976939) (lf 7449976939)) (lf 3473761)) (node (node (lf 30239724199943) (lf 112162400469046) (lf 30239724199943) (lf 30239724199943)) (node (lf 53331750363153) (lf 91262015422484) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662547) (lf 1153056757825585222) (lf 16443662547) (lf 16443662547)) (lf 7896026197850478526480)) (node (node (lf 8781505959233624260750) (lf 9150539935839179931724) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12765696389844770111562) (lf 891803990382395414) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 136905775554793) (lf 105563719991326))) (node (node (node (lf 1646761) (lf 7084360466799689891884) (lf 1646761) (lf 1646761)) (node (lf 4362592311) (lf 1130538757541249062) (lf 4362592311) (lf 4362592311)) (node (lf 7047274567) (lf 134151559610406) (lf 7047274567) (lf 7047274567)) (lf 3326245)) (node (node (lf 5704425477) (lf 9372062977818008420398) (lf 5704425477) (lf 5704425477)) (node (lf 5436416069) (lf 127552744914956) (lf 5436416069) (lf 5436416069)) (node (lf 130307497500845) (lf 1071964470836232248) (lf 130307497500845) (lf 130307497500845)) (lf 3195253)) (node (node (lf 31338833174565) (lf 9150485886046581620800) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728595) (lf 1107975676205760532) (lf 1728595) (lf 1728595)) (lf 136905641205973) (lf 9371864802941729341456)) (node (node (lf 93091568025198314593337364) (lf 139652339056726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321749) (lf 114354578456598) (lf 6510321749) (lf 6510321749)) (lf 141304358953199) (lf 117658348077086))) (node (node (node (lf 5167521805) (lf 109962706092076) (lf 5167521805) (lf 5167521805)) (node (lf 17114325167) (lf 16510050422) (lf 17114325167) (lf 17114325167)) (node (lf 15503777959) (lf 9002902911963730853926) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 12819095695) (lf 109963242962996) (lf 12819095695) (lf 12819095695)) (node (lf 13758980235) (lf 738668406630416398) (lf 13758980235) (lf 13758980235)) (node (lf 132507192058031) (lf 140753058463800) (lf 132507192058031) (lf 132507192058031)) (lf 7527028265980833103888)) (node (node (lf 15772016811) (lf 117660629778496) (lf 15772016811) (lf 15772016811)) (node (lf 134155184283858) (lf 108856349229076) (lf 134155184283858) (lf 134155184283858)) (lf 136905775538391) (lf 131951059927056)) (node (node (lf 135802505322663) (lf 9372062999808240975958) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321431) (lf 1099005860212703254) (lf 15101321431) (lf 15101321431)) (lf 1157564758855909568) (lf 7822203205952626606120))))))
set_option maxRecDepth 524288 in
private def p23702 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa12762c38b132905060d481409d23118474d4e859d2206a47424ec38bbe1672760c44f1b693afe1c582c29d7b13042ef85069d7701246dc4e9387263a4a72dc0391cb537ce1f6837e800f001c05246eb87ea37ca36ac6eb0da9189e37486268cf71bc433d82269d73034c75bc3730042038a75ac53d0b393ace21785089d6311c417782ce87071634103438187020f0c1c14e99807a3a62757c0d306e603b41dc86418c8219fc3594ead8b1a0e6a755c4270a113aa622484b89d4f08b40da4ea588521672751c47302de3a861798e289d3f00841b980d3054203b434786398dd218e274ec41b1d3707c40a14e95805a3a5274cce831cfe11a2348c69106e61bac35683bc9d2f034c0764e7f9cfe1a8274ac32105690c7e18f831307b93a4e1c883dc9d23118c16046958afa10c20ffc1fd03fe091230bc6170d2938a622584b888d311a47144e8f89821422746c51d08da1422739ce7309c13a2e317864e9d1305fc1224e8788d6050a742c6a11cfe0502741c46707120b0a369c6d30cd13a0623081f10b76397470e8e7a9cff1ae43334e7d879a0c8a73dc435092139e6217850e9cef124473ac6990d9539ce21785669ce311041b882a09cdf167c2818430873b0bac70b439b87360f2c1ce4dc38092370a736c361073139ae29e8455086139a61b982a09ccf398c07646d38cfe1b4c2464e65858603ac731c63d0d3d398623d820980860b42103c2070466082272fc567039613aa314c6e50c51397623080390285396e06981f1028603b4332c6650c7b1b6431e41ed808e0b3a0f4c1ed045607a272ccd6f01f536b60248dac9bd3101c1cc457191ea092412588688ad7161c6f444eb8ae210a42b544e789d6109c273466d8dba19b272bc55112f1395622f84909ca7116409c4e5180ce0242727c53d0ad1393629e84550ad1392613b82009c8b39147248e4519e1392e228832109d539262dc8d449c8f11446cf4e458b7616d467a4e438a7a38da720c5d10c0138fe12285a58a8a074a2d0c5a1085a169271eccb91976144c65b4e3b88fa056a6dec2731b7938e6058817900ce0682373c3e907d60ae233ac6e70ce938de23a85df0b3d38d60cd81a302f2024a719c3970b3938c603380929c5f03cc0494e2d86c6152236fc6eb0dbd37be03380ae8b5716ac65b4cc99bde3322715c179002d38a60f981429c4f11ac1604d038b6a16ec6814e258cb61b8636c86e09c47071c1224e2188f210c270fc7330aa21dca70ec50b0d95386e34c86a49bcb004c6f24e1982ee06d2515ca9503ae28aa2d5ccbd0b5632fa70bc029056d385621885d30a860f72709c2270d021bc433d4e119b4a048234cc6e90d31383e1e483db0649383623684b28a7f174c29f42e188720b8414f4e0b8a1205dc122453f8a7e0f72704c1d70876007c08f4e0788720b8c2484e05880e040a04bc409050217aa04ac095001a025a701c3ed054a0c92700c5d1080a16642f44dff89560d3429c4dfd881e37ee1458df98d821b0c3444df784ea17aa306c36900260e641cb847b059d182e004860d0c1537d626383029be7103c2ee8df18dde1aea664cc930b6633226f7c5bb0b5e32626f6c27f0bd937ae226816d096d37a613d85e686f30ddc1bc83dc9bcf102c0884de5802a02ba6f1c1cf048937861f683289a8f158c2e44cf79a8e33c42d78cf69a8f16ec2d98d468d5f196433c46138c261abc1dc45ed8ba217b26efc2830221377601780169bb70d841ee46e388a20c7415c4647800a000432346358dd618d236bc6e90dad185e30b86e29bb3116401782b49baf1ae434a4dd588ee0b4a323c0e30c8e0ee26e9c6ad0cb31bac32c465f88e20b3a30cc6190cbd01c607980709ba30ee433982a08d9f1b3c6e7c6d90d5d37362a081d29b9701bc0574dc983b6245a6e0c125002d19366e0864c9b8f13b40dd46238c4619326e2c5d102b611e423e85ec9b8711fc1674dc18de21aea6dfc42f0ad136f60bb81ba9b770fb41be40d58a8e03540e94db988fe0b4a6dbc47f02b518de36c86369b6b14f42b34db387d60c926d8c6730769191e32386349b5f1bac3484dad88fe05626d5c62f0d79188e3118da98d76103a6d3c11f1b4b1a5435c865c9b47095c6c846738d22191e37586ac8c8b19cc37386468c37186c32280f48bcf17442f34da18d221bac3664d9f8982138a6cec177036d366e23784b29b3305dc26f8127033512f6212859e897712ec21284bc9b2f10b421785069b2b109421385069b2711d42cf46db855e0e0a30ec61d0db536460bb819e9b1f0bfc1ee4d8d845a06da28dc4850a35362e01f8061001a02ba37bc25f0ded362630e862d017d361e341862f8dda191230fc61f0c5d361609182590331360e047812d034136060e38d7f82ee096412248af84c2097c45746f7838607ea330c455056d143632b850b8dd2198205ac50b08561432059c0b3002202d2345c6f7050e1886310868a8cdf1bc43374d7d86c20dfa6bdc03f015d35e6131828b1aef03f46bac6811ae71bc43264d7181fa35be37a86558d861952377c6f10ddd35b612c819a9ad70a2c6b4c6ef0de21a026b3c3f70fa53596130864b849a0a2c03e868901ee187c3254d6380fa03dc6b0c0bf0c571914376862a851f0a3c443807f0e2d0a3e03e80850eb50a3614782210519357e1f1824d01e935761fb826301f5) (q (ReplayFast.packedGroup 6 0x68e01a82d5182e0bac0d18c3518351b2623684470a3a12d2242c44709690d262d48c19090a0d24288876307162b4c59e846f176a12d227bc46b006a034c010860b01361b22242c3a90ec5050e70680350b5216ec2da846118522d546178c3305d611ec29e8acb184e050c2ce8c2d0d6212142eb81a909ed0b8618382e089ef1a3c36b84f698a30dcc1dc4c49889211bc2df84b4987f373c34f4b5f9d060e245af4c37886a14642454bb788a20ae25afc69f1b9e0eea348c0391d21199634886b08347068c61b8c51175e2edc5ad81f91d5d068e2308665087236840d18b3d03f22d7a332cbab187e2d5c0fc838d0cc930d62308c350d96142c23081431d222eac6d08b3c988b017c2344c3d87d20df261ac491092610dc21c8517187a30ec6208acb8a7a16f47614143985611846138b5515961ac46d0847b0d1e16a42da850b185e050c29e81ef0b4530c61f58322982310dc2db8490980f00747374acf959e304a5dbc38d18a12c261c68c22892b12540524abd80521b0622582b488d33a7455e8469004a1b045db8b0516220e2c01d80cb15fe24cc5868b0903e211ac74b8e6305852ede3608e9d157a11a401280cb1266305c5d3803707160afc34f863d182630145a981f11d2d2ed6225844917562ecc0108e708d833a7455e8469004a30643608041176a2c145898b1108be0e2c01d82c30d3e1a646e786cb176e032c0308751161a05741a185bb09252ede1dd85bb16192ed636080411d3a2af423480251832032c030815d182e2e9c01b838b0ea20afc34f86991836304c6e786cb0b76124c1a183ba95a70e245da46c19d3a2af423486c1160a2bfc5868b1316123b9458846c18d822ea47628c288d832b4c4ca86c10716302a360c03303e21b040b18c4316b6389c1c58ad58d3e18f474b46c183e239fc6218b590b761b046228eda95a72eb459e8baf174a16ec0b184611c4e368434c8bab0d96360473d8bb0959f07c473f4acb984e2d546158e0d1b412b0e29084b2957b3a74771498d919603a4458493382de0104030473788de16fc75a46f78e5e1da410d87468dbb073406b46298dee304a24ac6290c1d11a624a8c190dba11a455e8b0f160a0c244998b110716263457f8373132e2682234cc19092a1b742348ec90e6e00cc60c8ec5186a2b4c5ac801d00ca0c240698373053a1824347499787da0df41e983248e6f2b0c5d680b9132a1d3c5db810d132d11a660c84950dba11a477446ed87160e3462444699832125436e80431cc20b4410384690066301c39b80b915a22b3c56a86ed1595301e6288c0d03f23bb239bc737184e2d546188c07087207e474347378e6e30245a88c11087207d4743c38d1d3d1cde0f881631026016c39b4469975e2ea45d58bb5174a10e401a84688ddb10e423446dd8dda010c36e8e8692672c140218e6105a22c5c58481f9071a081c4994bb787120ea45da8bb70b82266a776c38d12653bae0b784b68dcb0ad4159845506fd125674e86e51dd1124e24a841b09253ba64ca8c171dcf0e2c5d34ee582c607c41c586649d3b010c1664e0d9c1a30c42d78c2a8dcb30643728e9d1d920b645884ec980861b7274ecee50086013402586e518323b9c05c8ec91d3a11bc2df8ea09dcf0b645694e9d9d3a0b64624838d0ec53b9637286dd1dc7306416c8c169dc3168c2ce82791dbf10240814ec99d9207a416c8ad316b2311c05c81db0e5d3b2616c8c289d3b0b645d646e598323a7402186e49d830bfc0384a4f949e29441ee4e9d98320b343724acd81722b32743c2e505be30da622cd8118893a1622f82c09cff389c73f8e869d03111c2594e6f86120b82732c5cd0a7a172a719c451056938362d985bb18a1358e6ca8e0c8def306c0b18c048de311e40ab46ed85be0b6461a46e98c6e0022372c2e505b2310a168c47f05a11b7623882d08db711d473746d988fa38ca364c03b1cc91b1e1298d6288d3118423446c388c63a12360c1631d011ae601c8e9c8d6f0fb436d46b5841a1bda2edc5cf0bb517662e785d88bbb173c2ee46b185c63b22346c5bd1d8118c634686308d531b0c36046158d721852351c6b90d611a8635c86a08c7f1ae431f466b8dba19aa316c6dd0c5918463768610844f1bb411343bf8de20efa0e2c6d903890bee37282fa8cfb1b9435446098dd21822211c6c9084519c63638422877f1ad41df46118d6e0efa17dc6a305f5089e33e8226838b19c40e240098c220022307c60f0011182630480088c2b18540044edd88ee0b2a743c03d1d0d38b62e98e2c9c4f00f47134e0581de3812704c1651c1137de2e88df69bd711cc6f540d781e2035a2a4c5d30a9117962e885e48bd317442f445eb8ba217aa265c5d50995040e07781029c0309ec70040978ba2025a6dbc0491b6d3b6e6058c3508c2368276cc317056939de11d82350405213622f8e770579208e42785cb109a17ec4114da185c6368270ec53d0b4d068e2308e1d028506760ce822d03453b5e2c685c89dab0bac1674e5d8a26122a332c0391d2e199472e4ed380860b3a764c0211d913b460218e9588ee0b3a6c0c4511d2919fe13b8d808cd319fc3344e9182c63a42767c2ff06513b0e23a8ec29d9b10146f64da18042381c6d08ec888d3058c2d884691c3b38742484ecb8c161a6a320c64101d9055623e81549d9310e47344ec79b0e) (ReplayFast.packedGroup 6 0x3cc020801694230bdc030498d835226343cd48cb87a2090411b81bf07ae0e5c5088a311476290452183890352232a53fc3d107ae0e7c11b8241036a284c5348a5714f229fc0d4838f11952b3623a85088c2716cc3094443888607745664db9848208bc0798093012a00ac0cd4aa7819a2a7e0128060953303c40798049002d0f6e1ed83c901e60254048802d0645286e1fe80fc8c4b01243124a098cda1a1a374c6e901c522d6029824107a208dc1eb803f142601040218a33036a29a41cb838b0f5b295c5198237047a03bc530820103e21eb404f88b493170e6474e488393160b8c441498b95320b7454f488385ae2a9a02ac45100520bc402a48638b1a081242dc4c11d191ffe07880f30052005a396cdbf09c51c2e042870a8d2f147c23a8ebc8c331304710405380a629c453088830c323d44014802714ca291c50d8165184d18661718f5305aa0b8c1728a6514da114402ac3150569014e07880f3002e220c014805302ba0152272c42b09d101565328027143608bc120819914120f241eb837306fa13945368e0f06120b7c431898b00fa01543ac44e5888e0f441eb852905ea12dc238846f14d229fc1ca82d707122682029c02914ca00644418447048208bc029851d0982009c0cc8a47143613942228373060a0a8c34b86191b722982029c02914ca220c2238a09048208bc1e483d7004e066450d837d06e61cb429482f500a611cc775405394f2090411b8a57036e3a0c50981a90ffe216c029807d0e411cb60148a6514360dcc1eb83c906fa009c5048a6d1c1e0c2441b8a47143609041178237047a03cc077805302de06dc53081e3015a075c50980b90e59220e7a888831ea700a45324883941229d47a88883030e009c523488387920f6c14a832b141229d4186822f0482067c50d829507920f5c4414863948e286c43181d714c1218e117823d03c6218a441c37d06e6220a741c0f301de3a0a0abc47302ad3d460788f4f81e6005a741c0c90159184e1c486131d053d3604280f68d0b134c26c84308ceb0a2433a86849e97175426383dc9e930fd42e783e30c213d1e1b0837c9e8b10b4212856c9e870f8c79c4ef384d23bca7a0c3e31e723cfe6d5840e8c6318c43624f3d89320b1417b4f3b87a60f341cc4f3984a601f407b4f3784fe06f62c284050bd106e60de823503713cd60a382069e6717d4796c5011e593cc62cc820491fb3cc447e821511c53cc610d820d126d39de0a38e77036d3cbe20085f11e5b09fc2f54f2b86d2035a794c3c307313c9e13783fd0bb937de2028df69e4b150c1b64dc78132371a779c3f51de53c8e20085ec9e43053c7244f1f89b613542184f0987f23c2278ec2650bb53c6e37882069e3313c42ee4f17838e079a78ac3cd06513c4e22882b69e2315cc1034f0f87a60ca2328c6750ca13c3622a82b49e170d9406b4f098aea176a783c1991e0b114c09b4f0386c20e5a780c045002d3bfe26e808d033d35c61378d710bb53bf611d819a9df70d841bd4ef9846a066a77bc27303753bd62bd85da9de715dc2ed4ef188f63b4a777c19902f61382776c44f0ad23ba621784e09dcb15cc1024ee3828e06d2329c62d0ca537461b980211ba13b6e2268ed9804e04d2765c2ef1d913b1673181d90d5d3afe224846d0a42170c25a4eb3880217a2758c0471d291bc602286f09c0f11842dd8e069d5f10b47594e9f8d020a2a08dc1d7023539c622c8e709d3711640178b549d2300b41594e8788b200bc15c4df580d637d273fc6830511132626481829ce300bc15b4acd959a047a5d4c02d1db105b60b68ba885d3112c1744e6383b2398a737c4490b8612ca734c445053d398e221811e9c4f0bf42654e0d838e0812357c6af043d2b3656680e285d30ba415a462588fe055a043c625010d36e601081d7023d368601c8e9a98a3115c09b4c45838e09dc1024c3587820e62619c2591b2130b62268134984f008c2228e6903ae369a5dac38b05b20b0a561c46d15852ea6239844d16ab05640ab81370cfe04d258bc459026d2c5601482f100c12c4e22c81349623010c7584b0d83460e2c309c6130d3d2c2e069806500363b2c0d14b05804e04ca57fc0430cbd2b4e32c811e959f010c1778060959b18dc32d432d882e0d72193c327078a0cb23bdc7770ef60e843b84acb89ba14ca378c1b30de111a61c58ad2857f169c0a1c36b0a8a035a01bc143008200dc15f8db916210afe01b814308d20b5402f82bf162a118c582803b0716068c34f863d00822bfc5868e9703de07d40ac847d162d0b0661f82bc857f017c02082d508f205640f78aff160a00ec1c58e970c7a1a7c0d1841b08be3a7c58982f3161d068e01d8ebe806f050c160816f008211cc0ac81ef08d20b540d18037174e0afc5a9469d87162ea2160c69d006e306415d846905aa0bdc0148acb159a306c1a4845f05821a7c34c8dcf0d9630dc60e845106420ae41b78ee707710afe1c58ad5057d2b2e34e846900ba3b9c3b146ed838e078a36bc47d02ad1a7634e8c1682ff05fc218469d9d76050a33ec4c900d2060a27bc6ed17590d262dd8c1282872c2c602846905aa1b5c60c8ba7188a050c179805d1c4e305434d869d0d3e36bc33e8dcf07162d4c27b834918a11b5e2348c190286068e1778c1682870b543148143174e2b3c6024143980a18a40d181431835))) (q (ReplayFast.packedGroup 6 0xc8a808c47b0b3d316e0b28c5aa01709d4805500f9ece0912806cd930735402e2fb82929c4f13e4713500987820df2803c3d5078e0df27fbc46d1fed18ae31580c2a00b00fc02081b4a00708ec0f0819a9df33be4149500184b204b47f74ff188de3fc42cf4fff86ce15fc2ad8f8e9ffb170c2fe4d6f84de35ba7fdc1c704013fe624d84309fef11bc2f64ff5820e02ca7f9c46f0b3d02b601f8061001a02b21b6c36d07b939661fd826f1d1a03a472c4f7f84d63dfa7f8c42909693fbe01281989adf05dc0da8d9d013213b46b78a1a9fdb06ec0da84791fd701040ac4fe985aa12427f3c173008238ea7bfc4f11efe35be6b78f269fb709fc7ed4fe584fa35fa78cc4db1e313f8e13e85011f9a3e120aac1551b6e0e6a6e2c409050237127f0c5990bd9186e30d86829eb309347ac4e2789a6389a7efc56303d13f7623a85a69bdb14146f64fdb8a0a140c7c54fd98ac204ac0f44fd789ba067252bc09709f2295a7eac27701de29e412281af146d3f4e12682611fa33e6c52d4fcf825207a27e6c27f0a0a06dc23e8f629ac301fc6b04fcb828e29e27e4c24d14b53f1e163839a9dcb3b9475e4fc59ce23f0e1e183d306553f060e48f0a9f7f28dc0884fbd8a02025a6e3cf271b8e286a7ddc30d19b53c561e08f149f7313747184fb78baa05ec1224fb584b204bc2b081e49eff0ff47bf4fb3895617227d8c03f00c13ebe2b0849f0b993eb6097856103d115ae2f7856a9f5735d407d4fa9824605ca7d3c26b01f93e9607881c91afd3e460558f909f4704b40f44f5b990e2fec0f88cf88cdb027c1358f5a8c9319b43244fa1869a2b2a7cfc12d1c613e762b381e69f37361c1454e9f9ae63a7a7ccc1e91f2f2c4c1c04dc59b8a011451b4eab884a3aaa7cac2a71edd3e4e11d822d03c93e4605480169f1f072c2a44ecd8b0a3b327c6c1c9002d3e2e6bf81cb08613e261f682a51e9a0dea7c3c06f00ce0c927afc5971ebd187e30f86889f0b06dc7c281ba83070bf417f81829f0b01140ac4f839b0e0a327c0c1cb04893dfe04f80fc9efb10a421285a29ef709147bcc17b08613dde097819c9eeb00b415c45438a8610c27b9c35b19813dc601f8a369edf0bdc02182d29edb31740a9c04102a53dae05c8ae49ed30a941914f6780da060a7b2ca8d159a025a7b1c409050217b27b0c50508613d7e2c884309ebb05ec7134f5b87f603f27acc2890d0618bc52d4f5784f209127aac12314ea078a7a9c17b09953d4607483fb01f53d361e983229e630a941c04f1b8b02162c2184f1984b204bc780c17703353bf627d84ff08611bae2e786ea961709cc585488382d6220a332c2e30cc93bd61368f18942f117450b4edf84f63cc26b8c3fd1ae1381e0b18e068237007c08d4bb580762ed276dc2531dbd3af61fe8ebc9d1b09a47464a33808628ca734c0231cd1340e2d78d02962700bc5894abd82e23b6a168c2f31579012602482d09ca700bc7294eeb8dde0ff475e857307313b8e1f08337081d3b7e1f38f4c9d7b09bc2ed4e9b828e3922746c3f91de93a0e1f5834f083139ce12582849cdf0f9479c4e5d87fa35cc37780fb03ea176a52dc3e714b5383e2808df18bde025a6dfc2130519369620482810bda3c6c51b4d8d81fa194c0604b0b9b1a0a4a558c3f70b9e103c37586bb09da35cc6de809901f92a9e6f885da953309dc7714a8d88120a042f44a8987820f2c542c56306fd29fe6fc840e94f309e41004a75847608ac091819a94d306dc0dd80671e01299612c8efd03c929862c285c694b701fc07b46958b061a5252bc2810812025c2f484fd0d2929067208ab0946f0a0476f431d86220c741ee40ff81fe09fc0594a3385da2a9a518c453032a04d250bc4351cb9284e1798afe9197008c22282a09107010423e8e9a8ea303c40798a0c8793113c739429f942e290453a83c905aa1d440298e2f14b60c8414f4751809e0f2653a83d107ae232c02988b500860e5c1e48a7114d228cc441838b0ea1220e441805505ca29b21e4c8cb00a60f2453a8a31046e0104120803f036a284c52b48cb948229d46c08a371ea2010c020803f14c2220c236846f119529865308a74946f29d45208d8114b628dc53c806114ca2a640b94a6594ea296c5324a79948229d452d804314cb220c14f4a37948238bc53a80f30122137c51b84b7009a29047a84a6194b60a7a465ca7f1195296e079819701210a7e5238a6500460a7a361c03d0d85290e01184450239284e53c803f142606a402687fc946f03cc04884dd012528c622384c10a3a11b421884b30a0e0f4411b823d07ae15f42f48e6f0a910a7e1e48a7501e6024c0488305030a065c5238445053e369408e40c7818e37ba50fc4e1011e138a506c02b002d0c5618a8dd887930f2453a47ad80561eb2003c00701d91eb6229819702690f261e48a308e7f11bc75043c9948228340ae8a410792285c4998061007e010c52b8a3307a20f5c1cb823d046e080412081f1036a29a4509838b0f5a1cfa1e4ca0d079224cc02080cb00a50f2652d83c9142f032c0258052941b03c407989a1809e005a1e4ca370072287c1e883d700c200fc0218a17072e2a241c5846b079201546c08a8d141a0b6458543c9943e0f241eb837d150a0dcc16b89a0946328c4520c00b004a014a51dc0331d2d28c65388a3114ae058c5304a3181e2) (q (ReplayFast.packedGroup 6 0x31748798eca819b045c08a84cf030e033430b82df194d185e65e8c9f0546185c20e40cd95c6323456d815f019a00944998c5495c70b5c15186930dc210746588a3315c542d622585bf0b82335c1b88ca6a15b325c1b88c8ca0df21fc2528961094e129441885c10b7e1294226906f03d223fa837c219193527f67cd8d5e92330fd485a8f1c850b16fc252849f0896129c43f8983135a21441c089f5074627f42c6895304be084c81f824d123a41bc142487f821e17042df84a5089a112c22390ed10fe278c8788cd7184a326c1d681d90702246243fcef921e221fc85688fea1fb0f4c1e2837aa1f70ffc78150f98796106254fc97f153d2a9e1fa8aa6a1ef0fb41bd4e119c220a8a87ac04921e716346d64ef984ae3be2878c25521a60a4a877c4cf0fed3896712841ca1db129c4214e7d87d639f420c4c4198960b5c6204d7d87d235f2875c5fb20291a2e124821b0d1543a61378f08a0bf092482f50e3849a438a721c5bd1c850dae0e8836aa1cf090414f84cd045e067a558c26f1561438612690e0a0e703c483948bd84ca098412f88bca1cb094c07b4f978ac63e5c7ef50e384a621ea4d5d0e313560e844d150e3874e0eb44f850e19d8e03da3f0c3f507ee0fcc3f050df88aa0ae27d3c09f1f4d25fe008800b0121237623f843091b323641d088dc8f1725e41d0897e86430c843c550dd8302132a86dc833075a212a86cc24d1bf9435e1e983c506fd42d685a86f4954f2a9c20750d587ea3c72869c23304520792868c3f504ca37f27cfc25903363e7c0cf50cf9cb21e12866c23b038e3e12716c1cb1c593d5e0778f568d8f0f8c36350cb849a03da274c45309d143267388326a18b0da4862500388960ada4ffc96900fe1d324f9c25920050db61b683a9075e27ca1b6c9ff074227e20e4c1c9047e072c1b650c788a63b62862c1c901ad139621284e4a18700a415a50c18aca0792716c55d1c5942fe1f0875c9ef709647bd4fbb86ce163c1cc4f759f7633ca3d3c62f01ed1e2e2288f748f131e2c3d38793042a1e22101c27b0b22080a85ec043004e018285dc0271f6142c6097844914c925f6858897d075e25d285cc3e1139942de7c68244a16b1aa4207442d885a10942b3495d8fca1ef61d787da8c9b103c32680fc8f6325744bb83ad12bd1e9e10e82130f611e2e3c587bd042e1e9a4aec3b3075e2572859c3e107be2702858c3a9074225da7cec1e70a7a40647ce50af9d1623aa7b0c5591ec1361e76d8d8720391a2e132868b1e1142b608a8c2483bf15440ef50ab829e081a854c4471b3d38fe22b85688273114c09c482583e22f6240cce530272114c191480d899238fa107c20f103220341068824a14f1464660467584be19d282dc00d20b54296006800b015d150e2a183dca14711542b75077a0ee05ca850c1d903ae2de20fdc26703f5427e2b181e69dcb09dc7724f67898a3d9a138c271052542760a88206a137070c0ef50998352318a849c57f2125425e1b383dca12b15fc2c48f1ea1271624342424f82ea093c1134653884a114c3295091824a41ea6bacd752081423e093819c8ceb083433a507f87da0cac83f83288adb11542b6508d824e05ca7fcc4a31ff1422e22984e083bf09440ef508988aa159a0efc1df1251421e0378302a10b005400980b0a107161473650818b0e17b283fc2a506b915062a08568a0fb1664736507b811e06622a3c54706d2074a101c1cf040541e60a382771b390dae1b585489c3b172c70e85cca0ef017c259507583a615142e450738ba6074412248f39ae61bbc479506184924182838c24d05153f461268fd0a0df361c49450178c5e405a836c1270add41ae78d85ca83bf03840ef5069824a023c0ce50678bf60a4a832c0250125418e0e68204a0c3099482fc21b05113f862038e6c8a9f14f42cf454d84f63f82211c54d0a9e108a82ec4710861416e00580b0a0b309e470250178d06405a82bc1cd1d3539ce1308e72899306c4264472d889e1cb26d2c5871b4941560bb8d910336414e0159051889a04da772cd730dde3b9411d88f2a09f16341c1862507351ad681b83d31c0519d633a86b4a09b157c2ac85029ea311242b74dc78abe1732494c25107ca038407a48f384de371a475c2671ea119460178b1683f703a41fd81fb0ca203ea322c4490ad1083e10788eb043224a2107c20f042623ca0efc64503bd3d862af84308c93067c0cd802b18a1155e29485ca8aa71924340441d8aae10742a9418b8496062a281c5031ec139761348e5d0c85412e1fe826f01f541261378e5ca08f09cc1494a1b84de286a822c2af1b75410e817802703c539a616a8e68a083097c142503f889a11240f44d7b836e06e40be8d7aa07b13b404c81b8a07710bc21585a2a0730d8481bc2a51b7540d622784e2826304c40f45033880a17b2818c1bb036e01146f7502f83c6406409a502d807e37ba815c14b03713a262ea8e88a0530d841f682a506f5409e21584e2a04b071c7e541f784d20ff475e81f701f53e062e98f80a04706ec0da847902b1376e1f68dda899301b426450218a7a12f42b3501f86d20f7280ec24b0515406e13c88629dcb1bbc772501983c6115c0f34f57838e3d5a329c1730082056a0c1c183048902ee32980ba8c931bbc75e418d8c92063280bc265051506260ba8188a02b12ac2e6501387da) (ReplayFast.packedGroup 6 0x4cc1798a72826738940998031087a16c43288b13019237647388a6b06de075411883cf047e0f540f3856314e611bc25d839509ba1cdc5488a290b66184a105c40b0bf904ce2d88031162613341218231033e1a3c5358031087a04cc23a84790b622c4c26682430462067c34783cf07aa0e7c11c823f041629645408a35071207e44a041338b6200c458984cd048608c40cf8647065e0f3c11c81330a6619dc0dd88cd01961d9c50a809f02061f4233bc031047e0f5433b468f8b6200c458982eb217a02346ec4677807e019c06b8ddc8c8f16c40188b13099a090c118819f087a03241e782390ba208fc237847305e60b44738808d217639b4081820b132a267c4988e590f8118de19c89c689d30f3c11c85d1047e0f54100837b872e168215dc1631d310a6e5358a8107122762099c5190a2a2ad2018c0310266297c53541338d1e0a6c539813314ee17542e98453196210c2099ca6708ba13a428b80c90b6210e4099848b0d9a36bc60386b10ced04ce274832f0266174c2d486470b6a16bc55c8abb161a0aec23d8f1e853713a406485d50ba6281c1bd8aa1156a11dc2188457156e0a6c3498637147e289c54781db1d710dee5338a0f11ba115c53e8a0f11ba115c1ea83c706f613a4183832f0266010c1b888dd08ae16c46d6847f05a616d476b89be941f13a406485d50ba629ec23b843108ae29642308a7d053616d46d786cd186d281e274851509da1334197813314ce14cc18389b489d313a453749f18b6a2a52347c03114d513a60188a6b0b620bb406890bc85771754274403193e217542e8868f006211b42838521150500c63478a6715660c2401885b105761eb428f8a0e8577299c559830714ed00c601885d5048608e42e88507016a11e40da4031941600ac01882bb0b6200fc0628a108d1f29ec018813314ce1a3c5038a77161b1754845468f806204cc533868f161a299c2d887ad15660c245054ab3806204cc15d80c915652c36018813314ce1a3c2994ab385ee2622347c44d0baa1a3c2708a77140f0c1c28a89b48d1f113406485d50ba614445038307061229dc2d887ad0d1d281e4da8989093210c239bc5d115661cdc66749f1806229ba347c527141d19de51487ad140d191e22b86768063299c50e80c9006227c422b86770c8e117c358868f0d32068c51a46478b522a845138373147e0e2c586841b1ba1184e1c486470c2527c64f88a7c955b058c5314aa986ea288a4f8c3d5078e0dec1ea82bb079e0e5c51a8a6706e20e2c4f846778ba6401c2b344f1933e13c44cc403181a216c401382f500c200c433b852d150519de2d880c9097619dc2d4835d08162d7c54041338b620f641e383250f5a0c8a064c0c914d60b74099498d83e2058c40f4133826608e401f83cf020601040648243047e0f540da8aa914e611bc236820b073e29ec50a8a59131a28d2554c5d50ba610f4218844d05ae2a82552c529096d04ce2d8802705aa018406882d50b62009c03080c9048608c41e383d502662c4c3288dd91ce23bfc54284bb153b2a7455282dd15592a7617282d9155104ce09982df05ae2a92099ca9b05b22a72064c2d50b62009c02190bd04860f647318a33019201c400b8133218a3a72099c5b1048608c4099813708a6067a731ce2505ca29ba712ca5f14e538465d4819e94bf113452f48dd8baa174c46e4c958b762a52608c51714f5257e2e985d108fa1672492c5d30ba2404247ec43714f923be47e892511de08444af4a5f8baa174c82e448d886a144c246498b8af62a5c52f81f1148916c62d882d51822262c77882dd14d5297616e8a8a931730442d8816b02ba262c64a82dd1516297451e8aab071a396c512498b8b620b541e783d5131536862d785bb152d30460b88a728b6305c453985b102d629642858a630d2228d22d8c16b02e205743658a7314b2298c2d88a8108c2304453e85d51c0e16ec53384931cf639ac53b847500aa29ec28b8a6e8b6311842d88493092239ec21c8a7714ce10f402a8a6f1d32145c5358cb188ee29ea651c4750a1d10f62ea85d308b210c214dc43d06e20c1c14d4c9588be118452e4c5d9ce20d2c743450d8a1a290a620c041004e05ac0304ae586aa0d3c04a852515c92e8e22a8d7c95c717ec8234a658efe133c3ae48ed8b7e393a36fc4f10dd51ae613183f71bf919e62e88fda8cef12ec837846f096d15562228e108747155436f86ac843f07c410f86770746142c35c43a38cf219dc36f850b0745227611e8237040121fe2e985d50861045608a8d3105be343a405c1d703b22e8a370c1d90c2f0dd4405411585760b6408a441d8b82326a08bc1710f59045668d82d71a61033608b80cd20de112c22685bf0b8216a46208ca705ae33bc08a8d3c874715542108da0822f11bc2528ed2822b008c1b881d91c4a398a066c87f12e241bc22685c1019a045464d8219042621a44398fdf0b1a22641d1889c822b41bc253844b088e11342e0819d083a04546468a3305ae323a08ac4470b7e113453280cd20de112c21985c10b52086410988ed0b1a246c6128cd7194e0dc416b8117074e045432d441d994e0b7c6604285983233d4090c1dd1701045e0118120822b373c37083b7083a0e147658d3c819b11342e090b5184a41bc14284a70896111c25284330b7e17042d480cd1946325416b815f195a)))) (q (q (ReplayFast.packedGroup 6 0x1b640f28a4f08be116c0ea82c108fa39ac50c42c187aa0f6401883cf078e293c21d85d3072a26a42e484550ade0dbc16083b888b707941ea83d900620f3c1e38a4f0876184c118823f08b615cc1ca81e311f5116e10781e507aa0f6401883cf078e293c21d82430db2184c2ea85d314aa11f42188433109910ee018838b145d0796121820f0db21b9430980310baa174c11883cf0ba208fc1ea843b03ca115421881e308b611f424883950d9a19643f58807120223ec08f814d003e238c2bd8a2c8fd7090c21d820f0db2184c2e985d50dca079422a843108fa1fac3f9838910991fce54581d714491fae8098a9683cb2864018823f0462079430988fe8dcb184c10782430dca384c21d86d90fd62a1c54d81651caa1b3432c8e0914451fae3f58a628db3174c1e785d107aa16a436c8da08fd705946138a1c8dcb370c10746138486083c16e8a6a826704cc4f8420f8062090c24081730c2620c43728a8304861fac3f985f9047208fc1008031090205cc309823103c6298c52c8a1d146a083c1d387f988c2396a3f9c239047e0804018848102e6184c1e785d107aa39041bd84171b420e644098857103a213c2bd82e5155d1fae12186e50a222a0c14185fb020e00c424081730c260f3c11c85d1047e0f54100837b1b420e6441188570f26396440e437b879e17441ea837a8dcb090c2408a83006208c411c823f0c2605cc10088330dca204c41681e51432201a372c029047208fc1008031090205cc30983cf0ba20f54372882d0fd60e5c0218061021a25023f5c23f005208e410085d3078e17441ea85a7084a23a2372c481006208c411f8da10dca07942e48a19101d1b961ea83cf073200a455d848100621754118823f206a078c3728e9d14ba1fac505831715391fae2e887ed0ff21fcc3f5857b202520ce11c823f1506090c1008031090205cc3098a21105a204c1718a66905b0f3c2e883d50b7a0dee492837a902717444198239047e080440983cf07aa0e644c5882c944300c4121848102e6184c018823f0462079450c8810920f16f42758e4d06f923a61bf82b690cf3ec401b4645920e21a4267891c848729cc54180310ba608c411c823f03c6090c01280cb126608047ed88671432170c322486787aa0f3c1cc8031047e08c40f18a63047208fc1008a35150207d41c688e8848700c411f823103c62a0c2ea824307b20f1c2e883d503323ff45058a4914ee0b441be8a2b089228644308867052e2aa45514a19806228845258a5303b62862515c5d3006208fc11881e307aa0f1c1be856f113229344348a21945607640ee8a209ffb111c8174a77878e0f541ec8243046200c40cc8a830ba2282c4448a4986560ca42258029056e14b420b8ffd06fd282e0188a491416061c53b505d88e605bc7f5502f8a4e138a809c03114aa075c5164fdb8b823f6a535cdc314d5384e0188a48850f384c143424f849e1a0a808c38913291b961e383d50dc92aee0188243046206646c08aba89e313c446150098ba617447f9c46f0b39033e06780949fb7174c2e88ff29f3710942ce4ed784c609341f18ec59f3603da74cc3431bf937060cf819b00ce370273dc2752065398e11d822d03c52c5e0178b1318662c5a4c7c4530c3116de3a88052887b10f42db898e8407080c2814e25860a0cc42db89989c4308741464e198aea3c72708c58d1e69377620085e4905f09344174da984f617aa6bac3f51de9351e1a186df84da1b7a667cb252132335262dc2731b392d561fa8a3e8c5318a45aa815f18b532c62fd84ab0b9532561f1840e986f23cc6d445e784ea179a608c07f15b929360188a4d06e2294a55dc24315752d7e018819896ab314c0b08c92961b098c80e47a78f4e1af255dc03103352ae601882430462066a55bc26320e12ad610682491aea23aa559c25505252aae1f18aaa955b071c8174aab849a1ae2550c26105152a5610a828c951f0a040de4a7d8c9e18bc7a14a7b80622d52537c2791c1915e610d828c83f715e40fd4a5f824607a2522c219051928fe19c840e947b158c1c041698d0e19ac0b44a2982e204da513c56f0b9928561ff8396942303441ae4a0f84e63862503c5bd012d276e20283dc8aab008c2aa49418216180a420c25515c520be13282888e6f0f4c8094693898213140dd468f86c2402478146778b7a113c727464786fa3c341bf45b7866e26222d8c165191d13a62db8ec4887b0cc419e89b4862b32dc0b28c90857710041ae40c988f639aa018c0c914de16c401884591626090c11882bb05e200c215dc3151c210a6e0d18a38826716dc64a40c9826600c421e80c908fa184c14d85b1006219442e882bb019213a42d083d5078e2a12274c031087a032423e858b08f613a215dc133057616ec53142bb806210f406485890b622102064c29b02661204018843d0b62194406483cf07aa351c15d86471b42213c41782c50729191e15d829b0b6200c432881330902351c21e83cf07aa3684309847f072a276a15dc385057600c41758e9c85770aec1c5838914890aee555838d14790a6e099803108b20e74743843d057611f42ea85d31c420f3c1ea8395182216c45898e7109023e8414d42bb80623a1c7388133090216c458982bb18223e8441f8613955a296215dc03108b20e7421e8475026603245358a6314b20aec54041338062) (q (ReplayFast.packedGroup 6 0x3af26eec47b03d9371e2cc8fe09b57071c80d4da7838e3b7a6d0c0730d690d2e1f5834a9aff16641cd4d79880217c420c4d77880e3c0a64dc8cd013e1f42107c47b041d326682c8ee082073e44081428784ca173c0ba824b050d28360bb822b039a066c5068d9098c72d54630cdab13e131660918fe69197008c4654c5387ea0fdc3ee47e7881e0fd41fb87e7075e1f72613c4dd1b452f9e1308dfc96ab0f845aa4bdd849643425b9c38d07122f722f3c5f30bcd2c2e2f88ddc955f0d0c7a04aa997ba0e245f34aa588de170425948cb919611146d348e391c60f4c81b444386ea007c2214aa38492434254ec5851ec52a6e00d8494952f0ffc49a4a9387ee3d02548c6ef1e223af2545c1271e012a1e2fd8b0a9507296c7a188889503296c4e74a778a6e130429c4a75825a3e32539c02702e529ae020802708ae29ea534c0d30066182224ac03300ca1252533c47903663a3a532c16b0f59298e0e68f2a8887034c22145818b02073c1024193819a371a0c7c193031e07fa18ac31518312976202907c8ad717bc2b5858709f213f47b085c694b337e480e48e387da238a160c5d3058106560188194887b389421e4a5787ea386252ac0ef1fc9123622e848c910700c4441416d806205b228ec51d2151294e12b90468bdb09fc2f64a5187d23bea476c44911d9079622681e4949f135c7ae4a4d85da3b42525c5d11fa919d612486748ca7111c3294a49888e42c251ac5ef14ad17a620287eb0bd128be0e78548945b0d0c41f41bd84ea17cc0de4a2b839a3922514c08d1fad289613f824494470f9c87040b9849a098c1fb8aab051602e46bb4a2187c6287e12690d0943b093407089fc943309344fe4a1787ca038410d861a94170fdc6bc49f184a2296a4eccd611f9126a61318fd0934309341f380f493373ca420c498f83be18bc1118e7e93170f9432549438be206f2492c401124925062008f32926b17e474149258bea3a0a412cc63104a326a480ca1b207a3c9a47ec6431db520be0d48c588aa71a0480e44918aa620ba240c8fd092212045e3449183f2124462948fd993212445eb48fb89da333a474c6431251238e1a68f68911f083414644f7896217221a5c34b083111a623484f68fc3101484146af83ae1abc70447a78b8212d23bcc22904011d46106909a8bdb14042f645778e9e0f4619f833d0ecd08f61a1888e8443299438c41c18382439c139817704aa08f40f190050ea107ee1e883d70729070647182731f4a05dc12a8f81038201cc0fd87791ada04bc0158a6909da19e477e8577011a1f841f189ef07ea1bac20782210f4d201e1fb87d68fc3279c33fc3430ed515de085817711c619fc0e082731afe1de453a8d6d005615da3bcc27304aa0a4c0e0819703d205dc7c0844f11c618643bc88e9020e031a3bcc067032e07a422781770982147c50f803f216d18660dd8619036915de7188857204507ee08789e28383238c33f827302ee09547c08c331b0a066422988fb03f60704096845304e605b462d84c108da3e2a0fdc3b91b5a316a0e0c27311c635fc12a8177033207841498c331b0a07ec2e4839b038107ee139869718b611f486641c18aee09cc12a81770332361409688e31afe23ec7c6867f2046029c08781c113c61d8c0e4c3a90ed10706139825502ee06646c2812d11c635fc47d867f2046043c7d28f91013207044f181fb039217861a187d0839309cc12a88e30cfe05dc6c288fb204606640968099021e278c7d28f910392359c3bc4319818218c420741c984e6095414988e30cfe35fc61981771b0a23ec8118199025a3e34053810f00c201bc0f08e4505e20d6c1c08319039217f42f08cc883f707ec1fb8779818218b435f8c9483f70d0c4f2883f13b2250c10b81fa8aef09cc12a81770332361409688e31afe23ec7c6867f2046029c08780611f4a3e4404c81e11866114c7c082930bf6402c77e8fa10a563c7c62d847d07361f844f185770eef0ce44dc45778e761be42bb878307521de22bbcd711cb215dc3bb47e19c8a278c1f187e1081e1aec3e98d73100e03f4133c26712ad23ee12a817704e63e04474803f0db123a66de804518b5238e12a823f847e00c40f148dd9f2206ea42bc0110016024a427ca3d1bb23f7a426c16b1fd520ce1308d86905b098c74f8fa690472d041c58b729027098c1268d6a900f08cc11d88f28fe711246da47eb8b2a163c21846e587ee3e9a0c6c07d031a3d0a36cc177036a36444c781988c37093430d882e8c3f187c06146cd854a24d22f2c4050bc906560c881950489184e2378545086112460fa81f118c112065eb81f317710d1602c89a085b70b6c1a28e1b1d090f3e58990c7064d0f1e7c18f388773130423b8430858308fc118803103c615ba14dc4471549090e20285850bc9083e0218ed483cb009c51441a380520aca099c2430baa083c37281a31b4204cc06486d8834707940ae86e50c26083c1218481150617542e983cf07aa0b041e388fd0b9211f487a8431072e116c228845f05360ee451c8a931522068c73a8a168537117c0ae80310ba21bc46ca85110a4a122c36580370d32059414d43c7879e0f5422a85bd11ba0e541e3845b80622a2c0b28a50878f0ee48088a968773059421d89948583184c4cd41e5841e370c3728613041e090c24080310baa0f641e783c707aa) (ReplayFast.packedGroup 6 0x236e1a189e69173077c13e81770ba239547d290011f2122ce45c88b3049a236c4eb88c91fae274246dc9bb0686236a4ddc3af1401236e12683e321a20ebc50248b383be22e46d3824d1166102c0ef88b907c61a0c31790cb00e609643038a8d012e165456648b983be236c45c840b0c063ffc05a8a4f1f5a3b8421885cb11bf11c41cd48db83be395482d90850b0a3d8c885839b1f8e11dc0588e2b1d1e019c7b748b987c627f445c88db0d7a18bc7e48b37136a231436f89ba91b7093453f828b04ca098446d83af11bd29fe1f186830c5e3f2453f48b983be369c4fe824d1b1222ce145825f04c222cc1d788b89b1327f4341862f1f9240d24fec24d03be36ac4fe88bd1bf6077c6d589fd117a0f8c7e88a7fa0de26ea4fec1df04b2395482d8e31210a16147b1839b22160b1c23b8e2b1d1e067a2d5c27d02ee03bc12c85d11caa28947d280ab01523e4453a907a818309f4702809901810a2652787ea83bf1dac4b8828913fa16ac48981df04470ce46c441df93d6086c53f862f0d06417c11181df13a929fe49489d48b57102c08889fd122616ac1f189eb13de0fd453f90608b57102c48989fd051216ac6e389eb0436251c12f8f591b1340e44dc45ab880e13ac4f58d890b3238042a686070a4214942d54d8993aa08444a349fd851227f46c480b90fa93626489833906860cbc71f89b91b12279a71fc9d5125226e44f3864309562a3c26e86ef13de43542b98f3b2145362626e840701de0d847c482a507da3d2c79e8f6093fb102c088891307c62a8c4fe87e113dd27f64f7824913aa03844fe825f04c2251c79a88d085130a243b54a1f880a3a7a4c8c7d307661f023dec7bd081d0a262058289022122fe04f88be924737bc490c08f20e122be4578fe085130a241b08de91de235da477ce3f033922be2c4907c8513446414447b1924624a44fd460d924224a44fc4289943e1ec450f911508160a2480f83570c1a137472a8ddd210a416c7e2808b1ee2005a144c289143e0eb41d989d285130f8c88a828904fa38146ee906d07a60e6c2b988af123226c2457c1770bd2440c2808fe30996444c3f54289849a287c88a901f0bd2395488180991bba23bc4c888af07860f4c14483290d0e01cc6c451038b32440a50fca1f22330cfc4ce460d89ba101c13e8e051bba18347e2808f02053f167e2819c943f25c488a8a8f143e0eb44ea4a8f8bde2a3a88ad115223137762038de91bba0e5a88cc3d10816446250fc3e3143e26c288cc35d222f181c6605115a22a0f461e8834313314456205835d2216180c660411580520452889c4a30a65407e1f1901f134644461d789aea21f00ac7184e1f9c3e1e0280fc33f203d2646477824d115e0a24341862f1321443619c8622932326444f888fea14737a461a85c906ce428c1914e33805238ca80fc7b107660eb448b8aa313f13f4e078901e91b7270c4bd8fd311b5442e2c29102a0e341c40458016834339c478981a0a2131d9c19b8756a20f09245f34acd959a3a3c8804a258ba205dc5124e0b884a10a421381d31c1519361fb864ca20b027c4645103a1fe0e6a880c17b033d43fe7b18eb1146d43d671e8c9b1645421e26390868f7b0fdc3de8d668c6f0d0c31b4e57824635b247ac9851cae23d22f4c28109aa136c3f585e921e7147c7b150f189f2132a876cead1b860e0a866c783075e1dd261ac3c3186942d6265843089bf137c26b8430a0e341c400b4b2b9e0a2caa858c59308613dae7b58cc09a97071c2cd8f7a966f0d0c19c89b48d872cdc6a58d310d86321a854c0711e760c04770509b9c5601c284cc49d094a10c2845c3391375040e13e8102a1070d9c1cc46318c62030a7a5cf4b149d41f61b08f611dc20ab487b50719c563b024c4c33f06722622837c3f516aa103c1a189b4a0db370c7588d9c8a930d9c2a4503d9de6251a81ac9b7075e26ca817c1770331404e1198f2a950b0ce44b1477d867226da34ac36107da2a122f3c75b066e1df227ec69509fa179a05dc6e5013e02ea4d3c343067e269a808cefd0a69263e10d898f1cdd3b161268ec49ffb03b47f2c63d00113f6e13283e30c9515f62be85029faf0fd47944fd586860f8c3114fa1842a3d62409c8131d793cce25685cb1e661734732906d1fcd3e3e12880f6947f1b946b986bb07ee0f8451f4f8d8be60a4a7c5c8571bdd3e0e77686489e6b36942c38f3496770cfc7a04b2b8ca20caa58dcb2b1636058c59d462387ee188c3724de38ba6378a7b7c259033d3c4612b8f1091bb09f407784dd04b205dc78c8c331f022ae40478efd1f4a23727b4c2f708f63dba76bc17704fa03bc2e884091c1e17b42808fcd048a36742a281ff0b4502e605c8ed69ebb0d0c5584dff89ba37fa506cf1f14193cce2568c590b953ca61328d6b1de919ee77e81ba83ef09bc2e78d730dde07dc33d4e9b838e3a6a72ec8410221288e1f3826f144639748654f118bf609c2169c47b05a537160f78dc509013bee250853885a70b4c0238a369dc316242bf84309dab0d9c7c74211838608440ef4ed186c210241cc4e9f8b3217b2723ce4706513a1602b90571cff013400b4d0d871a3432037ca371aee011c0378f910161383614085991c1939d62f686069cb713f41214e5585023812720c2fd086138964bf82cc9c370ffc7364e19802e0abc1be4df9871a))) (q (ReplayFast.packedGroup 6 0x172c84a8589033e02cc1818dff10ae056c155909f00be07aa155c3e30b96425429884ed0a720cbc79982aa8637027c46842ab85561bac1c98b1a860701bc205809304ae041c08b85cb0b9a425477c84570a720a4c11a819f04ba09c40de835717520c6c7a3830287271f5c04f88d28607172c84a853109da14e419783e31e66055437588d30c4620943d542ab8f2e1bac40241eb83d614c40cf819b0a1e00ac21381368473421470241eb89aa42547b085c4822f024c037825704e206f41498107046602d408b909f14b6017c0aa8dcd03d612741c9880283d71734314805918a1045e037809304ae041c05981bd016a0a4c11c8237046a08cc1388a5b096205546e68117149e07ac2528ee1055507ae4038628822f0b542058b3706b60fbc02c804f1e56005c0f584a505560bbc77090a90602132c08b830283d7172c18a883903d6201a52dc3d108160d740498cc0907320e42e644b18962172c62c85cb0b9a289c22b8fe68ba7174c26f8ab890731a4c17b480385a21a3c1778802900f172c52d85cc90071a5c6d546c38d860dc41b98b988d87345c1ba8b888d2f162406684b68d2700a486f43f198320fc40b2815f19050fc6678816118d10e4e8148a4f1ec10c0e60c8cf9190e057c36142e989be0ba205ec12502e5024e03785fb037a095c34980bd02ee070413983030126017c852816d206237bc6ca8047026e0e6c34b819a82db05dc12b8f071b45024e13981c102ee17ec0de82571b7a024c6cb8d950c321b640cd808f00be04da049ca0f1b7a11e413981c102ee17ec0de82571b12215c6cb8d950a0e18642ea8db9033600ac0b68a7b1532024a05ec0bd072302cc181c10700dd02f66e3869300de17ec0de80b5017a293c083904f009e01640aa907106d2431418185c30b820dac84c43039b9a18a47828c510b9215cc1f1839106060bb41cb83c1079a0fc4595840f00e618c21c8c3430bc227a464d8d70860702d487a40bd9b8e1a4c03785fb037a102c1f18b37020e200c403840f0d7e18b405e85c105570bbc1cd40bd8bf60d6c827815500b2041c0de80b504ae18a4536829106060aac0398197017a38f464d430385ee19447438a891e050aae01882c505d60c0c1c985c918a2115c7ff82aa860700c441c85bd07220e041f783dd060605ec261819e86070c0c7708179148120e601885c9186a3cec62884570a7e0aae0f08f7a805b00b41558c52900f0fd440348039072200a6e6ca2d1005371e02f86929b070f5c1ea469380de1a4c6c1825704e636de0bb900500c2009c7f74dab95fe0e6a401c3e30f0f1e1c31188028d2704cc03785fb1b061a4c0838dab1b6e023c0458de51cfd36de12b8d99020e09cc0bb8da3116a40bc26b82451dc237940e081bd21da074c6e68d970b9237ac62d4dab8bf636ac02b8e309b5705dc12b8da3205e290427084c102d6316a349c27302ee095c6de8a0f08f205243498dab011e41c483984df18823c026d5c177205e1b64760812520e6005a349c1771532283c13981c1026617ec12b8d890126129c6f586931e01024e02b8e2f0126091400a8dcd20e93626139817704ae368c52086938d2613826c1c06f020e17ec1e88d6187c6234431187d498a73bbc0ce4acd82463e4c6c24a7f9b6e38ec1cd47978c461e5c47dc26d11f529e629b8a770a1d23ee47d86ea944f39945134a5b88ae3b823c3c7970f0e1b7c3c84a41833e114c0cc49fd8a7e3d422a3cde309bd02be0bb80af1bde00340cc819f1e0a114c27084c11ced0f561ea854704891f761b385471f6e10c23eccc53081e1aec6b986e50fba1b7c3ec483986860ce441c48bf894642323dac09f0fa51c7619b86de8c0b14ac79e8f1e8bd3101c081406f80de25c22f2c34312d9125e45f87b8872b14dc29a84971e3d0ba612c8d8285cf0f0c7a6428984be098438e41eb86023a4a060c2591ea901be3b5840b018227f403741df8fd61792097c5df051101be205811103be0304302836104b203bc203806f02ee3c6413e8f811dfa06ec0db8f9f1e3e11f423f839480df030430287b503be0d842058de91aee296c312806f0c0204bc0f581c714f107ae23d82590b3e153c21781cb03d60e04287812d05d20b9c29b412f9de237a2037c3611bd235dc23d90c504b239542f4858f20b6011c71c8e2b00de04bc87884308c0b0304302840b13fb04441f6836101de101c7a583611bd236ec6f980c91aed181620587b50182181408881df08162cdc13e835b14823e9420383611c0a040c02c8ddc8c0b102c08887b5081627f43028b371ee5296e02f8ef093fb102c72a87b503be09643038a8d012e165482d8e3115991ed620581110182077c1b08a3d1bd2083c6bb40c18816030408845ab84ca097c3da40c183be03042d5827d02ee09640778f811e323bf40db88dd03763e7c78f847f137711f41cd45ab8b5622f645989d4917327dc4fd8ef3129d22ce1d789ea8b57030412681df1b562a3c45e828b151e36ac45e85ab09ba22cc341862f07c6432c03986810dde36ac45e85ab065e27bc86a85731e7630d419448b3849a0f8c86889ee8b57093414586830c5e3f244dc40c1849a0f8c06089e713de0d0c86840c1818222cc12681df1caa16ac59b8099206a358452d40c19166077c45c8dab049a0f8c06089e706860a2c868825f12910306343862d0182) (q (ReplayFast.packedGroup 6 0x290477481d2879301bc00a81e104ae17dc20281c102ee09cc1ea840b1b7a36242ef8df5031e39b41f7439182a21e5a0f5c17704ae07aa181c30309fe17f2181c27302ee095c74482450a0e147c55c42b18366081a148c4dd0bf9078614f88b5099a36e2092c1cf02a2283205ec5510fb5005600a832f024a02f4049806f04ae102c148810701660ac42fb834d07c60bc417681e10d1e01cc31887e68563041c059835b05da013c02c907106d212720c7c5d113b500561c88014805b0b14237839a802b049405e806f04ae00542fb802d0eee137402c804f20e20da486282b1033604dc0f28425084e143c565402d80de041c0928093005a40e4181402d80de02f40928291002a00b412b81e1031e149c0cb8314831f41940358179024a0164717806f0bee02f40498257157238d4122818f07920e6c2a2858f0a42128426586128b1f14cc17b8d931ff619421e4c059058a0bbc17585330a1e109c09b89f307020f163618e4513a507860278059116a163c1588199033e00c478281951f02078485b860500e2435c74342b18476035c715402d817a210a00ac125012600541a18b3713ca40e41d789d0802b0494027805900de041c049840b002a41c41b48f2b03a217f4202839707320b1417785df09be43d200ac093081617f4037840b012602f409283c5079241940bc801500b238bc083829104ae1744202824505620e6c78185990b2a169401682f7149212d2158c405058a0bbc1758315032e43d42ef85091cda33dc21784270ace0ac21e4c04f00b2041c2c785fd0522095c20283c9072d163e027805907a60da43ec43c9916a0b141778315079243d478281950322114c53a84e1060201c21e4ce8f0bb10f1609280bd012601bc516810707c61e4c1e29039075e21221e2c0bd00de041c1f1858f080a17440498a2d0f260494027805905220b5412b83c520ca38bc00a817900d609141e482ef1fee0e6c25a8599149216921e4c4050ba228b41c28cf71c8a166436b85a503aa07844f983af18320f24465837918e22e245f58cdb0ff234422c7ca2d0f0d0f161d7804f00b210144248f031cda0bbc175858f1c8a3d1c1e2878d218a1f6684d83448f1b3bb447744bd880a1532016ce87005a2edc71a4201885212f2092c12500de041c049832f07c6080446183b3119d0806311899081770cfc3e080bb1185049603780bd05221f640498257081617f41009119024908062938aff073611bc25c8429089a167c0cd819d004a08ec4998200824b102c04987d90bfa01bc05e81070f1a0a440998315217a009c1cd8a6d024a2b2c23a850f085e109c2cf8d4b026d049605e806f0126041c3ec878d062a009c0308011217a0e6c620840b0bfa0a4412b83e320ca376434787e70d761bbc3ee8f050d1a3fec09247dd833e14cc0bd8ca28fb301bc2fb83d1020e35820c7c62502aa063c1cd478d8f1a0cfc415478d87c61e341d987928faf28cc85e819c8f1b1fec311878c8f2720043118792817b01bc7fa80bc8f2f166c10343c186ce167a05ec3c1017a0d840498057009a41c46dd8df3218a3cac1568540878302f43cb805f06c2015c3de83c10c8d1ef626a8f028f2f02f403780930f2e17dc1b0805f00ae013453f88bf056a0df41c0868f186a11ec2a74797817a024c20585fd0dd7101402f8e6d0ca73bc478145d9a20214222e2c0431e0512c6664877c817b02f40378107065e024c181c3e30f7a1aec6b9895d0dca2342155cf8f0f4907fe1b382aa824f0ce448140bd80de024c12b80bd0bee049c26e906903fe013418141ff89ba41a402f804d20e20304795823b03a2066c0f285331d2a4032093c06f017a17dc148809304ae42cc09381070962009402f90651c5e04cc0bc806b1bc626243f389ef0d760fd437784d5073615cc2cd81ff0bb23c7c45f84ed216913566e18ef1040d12c6093806f10ae02f4148809304ae009402f90651c5e04cc7488a7f002a05e445f82451cbe2624258839b14be1692093c06f017a17dc0498257020e017c02b82b309aa2624258839b0b26166c78f812689ab017c02b82b3216626243f386bb0dde12c41cd9021024912c6026805f1de20b3c32f8cf7085a0ac636189d283430f0c1e08c351de20e5a05ec05f00de024c20580bd03420094026907106d20ac424ec397080a17f20d0c2570562015c026907106d23cac1cb823b07820f340d083248563102c77880431d2a39ec2fe40bd8126127405e840b073616642fe4127833a067c0938f78817b013424e813300de0a440498257017a00948328e2f002a05e4122839b14fe16940918fa9149236d40f440bd80de024c24e83d1017a1094158810707c61ef41cd86bb0b2a11bc3778a7f1f523d14092c6c3117102f603788b5012612741e8829104ae056c05e82b3020e0f8c09283c90ca62b3425987dd1c8a0e5c36184050fb2235a092c19d033e048c093823b1c561f7406b40bd824a02f4740819c893b0f4403780931b863bc402182cf0cbe10940b98cf70562048c7a2810707c61f4c361862311ad0c0e53190708557164c517425d9c56370208bc90706fd024e03782570126411c08b41eb9b46443c0cd411780de024c12b811703d612b414982350466097484a85bf1df2067c0f3905284bb045c0f584ab1b5507ae049806f04ae0a4c12e82350466041c08b8271037a) (ReplayFast.packedGroup 6 0x1dfc32486190c2a09c41308785049a19346b590d48c9b15cc2bd8a6f0e85192630c82710c9218544f346498c9a098450186491fa2158c4e483a71e6226b2326c2610c9a19ac7e889ce8cd70f8c3248563109e3ecc2b987771231193626e864d074e0e844d888e313f5193632485631e620e9c4ce46498742093455086810dde4354746857314de253a30cc58b0ed515c6145868107421bbc3ba8e8d0e790a0e141857115421a0c3178f4310c9185651a85ef1f5d162e1f18d65112114ee2cb85910d0a14ea2b7c3ed1c3101e613180788a9f3a3c2128d9e84f709ec2c390628a770c9c6f082ad1c8113d67b084f689e7025c7b185c10c0d094e12d8244849f3abc755856e844f11d421841f78b42153c23d8d76810f29a4043418b84a605d40cf868103ee0f9412986810d0635cc3178a1b2096432c07a8033010201dc0c541cd84561de20e2c1cd1e1506a62c5909c834f0c9c19482af05fe005a0c5c0db1ff9059e0ba819f1412062a08cc2330476072c30c408387ce3b1203cc24d049d002612683fd04ca173c14590170d021a0c34385d3134235cc377866b00f2020c82580fd1e4e3af4069803309ea13cc0d381a90c2a002411381f70a7619c40e281190432059a31bc27b210118c63f58ed4825b04b400b46139d163e9a1afc3fd0b9e0d7c775460d87d20dfa2f3c49f09b614e22eccedb1dca190a127c92904323b1a0b6cdbd206242940b641c384c208340e1824f1ce50a1e10681c3050d03ae7f280ea8ba70f9c86545ab882e33c20c8c1911cc516662f88f368b1f161458545778bde2a322aac75b137e39bc443454d91123ce43ae45419db621d229acedb0e2912c60be84b08a1f09640bb8b5f14a908b611d822d03cd141e76d8710877f0fcc4ef435f86be0efa27ec24b04921c32274c4ff205512c613b8e2287a313fc1e842a985520e0224ec33715610cc619883390ea9126619c876a88f30cc44ce442b89b63dda1eaccbb105e2c8a098c56502610f4624c8536879301fc38543c5950a1d1a1e0c6370bcd0e7e34b84ba87270f442bb439189b6444a18bcb3722110c0e21584fc860317ec6ff42b18bf24052155c16b14d5082e2dd820a8527098c2d5427180262772133c5ef1cb508462df87f283c302dc0f0420b82ca1aba0c6c253031907ee0b284e883d7422c3b641e59db621f20cfc2612039063e7ff85610861054e18090dc829f09442b84125a1c603da090c4050a9a166415840bb87aa063a009c0130ed502be3b487610e760844397406f80520ae2015c3e10e39004e015806f0026294a049c257201500ae0378107016600ac049806f0026095c02c804f20e2404c1494093824a00ac009809300de02bc05d84dd0fae095c138829320163be41cd8233046a053c0cf8531062e07943478f9c817701bc009802b024a02bc26e825704e2054c0498107024214e429a807308da02ec25c8ea1089229241c081ea815f04940378257002609c40a9840b0126041c25d835d07a202ba0f5cb9b19f23d6c6a7815583b60dd4473412580de095c009802b020e02cc1498233046a42440268f2b20e100ae3bb806f04ae004c1388093005637dc08381eb02aa02cc1f18125164a0e4c1fa88fb081e1aec3778ef3116107ae02f840b13120d5c660419787820e6a0cac7b5119d02d618685548057004c049806f04ae09c405a846d10b606540a7850f02f6067c0cd802b02e22b3c1cd419580de095c0098275052502d60378257002609c4049829304ea02d40a7839b149a11dc53c414f9b2611d473c41258fa642e431188ce82433dac59240af990e352467c816307c616ec3c9401583b20482009c0af00de00540928c2702ee102c0498013020e09cc8028dee824b102c0378093002a02bc009810702ee095c0928c5b008a37bc6d18a41052204bc73d41258816024c2fe8015081601bc04980af002606cc0e0827302ee095c20285df07320f5c10383d480270704139817704ae36f450784790ba6065c61384dd011e022c0cd8195026e10a4009814f024a16dc1224013a04636b400981d31c6e07ec122419582ee36640a481951df9065e2fe8a0f1b7a09cc12b8197029e3b7c0e781cd12421b620cbc25704e636f4507819708f207ac26f83671b5a082a0cbc1772122065a0f5cdbd141e11e42e981c104e605dc12b8da30336023c0cb90231b5a04dc009820b07ae382a0cbc1771b3205242818195a0e641c2057c06f002a0704083827302ee024c12b840b03c206546f18391032e07ac78f85fd0b3242ac0574197802a065403781e102ee095c1398de30382041c049840b1b7a283c54c86d900e6065c2fb85250a42147c18183e3033619240fe86510962391461a8d67081e3d1c35d86bd0c5e183477282aa832f024c20585fd166e102c1ad801500de36f412b81e102ee09cc0ca8de30db22a640e080931f06099c0cb86c9062a391442a426781262cdc0ca8a5d00de005412b81c102ee2a647c1840b06b6066c82a86510789082e20285df073d06560378257002a07840e0817704e6041c04983c9093a02640f5820b09b6149c29583e31f1637940cc81950a8216942588e451ace103c35d87d511e6099c326449d80de00540bb82571b7a283c23c820b0a3e21340cd420b8792024c10543c980de00540f081c1020e05dc12b85f7144a0f240f58f8b1bca))))) (q (q (q (ReplayFast.packedGroup 6 0x544537840b0a7a3ad464c85e900b207b40d980290d1e159c108844f0a62284430d40a7814e0afc083827d01de102c02f8057026617a409a81e5109e3f640f4822d07de2af40b585cd0b9206d40db8603020213fc84384fb0a85079608382bf014e017c02b85e9026a158c4d5413593ba102c1ab86010b4206fc40240a7814e0afc09a8351014e158476c8e631f2e0b0415f8107026a27741f1827d01de0efc02c804f204602a485b824703ca07ac1e282650e8a15c21dfc9dd037e07961d081e4826b3e5c2d483e304fa102c1c28e05100e17a404c80ab00b200a40138357026a06fc68d8c19173611146e8811505c6197c6a441358b7a170c1cd8dad026a06fe4c4876a826b102c1ab83f121b60fd418c8700814f041c05387ef0bd23e643bd40a7857e10ac2f48107081618044ee80a704fa0efc3bd85650aba1fcc09a8efd1cc606fc7f5905d09ca14ba1dfc2bf085617a4083840b0c02277405383bf07c609f4197840f0dfa184c2b2855d0fe604d477e8e63037510ae13e842b00b21d62215c4071c0a01646ee8361085a14d215fc42b020e09f4205852b100e1adc7e781e9157a05ac2e685c90c0608b40db81b509fe0afc7c846b7885614ac403835183d2009c09a8c2d06a21722295c42b0ac614ac385805f135514ae2158563020e102c295867b93ba0e843b9896b0aaf275c7ed888c8a5709f470285e900b2377454f802907860f4c7e18325142214ac849855688571adc083827d08563f3c2f489dd0b420efc3bd8fc11e6238b40f487f302560f8c73f817d0d7219ec1c9840e8bd343142f447839f8239fa35cc5a700e60f8c35e862f0f061ae235bc42b104a3f0435b8df307970f2c0814825820e1dec215827d1c0a43142f487ed80b242ec0f4475993ba0ea41d389ae88571d642158fc113ba0ea41d389af206e0f2c02c81028dfb0f8c37e840e88573f0421585e88eb3041c3bd842d04fa101c70290c50bd214d602c81ed032d07961f983e3081e1af431781e50a6a1d620f2c3f307c6103c35d86bd0d8a1bbc31786210fda3a344258dbf03c9201e20390c502061fbe01381e88e17101c86280570205184e36286210d7a18bc35d86ef07c61fbc3098e8d0fda1c2c7108bdd10e1184e3098e2103cb07944b447ef8d7a18bc35d86ef0a0e43347468a570e811fb649d8fc9124d1bf636286210d7a18bc35d86ef0dfa3d0c3f6477b93ba102c1b6897d07520e8413283e30ef6192c44b47458672192c44045078a0e1d123f6c7ef0fda2a543fa40a78b42102c18b835b1aa2029c75d83891a61029e2d08d51190e33e40f980a6900b2fec1c68d5090071d0c19b8f4110e5029e1d48944811305f405382ff011201c2400cdad13763faa3fdc5050b2a39ea3fcc3ed21ee43f419183630d090efe1fa83be8fe73f047c846978ac21a5c28180968faf2fec1c58d308e1b0f0c78746978ac2156c2de869687a30d341e886850e1a404238ec23b0e3a05fa3e9c62f07c61ae23c1c6bd0c5e1aec37783e31e7221cc74688a88dfb1bf474687088d9317442fe46b9a1ca1c6234bc5031ec5065e0cb83968cd7095482346138cd61e0a2d3c17d1d8110ae1b0904487c327a41a1876c86a310a421285a6866f254c1a18742801300244ee42438f020ebc3b940098012042c46887d300260fdc3b586130d2d05ee1f18d46811b1f8c37d8d470fd100264ee808d066e2344141824312e226e40c787d502f6004c02d89ef0012210a0bdc351085605ea1a8c3e1221a0d42215c05d109d090e4b888d104861b24138805d0f2d0d464198712848726e4046c9dd12e21f5c7ff83370fa6234434a808d02f7063c4ea8891031627ba046c25904e23bfc046842b06a205ec35c8ee104851fae04f876a8faf22f481c879793d60ecc4ce46d991320ebc45246b98db209c20c7c5ef031d0cde19b89dc887b017421e433793ce1f5c468828312e21e5c3ea83e3049a1ae419b89b88f2f1f5434a87970fb21a543f3c9d50ed60eb402e899c8fb30d0c31147d791a21f4c4b8826b07ee0f8c1268a1905161a043418d730c5e03f46ae90cb0142028c069801b11661ba22a0c54112b51f4e14187d48f2f0f7c4ea461b872633022f0c5e10df117ce0e3909e89f309543cb909e84cf17cc13a8ab284873cec61a839b06520b1426f418f84ce298412184f9031d03961fb8d732092357407e90e10c36039454d47b58506379a3cbc23320cd1e4e1a1890e8f1b05cc53981388f0f0b4c6ea8f628ef3041c4b8475b89423e5238ec12b21811c361a68efa8e170ebc4964283820e0a0a1ecc3a10ec10a0e141897083070f640c14283820a0a0a36cc08d09ba432451446d793721b2641988908313092c0c4417982f23b022c5c34311990a0e468876b0506162c13886af875227aa34bcf43112119ae4fc8e6f114d19267a188a48c2b0fcc7a042838c2a192414182710e6619ac45642838c2a192439986150c920a0c45646498c9209c43b5827907e619ac45d867184be1932335c3f30cd519361f1824d1d31192632486710e4e21741a1864d1e8119c63b586490cd6193632683f313b919ae1a1824d07c62f9a326cda70b0a37144a346498c921c9c42e8fdb11c11926126826105161a0434186ef0c5e35d430cc8a91e861e1230ac61511a109e612c80ef04f2071c5378fb51f6e3c6a30ac9130c92) (q (ReplayFast.packedGroup 6 0x2341268121050608b4494862f0d060ebc55088ce84971c940d9c261033e417c38b412182ce041409a8e55011a088c0d9824b0db224a43178683111e09344c781211289092e1ef808d0496287c432864b04be2392125c099011a1e4c3638243811a21920d9c1b3125218bc341888f051a086c09087408447041c12d8222845b041c1408585151e2a74885825b1bd213241278d8309ee3692111c2811e6a3b342c284c91b0637a20b3c3a113b904d60b381350397041c4b54167826a155c09a81050ec104d63bc8135050603840b382651431059e14189290c5e1a0c1268aa111a504d60828167039609340468135029218bc34183a113ba088c4498a45131e211470889ec84470e844ee8a45219a3844384416782ce072e1328a1d04ca0f7c04681b30c9621920d9c08d0e5d06be1328a5882cf023409a862f0d0605240a5c88f129105260468914826b24a439a8e6f10d504a67468d69111d044e76c81e881f705fc26540a78cfe1dfa046c3e301f60754053800905060e843ed81d5014e002404688d1025203ec0a483f30506158c7ef90d702261efc130824b1bfa059c09a832f099a01cc1858de10f9502360858255029204ac0ea80a711a203ec0a48283029613e4046414b83aa029c00483a101f60a0c3ed412b84ea3e32094c12901f70f8c07d81d5014e00240a48385036601744d540fb83aa029c3da81af029604ac0e581d5014e00241d388d104d60fcc4b8819f0d0235cc37780fb071a435402e89b08397075405387b50257052c0ea8149014e002446881cb0742042c12a81c7213e04ac3b941cb829605240ea80a7001223441d081cb09f2042c09587751cb21cf20e5c1d5014e00240a588d102160fcc09590cf1005052e0a581d5014e052400482830816072c0e381d50292029c0048255213e0d5a0a5c14b03aa029c0a480090506102c0d781cb83960d5a0d7c2670291052e0a481d5014e0024141840b035e052c0e5cf9700b604420d9c05b1f2d06be0ea80a7029200240d784f9029506be0ea80a70012234408581af1cb21c3c7bf886e835f1c6c3ec88a2831326f477a89c282970e1421583ee8293075405386af001104d60cf8a09031104ae53e866c8253075405382830f31029e0538242817f27341d489c4814f029c0ea82c106de22441f1826307ee407434086831ae618bc6ae80fd1abe432c01980d3010201dc37440a7877e02fc053840b1cba0b0405f83f70252158c64a83171e620e4a094c2c1017e3e5c74d82c1017e3e5c09489dd0d7635cc47583f7100504a634a805f109d02fe053840b022204a40d7814913ba02fc16083a90256190c09a412b9ae604ac74d88eb12ad0526053840b02220f8c0a4889107ee103c09481af017e3a6c862814b0c8618640d986550dea40f409a41b39436026402b805f009a0cc400b90e5036615320a5c129035e02fc160812b04461e120a4c0a70816044416086bd0c5e1aec05f8129035e1864095c27304aa1bbc6b988f31202052c1164129814e102c6ef84ff017e0b04053840b0292072c36485fd0c0e095409589dd06a21bb409881c720ae3c84094435187c60fdc20783a9066e23ac327862f1e861e020e5c0a70816072a0a4c4ff017e0fdc16080a708160f8c207814907522774088812b06a1052645083430e2d04ae095814909cd0d46053840b0bfa19ac1a8871089ff02fc74d86bb1ae602fc1fb82c109fe200c47586eb13b913fe053840b0bfa072e3358110829317441b08405025636ec266829f063904ae12a87fb045a05240f481e721ae04ac0e585032169052613f85650aba140c21881b71dee132c0a48dca845b1c742ae822c89f71ecc3f48e8d0fbd13962f78f2c8963092c74c877288570e8472c886c87df226c1d0889e81cb0f8c05c826301c9029605c83e304c60fdc80e8a190d021a0c6b9862f1aba03f4872803301a6020403b80e3014a189c31943bf821625c2094c129002d06be12a81ae85831f9c45e82c111210d5e1d0888c86a302dc6f342c184860b04420831587ee236c7a042c1817225c215fc2930515091e2c68c44837f00fc06340bf8ed622f44488243017e06fc12389dd04470fdc7a0833f1e82088c4ce42478752192485789548487029c3ea41e587420ea44e941bf84aa071c82141b380e6169a0accdad137605620d7c5f7208d04c607984b0817f102c08880a7820a09f405380bf1e6a04540f4822d157a17242e685830bbe21340db41158ab61a5a05fc0a7020e102c7df840b020e029c08080bf1c1a17a402c859500ae009401480271de237747f587ed1cc61a3c1088db5089e3f0c1ab8fe30c52181c08a8830817f029c054840b020e040405f902500ae3df47c88783028636d42d1822d1f9902fe08380a70816040405f8f7d1db207a4731853d1f9a168a05fc107014e02a42058101038e39242c88597035e06cc04b8607017e3f043f98345004e04c47af84b91c4e0d5c42181bf062902fe4ee80bf135504d63248780817f0f8c0e383f3013201641a28e5101ae04d40f485670422113c22a8fc30a660cbc20786bd0d7e18bc31680be826b0f8c1f98abd218e14cc1978319048502fe1d48555048601fc05f4101881239d454640a7814e071c7e5810702023e5c80d867a8203071c7e58e4902a229bc2058601020207a40138ed90bd23a92080c1c71c92) (ReplayFast.packedGroup 6 0x277412d80f9062e049c84281ab030103e60538105027e27741f1808d04b6053c1f980ab0506020407c8127210a06ac20781250d7a18bc54141ab83ee15da093c105027e102c7df412587e60f8c20786c50c421af4317875d0a0e06cc1e4812481f3029c0828095027e102c1ad84e71972330456e82211f7e026407c81270bbe32fc1c68bcc824f13cc71e40f980fe1b1c44240ab814e04fc082808d07c603e470780ab078a1dac3be8339024e086c1e3888083031dac1d4877c815704fc20481810156020404681ab14ba0d841cb8ddd00be2c441768159160a0fc442141ab827e03e40c08081015206ac02f83451e16071411d8fe2835704fc07c8e0f0a0210242f68081014e023412d828103563df4525823b03fa06da0d5ce4f21860e0207cc081014e041409f840b06b60c5c07c87e1222d03e60538105062e102c1ad818101560204054813f050227743c380f900be0d1478581c503a21f5c11d86071f9a3e140c182a90a05060e0d5904d1ec503e61f980a707c604fc082840b081e1f5c35e86c50c0e188479a83a701f1060651b813e81f318bc04680f90a82223c40140f98e563d0c43040a7820e0204082813f011a102c05387e103963952053c13f05021024040808d014e03e4197833f0302074c4ce82a511c613640c18f691c9e3fdc3fc4183a1e62a320c0c08d0102041409f80f9014e102c0f5823d0bca162c2068d6481f3023412d8105027e0a042e8808101de03e40c181d3049e28dc842905b1ca208b42cb85910d0a092c09f8081020a0ab47af8e27030200fc058424f87da2a347b185250a3e28dc842905b1ca23dc40d341d3946a17bc0c98a8c830703e4082813f13ba0204046840b03a60b4c0c18607044732d41c58bd883070414205808d010204fc0e9825b050217440778587146e421482d8e510b4a060c1228f6720fd03e6046813f08120414040840b01f207ac2728fbd146e02a41128e4d1c9e19dc7be8e8511c62a7c12541eb81f2102451b8225035639343968dbb04960d9409a8e508357413450340f987da3d8c080904d07020dfc15683630a05029e09f82810ba2041404080ef011a096c0d5832f014e03e40f58a37210a416c0fb822d1ca214ea0f5c08d0102041409f81ab014e03e419783ed081213947de82251c9a19dc39b890681f30cbc2058393054a3da427988ed0a3a3e22053c1ab020a04fc4ee8081151a3d8c07c8105014d06ae1f189dd07e607ac11181aa84973f0c6dd41f785021744077856b101a37c20d5c283027e041420786c50c421d1c0d5858703ed08b681d85a5201d088e09f81eb011a0f8c4ee83f301020fb4204822309ca3ef420786bd0c5e04940398225120e393433b8fc2844b0fb41bf838106ca0abc0814223811a053c08283e307e604fc040840b146e02a420786bd0d8a18bc3e9862100e603d4111835d206e0d941a24223811a0414399813f010210244cb8e53055e306408181d7038a1d2c820880283d7041409f89dd07e60204046840b151a3d8c11181d301f317bc28f88e301f1074e7b18a8d04b60a042e880ef0c0e153c7578225146e07ac842905b03a639446d2820720fe053417e84f4844b09140c1867d20fd088e09f8f63020a0f8c04083ed0812102c08085ed209a103c35e87d300e63cc41c090d706ba391a0fbc579049507ae87f835d03cb32a465f838f179906ae04684fd051237f20b3c3ed07ba0bfc2b7413f820e02040b389dd080e39b40d589ef027e079419c8a851fb622020f2c3e30ae60fd448c8f4110f506ae040810502ce06ac046840b13ba101c1b083971cda072c82c81f720523bc20e5c1cb06c2101c1cb8ddd008e02c40f2902905fe019c396907e83cb072c1b08407072e0fb46ee804701620a941a68f8683970d8413e8e05206e37720d5c9dd07da03bc2038361072e39b445785d505fa3a4a0c6c68511c5059e0b3818d0356072c19c8880835706340b381ab03ca0ce47ed810712c507960c6810502ce1264082875683570634082816703d50636083818d02ce0fcc08281e507c60414046886904a21c6486881aa83cb0f8c046871b111621ac630840e831b041c1f98f4107c6059c082840f0d7a18bc2838edb17ba1d7a0b3c891020e04fc0b38fdb12e1059e0b3813f03ca0cfc4c383e30102192c112818d099a238c4d841e58c2a04fa0e5c1050e2506b63b4868b0e8d06ae046887718c6217a0b3c3f3020e04fc0b381ab12da0f8c7ed8265047a43620d5caaf10f605d61a18a2082cf04141f08f41112504fe082876a826b0fb4006800b055e15bc1e9802500b2284419241218f261cba07cc3a9074e1d4a075cbcd071632a2040c1210396059c0908135020a088c0f28081111a0a0c1f18d65078e086c46b40819caa02641c2828301f20f8c38a87710e42086c130819f02ea438450c8681010201dc06c866f035a06ac2768f63097a15cc39e8675027e03aa111c167026a02340f2822d1ca907960b38121020a277444683d907c6359446441678242072c0908135020a02340b38e5504461d8444683e3078e242c10d89d282cf27741f981e5024204d40828f351c1e059c127886d0ce22252127c3e30c962abc12f894a82cf383c1f187150e7a1dbc12f84b0824304d40468167020e395409083af049e08b44b7424f820e3954046822312dd04860b381351caa))) (q (ReplayFast.packedGroup 6 0x1c7ea89ca807f04ac3b183f7000e00fc39487230e3e3b8c05086ba807f001c3c2877f00561d72003c097007e024c055808d04b2001c00981471dae0a0a055c03f1225025e04985d1081602ac13f80fd011a3e9412c8177000e004c082814701de10247c08097022a3e8c08140978c0e040404b8f7d0db5041612c8131038e1bb4790812c81fb0174023813f007e0f8c13883f302421ccc51b8099063102ae02e803f050604fa01fc147021600fc2f78a35151a024c023810b0bde001c138819300f30e844ea403f828e03f44f3803f02163cd41f18093000e011c13883f3081219fc20786bd0d8a18bc3108929111e1d0c4a78149020900fe4f383e30216011c0498007049209c41f980130502102c33f80ab17ce103c39386bd0c9a18bc12f8fc91176231c6d2858700f228dc13d8207007e04d41028a6704560972055c16706861c9c055877282cf09245f388d88293060c11240f98df603e43ce40f7863603da0a3c05d027f024c6f3412b8026011a085c04713d6024c00380130752277207ec9710127017402380fd0382244c083810b07c6024c023825704e204ac09286bd027e18bc4f883a9139904fe023827104ae04ac0e4412587e60ea41e0840e82170754049804704ae09c41f9812b02160f8c2f0840f0d7a18bc3f283a507661f6c03b87c6821703f40238257025609c41f981d50126279c1d383a907420f8c0858d99024a07241a1840f0d761af46b9862f11d624dc03b894c824b41e40a382028217011c12b812b04e20f8c04989e707e607241a1840f0d761afc6b9861d11d603f4023810b04ae04ac0ea8275024a13b428285df027e25541a1851b103d04fe85590631246049e0bb82571b46439c2a3412582ee05b2085c04714a603f608380fc820b27c449f40fd91a2017407e876b07c61f643ea40fd8126279a07cc09f0fa9024e049804681ef1fac39340e5884a0d343ad4087893226e203cc409012e18dc303405d8216001e00389708037240c03c89b2800f0394131824d07ee0f8c00380b700ba0c1450c828b0d021a0c6b9862f1aba03f486580650036021a02ecaab00ba11e44dc40e5820a1f5206ec3f507c630da058c0b10add03661f681a6814f10a43184007830a001a004c1d50011028e0458178811336443ee4077854a3e3c03980a31e62113c12540479122001e00380a707ee03940444007811a011c06c800700ee238c26c80a39e6240dc1b1856880ef279c06c8047054a01dc05383e3000e0fdc0468aaf0cfe103c35e87d300e6092c3968f30800f011c06c8007014643ac2ac855f0216029c1fb80dd060606343b580e58eee3d0206ec00701b2028c6588573008e43ac2ac85fb014e0fdc06e8f431e82190c19c8d730dde1b9475e88e107a2273a06ec00701b2028c65885730216029c1f180470f0a09bc75e8aa70de61bbc197862f11fa43946d0854c81b3267405383f716760222023c0471121029619c8f3e808f275402388b281032c441cd40478102028c00390eb0bf602342558a27089e32c42b98077008e02943ea83f70a720cbc7a040a58df61ccc49483a10c861d8c37781bd1d7a1e12051c0a7062a022603b876a810302041d691108103011c1d683a1000e01dc04089dd037a26c43aa87c7011223a46b986ef0dca3af4793857309da0e6c6e18a871185022604688f881030eb41d0874f011206f405180811331028e3e487c507ea2aba044c9a715261f0a040c3f7155d01de085800680a31b2c2464007800e25c2025cd411a220c3457d4007849a001c04c8a0b014d001e023840b022225c400380a30dae2342003c0a5000e012c02e807700a21e5c3f0856b0102265455a893081030e9c4ee4051811a014404687e111f20e9c486407780ba011c4c880470fc21f1c1d387de80a324441d988fe8097012c028808d13de2344489807711210146023805d1322011c025808100ba01443f485cf0f9e43b43cc879b03861eaa028c3a70f81012e003808900b6012c0288017038a0d9406b82330476408a052c97113ce029444840b181e6059a052c007014e2aac21e83e3161a1a0c31790cb00e62aac19e832f0d6a2672051c0a7000e069444883e304c60fdc1b780b7014a2c3450c86810d06037406c8d730c5e357407e8495219502866b986ef1bf2412a003c971014e02c400381250485001e050800680ef039412683e304c60fdc0cf90170d02286407b8d730dde037406c80771aba03f42ed838d01463f9474b40e5850e223c0728680814303e44ea400784c6023400380a11b0e2412050c08d075a0e841d780a10316234409380850bb2288c472412780ba23da050c08d0142234441989028143098c04681271b0e2422003c08d12160c14288826307ee02dc1d68007033e1a045558a19068e35cc06d80df0d4e357407e80330142182a003c08d075e0e841d6830507c6144413183f7016e23440938149035e103c2a98d7301ca001a093c501123e3b3448d400784c60fdc6ae800701f9049607c888c8163029c05880f913a203e4555833d00ba264a07cc2631439001e01983470d4a189c31c80068163023448940ab84c22872053c0470fa9020604687a080db01cc7c74047820e02ac09f828108121744082808101de02340538e5514ba0d841cb82391da2011c2d280b100da094a053c0ab014e04fc0828081011a) (q (ReplayFast.packedGroup 6 0x16dc120822f053e13340cd83da824b0e0c123816b209d04861798e16822b16ec08540b5830e02d2088c2e30d6219cc0834007800e0b6a085c0070cc9041e00383b48207001c1db4101800e0eea06ec0070779031606280dd02c22f841c58ce881fb05940b18c0e81df322c627815f19f5039621d838b02ca28e206ecc6707162eea062c69d185102fe2758548817b136c847406780ce031483240b98bea3802055c5951bd902a6003810d1301029609e80e91771028e03e807f0fe102862f8840105ea35e41e182ef072e2f6465a838b13b902662f8809904fe3aca04cc57d1e5d025e72b8fb91b09024e003810d13c5023600389e0810f02f43d2407980f2340c67d85b31aa901e62a585ad1a0616e467e4077992632341718007192632345b786b106e636c2036c8490aa2204202ec0070ec9011e7a98430808b16d42dc8c928057001c4f1401387f620b2004c9e90eda0d044cf40078012011c046825902ee017401583f300da03bc13e8f81000e3c6446e8efd1b3a06ec02280a907c6004c03b80732196021c79f407782ee09642878a750331004e049804700da0024046800711ba05dc02e827d07c6004c03b802b07e607041e2840f0d761bbc746892e800f001c03c82650056093404c800700f2025c0ba8047011a00240bb805d002601b413e807712a5025e03c824d000e09940158097013335ac7464097808e0234004817700ba004c036827d00ee1cea03cc007008e0234004817700ba004c036827d00ee00ac0e083e300f2260c04c892e80f3011c046800900ba07043a5400780560fcc02e800707c601e412680a104be025a050c047011a00240bb805d002601b413e8077000e256204bc7851d32280a03cc047011a00240e0809680ef096413c8f5714de257c7fd406d808e017404680090382379a023c91300ba01dc0048047005601b403c876b0146095c5718107001209cc1f183f30026001c05087e30686103c35d86bd0dde18bc27d8f8f00e606a409340a1801209cc1f181771cb2028406e8d6f0c860cdc0a88f8f00e6049a051c07700da01e43b58047002600ac1d383a1008e002405280ab025202e4051899c8173011c4d1894f09560d3413b8acb01ca160477e40ab808e1e2c0518960814b02940ba89e6814b0f8c01583a707e60024205878b12c2260c1a1840f0d761bbc0508e8d0f7e24bc0e29037026a0f2a03cc06d00ee0f8c023800900f2095c5718107014a318c4e48f5d0f950296004875d0efe127437d407987c61dac6318967010e2a8a036c0a504a20f8c01583a707420fcc004804702ee004c03b800713f626c43c282a50146280c1a1840f0d7a1b1431786211f1e01cc79890370496401c2af855907ae135c84c807904e6095c122806d01a901e6003840b0c0641ac03c40a584a20f8c01583f3000e273c3c280a51501028e15284ab069a013c5658dd505ed01de055802b07520e9c1f180a3117a02e44d780770c86028408387e48173011c05180b90055028e01583a9014502ae45e802b075202ac05180bf008e137401583a70752238c4d740bf8056011c05cc0130392318c05f40ab80560ea44c280a3035a05d450040a3800e281204cc2690af60d0c5534079800e052c4c3406d8012368c13b8a53000e102c3c28a81024e06a4148403f85920e6a015c04700ba09c2004c8d100da02644b880b7008e09c40048283007e1a2435483a700562d541fa826d0d021bbc2ed85dd0d0618bc003807913720f8c86c8f8f070e0cbc0398f490d6a0be427884dd1bc101e605b807904e102660518009050600ac04c805d008e09c41fa82491e521dfc26e80ab074e238c3aa40ab87b209c204cc05d07c60fd404c8087081d028e02e8746813309241368dfa805700ac0048283000e011c02e827107e60264130824901462a84341862f074e26c41f190d91f1e0cbc6d040a3849207540038aa10d0618bc3d840998012041c04bc00712e500ae0048283000e01741f1804704e20fcc01580972116441a04bc00700ba1e12036c107001100ae003805d008e09c41f98009050600ac083800700ba27fc4b483e3014a3e3a015c1070e99002602e87d511a201b40238271005600243728a3f0caa1bd41d380931cb243a4023809709ba238c4ce4097939a24fc78880b912cd024e00389ee80db0024049804704e20ea472c840b0f021d0c7888110805723440368009005628fc1f18623067e1b94327862f012e027c6b88573008e09c41d489a313ee02e46588978812f001c4e189a501723d0c4bd889b00260c041b6406d8ec200ae02383a104e1002600487d1012e01b40154097800e00243f4406d82f6234201fc249154100ae37d800987ee00fc046825911a20024135802b00da1b9451f86550dea0e841d380ab1cb23c2404b80fd1402427c51e81c70d99025e0468259000e24f40c485f3138d01b63bf802b807e23447ea88d1001202341fb806d012639640158ef50dea19543548a1b1f82026404b80a307c61b7c19e83450ea9025e0468259217e1ce42f9812480db0f64004403f91a20f8c3b586e5012e027c6b88f7f0c9e00fc311833f0202173c1fb804704e20e1c30882f9123a0cbc31789ad00da380a080cf7f008e09c407ec3a113a1025e04b80ab800e27a204bcfd50ed5024e003876c807f00fc4688a3f01263dfc4e44093947e) (ReplayFast.packedGroup 6 0x2762143c2650ed509d6087802a810b0214389426586aa00aa11dc23b031e08f465b423b993e0724650414d8d0a05343c6421b87f209946b58f1c825b04b461741d38552017456141cb83a6072a0fec6cf049d07b61f58ece836b09d40c782031a1106c611682391369035e0fb8c4a811b4284143405d80ba12a42128ed3011903466388d15006a2cb2046c08d089612a405bcc9f03ee32a202ec05d0952109476981b080bb02dc068841700b902de25482b3016e112c212816f1da631ec0fb8c80816f128c25480b706ba105c21284a901ae07b40d8c44b032b32d40fb8ca681af129c25484a301ae05746b18447089211342258433050e04ec0dc8b2519a2329c66b8ccf19aa008c0fe88ce82fb44143e640d78362128c25480b706ba04ec08782bb08920d64226844b094e109c2128ed3057a0b0406b8eab1eca36a42f58195092e434c10d8215199e22aa06bc44b0276111c13f82a1036a08ec0be804d00ae024400b8fc301ad0b0664681f7191d0af658f81f7164106c625184a9016e0d7415d844706b20fac22580ff0bd63aac0d89005021237bc6e5832a8567128c25480b706590a861508a8a811b128c159808d0896112425484a7084a279415e82cb14a208c44e842bd857a112c254820319390af6254818e856700ac254822d021a1daa0d7cfab057d069e6a082051a5504ae09581af034d0abe5e781c917990aa629084ba84bb01dc5bd8ca7022a332a12bc25d047a095a150c2291d4d0a7622884e0808f3c7c023429986a600aa14bc379211106a60d483268523075c5cc428d96620e2c583428b95ea081457d428985122cd41018b32851307241028b3084f7081411e8aee84bf2bc411e8afa84a30dd42dc8dc882ef05f40bb8090848719a435941fd88ca00d425f86630cd2108c56941578c82040209fc05502ae0bac60b82f31836117c1288c130b7604fa0abc05502ae07f41778349183507f60ab8c1700aa0a1c17b81fd08c611ac60f8c0502de304c2dc8c211d7e30920fec055050e305c60a825118322e9c5da869f1b9e2d4c1b9810682af3054128805504be305c0ab813f83fa04fc34f41fd84a2090c02a415780aa0a1c60a825f05ee305c233846b18463014020816f20ba055c13d827703fa2d4c01b886306e61a3c4e9425f80aa0bbc12f8c1a848f0374339824684a3304c02a8ee7182e0bbc1758c1b04a23052143c05505ea0bc460d8c1504bf304c128c11516a504fe6e7810080ab015460b82051836080c60c825f00aa305c09f82031422306209fc055182e081460d81f7182a0b44090820318320c3c7098a4704a204fc4ee425187fe376a09fc251174d015676982871832293460f847108f611fc60d8c23180a08f42d78c15174e015460e84350a2604fc6094287831e072460a8a13183509461c2825084fb117c2da827c8507062450a42818b76117c13ec101187e091213dc46308d6307c3788c0484bf14b4612413595520e2c09a41d184be074213ccb1318621eb46d942278b9a172c113853684eb34ac0fb8d1284e71b9c6bc42278a7a089a078c0f301e20d1211fc23f02ea1c12138c029030109b64f7894111a109ae57a838b159109a657c838d158d098601482610565099e133820303ee345a133cd0b031e34ba130c3e90c8d03e61ff80f91e05097e1c583891805097665081f71955095e1028c9c84ab315c0fb8c5484a734fc0fb8d2684a30e2c5848e61182d093e16a848a84970b54247410785aa041a080c2d50201092616a82a0848f0b5414e40dd85aa0372122c2d50585090e16a82bc84830b54249423f890e267211ec2e3133908e619a899c84630ec44ce422d86822672115c299133908961d5899c840b0b744ce420385b226720fbc2d713390726172899c831712244ce417589062672098c131039104fe2308174806b00d409f40a7885e029a054c0a90e9505e6118823e8243112c09040ab880a02aa07cc3e907fe386c1b08d7d08f60df4167800b02f103de07b80f8814300ac4a182370b32163c2f880a1080a16143f081f70832080c23685230a12131c0c54203805617c42c285ca83ef161461a418f85be2672050c02b128608a411981e3128608a4119818f0b1e17c42c290190b9602842368171096d07ae2bf908283a70e2c1c48bd683a334ec5fb839b071a27720e7c46f0f4d072e5e5838d196507265f9838d1a6d06f63c7809f0ff9051e71e81bd028d070e3868f1506520e6417e90b083830fa401541bd9c7a145c28c8ccc83770ffc01541b7832a1da20d9c333133906be1858f74806300c46ec8e71061e376a0d6c4d90d0a21fc84b41ab821200aa0d4cb170339069e0958ae7060e2ba20cfc2971339064e26e834f1cf906360c68d570b5e356a0c6c5b50b5a35620c5c5c713fa172a0c4c3c321f1061e1ff899a83071b741a240d581aa094a0c0c2b517460aca0bdc27f1e4505e633084551cd60de417e82b482eb1a440b186d28297243c0a58a00817f164c0e78e6d017d05b62f38efd0729059e647816187162f1a036c06d10a905462148f9a829715444fa4149998e145c669414799861454662414190a243bc41e413f88ca0502088c373022104f61f48d7913dd04d65b98cec82630e241c58c00825b31bc0b080ee82573374679830915d504a666890a71995049e2129026810f021c3f2405380a6)))) (q (q (ReplayFast.packedGroup 6 0xb3c78982c9066a099c2dc80c703d20e6c1448a650bc635ec0db40ab8022137c0559070840302fc04d80b1037a09d40dd82cb05b601ec2ff80a7218a005c10084df025e00fa100c0bf013602c40de90c504ea06ec16582db00f617fc2e881ff07a6024c0488335068a3c4a0ffc09b037606b607981ac837b3f3c7d181e909c60bf413c41ad8376005c1cb82c701e903ce16580f31b1d02c60dd809b05960b6c03d80bf04ea113c2ff80b1068e159a058c2750376026c16582db00f602fc2ff85d1089e0d847368e4f218a1714058409b84ea026c4b8418792c61d1c19d896c8137026c09689a9137103d60dd8ef1073102ae05580b2813b0a4c4c5409b83561f5203dc1ab0faa02844f7826f025a06ec05f827512e209347e88ab70d021a0c6b986ef1dd618bc50d8f2706c2279c4ea809d013613bc1f290cb06be03d403d82fb01b6183a096c0930ed502fe05f852716220a0a05fc187035a085c117820f00be0bdc19082e5017e113c22981e9025a07bc0ff810e825b3fac100862900f2215205fc51f05ae017c02c84cd053e085c43f834909d63c1405f843109863a4c09680791fd606ce3148854817f085c275804f00be06ac04981bb070a0d9c05f83dd1fd6372c31481ff03721c1c0de81b286930b9402f8059042e06ec1a583670732164c1a4434b842e18142b3811286931a342cf81e90a8a28c47ce4321835a0e1412e422f824a173422780c8842f0d8419c420f8376083c0d0c1a105b5083e0c381bb02120b947698196830f06ec1078e6d030e0e6c0928527042e27aa107c1ad1e7a162423d810d059210b41178266835b13340dd802908a20be416d81250a4e0a7c107832105723c4c1ce84dd0622017c1cd83cf035a1a3423e81e90c5201b462f8c9717aa07c4087420f821a083c18c434783763eea1a1c29702f2237a0a4c14919790d0604a80691ad90b261a0820305910d0666d81f719cd02de05b8203031e327219fc33f03920814696433f9a66080c6a1421788f610b403c417f92ee20844ba82170212249a015c17f005504b6096802a805b00b40154227844e00aa05cc0b9005507b60f6802a84e309c40154283850600aa13cc2790055064e0c9802a84e709cc015433d942a00aa130c26100550ce661e802a84db09b401540f981f200aa19bca9700550cd66d9802a866730c401543318c1a00aa196c34b005506260c4802a830306040154187830e00aa09ec13d0055026604c802a865716ac01542b1856200aa18dcd7900550c6670d802a862f24d40154315924a00aa187cae500550c0e6be802a860339f401542ff98ba00aa17cc6e700550b962fa802a85c7100401542df880600aa16ec34f00550b6e20c802a85b3105c01542d7882a00aa16ac41300550b4e208802a85970fac01542c9831e33620bdc17b00550b0e2ba821a857b109415b42bb8d9e3fa2072c0e508b506c6256835881fb06c407e8756852f12ec02e84b282ff0da450a412d825a17e4103839b0c4a3114275807913d500b61ff8109094212bc01685270a420a5c1cd8f3b040e0e64312836702fe42d214bc5210a4e042401684a10b2610c40a98b11142a0da41a242878942149c29081531c2906ce59c8b2f02222c0a096c05f021104962fc802a81fb06cc0d8876681df04b407e80ee821f04fc6638b790416325a084c02b021e105c084410f821e0494876802b07fe0a1c26a839b052e3a0c0bc82b3855209442da820519de0a845c9425199fe09445cf42a99a7a08146ab429784e207fc13bcd3d03ee34920ffc9eb122615444ea4109821200ac0c38ef10505043e26a810da1f600aa084c4d5073615cc6bf812503fe43b4086815d00b6015c026802b021243ec50a8287021e0da400b827702f20a5c159822d05521be43a384910ed90ace48789e912da274450b89e4855308b437b42979c8a09ec14b8ce7171a0a861ba8dc8852f07dc1028d1117f22e547388443183109ee13d8d2e84ef074c13b8e4513d509ee1028d4484ef0724101818f02d234d4117c5b913d5074e0e9852702a63fe20b4cce902423362086c02b09aa35fc09290ed021243ec50a810d050e043c117813b00820184014826700da23d44f58e21031608740b4422f839a08bc133808700da23d44f58e210d022a444f7422f9b1604840d1802905120184789870d12fe03dc13b8db682f312ec02e8d9a824b00ac1ff81250ca6386a092c1790056105c04983ff026643b4275842d1da6049450a839b045e09641e983670d1a084414b82e713aa0254118828f04f6097c1018af682f300ac26a90fb21da13ac26a90ed07fe0e5c1eb83d30736164c0bc829703290a1e0868f1703d208a46208ffa824b071c14386ed021a04946208f9d040d0a1e1ff87bc84cb1bfc0cf870284a7343c11e8d39097601746778d9b0b66094a131d07700ba05ca113c5f9095a0d3c064ca77044d02e6194870d064e3cec17e80c91429020e05c82650eae099404f827501721db43a3826f010502e605c832f04ea098c14388790c56174a143c32f04ea098c1f3862b21c9098e4b188810c3e2c3205cc07f00fa220204fc09f128200aa04fc275017227741fd802b050e0d3c197897104c60a84462809f1b190a8613a828712e2234419782a081730a1c13a802b069e0cbc05080b912e2098c4dc82a111623e8446742a1813e) (q (ReplayFast.packedGroup 6 0x42b40be401b835609d40498031025620f401a801b010e01ea01ac2750126061c3618964806306746bd80af027e014c850815f0c8a3db2017c33d06ce0f4c1e1839b042e00240d5827503760424400825708de0e7c01782db0536148c018849f0b7e3b8402384cb157a398c09f82c1011a09540af881080630cf41e181bb07360e7c01782db08de065c25c809f08921f343c490ac805f0e6c23781bb0b820b940cb402d805a0724038402d805a080c0c78d06805b012c688400980be00bc182805d001200d416c802d0736057401885a900ae05c40b785bf083a09dc028844101ae202c011811f0cba375c1b882a280af023c0fb8b93021634e2018c343011e07dc5c98d3904a6042a016c009006a0b641c28b1104b9002602f804d00ae002477882cf06320af2004c04d00ae017c00481bb0ffe00c416c805d021a048433085cd03d20aa40a5805b13d5002602687ff00ba00bc165805f0212015c0d58275012606ec00682db02660204086839b067a00ac09082b71ce219842b9870d002e07a403980690116020c6ca833f029e002415f898312d61d1c11681a704f6144c1ba8b94801304240d5827501261dac343862d0d021bbc06180091d7a00b2041c5e301a9020602f8133009a1ffc02b82cf01f20af202ec02f00be0424026805703760c5c18a82dd001e00d415b8425059e065a01ac00d005e017c0dd82e701ea0e5a017c05f00ae060401782d9006a01742e58ef104ad017601a802f00be024c0d840518b5210745c58bf118f60dd40ed821e806b00bc16c805f0212013402b81bb006a01741a1849b0a52148c167802b032e005c0a981de806b27ac02f80570302085c01a84eb005e0b64084807906f60144159405b82ea0942028c2d500be013402b805100b63d3c749405b87a603d2028c36901e900d601782d900be015c0c082170126014402d80350106020467285bb1a3d020616c8085061a020406080ce8107060410b82d9006a020c1ac408f9a1e081468f40859aa608f4691408381820a3c187853080b701440268057005e017c0c08217021206ac049808506b214a402d8095051e020c3e6819f15b5020e1478082810b0144017805f01260d6401782d900be015c084804d012614a402d8095010201fc042408195da16ec57e405180ae017c028405b89b606440918259012e3ea40f1811914fd01460c0821700a100d60b881e904220202017c05f00ae060410b802f006a016c028c9cd04622702017c05b00be015c0c0827501261d5c0288757042e04240c7802f09d6387c670808f0f0100be006802f0182025404e4051842e017c08482750126014466d8b89011e1dc40708731005e08ea047c2310e7a08543a4405b8126016c04d808f0ecd02760c781c91a3a0c2c579409b80b6017c02b8181042e00d404789b480f71e7c3e687b70ea21ea202dc05f00ae060410b80930a2203f44dc805119b609d401a805f060a068c084805b009a015c00680a90e86083439990c5011e03f43b3807b1a25023e02f81bb024a068203dc0a9041a1ccc18285110442048c12c8e2b0335014601a805f033e016c3b9403580be0c140d1805b02ba003411c803502e2078460c8c9f0456067c028818515720674521906500ce01ac1a086570cb6018c6e7807b16522e045348bde80f70e1408185a90b6616e42758d4f1a9a099c16b8e9280a3017c02d830504720254608403580be013401a8305034608e40288e9500e1014602f8305034608e401a804d1a2207dc74a8d28806b017c11c83050346003401a806700fe097a01ac05f04720c140d1805b02ba01ec60c8051006a370c038804b83ee34a201ac305047a012c6a18c83166a025401a81850a19014668a8d131a2201c46e18ef101a2346428585af00a101ee02f8239060a068c0b5853303720f540a388d5033e327a038c205047a3412029c14101462b8201fc481102900be5888011a07e0042016c7b90f9a02743cc401180220e6c237817900be12d2008c01105ca0a0a008c01103760e6c2378196802335fc141802d0bfd003e1b08339001e0bac19e400f86c20ce41388361037640e47368ef106790036058830304ea026c00680b108a6111c22881e903760b2c16d807b017e17fc1c2813f00ee428448789eb00f201142ef8148801b026c13a81bb05960b6c03d80bf0bfe0044097802f007e0e6c005800f001a11dc1a282ce807f026c0dd82cb05b604bc2e880b1007e0ee41b3836b035900fe04d81bb05960b6c097839a805f026c13a81bb05960b6c03d80bf0bfe004409785d1016206ac049817b206602cc119854909be3cec7e9802f007e41c2017c0110136023c13a81bb05960b6c03d80bf0bfe04bc819823504520cd401781988023029c04d80bf09c6367c17e84c50022026c0dd82cb05b6009c005827500f602fc2ff84bd04b6024c03885e300a602ea038c12702f6056c0938263090a33240d9401184ea06ec04d82cb05b601ec05f85ff0ba20bf47e984bd098a096c09380b1012607fc09c8d8304fe178c07f8011002e0e6c7e38ed2802304fc0938385002201c40ad8e4b04c6121466480770c52428440740a784ea06ec04d82cb05b601ec05f85ff016206ac04990c5014e06f410080110156049c6cf80c700be044a063c5d1218a07fc1e980b10376026c16582db00f602fc0d58093052e) (ReplayFast.packedGroup 6 0x245a00dc03b01a6008a002c03b0009001e049800900060064015801b068a018c008833d07ae0434090839b052a0e14003816918d62e0c5f088831002034c01d8c2b03de008e74b801f1fc9001e049800900060064008833d06ce0f5c1cd810d000e319c5bf8883100230a4756908903d233ac2da837503ba245a003c0930012000c00c801b05e20034008833d06ce04341c2845f000e20040f78ead00461a4c0378433005e33d45f28b85176a00ec56a402f88be09f401d8bdf17c62d0c28c801c80470e141538567178e325c01d827c800f0bc41c28bbb18d231b401d851904fa31bc3498305000d006e00880030126002400c810d024204244008c67040a31aa008c0930012000c00c810d0242008c00d8011040608141958cfe8023006c011846b007a024c004800300320cf41e1810d024200ac1cd838505e20d14122800d0d361a7c6e78107002200bc5f04011870a11ac01e82450d3e373c08086a10da20bc409d812104fa00c4349806f1d0e340472280ef08660042018c5a9007a0c141538db51a02391428c8006805f018c0908b8301a60dd43058cfb003e1a4c05c80311855006e011846b007a024c00480030032043409083850036091434f863d1b9e04042dd802f03e23a5c5bb402f803204340908bce8037008c0018093001200640868121005204241028e710cc207a400d8b4b175e2ffc0eb815f0c2d006e0f4813b03e2006c0af80ef02aa2d6a011c0030126002400c810d024200a4011802f021239c433081e9006626345c78c431a6a057c2214033968e2fcc5d68bf702c61b82017c0230006024c0048019021a0484015838505e20d14006802f17e62fd42dd846102c610d415d8100805f018c178833d078604340908385007207c40178b8f01a63a5c0ab863b0b72182c69a801f0d2602e4621803181162c4a017c5bb0d22090c0804023812600240018019191d00761ba85b503fa041a00cc02900860bac03040118a32092a002c0d31cce0912001c0090356024c1c28005000604246d68011003a2df45ed8c65003207e47788ce2803300e4069804300c2009457380191d2e18ec31f860b0cce019459380ad1d6206940178cde803b00440498005008600240018061004a00640848dad217a06ac1c2801d004630245d58ad10072034c0f880ed0c7618fc305866700ca2c3c0568eb1034a30ec017c4650289008e04982750356002410b80030212001485e8dad008601840128011003a00641c281d7005e1e24011823106ea00c44078705103a036c0f48e63006607c40f98ac517de01f403f847b0a7a1fd4174883a80672ef456b80e700ea01f43048657023500c60b2815f18e631dc2388ea8805f42f46d6801d037602840f5802f02ca057c5888c72805f207c0eb88290086018485e8707004a21644088e631b5a1e541fe802f03e207d456b8c7900fe01f423d883d05d21fda017c24d0f2a0a4c0d7401d968a2d5c5b1815f003707c440a40118126001402180090006018401281091b5a42f411e8011003a006c16c8b9f000600140498009217a04246d6804300c20094008801d00360b6410b8275070a0dcc0118ef10b95008e0bf8023043a084c4a64023902e0854423401b847a063c0848217001a0c9c60c801b1729007658880048037063c1b981d700362b6405a8c848037057c1328837102e01fc0f88ac8802300145888003047a063c1c2832b0035000e001800505de0e1403b4003800a0bb4006800316e20024078801105de3282008c2c500860e142dd81010d5a1aac31a86590a1618e4704801118722fb4069869118ea056415581ef1a423a5c0ed83750002038a008c3850b76040435586390a160bb421a801d0a2614640088beb0d2231c200ec3850b76040435186d10d5618e4120824f02c6117462a801180860e140ac81ef002228ec5e44011963e1bc46524003800a0bb400680f100b20bbc1628043001206ac0498385002200bc2dd843902021ab43518daf0cb21b4470380230062000c12482e10d8630641558b6680070e142dd81010d461b4470386ad0daa0004001801d00662d245b3815703de0562019c4390a320c1c127841f09a2061455f8091012a01ac1994031870a04043568daf08722e5c5b58b5d169a301c0ac82ab158207bc5d0902d06e22c0412480330006055a011c43902ca39a4011811d04820c140c284cf012a2e5c6038ac0805f0e1400482ef00b20bb40068b7700230dcc0888021020e1ab46d78635049210cc222843f17fa012c626400580120e14017805900220bdc16c8031006a011c1b981110042041c3568daf0c6a09242198445000a2fcc621804b80963ae2002c02106e6041c3568daf04921114219841b0d561a6431a8111048a001401d8eb7175e012e0ea8136808f2e7c1c285bb02021aac34c8b9308be091401d8b40806b00bc00882f705b2347c018802f00220bdc16c83850b76040435586991a1e0e1422f824500762fc2018c02f00220bdc16c8385003733fc5c3811119c90046015802f068a0cf41eb83d307860e6c13a81bb08de0bd416d85c1050e00446bf85fe802300bc02c800905ea09d41cd833d078606ec16d85c1002241441eb846f00560d141e98287189200341918367042e06ac04988011c6e3fc42f1801b00ce01a47f680af027e00c485089eb101208744784031963a))) (q (ReplayFast.packedGroup 6 0x44ee8003000a0b641128056800b001c002800100060b740148dd9056a11540a882d9031a11a40e881e9005d001e12b8003013e06ac00282dd000200a46ec82b508aa07a40e5882300aa3df40f7810f008a07743d14005824a000c16e85cd000a00a4786400580023a7409285a900ad000e0008003024a00cc002802d1cc2172a002c0030066000476580b6800709d400b8011000e00a400483150002054415b8009000600340268005062a00042d081c501b213742698007062200a415682cb0ffe024c099800f188220640e3802b086211d429b8015039a079a00ac2d306f1003e0048003001a0c54000800f03d23ad423e8172801f0024001800d009a001418a80010b42071406c84dd00560532004c0070052002400180010126277400282b5017a0894147400d800e00044ee82d102420c5400781ca8013001c0018005001a05c47518008801b0a2c10181c915ed0026003800300022774002817305a2048418a826b001e080c134400780023a7405b400380023a7401280030002024c4ee8005005a00340118025059200b400484730972112481f8381000e099a004c025000600044ee8009031e006a004c003000a0094016800d059200044ee846f0972111c0048014804b000c000809313ba009401b8dd900720b4401482b500c2219c22a804103d203bc06281d90e5e08e448140398126008e1128022806f00940008005035600dc42189dd012600a47d8828900c2010418a86290ca20f3c12c84dd035202240db818b026100de012800113ba1cfc0e540238e0a08e441d40038006008c012c0930031008e001800113ba008c714846f03c9008e0028001012627740018023062a06ac0148fb100c2079414680410b4205440e6889d056e00ac2ce84750fae0b2c04982d30266009418e8117155a30cc07b402586ee39140dc81b68047000401482b503ca09840a882e50311000e00089dd1d3a00b416481e508de12e42268449207e30641c0826700062024003c9eb043a23d2002c0250002024c01d803d005a06ac81689dd000e001404a8857056a376413080610852115401b81e903120e44761804703a1001601e803b012600b401181ab009640b414480251b02001c18982ad000a25fc01c81b702ee14e42998abb200a0b4c77e823706c60c7a01cc001044a2772002c02d055a024c3ff80610512024c00089dd035600e411281b7000a14e4169853e80730a24049833106c600e4002c4e90009012e000803b007a00b44ee8025000e198415b8e911ce210a421283150b3a074423481e9008f01e4017c02f026900f6012803d200600ec05b403d804a001c049803d10ae41941688061067206241b181d2807b001c0008315001e00ec008c0010021003e0158ff2800f00ec007803d000e00cc023400f8126215c007802500c2011e256802c807b049401981928077000401d80931c4900ee000803b0126215c166403b89ba000476e8ec90a6500e611281b6806b26e413a803503561f443b389a9030d00d619d876a806709d400b8033024a00a401a81210cc2173201ac093001e005c019833713ba00a415682271f62072c09281890662156418b8a89066e277416f85730b7e0a244b8813d024a024c07b816d029e086a019c03113ce08b40964031800203ac4ee402b86c614f4198400f812600a40d18e330d82376415a884f038210942af831b001e08244ee85cd024a03f460c8003121e36540d3833f0a2634a41c58bf88007000c142402383820b2c748401d884a033414b401b80360e241c58bee803734345f4401780023a72004c1b5060e0c2c0048aee802b20d44b18213043a086449c89b71206081c0e685bf1e2d00460e589dc801b0b2c19383250a4e0f3416d400984060e2c5f5400781962a7a002c4311dfa03ea001c01505210006004800301260064086800505e200ac1a2800d002e00040038011067a0d9c0908385003620040f78ead211207a400e8c4316b2311c2dd82a0803b00745c78d3503ae008a00ec5bb041605945c881d9101d006e63e8b65181616ec7048dd30201005e5898e87011607b2002c001000e004400180930012006408681210052042473886611002302c63f8bbf18fa2d940b284428003001c00880030126002400c810d024200a41c28001002e0014738866103d208146068c8b03ae0dd44854005870a000c0498009003204340908011000e000400b8005067a0d9c015839b05e20d14006828300c6006c6418bc3003a106c2108463191238dc72185a9191604040ed837507450076069803b176a1a6c34f8dcf020e037c305401b8b76117c08086ab0d461a64368824500762f045e28519086a093a00bcb3f16d200ec1408204800b00040038011012600240018019067a0d9c1e1810d024200ac1cd838502120e0c0e6859b05e20d140068063002e1bb42b6800516d22d445b6816500d9005e22c8b131d0e022c0e14005839a07bc376856d0036117c10580051749000600380930012000c00c833d06ce0f5c1cd810d024200ac0148385110601044008061162a005c0f78ead001a018c84481e9006216ec22f81010d561a641228001007600cc1058c1917662ec428c8437003900ce59e81fb169d00c61c2801b173a2d6c2dc802f83b2244200dc01b175e313c01d80d30b72055a00dc1d700362ffc011c5b906ea) (q (ReplayFast.packedGroup 5 0x72c0728003002e06ac02c804f01e2004431486511626116417c801f054a006c00e81bf1b9637941948f25000e0b8c16980090b41007683881b9028619e47ee401b8006024c007805f001a0cbc002800b0026005c3b381ab193602cc58e816316310056007805f0126003419780050016004c00c8001003a2772007c00d065e001404980030002277400a8033040608940e48cab1cc201242408207001d0056197823a8017001400d80150016016400082cd04ad006e001883f002f024c00c8029001a0cbc002801b002e03c45388033045a08fa00dc1c105ae1b8c0944017800a003400089dd0396088c169801d0a32145c00b838b17a62f4423a8451098210c470a802b062201ba00bc003195a32bc22884c108ea3854188829c802b00341978005002e004c00a4017800a024c030804304ad0056002800d065e0bdc0008f691d76081c01f400d802a001400d800d05da00044ee8167002a001400d800d05da00044ee8823002e045400e401b802a0bc41758030802b001400089dd002a3a7400d801d99560e2c5e7401b80023a7410282d91969005600089dd000a32dc1028ca91cc232fc1c682ae800b001400a83851d96000c0e5801d154a088a00ac3851d960bd407582f3002a0bd402f83851d96072c00d84a5088e3df40a8900905c6007c17380f30305007e04980030069006e00b80eb039611bc0498003039e12d42d4803506e60c141658301065a0f3419287ad027e007c1234017993a0e2c5e4401596e2063c177800110462772009c2f70002004c5b78b7702c63aec5b040138002004c00d80168027057400682f70002004c650802106e6005400dcf691991005612380dd060e0c243568cc315be36bc3d68249088a04fa009c001022a058c75d8c54801b327c65b8c91022a2dd2004c013000227742d485cd001220fc314802718a2115c2b182ff002e003470e847b0445003613a8093000227740d587670132005449587af001a22da00ac213002a1eea00bcc8d1926042c5b7400984ea17340098573000227740d58017104e206c3c88ab501d2243c1578bc716822f3c2b08059022a00241398bc8802f00044ee82230c52024c0008013217a00647b44015814a2302009c5cb199212044a840119fd636b423e81ca801f1d041168950801309d4001879110a6204c4134007863a0ae2001c003000e12ac0928299000200247b485ca8013001c092800305320ac422a84ab0191001e0d587d50012001c2eb8005025a09b4006c24d0025001e003800984ea25c2003c00513de27ac12682c2800b00044ee40038006001416e82d1000a00040018ec90a5a0652002c0011d3a) (ReplayFast.packedGroup 2 0x7805f0126003419780050016004c00c800113ba208c0e580f1002a000c0f78009027e220c0034009841605842d8400780060054007805f012600044ee800b001a0cbc002801300320394314801b0ca22c4c515810480070054007805f012600044ee800b001a0cbc00280130032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23702 : (runProg 6 (evenMask 217) (s23702,get4 s23702 0) p23702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h62 h64 h68 h76 h80 h88 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u75 := (R u80 (R u76 (R u68 Z596 68) 76) 80)
  have u74 := (R u80 (R u76 (R u68 Z602 68) 76) 80)
  have u92 := (R u80 (R u76 (R u68 Z608 68) 76) 80)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s23702 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5337,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z5869 u62 62) u126 126),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2411 109),(R Z7386 u75 75),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3313 u126 126)⟩,⟨⟨(R u14 Z264 14),(R (R Z5473 u39 39) u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1595 93),(R (R Z6488 u24 24) u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2628,(R Z7604 u64 64),Z2628,Z2628⟩,Z3614⟩,⟨⟨(R u80 Z759 80),Z5616,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u109 Z1917 109),(R Z7048 u74 74),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2822,(R Z7724 u92 92),Z2822,Z2822⟩,(R (R Z4791 u39 39) u103 103)⟩,⟨⟨(R u93 Z1088 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z7240 u74 74) u92 92),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3029,(R (R Z4901 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5366,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1468 29),(R (R Z6192 u74 74) u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2496 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3339⟩,⟨⟨Z314,Z5503,Z314,Z314⟩,⟨(R Z1736 u33 33),Z6548,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2666,(R (R Z7646 u24 24) u88 88),Z2666,Z2666⟩,Z3649⟩,⟨⟨(R Z908 u17 17),Z5651,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1969,(R (R Z7109 u24 24) u88 88),Z1969,Z1969⟩,⟨Z2871,Z7760,Z2871,Z2871⟩,Z4819⟩,⟨⟨Z1146,Z5768,Z1146,Z1146⟩,⟨(R u44 Z2243 44),(R Z7284 u74 74),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3048,(R (R Z5239 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5394 u39 39) u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u93 Z1496 93),(R Z6278 u75 75),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2530 49),(R Z7530 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3430⟩,⟨⟨(R (R (R Z378 u4 4) u16 16) u24 24),Z5538,(R (R (R Z378 u4 4) u16 16) u24 24),(R (R (R Z378 u4 4) u16 16) u24 24)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6912 u74 74),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2708 113),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3762⟩,⟨⟨(R Z959 u17 17),(R (R Z5681 u39 39) u103 103),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z2049,(R (R (R (R Z7176 u24 24) u74 74) u75 75) u88 88),Z2049,Z2049⟩,⟨(R u113 Z2928 113),Z7803,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4846⟩,⟨⟨Z1254,(R (R Z5800 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u109 Z2313 109),(R Z7324 u75 75),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3083,(R (R Z5269 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z190 68),Z5433,(R u68 Z190 68),(R u68 Z190 68)⟩,⟨(R u29 Z1555 29),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2579 49),(R (R Z7576 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3498⟩,⟨⟨(R u14 Z478 14),(R (R Z5586 u62 62) u126 126),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1830,(R (R Z6977 u24 24) u88 88),Z1830,Z1830⟩,⟨(R Z2781 u126 126),(R Z7694 u92 92),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3847⟩,⟨⟨Z993,(R (R Z5715 u62 62) u126 126),Z993,Z993⟩,⟨(R u109 Z2110 109),(R (R (R Z7215 u24 24) u74 74) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2987,(R (R Z4876 u39 39) u103 103)⟩,⟨⟨Z1342,(R (R Z5828 u39 39) u103 103),Z1342,Z1342⟩,⟨(R u45 Z2331 45),(R (R Z7347 u75 75) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3243,Z5302⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5344 u39 39) u103 103),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R Z6054 u24 24) u88 88),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2424 109),Z7491,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3317⟩,⟨⟨Z277,(R (R Z5479 u62 62) u126 126),Z277,Z277⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6498 u92 92),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2648,Z7619,Z2648,Z2648⟩,Z3618⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5624,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1937,Z7082,Z1937,Z1937⟩,⟨(R Z2836 u103 103),Z7736,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4798⟩,⟨⟨(R Z1116 u24 24),(R (R Z5753 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z2197 44),(R Z7249 u74 74),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3033,Z5196⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5371 u62 62) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u93 Z1484 93),(R Z6216 u74 74),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),(R Z7513 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3385⟩,⟨⟨Z340,(R (R Z5508 u62 62) u126 126),Z340,Z340⟩,⟨Z1752,Z6580,Z1752,Z1752⟩,⟨Z2670,(R (R Z7652 u24 24) u88 88),Z2670,Z2670⟩,Z3691⟩,⟨⟨Z923,Z5658,Z923,Z923⟩,⟨Z1974,(R Z7120 u92 92),Z1974,Z1974⟩,⟨Z2878,Z7770,Z2878,Z2878⟩,Z4825⟩,⟨⟨Z1167,Z5776,Z1167,Z1167⟩,⟨(R u44 Z2248 44),(R (R Z7309 u75 75) u92 92),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3052,Z5249⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5401 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1501 29),(R (R Z6356 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2550 113),Z7537,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3455⟩,⟨⟨(R u68 Z386 68),(R (R Z5559 u39 39) u103 103),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1811,(R Z6924 u75 75),Z1811,Z1811⟩,⟨(R u113 Z2720 113),(R (R Z7676 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3774⟩,⟨⟨Z968,(R (R Z5686 u39 39) u103 103),Z968,Z968⟩,⟨(R Z2055 u39 39),(R (R Z7180 u74 74) u75 75),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2942,(R Z7807 u64 64),Z2942,Z2942⟩,Z4852⟩,⟨⟨(R u93 Z1286 93),(R (R Z5812 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z7333 u24 24) u75 75) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3102 u92 92) u108 108),Z5276⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5441 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1566 29),(R (R Z6458 u24 24) u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2590 49),(R Z7580 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3506⟩,⟨⟨Z531,Z5592,Z531,Z531⟩,⟨Z1847,(R Z6984 u92 92),Z1847,Z1847⟩,⟨(R Z2785 u126 126),(R Z7699 u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3866⟩,⟨⟨(R (R Z1014 u4 4) u24 24),Z5724,(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R u109 Z2122 109),(R Z7221 u74 74),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2994 u126 126),(R (R Z4880 u39 39) u103 103)⟩,⟨⟨(R (R Z1357 u74 74) u92 92),(R (R Z5834 u39 39) u103 103),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2356 109),(R Z7353 u75 75),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3260,(R (R Z5312 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5350 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1417,(R Z6106 u75 75),Z1417,Z1417⟩,⟨(R u80 Z2471 80),Z7499,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3323⟩,⟨⟨(R Z294 u78 78),(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u80 Z1642 80),(R Z6516 u92 92),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2652,(R (R (R Z7635 u24 24) u88 88) u92 92),Z2652,Z2652⟩,Z3633⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5629 u39 39) u103 103),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1956,Z7086,Z1956,Z1956⟩,⟨Z2840,Z7742,Z2840,Z2840⟩,Z4802⟩,⟨⟨Z1128,(R (R Z5759 u62 62) u126 126),Z1128,Z1128⟩,⟨Z2229,(R Z7262 u74 74),Z2229,Z2229⟩,Z3038,Z5204⟩⟩,⟨⟨⟨Z88,(R (R Z5380 u62 62) u126 126),Z88,Z88⟩,⟨(R u93 Z1488 93),(R Z6242 u75 75),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7520 u92 92),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3399⟩,⟨⟨(R Z349 u103 103),(R (R Z5524 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1759 u97 97),(R Z6628 u64 64),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2674,(R (R Z7657 u24 24) u88 88),Z2674,Z2674⟩,Z3730⟩,⟨⟨Z929,(R (R Z5664 u39 39) u103 103),Z929,Z929⟩,⟨Z2041,Z7137,Z2041,Z2041⟩,⟨(R Z2888 u88 88),(R Z7775 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z4835⟩,⟨⟨Z1190,(R (R Z5788 u62 62) u126 126),Z1190,Z1190⟩,⟨(R u44 Z2256 44),(R Z7315 u75 75),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3061,Z5255⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R (R Z5413 u62 62) u126 126),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6368,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2554 113),Z7555,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3463⟩,⟨⟨(R u80 (R u68 Z397 68) 80),(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),(R u80 (R u68 Z397 68) 80),(R u80 (R u68 Z397 68) 80)⟩,⟨(R Z1815 u97 97),Z6949,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2757,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2757,Z2757⟩,Z3799⟩,⟨⟨Z980,Z5702,Z980,Z980⟩,⟨Z2072,(R Z7202 u74 74),Z2072,Z2072⟩,⟨Z2962,(R Z7817 u64 64),Z2962,Z2962⟩,Z4862⟩,⟨⟨(R u93 Z1299 93),(R (R Z5819 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z7338 u24 24) u75 75) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z5288 u39 39) u103 103)⟩⟩,⟨⟨⟨Z244,Z5451,Z244,Z244⟩,⟨(R u93 Z1580 93),(R (R Z6470 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2604 113),Z7589,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3559⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5600 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u68 Z1857 68),Z6993,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2796,(R Z7706 u92 92),Z2796,Z2796⟩,Z3881⟩,⟨⟨(R u68 Z1031 68),(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u44 Z2150 44),(R (R (R Z7228 u24 24) u74 74) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z2998 u126 126),Z4886⟩,⟨⟨Z1368,(R (R Z5841 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2382,(R (R Z7361 u64 64) u75 75),Z2382,Z2382⟩,Z3296,Z5318⟩⟩⟩,⟨⟨⟨⟨Z35,Z5358,Z35,Z35⟩,⟨Z1424,(R Z6180 u74 74),Z1424,Z1424⟩,⟨(R Z2482 u108 108),(R (R Z7504 u24 24) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3328⟩,⟨⟨Z300,(R (R Z5492 u62 62) u126 126),Z300,Z300⟩,⟨Z1725,Z6534,Z1725,Z1725⟩,⟨Z2660,(R (R (R Z7641 u24 24) u88 88) u92 92),Z2660,Z2660⟩,Z3642⟩,⟨⟨Z898,(R (R Z5636 u62 62) u126 126),Z898,Z898⟩,⟨Z1964,(R (R Z7095 u24 24) u88 88),Z1964,Z1964⟩,⟨Z2852,Z7746,Z2852,Z2852⟩,(R (R Z4811 u62 62) u126 126)⟩,⟨⟨(R Z1142 u88 88),(R (R Z5764 u39 39) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z7269 u74 74),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,Z3044,(R (R Z5214 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5386,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1492 93),(R (R Z6252 u75 75) u92 92),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2525 49),Z7526,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3422⟩,⟨⟨Z357,Z5529,Z357,Z357⟩,⟨(R Z1763 u97 97),Z6680,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2678,(R (R Z7662 u24 24) u88 88),Z2678,Z2678⟩,Z3756⟩,⟨⟨(R Z934 u81 81),(R (R Z5672 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z2045,Z7160,Z2045,Z2045⟩,⟨(R Z2892 u88 88),(R Z7786 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z4840⟩,⟨⟨(R Z1197 u88 88),(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R (R Z7320 u24 24) u75 75) u88 88),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R u44 Z3068 44),(R (R Z5260 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R (R Z5417 u62 62) u126 126),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u93 Z1531 93),(R (R Z6404 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2558 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3489⟩,⟨⟨(R u14 Z465 14),(R (R Z5570 u62 62) u126 126),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u44 Z1823 44),Z6963,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2772,(R Z7688 u92 92),Z2772,Z2772⟩,Z3823⟩,⟨⟨(R Z986 u81 81),(R (R Z5707 u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z2079 u103 103),(R Z7206 u74 74),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2975,(R Z7842 u64 64),Z2975,Z2975⟩,Z4869⟩,⟨⟨Z1322,(R (R Z5824 u39 39) u103 103),Z1322,Z1322⟩,⟨(R u109 Z2325 109),(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3232 u64 64),Z5294⟩⟩,⟨⟨⟨(R u14 Z256 14),(R (R Z5456 u39 39) u103 103),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1591 93),(R (R Z6478 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2614 113),Z7595,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3582⟩,⟨⟨Z724,(R (R Z5609 u39 39) u103 103),Z724,Z724⟩,⟨Z1871,Z7007,Z1871,Z1871⟩,⟨Z2815,(R (R Z7711 u64 64) u92 92),Z2815,Z2815⟩,(R (R Z4776 u39 39) u103 103)⟩,⟨⟨(R u93 Z1076 93),(R (R Z5736 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2179,(R (R (R Z7235 u24 24) u74 74) u88 88),Z2179,Z2179⟩,Z3009,Z4893⟩,⟨⟨Z1380,Z5851,Z1380,Z1380⟩,⟨(R u45 Z2394 45),(R Z7371 u75 75),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3307,Z5326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5338 u62 62) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1408 u92 92),(R (R Z5871 u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2412 109),(R Z7395 u75 75),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3314 u126 126)⟩,⟨⟨(R u14 Z265 14),Z5474,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1606,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1606,Z1606⟩,⟨Z2645,Z7606,Z2645,Z2645⟩,Z3615⟩,⟨⟨(R Z776 u75 75),(R (R Z5617 u39 39) u103 103),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7050 u74 74),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2828,(R Z7730 u92 92),Z2828,Z2828⟩,Z4792⟩,⟨⟨(R Z1091 u81 81),(R (R Z5748 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z7242 u74 74) u92 92),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,Z3030,Z4902⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5367,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1473 29),(R Z6196 u74 74),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7510 u24 24) u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3341⟩,⟨⟨Z317,Z5505,Z317,Z317⟩,⟨(R Z1737 u33 33),Z6560,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2667,(R (R Z7647 u24 24) u88 88),Z2667,Z2667⟩,Z3665⟩,⟨⟨Z920,(R (R Z5652 u62 62) u126 126),Z920,Z920⟩,⟨Z1971,(R (R Z7110 u24 24) u88 88),Z1971,Z1971⟩,⟨Z2872,(R Z7762 u64 64),Z2872,Z2872⟩,Z4822⟩,⟨⟨(R Z1147 u88 88),(R (R Z5772 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2244 44),(R (R Z7291 u64 64) u74 74),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3049,Z5244⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R (R Z5395 u39 39) u62 62) u103 103) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u93 Z1497 93),(R Z6286 u75 75),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2531 49),Z7533,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3451⟩,⟨⟨(R (R (R Z379 u4 4) u16 16) u24 24),(R (R Z5543 u39 39) u103 103),(R (R (R Z379 u4 4) u16 16) u24 24),(R (R (R Z379 u4 4) u16 16) u24 24)⟩,⟨(R Z1789 u33 33),(R Z6918 u75 75),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2713 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3763⟩,⟨⟨(R Z960 u17 17),(R (R Z5683 u39 39) u103 103),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z2050,(R (R (R Z7177 u74 74) u75 75) u92 92),Z2050,Z2050⟩,⟨(R u113 Z2933 113),Z7804,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4847 u62 62) u126 126)⟩,⟨⟨(R u29 Z1255 29),Z5801,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2314 109),(R Z7326 u75 75),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3089,Z5271⟩⟩,⟨⟨⟨Z194,Z5434,Z194,Z194⟩,⟨(R u29 Z1556 29),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2587 49),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3500⟩,⟨⟨(R Z483 u12 12),Z5588,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u44 Z1832 44),(R (R Z6979 u24 24) u88 88),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2782 u126 126),(R Z7695 u92 92),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3848⟩,⟨⟨Z998,(R (R Z5717 u39 39) u103 103),Z998,Z998⟩,⟨(R u109 Z2115 109),(R Z7217 u74 74),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2988,(R (R Z4877 u39 39) u103 103)⟩,⟨⟨(R (R Z1354 u74 74) u92 92),(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7348 u75 75) u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3244,(R (R Z5308 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5345,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1412 u75 75),(R (R Z6056 u24 24) u88 88),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2435,Z7492,Z2435,Z2435⟩,Z3319⟩,⟨⟨Z283,Z5480,Z283,Z283⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6500 u92 92),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2649,Z7620,Z2649,Z2649⟩,Z3619⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5625 u39 39) u103 103),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1940,(R (R Z7083 u24 24) u88 88),Z1940,Z1940⟩,⟨(R Z2837 u103 103),Z7738,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4799⟩,⟨⟨(R Z1117 u24 24),Z5754,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z2198 44),(R (R Z7256 u64 64) u74 74),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3034,Z5197⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5374 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1485 93),(R Z6224 u74 74),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R Z7516 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3393⟩,⟨⟨Z343,Z5509,Z343,Z343⟩,⟨Z1754,Z6596,Z1754,Z1754⟩,⟨Z2671,(R (R Z7654 u24 24) u88 88),Z2671,Z2671⟩,Z3725⟩,⟨⟨Z924,Z5659,Z924,Z924⟩,⟨Z1975,(R (R Z7127 u64 64) u92 92),Z1975,Z1975⟩,⟨Z2880,Z7771,Z2880,Z2880⟩,Z4828⟩,⟨⟨(R Z1169 u24 24),(R (R Z5777 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z2250 44),(R Z7310 u75 75),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3054,(R (R Z5250 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z5402,(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨(R u29 Z1502 29),(R Z6360 u92 92),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2551 113),(R Z7538 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3456⟩,⟨⟨(R u80 (R u68 Z390 68) 80),(R (R Z5560 u39 39) u103 103),(R u80 (R u68 Z390 68) 80),(R u80 (R u68 Z390 68) 80)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6946,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2731,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2731,Z2731⟩,Z3793⟩,⟨⟨Z969,Z5689,Z969,Z969⟩,⟨Z2067,(R (R Z7182 u74 74) u75 75),Z2067,Z2067⟩,⟨Z2946,(R Z7814 u64 64),Z2946,Z2946⟩,(R (R Z4857 u62 62) u126 126)⟩,⟨⟨(R u93 Z1287 93),Z5813,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z7334 u24 24) u75 75) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3103 u92 92) u108 108),(R (R Z5283 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5442,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1567 29),(R (R Z6460 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2591 49),(R Z7582 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3512⟩,⟨⟨(R Z534 u12 12),Z5593,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u68 Z1848 68),(R Z6987 u92 92),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2786 u126 126),(R Z7702 u92 92),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3868⟩,⟨⟨(R u68 Z1018 68),(R (R Z5725 u39 39) u103 103),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u109 Z2128 109),(R Z7222 u74 74),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2995 u126 126),(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126)⟩,⟨⟨(R Z1358 u74 74),(R (R (R (R Z5835 u39 39) u62 62) u103 103) u126 126),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2357 109),(R Z7354 u75 75),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3261,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1418,(R (R Z6122 u24 24) u88 88),Z1418,Z1418⟩,⟨(R u80 Z2476 80),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3324⟩,⟨⟨(R Z295 u78 78),(R (R Z5487 u39 39) u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6520 u92 92),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2653,(R (R (R Z7637 u24 24) u88 88) u92 92),Z2653,Z2653⟩,Z3637⟩,⟨⟨Z883,(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),Z883,Z883⟩,⟨Z1957,Z7089,Z1957,Z1957⟩,⟨Z2841,Z7743,Z2841,Z2841⟩,(R (R Z4805 u39 39) u103 103)⟩,⟨⟨Z1138,(R (R Z5761 u39 39) u103 103),Z1138,Z1138⟩,⟨Z2232,(R (R Z7264 u64 64) u74 74),Z2232,Z2232⟩,Z3041,Z5205⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5381,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1489 93),(R (R (R Z6246 u24 24) u75 75) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2522,(R (R Z7521 u64 64) u92 92),Z2522,Z2522⟩,Z3412⟩,⟨⟨(R Z350 u103 103),Z5525,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1760 u97 97),Z6656,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2675,(R (R Z7658 u24 24) u88 88),Z2675,Z2675⟩,Z3732⟩,⟨⟨(R Z930 u81 81),Z5666,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z2042,Z7139,Z2042,Z2042⟩,⟨(R Z2889 u88 88),Z7783,(R Z2889 u88 88),(R Z2889 u88 88)⟩,(R (R Z4836 u62 62) u126 126)⟩,⟨⟨Z1193,(R (R Z5789 u39 39) u103 103),Z1193,Z1193⟩,⟨(R u44 Z2259 44),(R Z7317 u75 75),(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R u44 Z3062 44),(R (R Z5256 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z179 68),Z5414,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6392,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2555 113),(R (R (R Z7567 u24 24) u88 88) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3464⟩,⟨⟨(R u1 Z408 1),(R (R Z5565 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6950,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2763,(R (R Z7682 u24 24) u88 88),Z2763,Z2763⟩,Z3800⟩,⟨⟨(R Z983 u81 81),(R (R Z5703 u62 62) u126 126),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z2073,(R (R (R Z7203 u24 24) u74 74) u88 88),Z2073,Z2073⟩,⟨(R Z2969 u62 62),(R Z7836 u64 64),(R Z2969 u62 62),(R Z2969 u62 62)⟩,Z4865⟩,⟨⟨(R Z1304 u81 81),(R (R Z5820 u39 39) u103 103),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2322 109),(R (R (R Z7339 u24 24) u75 75) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z5289 u39 39) u103 103)⟩⟩,⟨⟨⟨Z247,(R (R Z5452 u62 62) u126 126),Z247,Z247⟩,⟨(R u93 Z1581 93),(R (R Z6472 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2605 113),Z7591,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5603,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u68 Z1860 68),Z6995,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2802,(R Z7707 u92 92),Z2802,Z2802⟩,Z3882⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5731 u39 39) u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u44 Z2151 44),(R (R (R Z7229 u24 24) u74 74) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2999,(R (R Z4887 u62 62) u126 126)⟩,⟨⟨Z1369,Z5842,Z1369,Z1369⟩,⟨(R u45 Z2383 45),(R Z7364 u75 75),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3297,Z5321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5359,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1426,(R (R (R Z6186 u24 24) u74 74) u88 88),Z1426,Z1426⟩,⟨(R u49 Z2490 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3331⟩,⟨⟨Z302,Z5493,Z302,Z302⟩,⟨(R Z1733 u33 33),Z6536,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨Z2661,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z2661,Z2661⟩,Z3644⟩,⟨⟨(R Z904 u17 17),(R (R Z5641 u62 62) u126 126),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1965,(R Z7106 u64 64),Z1965,Z1965⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7747 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z4812⟩,⟨⟨(R Z1143 u88 88),(R (R Z5765 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z7271 u64 64) u74 74),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z3045,(R (R Z5227 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5387,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1493 93),(R Z6258 u75 75),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2526 49),Z7527,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3424⟩,⟨⟨(R (R (R Z374 u4 4) u16 16) u24 24),(R (R Z5530 u62 62) u126 126),(R (R (R Z374 u4 4) u16 16) u24 24),(R (R (R Z374 u4 4) u16 16) u24 24)⟩,⟨Z1765,Z6704,Z1765,Z1765⟩,⟨Z2679,(R (R Z7663 u24 24) u88 88),Z2679,Z2679⟩,Z3758⟩,⟨⟨Z936,Z5673,Z936,Z936⟩,⟨Z2046,(R Z7162 u64 64),Z2046,Z2046⟩,⟨(R u49 Z2908 49),Z7794,(R u49 Z2908 49),(R u49 Z2908 49)⟩,(R (R Z4841 u39 39) u103 103)⟩,⟨⟨(R Z1198 u88 88),(R (R Z5795 u39 39) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z7321 u75 75) u92 92),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R u44 Z3072 44),Z5264⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z5424,(R u76 (R u68 Z184 68) 76),(R u76 (R u68 Z184 68) 76)⟩,⟨(R (R Z1552 u78 78) u126 126),(R Z6406 u92 92),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨Z2575,(R (R Z7572 u24 24) u88 88),Z2575,Z2575⟩,Z3493⟩,⟨⟨(R u14 Z466 14),Z5571,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1824,(R (R Z6972 u24 24) u88 88),Z1824,Z1824⟩,⟨Z2773,(R Z7689 u92 92),Z2773,Z2773⟩,Z3829⟩,⟨⟨(R Z988 u81 81),Z5708,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z2080 u103 103),(R Z7209 u74 74),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2976,(R Z7852 u64 64),Z2976,Z2976⟩,Z4873⟩,⟨⟨Z1323,(R (R Z5825 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u109 Z2326 109),(R (R Z7343 u75 75) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3234 u64 64),(R (R Z5296 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u14 Z258 14),(R (R Z5462 u62 62) u126 126),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1592 93),(R (R Z6480 u24 24) u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2615 113),(R Z7596 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3589⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5611,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1894 u33 33) u39 39),Z7010,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2817,(R Z7720 u92 92),Z2817,Z2817⟩,(R (R Z4782 u62 62) u126 126)⟩,⟨⟨(R u93 Z1077 93),Z5737,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2183 u108 108),(R (R (R (R Z7237 u24 24) u64 64) u74 74) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3018,Z4895⟩,⟨⟨Z1383,(R (R Z5852 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u45 Z2395 45),(R (R Z7376 u64 64) u75 75),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3308,Z5330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5339,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R Z5872 u62 62) u126 126),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2420 109),(R (R Z7489 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3315⟩,⟨⟨(R u14 Z267 14),Z5477,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6494 u92 92),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2646,Z7607,Z2646,Z2646⟩,Z3616⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5618,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1924,(R Z7054 u75 75),Z1924,Z1924⟩,⟨Z2831,Z7733,Z2831,Z2831⟩,Z4796⟩,⟨⟨Z1095,(R (R Z5750 u62 62) u126 126),Z1095,Z1095⟩,⟨Z2189,(R (R Z7245 u74 74) u92 92),Z2189,Z2189⟩,Z3031,(R (R Z4903 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5368,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u29 Z1474 29),(R Z6200 u74 74),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3372⟩,⟨⟨(R Z323 u39 39),(R (R Z5506 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1749,Z6572,Z1749,Z1749⟩,⟨Z2668,(R (R Z7648 u24 24) u88 88),Z2668,Z2668⟩,Z3689⟩,⟨⟨Z921,Z5653,Z921,Z921⟩,⟨Z1972,(R (R (R Z7117 u24 24) u64 64) u88 88),Z1972,Z1972⟩,⟨Z2874,(R Z7767 u64 64),Z2874,Z2874⟩,Z4823⟩,⟨⟨Z1148,Z5773,Z1148,Z1148⟩,⟨(R u44 Z2245 44),(R Z7307 u75 75),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3050,(R (R Z5245 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5396 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1499 93),(R Z6288 u75 75),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2532 49),Z7534,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3452⟩,⟨⟨(R u68 Z380 68),(R (R Z5551 u39 39) u103 103),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1799,(R Z6922 u75 75),Z1799,Z1799⟩,⟨(R u113 Z2714 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3764⟩,⟨⟨(R Z962 u17 17),(R (R Z5684 u39 39) u103 103),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z2051 u39 39),(R (R Z7178 u74 74) u75 75),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u113 Z2934 113),Z7805,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4850⟩,⟨⟨(R Z1278 u17 17),(R (R Z5805 u62 62) u126 126),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u109 Z2315 109),(R Z7327 u75 75),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3099 u108 108),Z5273⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5435 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1557 29),(R (R Z6454 u24 24) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2588 49),(R Z7578 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3503⟩,⟨⟨Z524,(R (R Z5590 u39 39) u103 103),Z524,Z524⟩,⟨(R u44 Z1835 44),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2783,(R (R Z7696 u64 64) u92 92),Z2783,Z2783⟩,Z3854⟩,⟨⟨Z1004,Z5718,Z1004,Z1004⟩,⟨(R u109 Z2116 109),(R Z7218 u74 74),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2992,(R (R Z4878 u39 39) u103 103)⟩,⟨⟨(R Z1355 u92 92),(R (R Z5832 u39 39) u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7350 u75 75) u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3258,(R (R Z5310 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5347,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1414,(R Z6058 u92 92),Z1414,Z1414⟩,⟨(R u44 Z2446 44),Z7495,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3320⟩,⟨⟨Z289,(R (R Z5481 u39 39) u103 103),Z289,Z289⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6502 u92 92),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2650,(R (R (R Z7633 u24 24) u88 88) u92 92),Z2650,Z2650⟩,Z3620⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5626 u39 39) u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1943,(R Z7084 u92 92),Z1943,Z1943⟩,⟨(R Z2838 u103 103),Z7739,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4800⟩,⟨⟨(R Z1119 u24 24),Z5755,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z2199 44),(R Z7257 u74 74),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3035,Z5198⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5376,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1486 93),(R Z6228 u74 74),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R Z7518 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3395⟩,⟨⟨Z347,(R (R Z5519 u62 62) u126 126),Z347,Z347⟩,⟨Z1755,Z6608,Z1755,Z1755⟩,⟨Z2672,(R (R Z7655 u24 24) u88 88),Z2672,Z2672⟩,Z3726⟩,⟨⟨Z926,Z5660,Z926,Z926⟩,⟨Z1976,Z7129,Z1976,Z1976⟩,⟨Z2883,Z7772,Z2883,Z2883⟩,Z4829⟩,⟨⟨(R Z1172 u24 24),(R (R Z5784 u62 62) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2253 44),(R Z7311 u75 75),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u44 Z3055 44),Z5252⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z5404,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6364,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2552 113),Z7552,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3460⟩,⟨⟨(R u68 Z392 68),(R (R Z5562 u39 39) u103 103),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6947 u24 24) u88 88),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2734,(R (R Z7678 u24 24) u88 88),Z2734,Z2734⟩,Z3794⟩,⟨⟨Z971,Z5690,Z971,Z971⟩,⟨Z2068,(R (R Z7183 u74 74) u75 75),Z2068,Z2068⟩,⟨Z2950,Z7815,Z2950,Z2950⟩,Z4858⟩,⟨⟨(R u93 Z1292 93),(R (R Z5814 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2319 109),(R (R (R Z7335 u24 24) u75 75) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3104 u92 92) u108 108),(R (R Z5285 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5447,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1568 29),(R (R Z6462 u24 24) u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2602 113),(R Z7583 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3531⟩,⟨⟨(R Z536 u12 12),(R (R Z5596 u62 62) u126 126),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u68 Z1851 68),(R (R Z6991 u64 64) u92 92),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2787,(R Z7703 u92 92),Z2787,Z2787⟩,Z3875⟩,⟨⟨Z1019,(R (R Z5728 u39 39) u103 103),Z1019,Z1019⟩,⟨(R Z2133 u97 97),(R Z7224 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2996,(R (R Z4882 u39 39) u103 103)⟩,⟨⟨(R (R Z1359 u74 74) u92 92),(R (R Z5836 u39 39) u103 103),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2360 109),(R Z7357 u75 75),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3263,Z5315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5355 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1420,(R (R Z6124 u24 24) u88 88),Z1420,Z1420⟩,⟨(R u80 Z2477 80),(R (R Z7502 u24 24) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3325⟩,⟨⟨(R Z297 u78 78),Z5490,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1712,(R Z6524 u92 92),Z1712,Z1712⟩,⟨Z2654,(R (R (R Z7638 u24 24) u88 88) u92 92),Z2654,Z2654⟩,Z3639⟩,⟨⟨Z894,(R (R Z5631 u39 39) u103 103),Z894,Z894⟩,⟨Z1962,Z7091,Z1962,Z1962⟩,⟨Z2843,Z7744,Z2843,Z2843⟩,Z4806⟩,⟨⟨Z1139,(R (R Z5762 u39 39) u103 103),Z1139,Z1139⟩,⟨(R Z2236 u108 108),(R Z7266 u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3042,(R (R Z5206 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5382 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1490 93),(R (R (R Z6248 u24 24) u75 75) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2523 49),Z7522,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3413⟩,⟨⟨(R Z351 u103 103),Z5526,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1761 u97 97),Z6660,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2676,(R (R (R Z7659 u24 24) u64 64) u88 88),Z2676,Z2676⟩,Z3733⟩,⟨⟨(R Z932 u81 81),Z5668,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z2043,Z7146,Z2043,Z2043⟩,⟨(R Z2890 u88 88),Z7784,(R Z2890 u88 88),(R Z2890 u88 88)⟩,Z4837⟩,⟨⟨(R Z1195 u88 88),(R (R Z5792 u39 39) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z7318 u75 75),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,(R u44 Z3066 44),Z5257⟩⟩,⟨⟨⟨(R u68 Z180 68),(R (R Z5415 u62 62) u126 126),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u93 Z1527 93),Z6396,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2556 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3465⟩,⟨⟨(R u65 Z452 65),Z5568,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1818,Z6957,Z1818,Z1818⟩,⟨Z2764,(R (R (R Z7684 u24 24) u64 64) u88 88),Z2764,Z2764⟩,Z3811⟩,⟨⟨(R Z984 u81 81),(R (R Z5705 u62 62) u126 126),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2076,(R (R Z7204 u74 74) u92 92),Z2076,Z2076⟩,⟨Z2970,Z7840,Z2970,Z2970⟩,(R (R Z4866 u62 62) u126 126)⟩,⟨⟨Z1307,(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),Z1307,Z1307⟩,⟨(R u109 Z2323 109),(R (R (R Z7340 u24 24) u75 75) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3151 93) 109),(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u14 Z249 14),Z5454,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1583 93),(R (R Z6474 u24 24) u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2612 113),Z7592,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5606 u62 62) u126 126),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u68 Z1863 68),Z7001,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2805,(R Z7709 u92 92),Z2805,Z2805⟩,Z3885⟩,⟨⟨(R u29 Z1044 29),Z5732,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z2152 44),(R (R (R Z7230 u24 24) u74 74) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3005,Z4888⟩,⟨⟨Z1370,(R (R Z5848 u62 62) u126 126),Z1370,Z1370⟩,⟨(R u45 Z2385 45),(R Z7365 u75 75),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3298,Z5324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5360,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1431,(R (R (R Z6188 u24 24) u74 74) u88 88),Z1431,Z1431⟩,⟨(R u49 Z2492 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3335⟩,⟨⟨Z305,(R (R Z5497 u62 62) u126 126),Z305,Z305⟩,⟨(R Z1734 u33 33),Z6540,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2662,(R (R Z7643 u24 24) u88 88),Z2662,Z2662⟩,Z3645⟩,⟨⟨(R Z906 u17 17),(R (R Z5648 u62 62) u126 126),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1967,(R (R (R Z7107 u24 24) u88 88) u92 92),Z1967,Z1967⟩,⟨Z2867,Z7754,Z2867,Z2867⟩,Z4814⟩,⟨⟨(R Z1144 u88 88),(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z7280 u74 74),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,Z3046,(R (R Z5233 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5388 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1494 93),(R Z6260 u75 75),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2527 49),Z7528,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3427⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z5531,(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6887,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2680,(R (R Z7664 u24 24) u88 88),Z2680,Z2680⟩,Z3759⟩,⟨⟨Z941,Z5676,Z941,Z941⟩,⟨Z2047,(R (R Z7174 u74 74) u75 75),Z2047,Z2047⟩,⟨(R u113 Z2921 113),(R Z7795 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4842⟩,⟨⟨(R Z1199 u88 88),Z5798,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z7322 u75 75),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3079,Z5265⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R (R Z5429 u62 62) u126 126),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1553,Z6416,Z1553,Z1553⟩,⟨(R u49 Z2576 49),(R (R Z7573 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3495⟩,⟨⟨(R u14 Z476 14),(R (R Z5575 u62 62) u126 126),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u44 Z1826 44),(R (R Z6974 u24 24) u88 88),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2776,(R Z7692 u92 92),Z2776,Z2776⟩,Z3830⟩,⟨⟨Z989,Z5710,Z989,Z989⟩,⟨(R Z2081 u103 103),(R Z7210 u74 74),(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z2982,(R (R Z4874 u62 62) u126 126)⟩,⟨⟨Z1327,(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),Z1327,Z1327⟩,⟨(R u109 Z2328 109),(R (R Z7344 u75 75) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3235 u64 64),Z5297⟩⟩,⟨⟨⟨(R u14 Z261 14),Z5463,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1593 93),(R (R Z6484 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2616 113),Z7599,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3591⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5614,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u109 Z1905 109),(R Z7026 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2818,(R Z7721 u92 92),Z2818,Z2818⟩,Z4787⟩,⟨⟨(R u93 Z1082 93),Z5740,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R Z7238 u74 74) u92 92),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,Z3026,Z4898⟩,⟨⟨Z1401,(R (R Z5858 u62 62) u126 126),Z1401,Z1401⟩,⟨(R u45 Z2398 45),(R Z7383 u75 75),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3311 u126 126),(R (R Z5332 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5342,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z6036 u74 74),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2421 109),(R Z7490 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3316 u126 126)⟩,⟨⟨Z270,Z5478,Z270,Z270⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6496 u92 92),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2647,(R Z7611 u64 64),Z2647,Z2647⟩,Z3617⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5623 u62 62) u126 126),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1936,(R Z7060 u75 75),Z1936,Z1936⟩,⟨(R Z2834 u103 103),Z7735,(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R (R Z4797 u62 62) u126 126)⟩,⟨⟨Z1114,(R (R Z5752 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u44 Z2192 44),(R (R (R Z7247 u64 64) u74 74) u92 92),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3032,Z5194⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5369,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6212 u74 74),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2507 113),(R Z7512 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3382⟩,⟨⟨Z329,Z5507,Z329,Z329⟩,⟨Z1750,Z6578,Z1750,Z1750⟩,⟨Z2669,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2669,Z2669⟩,Z3690⟩,⟨⟨Z922,Z5656,Z922,Z922⟩,⟨Z1973,(R Z7118 u92 92),Z1973,Z1973⟩,⟨Z2877,(R Z7768 u64 64),Z2877,Z2877⟩,(R (R Z4824 u62 62) u126 126)⟩,⟨⟨Z1164,Z5775,Z1164,Z1164⟩,⟨(R u44 Z2247 44),(R (R (R Z7308 u24 24) u75 75) u88 88),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3051,Z5247⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5400,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1500,(R (R Z6354 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u113 Z2549 113),Z7536,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3454⟩,⟨⟨(R u80 Z381 80),(R (R Z5557 u62 62) u126 126),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1800,(R Z6923 u75 75),Z1800,Z1800⟩,⟨(R u113 Z2719 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3773⟩,⟨⟨Z967,(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),Z967,Z967⟩,⟨(R Z2053 u39 39),(R (R Z7179 u74 74) u75 75),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u113 Z2939 113),Z7806,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4851 u39 39) u103 103)⟩,⟨⟨(R u93 Z1281 93),Z5811,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2316 109),(R (R (R (R Z7332 u24 24) u75 75) u88 88) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3101 u92 92) u108 108),(R (R Z5275 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5436,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1565 29),(R (R Z6456 u24 24) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2589 49),(R Z7579 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3505⟩,⟨⟨Z529,Z5591,Z529,Z529⟩,⟨Z1845,(R Z6982 u92 92),Z1845,Z1845⟩,⟨(R Z2784 u126 126),(R Z7697 u92 92),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3861⟩,⟨⟨(R (R Z1010 u4 4) u24 24),(R (R Z5723 u62 62) u126 126),(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨(R u109 Z2121 109),(R Z7219 u74 74),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2993 u126 126),(R (R Z4879 u39 39) u103 103)⟩,⟨⟨(R (R Z1356 u74 74) u92 92),(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7351 u75 75) u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3259,Z5311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5349,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1415,(R Z6100 u64 64),Z1415,Z1415⟩,⟨(R (R Z2459 u16 16) u64 64),Z7498,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3321⟩,⟨⟨Z292,(R (R Z5484 u39 39) u103 103),Z292,Z292⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6512 u92 92),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2651,(R (R (R Z7634 u24 24) u88 88) u92 92),Z2651,Z2651⟩,Z3632⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5628 u39 39) u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1951,Z7085,Z1951,Z1951⟩,⟨(R Z2839 u103 103),(R Z7740 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4801⟩,⟨⟨Z1127,Z5757,Z1127,Z1127⟩,⟨Z2209,(R Z7259 u74 74),Z2209,Z2209⟩,Z3037,(R (R Z5200 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5379,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1487 93),(R Z6240 u75 75),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2515 113),(R Z7519 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3397⟩,⟨⟨(R Z348 u103 103),Z5522,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1756,Z6624,Z1756,Z1756⟩,⟨Z2673,(R (R Z7656 u24 24) u88 88),Z2673,Z2673⟩,Z3729⟩,⟨⟨Z927,(R (R Z5661 u62 62) u126 126),Z927,Z927⟩,⟨Z2030,Z7134,Z2030,Z2030⟩,⟨Z2887,Z7773,Z2887,Z2887⟩,(R (R Z4830 u39 39) u103 103)⟩,⟨⟨Z1186,(R (R Z5786 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u44 Z2254 44),(R Z7314 u75 75),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u44 Z3060 44),Z5254⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z5405,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R u29 Z1505 29),Z6366,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2553 113),Z7554,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3462⟩,⟨⟨(R u80 Z394 80),(R (R Z5563 u39 39) u103 103),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6948 u92 92),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2750,(R (R Z7680 u24 24) u88 88),Z2750,Z2750⟩,Z3797⟩,⟨⟨Z979,(R (R Z5691 u62 62) u126 126),Z979,Z979⟩,⟨Z2070,(R (R Z7185 u74 74) u75 75),Z2070,Z2070⟩,⟨Z2961,(R Z7816 u64 64),Z2961,Z2961⟩,(R (R Z4860 u39 39) u103 103)⟩,⟨⟨(R u93 Z1293 93),(R (R Z5816 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z7337 u24 24) u75 75) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z5286 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5450,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1569 29),(R (R Z6464 u24 24) u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2603 113),(R Z7585 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3536⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5598,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u68 Z1854 68),Z6992,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2789,(R (R Z7704 u64 64) u92 92),Z2789,Z2789⟩,Z3880⟩,⟨⟨(R u68 Z1025 68),(R (R Z5729 u39 39) u103 103),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z2136,(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),Z2136,Z2136⟩,(R Z2997 u126 126),Z4885⟩,⟨⟨Z1360,(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),Z1360,Z1360⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7360 u75 75),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3295,Z5316⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5356,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1422,(R Z6126 u92 92),Z1422,Z1422⟩,⟨(R u80 Z2481 80),(R (R Z7503 u24 24) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3326⟩,⟨⟨(R Z299 u78 78),Z5491,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1723,(R Z6528 u92 92),Z1723,Z1723⟩,⟨Z2659,(R (R (R Z7640 u24 24) u88 88) u92 92),Z2659,Z2659⟩,Z3641⟩,⟨⟨Z895,Z5635,Z895,Z895⟩,⟨Z1963,Z7093,Z1963,Z1963⟩,⟨Z2846,Z7745,Z2846,Z2846⟩,Z4810⟩,⟨⟨Z1140,(R (R Z5763 u39 39) u103 103),Z1140,Z1140⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z7267 u74 74),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,Z3043,Z5207⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5383,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1491 93),(R (R Z6250 u75 75) u92 92),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2524 49),Z7525,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3417⟩,⟨⟨Z353,Z5528,Z353,Z353⟩,⟨(R Z1762 u97 97),Z6664,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2677,(R (R Z7661 u24 24) u88 88),Z2677,Z2677⟩,Z3735⟩,⟨⟨(R Z933 u81 81),Z5669,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z2044,(R Z7151 u64 64),Z2044,Z2044⟩,⟨(R Z2891 u88 88),Z7785,(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z4839⟩,⟨⟨(R Z1196 u88 88),(R (R Z5793 u39 39) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z7319 u64 64) u75 75),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,Z3067,Z5259⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z5416,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u93 Z1528 93),(R (R Z6402 u24 24) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2557 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3488⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z5569,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u44 Z1820 44),Z6961,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2770,(R (R (R Z7686 u24 24) u64 64) u88 88),Z2770,Z2770⟩,Z3818⟩,⟨⟨(R Z985 u81 81),Z5706,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z2078 u103 103),(R Z7205 u74 74),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2972 u62 62),(R Z7841 u64 64),(R Z2972 u62 62),(R Z2972 u62 62)⟩,(R (R Z4868 u39 39) u103 103)⟩,⟨⟨Z1321,(R (R Z5822 u39 39) u103 103),Z1321,Z1321⟩,⟨(R u109 Z2324 109),(R (R (R Z7341 u24 24) u75 75) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3211,(R (R Z5291 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u14 Z255 14),Z5455,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1590 93),(R (R Z6476 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2613 113),Z7594,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3581⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5608,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1865 u108 108),Z7003,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2812 u39 39),(R Z7710 u92 92),(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3886⟩,⟨⟨(R u93 Z1070 93),Z5735,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2170,(R (R (R Z7232 u24 24) u74 74) u88 88),Z2170,Z2170⟩,Z3006,Z4891⟩,⟨⟨Z1376,(R (R Z5850 u62 62) u126 126),Z1376,Z1376⟩,⟨(R u45 Z2386 45),(R Z7367 u75 75),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3299,(R (R Z5325 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5361 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1437 u12 12),(R (R Z6190 u74 74) u92 92),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2495 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3337⟩,⟨⟨Z308,Z5498,Z308,Z308⟩,⟨(R Z1735 u33 33),Z6546,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2665,(R (R Z7644 u24 24) u88 88),Z2665,Z2665⟩,Z3647⟩,⟨⟨(R Z907 u17 17),(R (R Z5650 u62 62) u126 126),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1968,(R (R Z7108 u24 24) u88 88),Z1968,Z1968⟩,⟨Z2868,(R Z7758 u64 64),Z2868,Z2868⟩,Z4817⟩,⟨⟨(R Z1145 u88 88),(R (R Z5767 u39 39) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2241 u75 75),(R (R Z7282 u64 64) u74 74),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3047,Z5238⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5393 u39 39) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u93 Z1495 93),(R Z6272 u75 75),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2528 49),Z7529,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3428⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5534 u39 39) u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R (R Z6905 u24 24) u74 74) u88 88),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2682 49),(R (R Z7665 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3761⟩,⟨⟨Z953,(R (R Z5678 u62 62) u126 126),Z953,Z953⟩,⟨Z2048,(R (R Z7175 u74 74) u75 75),Z2048,Z2048⟩,⟨(R u113 Z2927 113),(R Z7796 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4843⟩,⟨⟨Z1200,Z5799,Z1200,Z1200⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7323 u75 75),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3080,(R (R Z5266 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z5432,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u29 Z1554 29),Z6444,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2578 49),(R (R Z7575 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3496⟩,⟨⟨(R u14 Z477 14),Z5585,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u44 Z1829 44),(R (R Z6976 u24 24) u88 88),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2779,(R Z7693 u92 92),Z2779,Z2779⟩,Z3843⟩,⟨⟨Z991,Z5714,Z991,Z991⟩,⟨Z2083,(R Z7213 u74 74),Z2083,Z2083⟩,Z2986,Z4875⟩,⟨⟨Z1330,(R (R Z5827 u39 39) u103 103),Z1330,Z1330⟩,⟨(R u45 Z2330 45),(R (R Z7345 u75 75) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3242,(R (R Z5301 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u14 Z262 14),(R (R Z5471 u62 62) u126 126),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1594 93),(R (R Z6486 u24 24) u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2617 113),Z7602,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3613⟩,⟨⟨(R u80 Z758 80),(R (R Z5615 u62 62) u126 126),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u109 Z1906 109),(R Z7039 u74 74),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2820,(R (R Z7722 u64 64) u92 92),Z2820,Z2820⟩,Z4790⟩,⟨⟨(R u93 Z1083 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z7239 u74 74) u92 92),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,Z3028,(R (R Z4899 u62 62) u126 126)⟩,⟨⟨Z1404,Z5861,Z1404,Z1404⟩,⟨(R u109 Z2409 109),(R Z7385 u75 75),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3312 u126 126),Z5333⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23702 ok23702)
