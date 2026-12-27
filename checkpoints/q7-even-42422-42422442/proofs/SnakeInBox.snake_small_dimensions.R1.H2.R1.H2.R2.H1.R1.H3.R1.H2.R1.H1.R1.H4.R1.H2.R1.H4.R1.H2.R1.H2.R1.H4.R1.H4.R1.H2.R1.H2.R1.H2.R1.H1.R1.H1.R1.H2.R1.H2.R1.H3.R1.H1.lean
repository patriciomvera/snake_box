import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s40739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358772929) (lf 91268860657676) (lf 57349)) (node (lf 10478020865789331144716) (lf 783715955963707422) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953558581) (lf 92369446043676) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272217) (lf 139654083887216) (lf 15101272217) (lf 15101272217))) (node (node (lf 11208417415) (lf 3227941) (lf 7969732111551181389844) (lf 11208417415)) (node (lf 100617059360903) (lf 12214362166) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058221) (lf 8264925058224903012382) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 1130504671472320532) (lf 1990891) (lf 1990891))) (node (node (lf 9961448974183116652550) (lf 3293521) (lf 14496235600) (lf 9961448974183116652550)) (node (lf 11611234469) (lf 1080950779503951888) (lf 11611234469) (lf 11611234469)) (node (lf 14430052551) (lf 8264925065921484406828) (lf 14430052551) (lf 14430052551)) (node (lf 8855486620552901755048) (lf 891802896575283236) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 84023517546408279848181766) (lf 3219847) (lf 1153022670817132582) (lf 84023517546408279848181766)) (node (lf 31339638579237) (lf 8264898033328603856920) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192721) (lf 8855301945472603127860) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248952559) (lf 1044953871208480856) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 1597575) (lf 3350935) (lf 7969732107153134878732) (lf 1597575)) (node (lf 999886538786652302) (lf 783718705078321192) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288719513) (lf 9371729701549977747484) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321693) (lf 1130504670667014152) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760605869319544422404) (lf 3359023) (lf 8781388851895389683734) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 1080981565829988387) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575599) (lf 8855301933377975222302) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 1130511268676403222) (lf 6778560549) (lf 6778560549))) (node (node (lf 1225023080250851340) (lf 3408225) (lf 17181769832) (lf 1225023080250851340)) (node (lf 61026049810471) (lf 11677319184) (lf 61026049810471) (lf 61026049810471)) (node (lf 57730333745223) (lf 9371810775139363586092) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693613) (lf 1130522264866586662) (lf 7315693613) (lf 7315693613))) (node (node (lf 118209782145159) (lf 94560953065488) (lf 1153052362329145452) (lf 118209782145159)) (node (lf 103916265447589) (lf 95667712540696) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443285653) (lf 139650057355316) (lf 16443285653) (lf 16443285653)) (node (lf 7852564533) (lf 1108016360619688046) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630814725) (lf 3326221) (lf 118756785979406) (lf 4630814725)) (node (lf 88255274414894044227608610) (lf 963864889196724268) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 417835) (lf 8855301932278463594524) (lf 417835) (lf 417835)) (node (lf 2089183) (lf 140754333794312) (lf 2089183) (lf 2089183))) (node (node (lf 1138699) (lf 3506491) (lf 135250937036836) (lf 1138699)) (node (lf 11342749833) (lf 17046986878) (lf 11342749833) (lf 11342749833)) (node (lf 12953575609) (lf 139648580960286) (lf 12953575609) (lf 12953575609)) (node (lf 7047274535) (lf 12349300792) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004465157) (lf 3260777) (lf 9076545771971115532324) (lf 29139004465157)) (node (lf 131403384971407) (lf 1144024264971190288) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147973) (lf 98967723868206) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438291503) (lf 1071957876786708536) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48932092846101) (lf 864774695835664408) (lf 48932092846101) (lf 48932092846101)) (node (lf 34638441930791) (lf 7379562404179991855128) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215052822) (lf 9372026953419035902006) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310323383) (lf 9127460872) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 1153049057485979662) (lf 2617319431)) (node (lf 1368103) (lf 819754099167117364) (lf 1368103) (lf 1368103)) (node (lf 2056347) (lf 139648446742556) (lf 2056347) (lf 2056347)) (node (lf 876645) (lf 1130538755796418572) (lf 876645) (lf 876645))) (node (node (lf 9887652997286160605194) (lf 3162439) (lf 129754720993336) (lf 9887652997286160605194)) (node (lf 11611234443) (lf 711654505045000208) (lf 11611234443) (lf 11611234443)) (node (lf 11953940559313576148996) (lf 105564391079976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 16846258284) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626117) (lf 3375473) (lf 9002893903664964468772) (lf 99516339626117)) (node (lf 131954281660588) (lf 85772107743256) (lf 131954281660588) (lf 131954281660588)) (node (lf 1933508) (lf 117659421818926) (lf 1933508) (lf 1933508)) (node (lf 16040911023) (lf 138001997496390) (lf 16040911023) (lf 16040911023))) (node (node (lf 119309428007049) (lf 819740898585133084) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015777091751) (lf 131951596797976) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 8265105225299742343240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975227967) (lf 8560117987306438590472) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 286727) (lf 141304291655872) (lf 9395896332) (lf 286727)) (node (lf 103914386137229) (lf 864777994370547742) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953558553) (lf 7895981168451274506268) (lf 35737953558553) (lf 35737953558553)) (node (lf 778333) (lf 698136016694919176) (lf 778333) (lf 778333))) (node (node (lf 1122313) (lf 3162407) (lf 91269531746326) (lf 1122313)) (node (lf 8486285992611741450374) (lf 1008911880586788928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564735) (lf 7379508364282998194206) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 1130531059751780372) (lf 1990819) (lf 1990819))) (node (node (lf 10671480971) (lf 3424599) (lf 16375513168) (lf 10671480971)) (node (lf 130303739125901) (lf 900812289282998288) (lf 130303739125901) (lf 130303739125901)) (node (lf 15503909063) (lf 7896017206044386557996) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 1044925283906158628) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421443301511) (lf 3473789) (lf 1153052357631524902) (lf 87421443301511)) (node (lf 64324987412501) (lf 6641602569237720039448) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512451469747699730) (lf 8855337974269622157364) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17248952553) (lf 1130534362850115672) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 1335443) (lf 3482023) (lf 9002749775282748817420) (lf 1335443)) (node (lf 1335331) (lf 963862690173468712) (lf 1335331) (lf 1335331)) (node (lf 101716973658265) (lf 7896017197248293535772) (lf 101716973658265) (lf 101716973658265)) (node (lf 8523620447) (lf 85221278613512) (lf 8523620447) (lf 8523620447))) (node (node (lf 110511187370119) (lf 3277107) (lf 7305658333195195957270) (lf 110511187370119)) (node (lf 10920940896786378424328) (lf 1144031961552699427) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12819292319) (lf 8855337962174994251806) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 1044920335768289302) (lf 15638241445) (lf 15638241445))) (node (node (lf 1543675923) (lf 3514795) (lf 134156391448686) (lf 1543675923)) (node (lf 11142328850567594852390) (lf 12080021520) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729796874309) (lf 8265105209906579554348) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726061) (lf 1071947981182058534) (lf 15906726061) (lf 15906726061))) (node (node (lf 7896026202252887867526) (lf 109955994902544) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702591025317) (lf 7379508360984463310872) (lf 134702591025317) (lf 134702591025317)) (node (lf 134154915709076) (lf 105565330604086) (lf 134154915709076) (lf 134154915709076)) (node (lf 134706416615604) (lf 76974940848136) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 11074084997) (lf 3375377) (lf 134149948997646) (lf 11074084997)) (node (lf 99517413531813) (lf 11544059948) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548459) (lf 8855337961075482624028) (lf 1548459) (lf 1548459)) (node (lf 53332690018385) (lf 16845471756) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9597722763) (lf 3408193) (lf 11140726822) (lf 9597722763)) (node (lf 128104447385737) (lf 711652306021711888) (lf 128104447385737) (lf 128104447385737)) (node (lf 17248559289) (lf 8264925063722461151272) (lf 17248559289) (lf 17248559289)) (node (lf 7986798663) (lf 16845930564) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321931657363) (lf 3195245) (lf 7969822192339821985828) (lf 86321931657363)) (node (lf 12953444525) (lf 1144046255204073488) (lf 12953444525) (lf 12953444525)) (node (lf 128106595147913) (lf 100067235512366) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503584177088541540398) (lf 140754334187576) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10330573028832560988180) (lf 1080947480969109528) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 30239992635415) (lf 105563317338136) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881943) (lf 8855337980866691924032) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144050111280234678) (lf 130851011411976) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4764852231) (lf 3391773) (lf 90169885884436) (lf 4764852231)) (node (lf 30239321546759) (lf 1008905279020490804) (lf 30239321546759) (lf 30239321546759)) (node (lf 4362575917) (lf 8264898036627138740254) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 1130512367651176462) (lf 942183) (lf 942183))) (node (node (lf 11610988683) (lf 3293511) (lf 17181376568) (lf 11610988683)) (node (lf 8633859947400709554314) (lf 819740897712504848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15369576645) (lf 9371846801737359360040) (lf 15369576645) (lf 15369576645)) (node (lf 62129453998121) (lf 16846323828) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 6641530511650192507012) (lf 3178869) (lf 8560181053094384680996) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 6641539518842936737816) (lf 3691421747) (lf 3691421747)) (node (lf 15839297676) (lf 9371954891426951331886) (lf 15839297676) (lf 15839297676)) (node (lf 62129856946281) (lf 1130531063107223622) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7969822186296669536392) (lf 963856087936163868) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135802102669479) (lf 6420178592157042720796) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106505241) (lf 123158724870216) (lf 48934106505241) (lf 48934106505241)) (node (lf 14093884494345342271550) (lf 7969876220142187741192) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 130851279847436) (lf 1106053)) (node (lf 846763051944411276) (lf 963859941058854942) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 31339638497305) (lf 6641611578635998052380) (lf 31339638497305) (lf 31339638497305)) (node (lf 12765570287955020955674) (lf 1130485978969063432) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 13745036271621) (lf 3309863) (lf 118757322850326) (lf 13745036271621)) (node (lf 31338833174565) (lf 12886237248) (lf 31338833174565) (lf 31338833174565)) (node (lf 8523358271) (lf 98966650126366) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 1130538756333289492) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745222791) (lf 3277145) (lf 129756868477016) (lf 11745222791)) (node (lf 12684992653) (lf 810742494416699408) (lf 12684992653) (lf 12684992653)) (node (lf 1646665) (lf 7084369473998944649260) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 1130537657895387172) (lf 15906726059) (lf 15906726059))) (node (node (lf 118207768879239) (lf 3383707) (lf 1153052358839484472) (lf 118207768879239)) (node (lf 64325524299813) (lf 8264916047727113371672) (lf 64325524299813) (lf 64325524299813)) (node (lf 16309215443) (lf 8855401024664405458996) (lf 16309215443) (lf 16309215443)) (node (lf 7852679219) (lf 1108013062084804712) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 82472901722126) (lf 1409359877)) (node (lf 417827) (lf 11274838056) (lf 417827) (lf 417827)) (node (lf 833265998702641304) (lf 9371756723147742019612) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8523603999) (lf 1044920334828765192) (lf 8523603999) (lf 8523603999))) (node (node (lf 110512261111941) (lf 3424567) (lf 107763145932836) (lf 110512261111941)) (node (lf 128104447402149) (lf 15033172003) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114325151) (lf 8855401012569777553438) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 1130537656955863062) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161191059) (lf 3228003) (lf 17181868148) (lf 14161191059)) (node (lf 11745452199) (lf 12214255632) (lf 11745452199) (lf 11745452199)) (node (lf 57729259970569) (lf 8855446056262632734764) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 140754334040102) (lf 15906676909) (lf 15906676909))) (node (node (lf 13745439023113) (lf 548880) (lf 13745439023113) (lf 13745439023113)) (node (lf 6936804533563976614036) (lf 98966247473176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587159) (lf 8265105215404137693238) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975162455) (lf 82472499068936) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 13221601413) (lf 3522833) (lf 6789140487533087719438) (lf 13221601413)) (node (lf 125906229502117) (lf 819750800632234030) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564843) (lf 8855401011470265925660) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348688) (lf 1130504670935449612) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1155085) (lf 3522881) (lf 134151559610406) (lf 1155085)) (node (lf 8560118005452542083208) (lf 810731499300257808) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 614467) (lf 8264952085320225423400) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1269840) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537312403) (lf 3342701) (lf 9002839860469435924516) (lf 10537312403)) (node (lf 16174817455) (lf 6346382606463792283672) (lf 16174817455) (lf 16174817455)) (node (lf 128107668906121) (lf 8855301942174068244526) (lf 128107668906121) (lf 128107668906121)) (node (lf 17114734831) (lf 972885282054144068) (lf 17114734831) (lf 17114734831))) (node (node (lf 101715094462613) (lf 1144003925751349272) (lf 101715094462613) (lf 101715094462613)) (node (lf 65424633159703) (lf 109961363914776) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 8855401031261475225664) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089211) (lf 6125057697579801018376) (lf 2089211) (lf 2089211)))) (node (node (node (lf 79187223900077411688054791) (lf 3359007) (lf 129752305074196) (lf 79187223900077411688054791)) (node (lf 56628003266567) (lf 864791188510081078) (lf 56628003266567) (lf 56628003266567)) (node (lf 4094074909) (lf 6641602572536254922782) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 1044920335231418382) (lf 1925349) (lf 1925349))) (node (node (lf 11611119757) (lf 3539273) (lf 127556503011396) (lf 11611119757)) (node (lf 33538124849165) (lf 10469212176) (lf 33538124849165) (lf 33538124849165)) (node (lf 1876165) (lf 9371909852132142661672) (lf 1876165) (lf 1876165)) (node (lf 13282128667113555558440) (lf 2097179) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47830836387863) (lf 3309941) (lf 8781623046772594769956) (lf 47830836387863)) (node (lf 92487031301390908245950482) (lf 8264852997332330070040) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15973728454) (lf 7896026217641687826484) (lf 15973728454) (lf 15973728454)) (node (lf 1657386792662171728) (lf 1130538759688732742) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 253979) (lf 10469269532) (lf 253979) (lf 253979)) (node (lf 135801968320663) (lf 7895918118056491204636) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549291054346862616) (lf 139651399532616) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 140204310388927) (lf 1153049057083326472) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 6125057699778824273932) (lf 1597573)) (node (lf 10551960982613777399830) (lf 10603749406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115288719541) (lf 7895990175650529263644) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 1130493675550572552) (lf 2056403) (lf 2056403))) (node (node (lf 40134926082057) (lf 3326251) (lf 6789140491931134230550) (lf 40134926082057)) (node (lf 57728185999399) (lf 13423108168) (lf 57728185999399) (lf 57728185999399)) (node (lf 4228243487) (lf 9371765731446508404766) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 738675561106538518) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898509) (lf 3490139) (lf 17181638744) (lf 44531361898509)) (node (lf 130303739076749) (lf 1144008871808172048) (lf 130303739076749) (lf 130303739076749)) (node (lf 40136939708425) (lf 7896071249239915102252) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194667) (lf 1130504672680280102) (lf 7584194667) (lf 7584194667))) (node (node (lf 118209782145171) (lf 3506559) (lf 972885277557784644) (lf 118209782145171)) (node (lf 101716973740181) (lf 7084333434206809341976) (lf 101716973740181) (lf 101716973740181)) (node (lf 14161584277) (lf 123157382692916) (lf 14161584277) (lf 14161584277)) (node (lf 16577880243) (lf 1130537662727225452) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 101164599672846) (lf 2483134469)) (node (lf 1466531) (lf 819749701120606252) (lf 1466531) (lf 1466531)) (node (lf 499763) (lf 100066027552796) (lf 499763) (lf 499763)) (node (lf 15101321375) (lf 1098963530357309448) (lf 15101321375) (lf 15101321375))) (node (node (lf 900812293645844612) (lf 3359035) (lf 127554355527716) (lf 900812293645844612)) (node (lf 101716168335497) (lf 1144037463741677664) (lf 101716168335497) (lf 101716168335497)) (node (lf 1441187619047702584) (lf 123155906297886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 16845668388) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 3424615) (lf 7305658340891777351716) (lf 1220629)) (node (lf 11745419407) (lf 12885426192) (lf 11745419407) (lf 11745419407)) (node (lf 57730333745161) (lf 9372026947921477763116) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856929839) (lf 1130522266074546232) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 48929945346057) (lf 711652308504789016) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857884217955877012) (lf 7896026202248525037592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003799) (lf 8855446061760190873654) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421719) (lf 91268592222216) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 7231862348606289805445) (lf 3162391) (lf 9002749776382260445198) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 1008901984982138926) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1466523) (lf 123155772080156) (lf 1466523) (lf 1466523)) (node (lf 15101313240) (lf 1044920335097200652) (lf 15101313240) (lf 15101313240))) (node (node (lf 24740152582149) (lf 3227973) (lf 108863999754296) (lf 24740152582149)) (node (lf 3154468875) (lf 963853888912556048) (lf 3154468875) (lf 3154468875)) (node (lf 1728707) (lf 100066832859176) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 16846094424) (lf 16577847527) (lf 16577847527))) (node (node (lf 10537345173) (lf 3260783) (lf 7969876235535350530084) (lf 10537345173)) (node (lf 16174817449) (lf 7084252369413516525592) (lf 16174817449) (lf 16174817449)) (node (lf 1044953874296258696) (lf 109962840309806) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 140203773485231) (lf 1130533261996294212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119309428007063) (lf 756694358065217564) (lf 119309428007063) (lf 119309428007063)) (node (lf 93696104730988573316399126) (lf 117657945423896) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 9371954901322555981888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 208914994790460) (lf 6789149491433807593480) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 6125057704176870785044) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 1008906378532118582) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 499741) (lf 8264916051025648255006) (lf 499741) (lf 499741)) (node (lf 1925351) (lf 10403086356) (lf 1925351) (lf 1925351))) (node (node (lf 17043571204103) (lf 3342667) (lf 118760544075846) (lf 17043571204103)) (node (lf 11068532865973856059428) (lf 819741997224149008) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12027664485213765386246) (lf 131952670539816) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132506789388489) (lf 1130494776941264932) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 47830836371463) (lf 3252619) (lf 9076861023945032040484) (lf 47830836371463)) (node (lf 12282388627) (lf 6346436649659320827928) (lf 12282388627) (lf 12282388627)) (node (lf 130856783495310) (lf 9371765743541136310324) (lf 130856783495310) (lf 130856783495310)) (node (lf 141303419363565) (lf 138004547862608) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1302683) (lf 1144003926019784732) (lf 1302683) (lf 1302683)) (node (lf 9076626847213796245654) (lf 9371657643955939688476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 139652339056726) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445881521099197104318) (lf 7231790286609372577804) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 90117) (lf 141303419248833) (lf 101164465455116) (lf 90117)) (node (lf 10478164998020038606868) (lf 810737553727979550) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 31339772813353) (lf 6420241642551826022428) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564270233) (lf 137997836312584) (lf 14564270233) (lf 14564270233))) (node (node (lf 13355901063) (lf 3260709) (lf 8560027921910960783380) (lf 13355901063)) (node (lf 127005875364007) (lf 1144014371850010678) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685058205) (lf 95668115193886) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 1130512368053829652) (lf 1925315) (lf 1925315))) (node (node (lf 9961448981879765196806) (lf 3277139) (lf 15570108496) (lf 9961448981879765196806)) (node (lf 11611234445) (lf 10603446288) (lf 11611234445) (lf 11611234445)) (node (lf 15503794375) (lf 95669054717996) (lf 15503794375) (lf 15503794375)) (node (lf 1049465172316979368) (lf 1130512369127571492) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87421443301523) (lf 3375485) (lf 1044926379995037734) (lf 87421443301523)) (node (lf 31339638579221) (lf 8855193843688383250456) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513271053890756680) (lf 105565196386356) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419347177) (lf 1130531064315183192) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1204363) (lf 3375365) (lf 8560027917512914272268) (lf 1204363)) (node (lf 999903581552459926) (lf 819747502097350696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 101717107875993) (lf 6715425576528734748700) (lf 101717107875993) (lf 101717107875993)) (node (lf 761885) (lf 1130511267736879112) (lf 761885) (lf 761885))) (node (node (lf 79791760605869320014209030) (lf 3408175) (lf 9002749780780306956310) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 1080981571400237142) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953575583) (lf 105563719991326) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 1130512368188047382) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225023080250851336) (lf 3440993) (lf 134156257230956) (lf 1225023080250851336)) (node (lf 61027123585063) (lf 864790088797028368) (lf 61027123585063) (lf 61027123585063)) (node (lf 48933166964745) (lf 7896107278036934131756) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429734148749317144620) (lf 1044926383417786406) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 6715326495144419672198) (lf 107213926793232) (lf 1153056760509939822) (lf 6715326495144419672198)) (node (lf 103916265447573) (lf 9371729699350954491928) (lf 103916265447573) (lf 103916265447573)) (node (lf 134154915823812) (lf 7379562420672666271798) (lf 134154915823812) (lf 134154915823812)) (node (lf 1675403390463279156) (lf 1130538762373087342) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 78582687194285503361908741) (lf 3162383) (lf 127552879132686) (lf 78582687194285503361908741)) (node (lf 88255274378863047984037892) (lf 1008900885470511148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11584834534455200006170) (lf 105563585773596) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826975) (lf 698136016963354636) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 3522875) (lf 17181212708) (lf 1006739467)) (node (lf 15637749925) (lf 17046683715) (lf 15637749925) (lf 15637749925)) (node (lf 17248559295) (lf 7895981175048344272936) (lf 17248559295) (lf 17248559295)) (node (lf 7986864231) (lf 16845832248) (lf 7986864231) (lf 7986864231))) (node (node (lf 83417800140907063963435012) (lf 3309929) (lf 1153012775078117412) (lf 83417800140907063963435012)) (node (lf 131403384938639) (lf 14362001424) (lf 131403384938639) (lf 131403384938639)) (node (lf 110514274869385) (lf 7084369475098456277038) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584177088541573222) (lf 1130534360702631992) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 48932092846089) (lf 900803493190197272) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772698647) (lf 7896071238244798824472) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 139650191573046) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310192311) (lf 118756383326216) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4764803079) (lf 3424537) (lf 1153051256509267982) (lf 4764803079)) (node (lf 30239724216359) (lf 900818892459933748) (lf 30239724216359) (lf 30239724216359)) (node (lf 9224227824150015983770) (lf 6346436652957855711262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942181) (lf 10403037198) (lf 942181) (lf 942181))) (node (node (lf 9887652997286160605188) (lf 3211591) (lf 130854232637496) (lf 9887652997286160605188)) (node (lf 15772000427) (lf 774704900767711248) (lf 15772000427) (lf 15772000427)) (node (lf 11953940559313576148996) (lf 8265042157312772997160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 15973179502) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537312389) (lf 3408241) (lf 9076680879959936892964) (lf 10537312389)) (node (lf 131954281660584) (lf 9371648634557661675544) (lf 131954281660584) (lf 131954281660584)) (node (lf 1605772) (lf 9371909855430677545006) (lf 1605772) (lf 1605772)) (node (lf 17114718383) (lf 972886381565771846) (lf 17114718383) (lf 17114718383))) (node (node (lf 828746454143238280) (lf 864780749122306076) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015777091735) (lf 9372026936926361485336) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 8855401035659521736776) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640382) (lf 1153022668803866632) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 548871) (lf 1157564758318907584) (lf 118756651761676) (lf 548871)) (node (lf 86321998758028) (lf 900809546275553310) (lf 86321998758028) (lf 86321998758028)) (node (lf 31339772715033) (lf 8264916049926136627228) (lf 31339772715033) (lf 31339772715033)) (node (lf 761939) (lf 1130481580922486792) (lf 761939) (lf 761939))) (node (node (lf 13745036271623) (lf 3211559) (lf 101165136543766) (lf 13745036271623)) (node (lf 8486322021408760414342) (lf 1008911876090257472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592311) (lf 7896017198347805163550) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 1130533258775068692) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745222795) (lf 3490135) (lf 16509747280) (lf 11745222795)) (node (lf 12684992677) (lf 1008898681950502928) (lf 12684992677) (lf 12684992677)) (node (lf 14430036103) (lf 8855247897879028072492) (lf 14430036103) (lf 14430036103)) (node (lf 7315742763) (lf 1130533259848810532) (lf 7315742763) (lf 7315742763))) (node (node (lf 100615985504407) (lf 3506557) (lf 1044936275599687736) (lf 100615985504407)) (node (lf 31339638464533) (lf 7084324427007554584600) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761491) (lf 109963242962996) (lf 1761491) (lf 1761491)) (node (lf 1153054011731837160) (lf 1130537661385048152) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 9076536751577721241612) (lf 7158066364012550996100)) (node (lf 303139) (lf 1008898681950724136) (lf 303139) (lf 303139)) (node (lf 106115288604825) (lf 8264952078723155656732) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510338079) (lf 137997836746760) (lf 6510338079) (lf 6510338079))) (node (node (lf 110512261111943) (lf 3391797) (lf 1153022669743390742) (lf 110512261111943)) (node (lf 11342766245) (lf 1144031964036055126) (lf 11342766245) (lf 11342766245)) (node (lf 17114325175) (lf 109961766567966) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 1130531059885998102) (lf 16443613413) (lf 16443613413))) (node (node (lf 82814444134824463330082835) (lf 3539297) (lf 135255903092846) (lf 82814444134824463330082835)) (node (lf 11142328842320922066958) (lf 1144013269854748688) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535120437257) (lf 8855401020266358947884) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177957) (lf 1130534359494672422) (lf 16175177957) (lf 16175177957))) (node (node (lf 7896026205551489900678) (lf 117660831105040) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 134702591025301) (lf 7896017195049270280216) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 9371810780636921724982) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 78074452492296) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3408145) (lf 135249460641806) (lf 13221568645)) (node (lf 99517145063557) (lf 13087637548) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548443) (lf 109961632350236) (lf 1548443) (lf 1548443)) (node (lf 12986944728738600517712) (lf 738675560435449868) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476770955) (lf 3440961) (lf 118758396592166) (lf 11476770955)) (node (lf 12416524425) (lf 756688302966505488) (lf 12416524425) (lf 12416524425)) (node (lf 1153027620231151800) (lf 95668786282536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 13288128539) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516071190675) (lf 3244397) (lf 8560118002699601379364) (lf 99516071190675)) (node (lf 16174669997) (lf 17046683664) (lf 16174669997) (lf 16174669997)) (node (lf 128107668906181) (lf 9371765740242601426990) (lf 128107668906181) (lf 128107668906181)) (node (lf 140203907735787) (lf 891820488761327684) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330573028832560988168) (lf 10200834072) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 65424633258023) (lf 9371810764144247308312) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 109964048269376) (lf 135804250415303) (lf 135804250415303)) (node (lf 1112522164304265398) (lf 134149546344456) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617434119) (lf 3473693) (lf 101165002326036) (lf 2617434119)) (node (lf 56628540153895) (lf 12080930868) (lf 56628540153895) (lf 56628540153895)) (node (lf 4362575901) (lf 8855193846986918133790) (lf 4362575901) (lf 4362575901)) (node (lf 843843) (lf 85221681266702) (lf 843843) (lf 843843))) (node (node (lf 95118293049477) (lf 3342663) (lf 108864805060676) (lf 95118293049477)) (node (lf 1417261) (lf 864776894657298448) (lf 1417261) (lf 1417261)) (node (lf 13490495621) (lf 8265105207707556298792) (lf 13490495621) (lf 13490495621)) (node (lf 13282160193960349040712) (lf 16509747227) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1237015) (lf 3195253) (lf 8707755005684329529380) (lf 1237015)) (node (lf 3557187603) (lf 7084261376612771282968) (lf 3557187603) (lf 3557187603)) (node (lf 16040845511) (lf 131953073193006) (lf 16040845511) (lf 16040845511)) (node (lf 62129856946257) (lf 1130533262130511942) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 972878684850667656) (lf 1008892084880695324) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135802102669463) (lf 6641539521041959993372) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287234073) (lf 9371954905720602493000) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358953199) (lf 891787498379329544) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 134149814779916) (lf 1138821)) (node (lf 1302559) (lf 963857187447791646) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 6715398554930970476572) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827027) (lf 10402988040) (lf 1827027) (lf 1827027))) (node (node (lf 22541666230281) (lf 3326247) (lf 135249997512726) (lf 22541666230281)) (node (lf 22542605918217) (lf 12885450816) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228309039) (lf 9371756724247253647390) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 10066550806) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745353871) (lf 3342681) (lf 130856380121176) (lf 11745353871)) (node (lf 15906349229) (lf 819749693805658128) (lf 15906349229) (lf 15906349229)) (node (lf 44535120453701) (lf 7896026213243641315372) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 1130538757407031332) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782161559) (lf 3408255) (lf 1153056756886061112) (lf 118209782161559)) (node (lf 64324987297813) (lf 8855211858086892765208) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 117659824472116) (lf 14430134419) (lf 14430134419)) (node (lf 7986896947) (lf 1130538761970434152) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 6051207674188580175886) (lf 2483101701)) (node (lf 1351843) (lf 1144006675268616232) (lf 1351843) (lf 1351843)) (node (lf 864792845495894168) (lf 7084369465202851627036) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101321431) (lf 1130531058946473992) (lf 15101321431) (lf 15101321431))) (node (node (lf 110512261243017) (lf 3178809) (lf 108862657576996) (lf 110512261243017)) (node (lf 12416524455) (lf 15033720928) (lf 12416524455) (lf 12416524455)) (node (lf 1581121) (lf 117658348077086) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 1130538756467507222) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013723795) (lf 3260771) (lf 17181884534) (lf 12013723795)) (node (lf 11745452175) (lf 1144014369366392848) (lf 11745452175) (lf 11745452175)) (node (lf 57730333810761) (lf 123156845821996) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080994218402152620) (lf 1130511270958104632) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 31337759301653) (lf 1597456) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002857885867424759972) (lf 9371756720948718764056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 8855401025763917086774) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 6124994647185017716744) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074183301) (lf 3490067) (lf 7231862345302922264590) (lf 11074183301)) (node (lf 125905692565637) (lf 864786796906020910) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564827) (lf 117658213859356) (lf 1564827) (lf 1564827)) (node (lf 1585320401457315920) (lf 1130512367516958732) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 15944059559947) (lf 3547567) (lf 135251071254566) (lf 15944059559947)) (node (lf 1400875) (lf 819738698689216528) (lf 1400875) (lf 1400875)) (node (lf 680003) (lf 98967321215016) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 2056272) (lf 16577798375) (lf 16577798375))) (node (node (lf 12147925139) (lf 3162479) (lf 9076626836764408348708) (lf 12147925139)) (node (lf 12953428137) (lf 6420169582758764707864) (lf 12953428137) (lf 12953428137)) (node (lf 1044953874296258756) (lf 105564793733166) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 140203907735727) (lf 1130522266879852612) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 119307280507029) (lf 734173611149213724) (lf 119307280507029) (lf 119307280507029)) (node (lf 93694038668630720082395158) (lf 9371846792941266337816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 117660629778496) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056435) (lf 6789140484234552836104) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 134150351650836) (lf 9597689991)) (node (lf 88858040197222780681601030) (lf 900819991971561526) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 499765) (lf 7084324430306089467934) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 1130538755930636302) (lf 1990885) (lf 1990885))) (node (node (lf 774704907278172292) (lf 3162443) (lf 135253084520516) (lf 774704907278172292)) (node (lf 59927477723173) (lf 1144000075715018768) (lf 59927477723173) (lf 59927477723173)) (node (lf 1613957) (lf 8855446054063609479208) (lf 1613957) (lf 1613957)) (node (lf 13282160193960348811304) (lf 2097307) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 47832447000599) (lf 3342709) (lf 9076770951952484466724) (lf 47832447000599)) (node (lf 12282405043) (lf 8855148807692109463576) (lf 12282405043) (lf 12282405043)) (node (lf 14899789966) (lf 8264961099116549947444) (lf 14899789966) (lf 14899789966)) (node (lf 1657386792662138960) (lf 138003205521488) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 221203) (lf 10940022812) (lf 221203) (lf 221203)) (node (lf 7010591510958326464662) (lf 8264852999531353325596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272279) (lf 123159664394326) (lf 15101272279) (lf 15101272279)) (node (lf 9445881521099734106334) (lf 78074720927756) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 6789140486433576091660) (lf 1138823)) (node (lf 10551960982613777399822) (lf 1144003926154002462) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 101717107974313) (lf 8264925057125391384604) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728667) (lf 747682759421771784) (lf 1728667) (lf 1728667))) (node (node (lf 79790579942186610048679940) (lf 3375405) (lf 7231862349700968775702) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 13422362691) (lf 57727112241161) (lf 57727112241161)) (node (lf 8523341871) (lf 7379562407478526738462) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 1130493676490096662) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898505) (lf 3539291) (lf 130857453863016) (lf 44531361898505)) (node (lf 8707709974640019669132) (lf 819750793317302288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852103) (lf 8265006130714777223212) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742765) (lf 1130511269750145062) (lf 7315742765) (lf 7315742765))) (node (node (lf 100615985488007) (lf 3539327) (lf 8560262135479863541828) (lf 100615985488007)) (node (lf 134702591025331) (lf 7895990173451506008088) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443449541) (lf 9371954894725486215220) (lf 16443449541) (lf 16443449541)) (node (lf 16309182643) (lf 140754334613612) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 107761669537806) (lf 4630618117)) (node (lf 1351717) (lf 864785697394393132) (lf 1351717) (lf 1351717)) (node (lf 499755) (lf 9371765730346996776988) (lf 499755) (lf 499755)) (node (lf 1827031) (lf 1130537656016338952) (lf 1827031) (lf 1827031))) (node (node (lf 7379454317793297612932) (lf 3391803) (lf 129753378816036) (lf 7379454317793297612932)) (node (lf 128105521160359) (lf 16107462768) (lf 128105521160359) (lf 128105521160359)) (node (lf 175926223028284) (lf 9371954882630858309662) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449944167) (lf 11141341222) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944596496403) (lf 3178857) (lf 7969741127546529169444) (lf 15944596496403)) (node (lf 16040452263) (lf 1144019866924613648) (lf 16040452263) (lf 16040452263)) (node (lf 99135164195684672269221896) (lf 139649520484396) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129856897071) (lf 1044936279022436408) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 48932092846103) (lf 756694357796782104) (lf 48932092846103) (lf 48932092846103)) (node (lf 9002857885867424645268) (lf 8264961083723387158552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 123157516910646) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 101164197019656) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1105927) (lf 3211543) (lf 9076536752677232869390) (lf 1105927)) (node (lf 8412490009117514285188) (lf 1008913530592428078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 2056371) (lf 9371954881531346681884) (lf 2056371) (lf 2056371)) (node (lf 17181712606) (lf 1130531059214909452) (lf 17181712606) (lf 17181712606))) (node (node (lf 24740957921293) (lf 3260741) (lf 12348686392) (lf 24740957921293)) (node (lf 7181033515) (lf 1080947480969019408) (lf 7181033515) (lf 7181033515)) (node (lf 1613893) (lf 9371765736944066543656) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 15570526312) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190661) (lf 3285391) (lf 8560172045895129923620) (lf 99516071190661)) (node (lf 105564794618024) (lf 7379400274593406222360) (lf 105564794618024) (lf 105564794618024)) (node (lf 1044953874296242312) (lf 9371846805035894243374) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943791) (lf 1071964473856475204) (lf 16040943791) (lf 16040943791))) (node (node (lf 101715094446217) (lf 783715955829489692) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957927) (lf 9371909843336049639448) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 131954281152576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 208914994659388) (lf 7305658325498614562824) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 6789140490831622602772) (lf 10134610055)) (node (lf 88859811120685952352403462) (lf 1008913531129298998) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559221) (lf 94568603549726) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 16845537300) (lf 1990887) (lf 1990887))) (node (node (lf 25840603766799) (lf 3178833) (lf 127556637229126) (lf 25840603766799)) (node (lf 11068532857727317475340) (lf 864777994168942608) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12027736542807803314182) (lf 139649252048936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789159081) (lf 828752501791981604) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 47832447049751) (lf 3277175) (lf 1153051257985663012) (lf 47832447049751)) (node (lf 16308953267) (lf 6420223625954293252120) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192777) (lf 7379562419573154644020) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194349) (lf 138004682096720) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269907) (lf 756694358199435294) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651826838) (lf 6641584557038233780252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509721) (lf 131956428636256) (lf 123709622509721) (lf 123709622509721)) (node (lf 9408965512754617893054) (lf 82472767504396) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 155653) (lf 141304291786976) (lf 107761535320076) (lf 155653)) (node (lf 10478164998020038606860) (lf 819744752982736926) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 31339772813337) (lf 6641602571436743295004) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622395033) (lf 138004682096667) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 13356032135) (lf 3309861) (lf 9076536755975767752724) (lf 13356032135)) (node (lf 6715398561535624495238) (lf 900825483422752832) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12684992669) (lf 9371729702649489375262) (lf 12684992669) (lf 12684992669)) (node (lf 1925283) (lf 137998642053140) (lf 1925283) (lf 1925283))) (node (node (lf 9961448981879698046982) (lf 3359063) (lf 15838576720) (lf 9961448981879698046982)) (node (lf 15906218155) (lf 1144001175226662928) (lf 15906218155) (lf 15906218155)) (node (lf 13490512007) (lf 7084360466799689891884) (lf 13490512007) (lf 13490512007)) (node (lf 1080992019110232232) (lf 972867689868099620) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 100615582834835) (lf 3391869) (lf 140748629082150) (lf 100615582834835)) (node (lf 29140480991253) (lf 92369177608216) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513271052884049936) (lf 9371810779537410097204) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16175177961) (lf 1130533263338471512) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1335435) (lf 3416479) (lf 8707601870102859120652) (lf 1335435)) (node (lf 999903581552459918) (lf 864783498371137576) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288703145) (lf 7084360458003596869660) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826911) (lf 891797947497889800) (lf 1826911) (lf 1826911))) (node (node (lf 79791760605869320014209028) (lf 3457327) (lf 9076536757075279380502) (lf 79791760605869320014209028)) (node (lf 10920724715757726105608) (lf 14362632278) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 17114341567) (lf 9371810767442782191646) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 137998776270870) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225023080250834952) (lf 3473761) (lf 135255768875116) (lf 1225023080250834952)) (node (lf 61026049777679) (lf 900818886352863248) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259986953) (lf 109962706092076) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177963) (lf 1130531060959739942) (lf 16175177963) (lf 16175177963))) (node (node (lf 7895918115861830975622) (lf 100059182293008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859493557) (lf 6715425574329711493144) (lf 134702859493557) (lf 134702859493557)) (node (lf 118761350267028) (lf 8265006136212335362102) (lf 118761350267028) (lf 118761350267028)) (node (lf 16443662517) (lf 1130538762775740532) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 9463472261) (lf 3244303) (lf 129751902421006) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 1008913530458210348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564861) (lf 9371810766343270563868) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 1130484879725854732) (lf 17114587295) (lf 17114587295))) (node (node (lf 2885787659) (lf 3350935) (lf 101166210285606) (lf 2885787659)) (node (lf 101716168319113) (lf 17047249022) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953559225) (lf 8264916056523206393896) (lf 12953559225) (lf 12953559225)) (node (lf 7449927751) (lf 13153894427) (lf 7449927751) (lf 7449927751))) (node (node (lf 10182728842672787832836) (lf 3342697) (lf 7231952429390097743908) (lf 10182728842672787832836)) (node (lf 8781505959233624260750) (lf 15033171984) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906183) (lf 7896026214343152943150) (lf 128107668906183) (lf 128107668906183)) (node (lf 13503521126143666995246) (lf 1130537659237564472) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10330428896601853558792) (lf 963853888912646168) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 65424767508519) (lf 8265006119719660945432) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 7896107289032050409536) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050111280365782) (lf 127552476479496) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1543626759) (lf 3490073) (lf 1153052356020912142) (lf 1543626759)) (node (lf 25841275035655) (lf 900818886352986164) (lf 25841275035655) (lf 25841275035655)) (node (lf 1548349) (lf 6641584558137745408030) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 16845488142) (lf 827427) (lf 827427))) (node (node (lf 95118293049483) (lf 3227975) (lf 134152767569976) (lf 95118293049483)) (node (lf 11745452171) (lf 783712100156669968) (lf 11745452171) (lf 11745452171)) (node (lf 1459221259480481796) (lf 8855337967672552390696) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870068535266164902) (lf 16846274670) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12147990677) (lf 3457393) (lf 1153029267752779812) (lf 12147990677)) (node (lf 131954281644200) (lf 6198817661073102192664) (lf 131954281644200) (lf 131954281644200)) (node (lf 15839297676) (lf 8855446057362144362542) (lf 15839297676) (lf 15839297676)) (node (lf 9372026984762366017710) (lf 1130522267014070342) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 972861642219094152) (lf 900805692213190684) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505339063) (lf 139648178307096) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348809) (lf 117661166649416) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884563509310) (lf 7305793433487435923464) (lf 1720444884563509310) (lf 1720444884563509310))))) (node (node (node (node (lf 155659) (lf 1157564758318907584) (lf 127552744914956) (lf 155659)) (node (lf 103364630364308) (lf 900806791725080606) (lf 103364630364308) (lf 103364630364308)) (node (lf 35737953542185) (lf 8855211860285916020764) (lf 35737953542185) (lf 35737953542185)) (node (lf 761883) (lf 1130484879457419272) (lf 761883) (lf 761883))) (node (node (lf 22541129293831) (lf 3227943) (lf 108861718052886) (lf 22541129293831)) (node (lf 8486322024707295297670) (lf 1008913531800387648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592303) (lf 8264952079822667284510) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 1130534358286712852) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911367) (lf 3539287) (lf 2097232) (lf 96217938911367)) (node (lf 11611185293) (lf 1080956277062172688) (lf 11611185293) (lf 11611185293)) (node (lf 15503777927) (lf 98967589650476) (lf 15503777927) (lf 15503777927)) (node (lf 7449960523) (lf 1071946881670430756) (lf 7449960523) (lf 7449960523))) (node (node (lf 118208171548823) (lf 3539325) (lf 140749837041720) (lf 118208171548823)) (node (lf 64325255864357) (lf 7379472332187444281368) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990867) (lf 9371846808334429126708) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 1130538760896692312) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1153011673955860492) (lf 1089541)) (node (lf 319523) (lf 1008913530189774888) (lf 319523) (lf 319523)) (node (lf 864792845495992488) (lf 8855247889082935050268) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8523604055) (lf 972862740790706184) (lf 8523604055) (lf 8523604055))) (node (node (lf 92919001325701) (lf 3359031) (lf 91270471270436) (lf 92919001325701)) (node (lf 101716168335525) (lf 1144031961552699459) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819226783) (lf 9371846796239801221150) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 1130533258909286422) (lf 15906676933) (lf 15906676933))) (node (node (lf 10134659219) (lf 3162467) (lf 17181818990) (lf 10134659219)) (node (lf 11142328850567594852366) (lf 900819985864507408) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57730333745221) (lf 117659287601196) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057823917) (lf 1130537658029604902) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7896026205551422750854) (lf 286736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702859460757) (lf 8264952076524132401176) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106587207) (lf 7896107283534492270646) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975260759) (lf 1152999579059339272) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10000375941) (lf 3440913) (lf 17181032462) (lf 10000375941)) (node (lf 125906229469349) (lf 1144008874291871788) (lf 125906229469349) (lf 125906229469349)) (node (lf 2056381) (lf 9371846795140289593372) (lf 2056381) (lf 2056381)) (node (lf 12986944728738600517712) (lf 1130493675819008012) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 3473729) (lf 127554489745446) (lf 11476787339)) (node (lf 15637881001) (lf 774702701744422928) (lf 15637881001) (lf 15637881001)) (node (lf 565315) (lf 7084360464600666636328) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 13288824902) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268876947) (lf 3260781) (lf 8707691955289546227748) (lf 10268876947)) (node (lf 12953444521) (lf 5829873772398985314328) (lf 12953444521) (lf 12953444521)) (node (lf 119310502109321) (lf 7896071250339426730030) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194347) (lf 1130512371275055172) (lf 16175194347) (lf 16175194347))) (node (node (lf 10330573028832560971784) (lf 10939990040) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 65424633258007) (lf 8265042148516679974936) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 9371846814931498893376) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050110474928310) (lf 135249057988616) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4764917767) (lf 3490077) (lf 9932767252) (lf 4764917767)) (node (lf 30239724199943) (lf 12080144436) (lf 30239724199943) (lf 30239724199943)) (node (lf 532541) (lf 92369580261406) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 137998239399950) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10537246853) (lf 3424585) (lf 13153992772) (lf 10537246853)) (node (lf 59926403964965) (lf 900805692213133328) (lf 59926403964965) (lf 59926403964965)) (node (lf 15369576645) (lf 8855401018067335692328) (lf 15369576645) (lf 15369576645)) (node (lf 13282160193960349040680) (lf 16510050422) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 17044108140563) (lf 3228021) (lf 9002902910864219226148) (lf 17044108140563)) (node (lf 7717953587) (lf 7379409281792660979736) (lf 7717953587) (lf 7717953587)) (node (lf 14966907023) (lf 139649654702126) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913489) (lf 1130534361642156102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 972878684850651272) (lf 1008895937198424092) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 100617327796375) (lf 6715326497336932417564) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054346977352) (lf 131954818023496) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 141304358953183) (lf 7969885227341442498568) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 135249326424076) (lf 1204357)) (node (lf 10551816850382935736334) (lf 1008895937332641822) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11511025036863824265240) (lf 7084333436405832597532) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056415) (lf 16845438984) (lf 2056415) (lf 2056415))) (node (node (lf 40133852274697) (lf 3457321) (lf 17181098006) (lf 40133852274697)) (node (lf 57727112241189) (lf 1144019866924638272) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309023) (lf 8264961087021922041886) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 10403102742) (lf 7047258149) (lf 7047258149))) (node (node (lf 783713206178758790) (lf 3359067) (lf 134154915053656) (lf 783713206178758790)) (node (lf 15906218125) (lf 864785690750451728) (lf 15906218125) (lf 15906218125)) (node (lf 48933166964805) (lf 8264961094718503436332) (lf 48933166964805) (lf 48933166964805)) (node (lf 1126030764565946538) (lf 140754334023716) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 100615985488019) (lf 3441023) (lf 891820483728162884) (lf 100615985488019)) (node (lf 93091568025198314593337380) (lf 94568200896536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564352197) (lf 9371909858729212428340) (lf 14564352197) (lf 14564352197)) (node (lf 16577896691) (lf 140754334580840) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630585349) (lf 3293449) (lf 90169483231246) (lf 4630585349)) (node (lf 1368227) (lf 783720904101576748) (lf 1368227) (lf 1368227)) (node (lf 864792845361676440) (lf 7896026204447548293148) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1843423) (lf 1130533257969762312) (lf 1843423) (lf 1843423))) (node (node (lf 756688309476966532) (lf 3211577) (lf 11006509092) (lf 756688309476966532)) (node (lf 11342766217) (lf 15033172035) (lf 11342766217) (lf 11342766217)) (node (lf 1441187619047702584) (lf 9371909846634584522782) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 11006148635) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161207443) (lf 3309923) (lf 6789149506826970382372) (lf 14161207443)) (node (lf 16040452267) (lf 900825483422728208) (lf 16040452267) (lf 16040452267)) (node (lf 48933703852041) (lf 9371954890327439704108) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 1130512370469748792) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346069) (lf 734172511369134104) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424759956) (lf 7084369463003828371480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 117659958689846) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086116386390102) (lf 7305586267904576503816) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 7305649321597894688782) (lf 13221666949)) (node (lf 125906229436549) (lf 900815593925050414) (lf 125906229436549) (lf 125906229436549)) (node (lf 2056383) (lf 9371909845535072895004) (lf 2056383) (lf 2056383)) (node (lf 1585320401323098192) (lf 85221547048972) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 24740152582155) (lf 3178821) (lf 17181229094) (lf 24740152582155)) (node (lf 3154485291) (lf 864774695634010128) (lf 3154485291) (lf 3154485291)) (node (lf 1614019) (lf 7896026211044618059816) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 14496235547) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321931657349) (lf 3211631) (lf 1153022670682914852) (lf 86321931657349)) (node (lf 16174653609) (lf 6641530511643681980440) (lf 16174653609) (lf 16174653609)) (node (lf 972888033719779464) (lf 7896107279136445759534) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175194287) (lf 1044942876092203076) (lf 16175194287) (lf 16175194287))) (node (node (lf 101715094462601) (lf 711654507528044572) (lf 101715094462601) (lf 101715094462601)) (node (lf 93696104730989123407855654) (lf 8265105198911463276568) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 9371909865326282195008) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 8560027915313891016712) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 135249863294996) (lf 10134560903)) (node (lf 88859811120685952419553314) (lf 1008906378532012067) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4094009373) (lf 7379472335485979164702) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 1130485979774369812) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3244363) (lf 17181474884) (lf 1171471)) (node (lf 59926403915789) (lf 774706000279355408) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 123156577386536) (lf 1630279) (lf 1630279)) (node (lf 13282160193960214593576) (lf 2097403) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 30238650327059) (lf 3162487) (lf 9076843009546522525732) (lf 30238650327059)) (node (lf 12148170899) (lf 86871619387416) (lf 12148170899) (lf 12148170899)) (node (lf 15973531790) (lf 8855256909476329340980) (lf 15973531790) (lf 15973531790)) (node (lf 1657386792527921232) (lf 127553751547984) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 221195) (lf 10469531676) (lf 221195) (lf 221195)) (node (lf 9076653869361651925158) (lf 8855148809891132719132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 131955757547606) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099734106302) (lf 81373255860236) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 7231862344203410636812) (lf 1204359)) (node (lf 105014031999119) (lf 1144001175226966046) (lf 105014031999119) (lf 105014031999119)) (node (lf 101717107974297) (lf 8855220867485170778140) (lf 101717107974297) (lf 101717107974297)) (node (lf 137453853360282) (lf 1130494775062216712) (lf 137453853360282) (lf 137453853360282))) (node (node (lf 79791760533807327459983364) (lf 3391789) (lf 7305649325995941199894) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 13423370312) (lf 31338833158153) (lf 31338833158153)) (node (lf 8523341855) (lf 7896071241543333707806) (lf 8523341855) (lf 8523341855)) (node (lf 7852564549) (lf 1130494776001740822) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361882121) (lf 3318163) (lf 134155988795496) (lf 44531361882121)) (node (lf 1433647) (lf 864786790262095888) (lf 1433647) (lf 1433647)) (node (lf 57729796874311) (lf 8855301941074556616748) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584194661) (lf 1130512369261789222) (lf 7584194661) (lf 7584194661))) (node (node (lf 118208171532423) (lf 1335363) (lf 972886377069412422) (lf 118208171532423)) (node (lf 99517816152213) (lf 8264925054926368129048) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564237461) (lf 131953475846196) (lf 14564237461) (lf 14564237461)) (node (lf 2007157) (lf 1099009161364930670) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 108861181181966) (lf 2483200005)) (node (lf 29140078370853) (lf 864785690951942188) (lf 29140078370853) (lf 29140078370853)) (node (lf 516139) (lf 7896071240443822080028) (lf 516139) (lf 516139)) (node (lf 17114587351) (lf 1107970729612066824) (lf 17114587351) (lf 17114587351))) (node (node (lf 900812294652502150) (lf 3440955) (lf 130852890460196) (lf 900812294652502150)) (node (lf 128104447402121) (lf 16107044931) (lf 128104447402121) (lf 128104447402121)) (node (lf 175926223028280) (lf 131951999451166) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986815079) (lf 16845684774) (lf 7986815079) (lf 7986815079))) (node (node (lf 29139004465171) (lf 3211625) (lf 8560036937906308562980) (lf 29139004465171)) (node (lf 16040583343) (lf 963880277192015888) (lf 16040583343) (lf 16040583343)) (node (lf 99135754527527676485861384) (lf 7896017207143898185774) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826572574767) (lf 1130531062167699512) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31337759285257) (lf 774708756306296856) (lf 31337759285257) (lf 31337759285257)) (node (lf 1499191) (lf 8855256894083166552088) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 9371954895824997842998) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805995245751) (lf 107761266884616) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1006706695) (lf 3277079) (lf 1153012773601722382) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 11678277678) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1400987) (lf 131951865233436) (lf 1400987) (lf 1400987)) (node (lf 17181712600) (lf 1130533258238197772) (lf 17181712600) (lf 17181712600))) (node (node (lf 9887580933094851559428) (lf 3293509) (lf 118759604551736) (lf 9887580933094851559428)) (node (lf 90068884478223274941366282) (lf 10200743952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1459221259681833026) (lf 7379562412976084877352) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040911015) (lf 16846225512) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876933) (lf 3309935) (lf 8707745998485074772004) (lf 10268876933)) (node (lf 1080969475363537064) (lf 7895909108658213191704) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 1486246156182241290) (lf 8265105211006091182126) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 17114718439) (lf 1130534361507938372) (lf 17114718439) (lf 17114718439))) (node (node (lf 119307280490633) (lf 810737553593761820) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107957911) (lf 123155503644696) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 9372026958916594040896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208914457788476) (lf 8560036922513145774088) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 7231862348601457147924) (lf 11208351879)) (node (lf 100617059377319) (lf 1080963973643788342) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559213) (lf 9371720695450234617886) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 1130493676355878932) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750411) (lf 3211601) (lf 135253218738246) (lf 25840603750411)) (node (lf 11068532865973856059404) (lf 900806791724777488) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 98531217821732469624815622) (lf 7084333445201925619756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 1130504672546062372) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 828753596270444582) (lf 84022336846697872777953286)) (node (lf 8929043885775664726162) (lf 6715371531134182948888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 7896071253637961613364) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363561) (lf 138005084799056) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269899) (lf 774708756708950046) (lf 1269899) (lf 1269899)) (node (lf 9076653868811560468630) (lf 7895963154052764991516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441666201) (lf 9372026976508780085344) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304358904033) (lf 6051207673089068548108) (lf 141304358904033) (lf 141304358904033)))))) (node (node (node (node (node (lf 548869) (lf 141304291786944) (lf 108861046964236) (lf 548869)) (node (lf 85837127663780156267462668) (lf 864780749256523806) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953558569) (lf 6715389547731715719196) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008925627905540248) (lf 698134917183275016) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7305658333200028598407) (lf 3326245) (lf 90170020102166) (lf 7305658333200028598407)) (node (lf 8486322024707362447522) (lf 963875879145463872) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 864795044384964764) (lf 7084360459103108497438) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990851) (lf 1130522263658627092) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911371) (lf 3408215) (lf 15972810832) (lf 96217938911371)) (node (lf 95119232770189) (lf 783718697226534928) (lf 95119232770189) (lf 95119232770189)) (node (lf 127008023060679) (lf 7379508371979579588652) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992018976014504) (lf 1130522264732368932) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 118207768879251) (lf 3416479) (lf 1153049059096592422) (lf 118207768879251)) (node (lf 64324987412517) (lf 6420241640352802766872) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 8265042163909842763828) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 1071975468972752984) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 1597579) (lf 3449251) (lf 8781388846397831544844) (lf 1597579)) (node (lf 8191210140077751713934) (lf 900812295390167080) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288703129) (lf 7379508363183486566428) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338135) (lf 1130512367248523272) (lf 6510338135) (lf 6510338135))) (node (node (lf 92919001325703) (lf 3506479) (lf 1153011674626949142) (lf 92919001325703)) (node (lf 10920940896786378440712) (lf 14362001475) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12819292335) (lf 7896107270340352737310) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 1130522263792844822) (lf 15638241477) (lf 15638241477))) (node (node (lf 1204243) (lf 3490145) (lf 17181802604) (lf 1204243)) (node (lf 11142112669538808283150) (lf 1080962874132037648) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933703852101) (lf 9371846803936382615596) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057873069) (lf 1130533259983028262) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7896026205551489900690) (lf 105557613084688) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101716973625493) (lf 7084360455804573614104) (lf 101716973625493) (lf 101716973625493)) (node (lf 134154915823764) (lf 8855301946572114755638) (lf 134154915823764) (lf 134154915823764)) (node (lf 16443547829) (lf 140754334695542) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000343173) (lf 3293455) (lf 130851414065166) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 11543085091) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548467) (lf 7896107269240841109532) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 10403020812) (lf 1843297) (lf 1843297))) (node (node (lf 5033287691) (lf 3375425) (lf 107763280150566) (lf 5033287691)) (node (lf 128105521160357) (lf 702645106632753168) (lf 128105521160357) (lf 128105521160357)) (node (lf 17248559293) (lf 94569274638376) (lf 17248559293) (lf 17248559293)) (node (lf 7449927719) (lf 13154607172) (lf 7449927719) (lf 7449927719))) (node (node (lf 10182836929063844724740) (lf 3178861) (lf 7305739405685070168100) (lf 10182836929063844724740)) (node (lf 11745468585) (lf 16107044880) (lf 11745468585) (lf 11745468585)) (node (lf 119310502125705) (lf 8264961095818015064110) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503584177088541573166) (lf 1130538758749208632) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10330573011789929414664) (lf 1008889885857701912) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 65424767508503) (lf 8855301930079440338968) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 8265042170506912530496) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050111280365750) (lf 129751499767816) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2617368583) (lf 3375389) (lf 6051207677487115059220) (lf 2617368583)) (node (lf 56628003282983) (lf 1008905279020367907) (lf 56628003282983) (lf 56628003282983)) (node (lf 4362575925) (lf 7379454321087469649950) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 738675560569667598) (lf 876647) (lf 876647))) (node (node (lf 10537246859) (lf 3260743) (lf 135252279214136) (lf 10537246859)) (node (lf 15772016811) (lf 810733698323546128) (lf 15772016811) (lf 15772016811)) (node (lf 1646789) (lf 109962437656616) (lf 1646789) (lf 1646789)) (node (lf 1908841) (lf 16375832692) (lf 1908841) (lf 1908841))) (node (node (lf 12147925125) (lf 3482023) (lf 7969885242734605287460) (lf 12147925125)) (node (lf 1466419) (lf 6346391613663047041048) (lf 1466419) (lf 1466419)) (node (lf 1933452) (lf 123156980039726) (lf 1933452) (lf 1933452)) (node (lf 1974385) (lf 1044943975603830854) (lf 1974385) (lf 1974385))) (node (node (lf 972878684850667668) (lf 963859940924637212) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107859607) (lf 6346391615862070296604) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348761) (lf 9371909869724328706120) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884026638398) (lf 882780299124572168) (lf 1720444884026638398) (lf 1720444884026638398))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303352131776) (lf 129751768203276) (lf 77978150488493595035746308)) (node (lf 103364630364300) (lf 963857187447529502) (lf 103364630364300) (lf 103364630364300)) (node (lf 35737953542169) (lf 94568469331996) (lf 35737953542169) (lf 35737953542169)) (node (lf 778267) (lf 698140414741495816) (lf 778267) (lf 778267))) (node (node (lf 40133315338247) (lf 3260711) (lf 10066984982) (lf 40133315338247)) (node (lf 1384489) (lf 1080969471201927232) (lf 1384489) (lf 1384489)) (node (lf 4362592287) (lf 8855247890182446678046) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 1130537656821645332) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671480967) (lf 3178841) (lf 127557845188696) (lf 10671480967)) (node (lf 15906218149) (lf 11274616848) (lf 15906218149) (lf 15906218149)) (node (lf 8486466154191170060422) (lf 9371756731943835041836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 1130534359360454692) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834823) (lf 3359103) (lf 1153049060304551992) (lf 100615582834823)) (node (lf 64325255864341) (lf 7895981166252251250712) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728659) (lf 8265105214304626065460) (lf 1728659) (lf 1728659)) (node (lf 7986913395) (lf 1130537662458789992) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 872488965) (lf 3490055) (lf 81373390077966) (lf 872488965)) (node (lf 352291) (lf 11275624488) (lf 352291) (lf 352291)) (node (lf 864792845495992472) (lf 98966515908636) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6376054815) (lf 1130522262853320712) (lf 6376054815) (lf 6376054815))) (node (node (lf 110511187370117) (lf 3408183) (lf 101166076067876) (lf 110511187370117)) (node (lf 92919941079177) (lf 1144031966183538774) (lf 92919941079177) (lf 92919941079177)) (node (lf 17114325167) (lf 8265105202209998159902) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 1130534358420930582) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013707411) (lf 3195235) (lf 135256305746036) (lf 12013707411)) (node (lf 11142328850567594819598) (lf 1080963973643681808) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933166948361) (lf 9371909854331165917228) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177901) (lf 1130538757541249062) (lf 16175177901) (lf 16175177901))) (node (node (lf 1253401) (lf 1335312) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 8855247886883911794712) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254355) (lf 109963377180726) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826975260727) (lf 81372987424776) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11074117765) (lf 3457297) (lf 6125057700878335901710) (lf 11074117765)) (node (lf 99517413499013) (lf 810743601377476654) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564851) (lf 8265105201110486532124) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348696) (lf 1130494775330652172) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 765696608578928779) (lf 3506497) (lf 130853024677926) (lf 765696608578928779)) (node (lf 15637749897) (lf 783709901133381648) (lf 15637749897) (lf 15637749897)) (node (lf 581699) (lf 7379508369780556333096) (lf 581699) (lf 581699)) (node (lf 108203214782563847118569510) (lf 16845946950) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 99516339626131) (lf 3309933) (lf 8781478931584518651940) (lf 99516339626131)) (node (lf 16174669993) (lf 6198808653873847435288) (lf 16174669993) (lf 16174669993)) (node (lf 128106595131529) (lf 8265006131814288850990) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194343) (lf 138001863278660) (lf 16175194343) (lf 16175194343))) (node (node (lf 84122774184073) (lf 10201096216) (lf 84122774184073) (lf 84122774184073)) (node (lf 65425170161703) (lf 8855337958876459368472) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804250415255) (lf 8265105220901695832128) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372058511608756486326) (lf 17180983304) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 118757188632596) (lf 4765048839)) (node (lf 56628540203047) (lf 1144013272338382900) (lf 56628540203047) (lf 56628540203047)) (node (lf 4094074925) (lf 9371702681051725103134) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 1130522263255973902) (lf 1892581) (lf 1892581))) (node (node (lf 11610988677) (lf 3457353) (lf 118760409858116) (lf 11610988677)) (node (lf 59926403964941) (lf 1080949679992307728) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490495621) (lf 117659019165736) (lf 13490495621) (lf 13490495621)) (node (lf 108807456308923179341512744) (lf 16846340214) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 30238650343447) (lf 3277173) (lf 8560262117887677497380) (lf 30238650343447)) (node (lf 7717969971) (lf 7895918115857467949080) (lf 7717969971) (lf 7717969971)) (node (lf 16040648847) (lf 7379517383576880857140) (lf 16040648847) (lf 16040648847)) (node (lf 62129722695761) (lf 1130537660177088582) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 237595) (lf 1008913529384468508) (lf 237595) (lf 237595)) (node (lf 135801968418967) (lf 7084261378811794538524) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549287205854838808) (lf 9372026963314640552008) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141304358887615) (lf 972852292208951304) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 17181016076) (lf 1335429)) (node (lf 10551960965571011592206) (lf 10940039198) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11511056563710483300376) (lf 7379481341585722294300) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1826971) (lf 738675560167014408) (lf 1826971) (lf 1826971))) (node (node (lf 40134926016521) (lf 3309867) (lf 6125057705276382412822) (lf 40134926016521)) (node (lf 31338833174537) (lf 963880282359513160) (lf 31338833174537) (lf 31338833174537)) (node (lf 8523341879) (lf 100066161770526) (lf 8523341879) (lf 8523341879)) (node (lf 7852630117) (lf 16845553686) (lf 7852630117) (lf 7852630117))) (node (node (lf 9346855575561) (lf 3391835) (lf 135254426697816) (lf 9346855575561)) (node (lf 103915460010125) (lf 11543085072) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259987013) (lf 100067101294636) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 828753601303609382) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 3473791) (lf 7969885260326791331908) (lf 118208171532435)) (node (lf 101716973740197) (lf 6641611576436974796824) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564352149) (lf 8855446060660679245876) (lf 14564352149) (lf 14564352149)) (node (lf 16577880275) (lf 1130534364192292972) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1409392645) (lf 3326217) (lf 91268994875406) (lf 1409392645)) (node (lf 1400995) (lf 810742501865848876) (lf 1400995) (lf 1400995)) (node (lf 516157) (lf 8264961085922410414108) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 1130534357481406472) (lf 17114603743) (lf 17114603743))) (node (node (lf 900803497552822404) (lf 3277113) (lf 118758262374436) (lf 900803497552822404)) (node (lf 15637749927) (lf 15033983072) (lf 15637749927) (lf 15637749927)) (node (lf 1441187619047702584) (lf 8855446048566051340318) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9003074085041038983332) (lf 11007123492) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 7231871364596804927524) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 1080969471201902608) (lf 12819226791) (lf 12819226791)) (node (lf 57729796874249) (lf 131952938975276) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574827) (lf 138001057972280) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 31337759301641) (lf 734173610880778264) (lf 31337759301641) (lf 31337759301641)) (node (lf 9002839869819446395028) (lf 7379517368183718068248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 9371909859828724056118) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798700558169410289718) (lf 90169080578056) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 7969732108252646506510) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 963865988708352046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1466539) (lf 8855446047466539712540) (lf 1466539) (lf 1466539)) (node (lf 141302345490649) (lf 137998105182220) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 15944059559941) (lf 3195205) (lf 107764488110136) (lf 15944059559941)) (node (lf 7181017131) (lf 900803493189845008) (lf 7181017131) (lf 7181017131)) (node (lf 1630403) (lf 8264961092519480180776) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 14496784472) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339658901) (lf 3244399) (lf 7305793448880598712356) (lf 99516339658901)) (node (lf 16174817453) (lf 6715317487938654404632) (lf 16174817453) (lf 16174817453)) (node (lf 1044945627757707400) (lf 8265042160611307880494) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718443) (lf 1130531062973005892) (lf 17114718443) (lf 17114718443))) (node (node (lf 119307280507017) (lf 878288799225069596) (lf 119307280507017) (lf 119307280507017)) (node (lf 93696104730989123407855638) (lf 8855401009271242670104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 123158187999296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 208914994790492) (lf 1153011673687425032) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 17181081620) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 1008906383028650038) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 499757) (lf 7895981169550786134046) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 9932333076) (lf 1876131) (lf 1876131))) (node (node (lf 17043571204107) (lf 3293515) (lf 13288210502) (lf 17043571204107)) (node (lf 11068316684945203691532) (lf 810734797835190288) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 56630687883271) (lf 9371954888128416448552) (lf 56630687883271) (lf 56630687883271)) (node (lf 132506789404873) (lf 747687708499165220) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 47830836371475) (lf 3211639) (lf 8781713118765142343716) (lf 47830836371475)) (node (lf 16308936883) (lf 9371657641756916432920) (lf 16308936883) (lf 16308936883)) (node (lf 15973728398) (lf 100067638165556) (lf 15973728398) (lf 15973728398)) (node (lf 132507192107241) (lf 138004279394384) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286299) (lf 13087506460) (lf 1286299) (lf 1286299)) (node (lf 9076653869361651925142) (lf 86871887822876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384921) (lf 9372026971011221946454) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099733975230) (lf 6051198665889813790732) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 7305649320498383061004) (lf 1335431)) (node (lf 855771350710796430) (lf 774711505823563816) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288719529) (lf 95667980976156) (lf 106115288719529) (lf 106115288719529)) (node (lf 794717) (lf 828747552714588168) (lf 794717) (lf 794717))) (node (node (lf 79791760605864921497911300) (lf 3457325) (lf 8560027923010472411158) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 1008923975214694486) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575607) (lf 8265006123018195828766) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 1130504671606538262) (lf 7852564517) (lf 7852564517))) (node (node (lf 1224988445433233416) (lf 3375457) (lf 135255500439656) (lf 1224988445433233416)) (node (lf 25841409253391) (lf 1080959575597105168) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120453641) (lf 105564659515436) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194605) (lf 137999850012710) (lf 7584194605) (lf 7584194605))) (node (node (lf 118209782210711) (lf 83565232717840) (lf 1044953867785797712) (lf 118209782210711)) (node (lf 134702322573461) (lf 8855220865286147522584) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443449493) (lf 9372026952319524274228) (lf 16443449493) (lf 16443449493)) (node (lf 7852679221) (lf 1130537662861443182) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4630683653) (lf 3293453) (lf 9530114062) (lf 4630683653)) (node (lf 55528357437477) (lf 900814494413422636) (lf 55528357437477) (lf 55528357437477)) (node (lf 516123) (lf 8265006121918684200988) (lf 516123) (lf 516123)) (node (lf 14967038111) (lf 1130538755527983112) (lf 14967038111) (lf 14967038111))) (node (node (lf 900812294652502148) (lf 3473723) (lf 134151425392676) (lf 900812294652502148)) (node (lf 12416524453) (lf 16107724912) (lf 12416524453) (lf 12416524453)) (node (lf 175926223011896) (lf 9372026940224896368670) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047274567) (lf 12348489755) (lf 7047274567) (lf 7047274567))) (node (node (lf 29139004497941) (lf 3228009) (lf 8707610890496253411364) (lf 29139004497941)) (node (lf 16040452239) (lf 13422362640) (lf 16040452239) (lf 16040452239)) (node (lf 119310502125765) (lf 8264952088618760306734) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438324271) (lf 1130533261190987832) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 48929945329673) (lf 864780748853870616) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772796967) (lf 100065759117336) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 131953610063926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323415) (lf 108860778528776) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1543577607) (lf 3326231) (lf 1153022669206519822) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 1144009973803499566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2056363) (lf 9372026939125384740892) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 1130537656284774412) (lf 843877) (lf 843877))) (node (node (lf 9887652990688889487364) (lf 3342661) (lf 127555697705016) (lf 9887652990688889487364)) (node (lf 11745468587) (lf 1143997876691730448) (lf 11745468587) (lf 11745468587)) (node (lf 1459205866317692932) (lf 8265006128515753967656) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577781959) (lf 15838961772) (lf 16577781959) (lf 16577781959))) (node (node (lf 12147957909) (lf 3342703) (lf 8781532974780047196196) (lf 12147957909)) (node (lf 131953073684648) (lf 8264843990133075312664) (lf 131953073684648) (lf 131953073684648)) (node (lf 15906414733) (lf 8855401021365870575662) (lf 15906414733) (lf 15906414733)) (node (lf 140203773452463) (lf 1130538759554515012) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119309428007061) (lf 819744752848519196) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802102669491) (lf 9371954879332323426328) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061472918) (lf 139650862661696) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 1153012773199069192) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 7305649324896429572116) (lf 13355835527)) (node (lf 100616656707719) (lf 12215148598) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559197) (lf 7895990176750040891422) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 1130494775867523092) (lf 1892515) (lf 1892515))) (node (node (lf 9961376916589078724614) (lf 3244369) (lf 17181491270) (lf 9961376916589078724614)) (node (lf 11068532865973856010252) (lf 963857187447488528) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12027736550504384708614) (lf 7895990184446622285868) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080992019110461608) (lf 1130511269615927332) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 84023517546404981246148614) (lf 3187075) (lf 8560118003799113007142) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 7379454317788934766616) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 8265006135112823734324) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194345) (lf 17181925456) (lf 16175194345) (lf 16175194345))) (node (node (lf 1286173) (lf 878296495940796446) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 8264898035527627112476) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 139653010145376) (lf 15101272265) (lf 15101272265)) (node (lf 141304358904001) (lf 90169349013516) (lf 141304358904001) (lf 141304358904001)))))))
set_option maxRecDepth 524288 in
private def p40739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488a837c46d08ee34120d5c1ab20d606fc86e41ab837a070c83741a7835600740d3531fa63e4c8485c829d21bd4c8615082a3215d4c7e7e28fbb053e3eda98ed13121860e4c83b531b9f5e3f2c1c98fb6a63308cc0278256a62f123c3159278a62b2ec42098d82a62704b40b453118bfe1962987c989113f259c44f530d8d7e1bc2985c2d506594c2635a825ea60f166430e5305819203ca981c7950f514c063ca86b10f51089622584450c72089297fc10900554bf61f283df08c54bee39a8570851b12a4256828ca5f3135435a825f029e039c01552f7894e0fca97ac12d03494bce33792f18ce21d928e7d1cf06594b8e4628944913b4b8c44e52ef8d5a2582976c6c100de1bc4975c8131275090e115803905ea090a974c16507694b9e0648114a5cb18ec30e47cd8fa220223e4c7c90cf61f32971c987132547ee0fc91fb0c394b860a884bea5bf1b8414642238c86088a96ec99b1187110c46988c2a5b70f5c4ca88b192fa22c296cc6d90fd61f1a912c4ad2449083e0fb820ea5af12843b252d58c7219624b5c98112d54b4e11b82e100554ae603192b8a5a30f1413c52cf9062204e40988e109f54b3600f868aa5971b3427dc4cf09f51fbe19e87ef0ec94b26267806f09f94b1e441896f92b625ba962c37308c54b0e1dc8434a583475441852bf8c6a15ca945c073251521fe43f92bd930220ca95dd1d51275240648e8900a573133c27d809f256f23844bf8830a56b14dc28e8e26a5673d141c58e8ea5631a2c3e992af8f2e1872956c647101d4aae36886fea553110c463899111714a9e2ff880e930b123425b4825930a2094490864ea54b11ac25c52a388da1f623ebc61f0fad138626684e09ff300e40208ff8a54321f494fc97f11c14a761158242a53701d405b529988e61f6294bc4cd0d2614a42705295860a118a949c6350cb14a461c58695007a0912947c6930a5a1bc2946c415111225fc459528b85be033408a5289831a18fc11352878c8a12c43fc51d98952476293cd2790c9d4a162738562a5071f4431e87c30fed4a060f8849502de086293fc48d24a549f6236861f0c4e49ee3289279897649de4938929119d49d60fc8222a4e718dc3e8880124e312943fc526f904e21d2936c7d50c821d5c3fc84510e290b16006800501b902fe11980490d660ea4162825c817b02fc00880bca4d701d405e4817906620560078817102949a632892678fce49968dd891ea4c7248c431c97d10c5498625787faa43f08d41f382bb05150026031811d001243da047c6950485002608e805f211e0474031805d001240fc9149106811b023481b833f219d023619d8339208d002608e808d011e018402e805b0012000481f90c9067208d4371925b24420a2488183e705561aec86d90b50d2a487c37890ed127a205c43f824507160e3483685a12211497e2e5850ea4bb1b5c145525b846a1b5c15b8288a4b31a9437f52578dbe1e541f587caa4ab0dcc1fa525388da12ea928d2431169493e4bf893aa49b04b40d447fb8fa21fea45bc95b116d492e26a823300ae00aa924c58b0c3925c692386f090ab260442a495392fe254a40ec81d12e1491e921893ca48b247446e5243930221fa920c7950f95221e1bf842e9043208444349118056033e0fe80ce86630cdc19884629217256c4884871921621c2416c87b0ca220b4495523f804606b2918d23110e148f63e8828d0dba1b843fd523b8dc20a2a91cc235051948de09981a2a46b04b40d15233890a0832918c991123d48be0b18151005548b60a6815d005548ae34087a8a45315bc87b5227a42a1942912c64303f2044c11252238fa219043b187f8a44308d4371828c907b25e441e521f8d76483a909c1f72425215e4ad8856929725e44a5521d9302235a90dc6e3051524164c88904a43321a44905217930e227290ad1c51241242e4c88982921324a44854827904e2422909c47f041d484646e891d11091fd63e887f4a41f002c000869309c24836378920b91ae260449e49618e1e1cca383c9610ee11c16382866f0e0d263e415898a92cb1b643e34961931e26444b04829905225928f8c47523e148268dd8982887310e41eb520787fa115c1a2520581da083a901c2370472118a900c88912fe23528efc48b23bd47fe4648869930e21a28fed1e9096d47ee09a82229157261c45551f989b218728fbc0ef049e0c6a8fac1390f3a169a8f9c71f05f947c6311871f0fb947be1b991ed85be120423151eb83de188c10151e9a38a23228f3c48323cb055c25f51e384920d8a8f0c32d08820f5a8efc36907ad477631187daa3b7057c0f651d983f2062c11151d790fa47564bf8888a3a7266c8e8c4b711a320b4468492d902624b433651cf8fce265e4cb88a592ce22928e6c4af0942201a450c9911141472e096802aa39307e411251c78ee21f744b191c5930e26128e1c1f1091e12ec10d91c1918e46fe4c88870a37b266443cc92910f146ee4c8898ea37312ec8dbc98f1322231a8dac1f701e2121410751b3891a21b623581ef0976036c4678205105720ac43651b183de036c10291af824246b64348987109508360fb8159041946ae340867903f2088c0c6818b0f9512fe0fb820c897b12fc21b84bca35307bc310846b0405469e0f8862b091e086232ac0b303d9194e32a86090ca54696204848b0979) (q (ReplayFast.packedGroup 6 0x207c007539380d24e4a991c5f326454db6037936c87f7135c1fd538d8a464e32146c23505194c26119930884871a6c12147f38fa21fca965c06f25953fe601e8ff8a51307e49445291853e4a42938c7d124e104de0fd813685d308dc17447f78fa21fda3fcc7d10ff10a2611a8288850f08d4143420b83ee082a108c1f70421097e119825e84bb08cc12e42598466096212dc23304b50a1611a82848e2b1f5438a450f89ae143a1bec23906f9095e1198256844307e4110422783f2089a10fc1f9043d477623c91dca477020491d53eb8c824faa9f2c6df27c9487e040921ea4b701f492d528389564a0a943c7d1250d48860429220a8731b04a09543788ae11441fa526b856a49aaa1ac183005550ce15a80b8a82714b4a09543183aa0b2c935542f8572486a92bc5d524ad09e6360822d281a09e2a16c077046a0ad419c8288a8570b2c05a54298ed21baa330c7450cc21bb2a13c03f09c550960b49423804603caa10c6bd281a4d02927c54709ae172c1fd48898d7e2224927930ca3df129c8f74893918a224a9d4c7eb0f91238614c93a8911308b4267888911c209e427e83bd0b5606a2a0fc3db08c521164bc884501fd507608a835b25ce0d8c066878706354ff636c93fca8374aec37754198096153499c54178e1e15c2a0ac6bf25d5504e01f928f2823482c271532985324ca2a07c299014a503695d86f0a47708d41f8923aa6974d2c37743e9846a0fa43708286a817190c2b8428b846a0a2c14483db06614dee11a937a89c7133434984e2a8130acc90d53ed80c21bc49f693f4a80f47fc25a53f1899e4fc2a02c31506c9500e34886f0a80308b413c53a9845a1b049d453ff86764b7a9b5c22d27260c949b552cf8d7e4b3a9fec7eb0f894fee08b809ea5bf020411a83f125bd4fe635f84faa7ef1984377521b846a486a9fac031037e02829f9c10b00554fc62da84fca4370f9c90d53ef8d224c329bdc6e126f54b8e41b92e30ddd4fb69718836a7d71d8c93053e9a57a02829f3c129036a05fa9e9c1db27a54cc604193308b2f165c30e456d8ada18729f2c4d70106175428753e38e1224be3a2866d12aa2604497485d80d621729efc2cf27bd4dde1679376801b003408053e192f6256c4ac52698c5249a29efc77f0e014f760de838f27ad25264c08948a7b71a743d153d9842606929ebc297078a4a34052484392fe210a4abc97912ad4f560ee93d3808e02ea9e8c0c102014f3e052878f12e7224c3d188c512e54f363fe93cb8c6e196a45cc9911172110a9bec6d526f94f2609481b5007e051a9e3c48107714f163ca87c4a75f4ebc9c953c3a77e02729d8c5b527614f0632f84faa77f20dc46288eb09f3133c27c53b1899e0a5c9d8418181f606029d8c6cd27624ef61e1936ca77707749dcc047016d243e470897f121e17ba489c06f12264db29dbc23524354ed60e780baa4bb08d492e53b3808e02d29d3c06f274d4d9e03780a512274d9c449485f825205fc2f7885f118a244a9d8d35509f94ebe080933311c94eb635293818da61bfa46bc8d7130201bc9c053838a9e4e0a9d5c03f0252138c0bf88d510b325fc42c523fa47e0452332c6650cbe4ea61e18278a74f1b249aa80a4a74b018c9b4d3690141029611680a4a7471c2439143e587be0f9418153a18f32118a9cfc6a70aa94e7635386fea73716ac3e4422384464b9a9ccc12902fd4cc636a84d70a8a4cc292dc33924b54e5e33e867f00554e5626783d1267e4db49aad35511d14df6353937ca4bf135c369854524bd4e4e36284faa7230744218538f832607aa9c6c0630d914e2e32087faa7130adc3c286fea70f150438043e387ba0f8c2315385930224bc33648dd846a0a2a40ec81d11b925d64bf8974a7071a9c381538191c64b2a9bfd36901394b461168061014b1b2c96840a381460004052537d8a821bf29bdc3e905154de6266803509c549360e8924ca6ef1dfc382537590d221ca95ed2bd11ad4dce01a85dea6e31b5c15b936f8f121bfa9b6c22d0d9a09e290fc6d7243d4b663f586cd045a133c96c87c90d0216ac3b284fd063a4dae474935504ed4da641b9367918a23ac96546c9899e1b242d984fca6cb0cec92d536383c20b2c05e536189624d7e3229274a6bb250c3784945928a224a994c3c3071e4a34994535b8d820f0c99492bb269d0c0e188830308c54d6690e88e2a6af1f243e586d924e54d5648e88909027204c46a53538db21fac96c93518d021d929a7c68f0de117262e485c58b8a18724afc8930e121da4462895f0e894d36378934ba53e24ea9a4c31104124c122efc4cd0d3a138a2eec5dd0c26177a9a3c5f7268b162c2ed53438f2a1ac4345400580be05fc00280a0a6830f449944945918a2514376533f8d9216ec27e533da61a018c4a1933b814220d648e8834a673075c03a80ba87f71b7c03c850e87f30fe422783faa66f1a94381529184564a42994c22d26514cd611683c5053209e495d86f2a66725e442253318b9a143a997c0150022068a996c01103494cae116829704ee4b0405053298d8201ac13c485d845a04a40d983c304f205fc44783bb92b621721dbc3bb088e0eda993c1f10c5212743f291bd04314c9631d85010bad4c8e3198658a437021490d532182b2169a4bbc6350cb51ed633687b5125e26044bb47f38c821d443f95223895e) (ReplayFast.packedGroup 6 0x451483d914b28264522596c375026d2be633090a300f2510c99592f907f61bd485a8af900f24cac1fd80451659428e85a90a32879514e3be86fca87f0af403b80b8a14750fc35390a3124d50fea1f90a38cc242d403c83fb25f24cac85181dd2875428e0d7943b03c2166ca2983b707f2426484b90a327ae35da37ac6f50ac550f6a1e90b30a2642c2a1ec07925f250f2409c03b252e1afc4095455856a01dc9b5540f8d7e01a401d8813252d429647b88d8a067427c84c909b214a425c349806712f92be6a0790ae8deb40d481986f515f1428e8339099071e428a37ac1dd03c2166c85a944f0de9514e85c9069215e42fc99490ac8deb0edc59290af20d20e3c85f46f38dea197c37952078c72088257cd0b5289e2be4819866120ff2cf45a0d0b3216e16d48434affa15a42bc57f907f122642ca356c6ad0acd2bfe1e1908695f340cc33090b500f20fec99594430aee19043218aff03c2513c57c4affa16a1984819807907f64caca21850f0cf619fc33785770c262bfa596c0b9215a108ca294af987f22be459e8b2d168205ec3d990a495ff2bfc16593d30b4e481c8569453a10e43041e88dae95ff513c02584d503ce053457f544d8f121c12a20c07925f14e0e3688574a067510403c80a7206615d43689382a88340cc97c86a70aea1b4437e87770acd4cd63228226924f249c2ba5033a16a40cc03c93bca06742d481993bc9e033c04781861ca28305f4007c3bb001d40ce8198661216a0fec995914103c250ea903c41d0f5145b62539206a2830fe485790ad27ae336483fc299217140ce85a903309ea4ef282dc643044140ce33090b505960ad483f83fb22820fe482d9033209e0f44a278b30a0ff06bc84e933522d2510489c81dd0b3641fc994916ca28342d4a2786610a1e0feca21867f0aee184c15a82cb00961354a298aff8056033c172944c95f30fe457f8af9160a1ecc8a993d72281514e16582b5029a04dc2278457068a51361fc90af215a4f5c58d832521794f5e1e183c521494f069e084e08cc3514c03a93d725f21984023804b2899514e03a866128a3005499e544d83ae5132a27d03502323ffaa26d3df0b494f5e330801500ea4cf403a944d03aa075c9eb90aea89b01d43308015015a4cf2a25d20b28895126422888ca88f18d430354458d261bbaa21c6db0a1d51068a5851d228d50fe9de90b4a87b42e429490b08cc3198403a90af03aa0b2c05d543ba17214cc85b542ba6aa4db2a13d23b2159198603a866101764ce40e793d725f215d49ef89270d4e16929ebd0b7216a42e49eb857526d614cc856829919cd4f5e85c8533284d1986167807527ae198291ec037102919863308075216a48f485b933d025a41a40e08bd0a47b50ac14781af216e40d485c90b300d21afc27d929f247a24ec3798581167d50ae03a94278a1e4f9499586db281f40d48b9d0b9215a43048b990bca7df04b499e53df8c2615ca330c66127bb01d49ebc1d7016d4ef685c851d2165198633090b4a76342dc28d90b28cc30a3c03a82cf056a4cd49f286610a6642e29d5c6392391483601d8693241a4a5a99ad33522ce14748b753958c6a15da9c4c57526d70cec9adc6dd05114d0e32184b123914cfe42b800ea2e7019c3b691b08cc3415c8b7913b22e6019c33080a4a67b06940d484a922e3190c8e446618d82019c44888e90cc2459c28e84fa8cc3475449d888d12ae1b0428786db0cc245c299ac5330a3645a2995c6e30a1d4be636a850ea5b303f440a523d8d7e13ec473890b0be119863b683250cc147ce36c92d8a3bf06d49d5485f836a217a145c2b3051546c636093349323018499549878a4a4cf24c0c23325f125fe23a91b092fb1b04a07497b8d8a4daa4bcc06127ad259e03793b092b70a649ad4939846a48f249bc47723e524d603e943292670114a15493180e650aa494c52127dd249e36893de923b01849ee466580d6199248dc6a32711246626a9342922f01bc9ca4915899e4cfa481c06f27791fbe3c087ee811f08ac047420383de080a10ac1f10429086e0f8821a848308ac12042478456091a122c22b048908160f78204840f07bc103420183de080226ec4cd09b9137e26684de89cb133427248ff8802477a10cc1f10431085e0f8821684f708b413d4273845a09ca27ec4cf09f909de116827684eb08b413a44ff899e13fa469c52d284d21ee469887a90df234c437485191a6214245ec929117904ae494812a80e324a403848c59252249a432c92910c920664628818903f231440f4841918a210241bc8c5106d225e48e88969037247440d48e9923a23a2423c91d108d20fe48e883e91df259c477489592ce2252427c967109d1b3e4be86ce91db25f447648bb930e22ea411c987104522fe4c888be915b2644456458992b616221b8c95b06e123e64ad897a915325e445448f792f223fa41dc981107522664bf8898902325fc40846cf92721b3a336c9370cd923d649a866c91e724cc33648c1926219b2308c91b0c2122fe48a8610917b246430848bb922e18422c4c9030b11157647c855c915323d42ae489991e6157244bc8f70ab9110e460844290a722f4221482f917e110a411c8bb08850dc6454837085bb225c16e481991320b72095c853025501c641780708087208c021400f9032003a408c811001d206e40d800e903f))) (q (ReplayFast.packedGroup 6 0x2d20a2c66103aa076c85c8067045a06bc2668511216a17bc06890871d6a41a401f88d30252235446d881110ae242c06381448bdf14448438fff0bde41a2324c6610a8642c22f8c045016904ee09d90b88bdf00fc0618ffc8277211409d4145a79205142f885ef08e2188410286490b6222fc4334845853242ba09dc6610a8601e42a380ab0a2242d409d8845126624648b79159241a408248cc079126624648588cd521713ff626681291022407a66ac0670d821a4c9478279127a24ec1de921d23aa2be413b8ffd064a4144813902b275240b248cc0791266019c11690b1099a24648118119018600ec66a901f91aa137a66ac843102203fc09393d892331b04349928f282609e449e83bd243a493481948458cc2150c2a381af03b642dc2888845216904ee3308547216e42d433085110a86151c0558cd5209e04ec03c8067016a011c85c86c112324aec80f504f80f24fbc9bb8b84a0672be47fb413b827640cc1fc904f228a454c8a590518d265082827d3d703762df209dc06700f202d400a8045008e06940d48213077a456c9de813b204604645654cd58cc2019c2a180ab0a2242d466a904f21721b0480f893b23aa42bc470908692331b0448c88e12136504c833504f835e144485a81cf108b2c3c85890b9108a41a266ac0670a86144466a915322ea458c36093bd28264f5c0e7908499ab150c288904f20660fe41e885b719a9413e36580670a86151c28881cf287a0f1485893bd217102ae16780aa977305c45a141359d361bca055d0b901560b2c14786610a2204d4827905100d61b0447083c3112223a413c85110d221a4c82c90530b36150c82b93f120a904d60558661216a04d4856456b89f61db49a54135859604d45dc82cb228a1a4c77e8efb0d82019414785110de209e4a10893b077a454c8ea929f04ee4b2c1929147229e1b7c2b54bb98d820194059828f0a2223841e1889123aa23a449d92cb177241e42a393bd22ad2ee60b581bb251e407c1fc91630b6e2ee283cd3bd22b1407e37886f30d221a4c3b6914d22c104d603282cb01660a3c28885430a9a04d48a39149122e4b2c4bd891322a64a7c8a783bd0db224ec494924122a104d6360806511c20f0c44888e92596459c0dd81352102407a055c0ab20693a6e49d8de1a53e4b2a055c2cb051e198428890b50156427c84b90990d823a6c6f08511213a4b2c94f893b12264f5c1de8067213e1bcc3b391f3214d3a6e84f90970d82019c1658e991d360a3c28885432066426c36f93bd077a37842b5c56b0c3a0b163cb87ca81571984059828f0a2202ac162913b051e41e489c913700d244fe35f84fb0d264d3283cd0a300ce0a3c89f90792801459632291c8a29b457c37a9164a27f22448ea88e912764b2c8ab8f058d261bc2162c0ab058a1984059828f0a223c1489dd169227a244c83cc3bd034e40a632185729e0b0b2c1478511216a3c148a391350d7e4b2c94f893b0abe406c8a64f05851e1444782913900d21afc27d929f12764d3c2af913e9e0b428c782501b8d1e1dbc37741358abe04d2782c067051e14442af8135077a0f1485992cb12f64a7c49d86f3269e1d9c8bc917723e645ea09ac06704f25004347889122d623a496540ab8cc202ac05985110a8e150c09a4919a2961b04a1e4135851e42e409a90ac908b234c46d921d121624f42f885810de504d6033884522b24ef41de81a9034e04d43218f071e0a1872422c6c100ce42c49de9413077a06a40969068858b0b2c33080ab01660a3c28890b5058a40a480d88452032246489c940f226d2466116907b123213348ab5019a03e406480e92cb0d264a7c49d930c9233030c03390a320f6455c01d93b0908b144414780b3205202ac2a6913b12320704422901f20323fdc09693891225211608c80c322e644e483c80690d7e13ec97a88e5042621128b9d07b2165406e8a3913520f6406a89dd167227641ec8105029a2d244f483d90229233420480f901900d24e9c35f92cb12f6244c815929f204e0ef436c893b035224a49a78029205240943878918a103046456e507b80ce030c08c92cb122623941de9333034e084c07f42c58cc202ac05985470a8645ca09dc13b27ee44d48a5943920f504ee266913b210240848b7822d00ce00dc08c80c315f2235446c8811107a04ec16253f7838241e47fb9083241b1b0490653bd8d2609e28add15b226e407403386c1280204640619448a7632be446a91d5102250040939389877a06a29bbd069215e070485b5173a67a04b409a85a48cc3198403b917326ed204e8a5901b102645129bbd32b271145ce15a8660a143054c09b4af980764a5a37ac79527f91986330944126ed198681a86f5017a428457c866105960a3c84390b3215a515c85750a18dea02f457c807928860fec16591732169378684f90972142019c192876d04ee22348ea895712764fdc3a24af98dea4ec46f08af90c0e51344bb53b1859e3782851c6c10d9a45a26f0d0b5277a01e4a218af90dea511c2bb4aff8da61c0a57cd0b5276201e497c943a8deb378457c90a30dea198457f9377a6ee15d257fc04515fe50ce03b943295ff078457f545988fe12fa83fc4a3043d378681a8af92146198485a8575257e416c83f945901f62d046aa8de10eaa16046f154599682329aa2bc3c3122545ce8b990aea87b) (q (ReplayFast.packedGroup 6 0x1b04030901d28020da4249832d114a20baa1ec03503864fa69f485dea8771aa437f4e4d80fa3932a1cc8351286508636086f0a8271b04947540f9172226c17e53fd806214bc27052d9809e096a335c8c7097505f6418885923aa20cc1169157078604a4335827325b205f29fdc4c308c54fde46b84e0a667014c999501f8d42407a9f8c63f23914f9e45b8414a1371ad402b909aa7b3014c35983af04b94f5e34893c9806206f44c35137813e20d489b47138e260ba29e0c03501414ec63b386f2a75313142315389805e01749fd53778b9a14fc9955371857e0ea412e535d805e1aec08e92e38eda4b8c04f535ba41613822e1c5c70b86187242bc85704894d6641a935ca69b0c9480e534b8386028a4c0c98101e54ce60d880a08ad71aec2b5509d85624272999c2c70d524b961d3825c8e930e3497247478d4a1bf2333c7470cce1d22972c69f0489494635084e08d8b1b14017811d257148f636a8700a4730dcc1fb520da4a2105242bc857028d47ce6f08830a2f71a9c2a58702a2f31b542a09336a2ef021414551758d8e018408d8325013e4b0413b51738daa1514381516f810242728b5d169051619bc12e825b072e0c04198846307c20a128b4c30b0742095a8b3c6e30511458e1808462a2c301749c992b701390c5e1d08316a2bf01dc05d4839902220e406f4b7d87862df28aec4e124161bba8adc03f071609128acc55100920b2499c515780d60f0ca0051398082145c89c8244a2a7415449e515186e6129c1fb514f8cde096a8a6c6a90a92452636a8702a28f061c09b51458592012403b909ca2771aa412d5139a48624f4986513792861bca859c58b25c9429e46f88210489429674d86ee862f0c5c12b50a38da2514a84fd29d2422138284ec6d70d52426e46e828904ba47bc12d50998d6a097284bc6b504b54216a2a8574801f003c0bf5083861a096a840c1b520fb1c442da890ea0f701d40ea80b4a0f3012412b50698d82419e948869512e1416631d8576a0af01dc15a80b4a0ab490c122505380f2152405c504f8c8649d242bc857110540ce025854f017140b624184bea0571a54378502791d2250c812c6c11e09407e02084e0a03b1b0414d8276a033208c45783d69fef018414d93f486870d0c36e92389c9b0d0c9ad4e4b8056065408a4cd5a8962be25dcc4a907ed05f609481b302f91c4603693f086130c24330c7110cc123f601d88fc9683227c41749198c9e22ec49048fd8b0a23f447d921d253e4f02485c3730761239e370828891cb179c5a148e185ce1a2a46dc6130aed20562db87b690271a949b847778c2e15ca324d359272502ae3248777015601dc9b584f50ae91dde15a80aa8cc3032c1744649815601dc3308511216a0ad4859936b0a92150c85e90b921621aec3b686930dd61a4c2f6c93d243a13721aed20b0dd5049e5f085e71be9040e36886a30eee1bfa07fd0a50b0902ae81a90ad01fe02ac093810283031dfc95541278cc2154485b90b50cc2144496588e712160d740c085490aa2049ca2785f100ea2d042f6858121861e246fa41278cc20d740c08549024e407a0c0c5110a9215440c090b687c70c741af4181835e4b2c475889311ce0eec471921d0d9a019c1f185ef20d2076c0e790af210e2d041e181808bdf238c26fd21d07b90f8e1f181cf210e16d45a143e3a0d20f7601f84de86bb153c858412780ea17ba081c66101fe152485940ff81fe40d2080c4ab08c503fe1ee81010156198485a89190aa642b428890a321664b2c94f893b0c9203fca2790b921621bd434990bb0dd60c543b388db06c903fe28890a3099e4b2c47188eb11ca4ccc94f893b024e42e428892cb253e24ec472933311c6487403390a30dea0d741f1810301fe0c741928003252e45748af83150ef60d7a1f1c1e115ba2ee4843435da596238c90e90b115f23ffa093c1e11126019c11680750be2513c66a86f5024e040c07f831d064a030c7268e4b204a409c3bd902d099210d41ae848108660c141f14127a43a019c1168213034a069c97a8127077a09ec07e88151026407401f8ff690272be401b907c8c93204c85c92cb11d6224c85190af00ce1924470909a90274b2c472933311d6133c033822d00ea075c2f8944f1026335414c907b2031408e264878106c5408626483648c931a4c14c86f1127a24ec90e864915f201d40eb85f1203124662a690b687bb40d485686610202178c2a980ab21460f7448c90b899ab01d42f89023018603fc10981a525ea049c8418037103d24663308511216a2464a2790b32596157c94f90bb12761bd248cd0b50cc2144448c8cd5203f178c5a08b429ffb21a48d44cd580ea17c4a2790b3099e4b2c47188e52666019c1168fff018603fc10981a525ea049c91e9068923319840ea81db00ce178c28890b320d22d0484392cb11ce0eec9f383bd07a2430486193a90ae90f761ee90b88303060413d46f58d1e1dbc37543dd82020f72324c06723aa4a7c47092cb21390f76330851100ce42cc85792cb05324a7c4bd93a7127642f48608929217e1bd48614101a15a040481a414587ba06a209dc06b11c104063308547015604ec85b866100f2144485a8649028a24cca2790b900ce3ffc0618af90076235446c8843107a23dc08080df0b0a0c74175876706ba236e26490c2908b0eac2d145efa8a2) (ReplayFast.packedGroup 6 0x38c2738d5631c25207640e93da9ccf39c41508e669d333aa41508e98aab302ac7094f179d820a8c76d4efbaab2558277bcefb053a0a5c77b4efb9e2e0a4c77d55639d6e0a8476d4f3b9e760a8477d5529854654a2791d5631e460a4c784556385360a8477b55619e760a6c78b555b9c360a5470b555985460a5c7915531853e0a8c70b55299c620a747844f558f0a1b5c7aa539783fa07e419c81149e97073c05a485f862a03ca18cc6af0632096a055c85f01563aec48dc6d7123502ae0558ec1051e0a44ab0485f81560a3c7608edb053e5582055c28f0c2e186c05581af03c20754aad9529046a4deca9985db2a62217c9958f4b1d2a3b3476b8eed00da243a42fc23503aa07840ed81fb03fa144405793970056237426b83bd1d2a3b3473c806d1dae16d442f553183c2185c0ea861b26f6176ca20952eaa5302ac0ea81e1051e185c30d95312ab21a8c2a49529288154c6a989558aab70a3c039807700f2556caacc28f2ab25586ab08eb6aab7185c081857881570a3cab080ab03f607e474a8075034a068c1f583e71d6e55643c2955aaac30124a56555b8e0a185c30d85490aa2175a055c0ab008a555e0258562815705ac14795571262556c05d85f10156158aaafd5591d6d02ae30b861b0a9e1534a9985430bb208d4aac80aaaabb07ec0fe86830d0a00aaaadc07912621ddaaaccebb052a3b6aaabc28f295b0c3ca565555a57a4fd29b8c6b326e1554e46a831d2aa5215e34f839310ad554e8ea8276aaa3276c06d8a34a3af475c94e554f808a02e2aa6c1fb03fa08d4042802aaa97185c0fe81f9022a0cfc2b8554983ee07f4aa3c0f32a8b01442b05543854606dc05155418daa1bfa99fc33900fa4dac99f553f8526027a66ac6c70eda14a414a8cd4aa7b18c410d553b867e5492a9cc1fd03f201cc08a5537a2ce159a9aec68f05361bba99fc6171c5215c28b3c7871de53d8e2a385709cd704747234e558c4611e43ee4e43a38212e2714c08522cd382629b869505424d72703ce091c0e045c08c8e289c0f381c08d8e549c133824721811d1cd51b1628f86c4828f4cfc0a34f558d461c024b3c52312cd3d460dc85b528bd3d2e7a595370a2e14b47b14f4b9e963d542908f50aa6f3d9c28a8f80aa6b135c2b8553383f607f426a804b005554c614786172a5f040c2b8552d8dae1bfaa95cf5b1e82177ca828f9caa532bfc2ed42bb8dae0aea915d22b0e650aee15d86fea99b014ca665527851e1bfaa92c6170ae121160fd81f70c3621140b4552383f607e42e681a4aa431af4378551d80c60a74a8e551f852e54760e180a0a72f07ec0fe9396aa37224447484feaa331da437655178a621382a8ac61f087718ac21d53998b560ef402f81b12731544e36b8288aa23172c1fb550f891e12e2a86c6bf2571542e0479509a48624f4376550782e2085a487c5b3121e1b2284dc6e3010a426aa82c3a904b1540e392872b0d150f4e24583d32a0312e4a7fc8b1119553f6064861d089a083aa7dc62128e506760cb819d005553e631481ef0c4222eaa7bc58b0bc153d62c585f50b4953361d794cca9e713542b054f1812604920cfc4a90c7e067c93a54ef8c4e18a46ea54ed8c42535aa75c4a90316087a110c63f031a0882a74c63f031a49d2a73c4a90336087aa72c62129ae486432754e38c42535c90c8650a9c3214449545078dee141c2a954df81da084221dc21b05ff48c432742fb85fe10ec17d54dd8bee531aa6dd1bb237e1274a59821b0e6a03d42bc54d98c7615e2993c58b0c7614042fa93250bb21eac0b59326a9af11d406d8204a9ab18a43158ca4a9a712aca68c6410fed533e0ab83b6a99b1acc12f54cb82b2082aa57c483295d53263fe94c38ea6530aa5ac7c32969531e0ac85a4a98b12ac3e554c3895e1fe28dbd1b70fc953061598344a97f228419354bd8dc20a1a09bc593026d52ee23d8427099552e603e8284a96f4f9499583f4a96b064c1fb54b3893a18c43f354b181a20bdaa57c157042152b6357825aa90704e4a4153518cf64d42a55c47b09954f2e40093caa9531abc12c48a790f2229aa53c263064d529639e87e2a9470b5417e54a185024bda396c81b11e91c9e39687270d15242624887e48b7f24242df549f84761c5c18d549d8e7a1f9aa4dc27f07e552668f487dca92f1ff432e5495850e48843ae8574a9271b7414354918b1e04daa47c6af04b9523621580a703d5522e38b87dca913055c1da548784920ecaa42c58b0bb1520e3ce83b4a903098c1ea45fb8bf64a4aa3fc15f076951f63009292a8f71cf4383464b9316231432547078e0e1f9aa3cc80312ed51de31c91d8a8eb12743f291bd043551ce09f8202a8e3059425f546f917a2662a36c2ed104551ae3d987e4a8d30da445c490992122662a33c86910c151960298256a8c705ac3d583f6a8c31aa412c50a9893e10842654fdb909e21da7dac4a7283e0d127d9d0a91f6a01bc0368fb29f6b42a47ed806b1f6942a602f806100c642a2a2fc0610a461b3405092b709f951760e792f4a8b71aa4024825aa8af51042a48193017551062a49440a70f1a9c9c354538e920e34906521180821d2490885dea39701ec8e554518d9a09da097c12f06f9512e3898462868701f41a154498d2a00cc4198831248647540478245203a11bc16a882e8013028400480a2905f)))) (q (q (ReplayFast.packedGroup 6 0x1dc14242a9909e225409282a901a208ec18d55c3901e570cae4d22306c1570e28882eb2b8e0a3c12495c2ab8f488c1b155c5819a0ba2ae1c4e721ea389486155c189ce180c2d455bf81a2159aadec64509621feaaddc7a312de23caadcc16504211d7e3af868aab6f1eec34555b585c61c52ad9c3eb24e9531e30194c6ab6318bc10d55af81e2159aad6c2bf063556ae07a91c8ab5303ec0b78214ab4f1d6438a55a5ab1e316aad1c8d1097556862548462a107013c841559f89ce1582a38c48328e156760bd862f0431566e24081652b3303c410855978c46535aacad09704b601242ad559389d21adaac8c4e70b51563e8f88623131e535aac6c71f224d562e22b831aab13520c62d42fb84760beaac3c8a1118d1d363a6874f0d152ee61b98bb8aaf7034408f417d80d605f2a3dc49b28f54fde2bf93f691fb144c47e516b855a45aa4c0c05713015536abc957aa5f7145c97d4f918d9a3e427adc51d1eb5547e3c3881ca6bb1b049ae54fd83ee53f2a8ec0612a3d4ebe291951ca2ef1b8c8bb516f80d24eba2b5c51d0ad544e635091389f430ac48b7452d8a5a3e8289fc517227d527624d949ca4371aec90d515baa9a456aac2c6912a413d9e34f8f66a96b12aca5a54dd8b165372a83c62f2a0d51d63189474a913120ca44547388e251ca004c02f0011504e14c9412a90f1204a434ff78a723fda9a6c0612699494601c9250ab0700fc270414582660512095c1f302551626269858886e308c41b842dd845e0b7240cc22f103122a626888a88abb13442ae489789a2225a44cc4d111314ca60d99328aae318c4ab8546b892e51aaa0dc47928353d5615b8f54a8a301bca2855238106548a9c3c6d5270d4dce2979372ab0300fc2ef545d80ea517218bc04f062d45a615f9168a6ef020c9bb5349809a4d2248ac06d122955fe25193aaa40b07dc902557d88fe0832ab4c6432ad1553626b954ca12f015c84b545b8592516a995c08526554c2602b9308aaf71914943950923b21b643e55577893a46fc8dd9576aaf3128ca7455778c6255c410c87ab02d6176aabac4bf041e0324917557382c60842ab8c49d0fc9520e23c862310d24714101948323b955be13e92f6a8d718b4a35556d88d212d2ab5c631237e46ec10c83c70fc955a62568113044d559e2b8861d2acb1b7c2e8850eaac718a432746ad8d5a158aab0c80f2445556e4079286aab3189c310864eaa8346ec3f387e30c1e0f2c45c552f880e12f20a3c0c3006e051aa95c62f02e2086221cd1bf118e21d44588409087212d2a94c6391006196aa93c64f24ca1f92a84c64509621fdaa82c18b09520fcaa14c751250d506e3118204a7b7159c9cbd3970aed4ef603f92e6a72f4b9c03f85709eff1f347bf533589624cd29aac48b05aa12d4221933f877e0c9a99dc049058252b297dc693261a00d49ad52cda43a1382950c0330d2a261a80ec0612039489e90e901ea4371a3ca14490f80da06ec4875179a16651028adc541010a427e85992f89f430a649de4f9d80ea04b40e781a89f231c449aa91569f0f05c40b98c969f03391c08b8e629eeb157c76f4f67872609127adc06f0ad53ceea8482449e470afc1da4f0989ce156a754d41b04ed3a661e182789ccf1ee43454e3d80f606b271ccec71dae14547664e258d423892716c16f1d293896020909e92f701bc4bd4e1f80424b3270dce17037a4cec4424e178d42456a707c87d10b205fa443c1af110d25d695084fa908b489c3ee4319a42a1f72055c04f0631003676f80ab0019207626488068157207430b88450daa4bec05548458f0a1a8ca93481d8f0a1a8c147938081570a3c081884501561a8c738828f1e524f6c7c38fa1052e52b41878e591e8200b412c8f5b2a0a0dfc2978f9d103a54aa422c28f0d461e14a9640ab8f0a1a8c147952d015621147078e1b1ce238b43c286a3051e185c22984590c364e042ed83fd1c7a0f442db8db4908b02ac70d828f1c3e211477b80532959211673887850d460a3c0fd86170c3607e49c081d11d3225d44228011034a55042eb4975877a02ac14786a3270238f436593331c2e38b40fd81f700aa399c0b48e3906fe1a7c3c787a312d225d43db937d0b66389274cc6170c3607e491a81a70106175a70fce710c36387c2d38e67851e185c8bc952e9cb3015ca564e1f9ce2186c2d2400d9dbe0034357828f061e387ca828e71295a015c02985a89c6325bc3d1481d8f1e2072006c00d2ab1217e03e9396801b02ac7548e31001a004403e8e671d32045c42f8e589d330a3c7388e1f01563aa47918e991c623e0400680851ece16d42918f09006606e402f93c2801b0a3c7388e1f01563aa47918e991c623c240198f810372017c30b861b26f63e442ed8f3b001a20c404e85110a464cac7b3400d8b6e06e402f828f253e210c42c938d1ece38a49db831d06720ef4733800d02fd3cee0558ea91c624e5c733811b1ee93c8e0fd86170c3607e4040923b07ce486c2eb81ac9c630a8475b4e1f81563c8c70f95291e75387e70f95311c613c8e055828f295a3bec14780111e453bee77d8e311c360a6470f4ef79dee385c70d82911c3d39c6055828f0c2e556c73886a3267d556e14794ad009e015c2b150218f0e408242fc1f703fa217a9edcf2905263c3299fd1732a5d3c8e9b58617267e15da754cf232ab6) (q (ReplayFast.packedGroup 6 0x591e12482d0a9bf0584a6f564586e6120cb21c15729120ec4359964184b6013c108560581f61264ad855f5aa0a062cb028288abbb10e46eb5495a97252529bdd0392972431296fc2632189199e4c791dc887302346cc8dff25be199c9bd84392bea19043a895dcac77227c43555ddabb6495c23684bb118e46fc92b85710a025772afad5f5096219143a895bd12721eac0fc925708da1f441aa963d0976231cb1d94af1d7e0d9c181563b86aa12043a895bd0c8a495c23684bb1192231c45688a12c7a1eac2bb8d670ae203d436f85012c761f2c1bb9482ac7f565c61b55f5a4ae11b425d88c910d2479cafa563d99ea101c6dd563b986e2ffc1319617a902110419355a788da0ddc3ca8463076a0b4c09c832d114621a4b0b44398cce37fc6cc808d25be4dec3b385112b4e1d44b0f90e308721e1c3c490e121be1c2435d874312ae24fc90d4439a4ae1fcc3d58d671b762f7465c816f087256a2ad3c6671bfe366404692df26f6495c236864509621d44ade87ab1272587c25c88c72b4e3afc86283672c5658de92b846d097223242409483186e306c131835517fd569e3a895bd096219140fc87d10ae21b7c28087cb0ce61a04ad34a45948a1a2c16a8a5a9d7f22b493a90e31d7e43140b588b907ae0c846a3537ba6f658bca6987512c6e58acb1cc6410906055c9cb8210ac6f0dcc23684812c6658d625d88c929063162b19c48109560dcc3e881f702ae118c1d88307042158c60408288ac5f19148ec54bf891a49fc16a94bf118d4dee255846d0ea24dec32087fb0f8658729bdd5bd0f821eec9bd959eac57359c6998c590c4646caaf8c14f02c200aa333d2df011a36646ff87532be258ac333562d8ea624060fb86410ba215c2333c31d0ece1444b0f90e321b6199c4ae89010b0558ae8f3962986965896699846d1b7631642459624ac3f36ec2048bdcabe34b7c6ff808d1b320d2c32093eb2c3e588469995f12c4f11b465c8c59091e5896acb9623a3fe12eab10c18b2ad1587e9f587c308da4894b0eccb91be62f74247952b2c2b470425d55f186e61f440fb84832912055c1d886b323f257c2b08d1dd18b1583e3ce92e8ac130edc84b85a8a5d3120c97455ffa382086a96fc46d011a36646ff95ff101e4b7c94394d30c8212ec3fc88c9089e111425594832c120d82a69c48d091e320296fc80f29a658441b087d10fe23bcc240960f06c6092436c846d24ae12ec464886906ee1f2c96f80b30bfa5854a67961b876e586609c9617a3d63162b0ac39f03d9584e0ce9274ac23534c3f8880f0fa20d841b98ef30902583e2318303060a159ab06d27f1acd582e07d8cb6a9a7203ca6986410fee113c1b0846d24ae12ec4648481290658261b1824907624b7cb03c15718b14b7e5ee90e9081236ea49cd2df1272581603e9334ac0724e403e916486870d0c49c8081044d5806068941aa3c7478c1db55ffaac237faafecdfb1a66563c62c55fb88ae112422e88e097ab2f540bd8b70abf3115c22483b2820f041c01555e9a4ea47ec0d44db1977636c40b88c94948b290c522868a90cb219446755e59a2a10245c855c3895e56f416f81132ad20d1c91d834494f70dd40154a2d94f6101c516408d811a375a162c327079208520e8c4770c46565c4c787dc811b37fc6cc95c303a20ffc236808d058a0d6c20d9257096a232443494712be956de46488692b2d569e2419203255f47e4957868aa6f72acc55b9502a23711b4ac984b9118e23248df91c50fba182431195e9186d42f63ce83b891f7057cae0439b8f8256da162c787244502366ff8d992b8607443a8808d2be60d6c20d86410ae2140c28087d10ace18749cb84b1058a1fea046c7510c8254d43b383ff0fa2144418e84af24464fac1a785772be603d49bd85710a061e2419995a707360e8424195e52bde160c47d89530cce446c046829521790e6e901839b08c557de36f87caabeb34cc3cbd59718b117463e892610c3a1b7c3cb85d10f9557ceaa48566abe312bc3e887c10f762382af7d103216a0a5486455eda06e40d414a9042abd701442ad48e1a406238423155e996be4a045f95593891e122c64a439b87360e5c1bb95930d15579e027913aa4af123492b537b80fa4deaaf2ccc517fe565caf1d1ff0979578692683b883a307446eb526d84c640da0e8c72f03a1495e2458d46a47f0ddc23146f989aa135c2a941d18ea2074491f846d07fe19043c487f9091212d446391bf09560d2c3f986f70df2495c2ba85012bb6577292bc6410ff212ac244845124da54d424080f524ae4e5c18d525784661a2c3dc95dca47f1d443c581d10c820d541a59257091212ac91f8576abbf03ec10d523f88660ffc25e848101ea577c91f941d00e614142ac523f874e0c3491f55df918e46fc2fe95dd997236ec6f9817b042948fe91f85710a86159291fc1e50ab201ec280923ea4af1d443c581d10c820d2c92b85768d6f13b43d386b6abb7359c07d8cb8a4af19041aa84810fa2495ca0e85050ae154de339866f0f95495e186953722c50746320953506aa12043e881f9096250a490191630ff61e24240927523920fac03d8109086607440ec818303aa156c2ac802b24ae0144aecd58b0771575e4a58880abab118c90182e30d15574e67a95d181262f72ae7ce43250157364a98742a2c712041cb9162ab97) (ReplayFast.packedGroup 6 0x84217dc73702ae120c082870b08da27b424884bb1192485c8e28dfb05f634ca4f6c73702ae120c082870b018a11b491295930976232490b91c52ac237f469a82fb8e3e0bea39bc9ed06e6041438580c508da0d9413e956f2a0a05ac0c98deb091e12ec46388c9237e21a410c862f0e6d37ae6f58c78a3c756946fe4deb996e563c5f94d579b72563c61b470ba3ce1c2a53cc5010ae91c2e08280c508da1c2c24889ed06e629e425d4d29aae2302e8de821894f3129c46388c9237e46ec43496212cd618c453ad57128c60862152c6430eaa0a92385c0c5069e1c2a516c15f06ea595a4f6c1052c49244617b884784760eda385c105018a11b43858373108e57d443488c90976123cb108cba908f11b43a994b52c42211c43488c90976123c65c484788da59ac24784bb118e46fc32087370c5e086c3dec0f50aed1cdeb368c4e8e171c2c67b8dbd2bea47fca97470b8e16589c699470b8ea61914152c1130aed089e11c8a7a820b50d460587df044e202c77980c51a5203141a38c0b092211b425d88c910d2231c8dd91bf0fbe089c405848105d6031418e810521d20a942038db9186e325453a8a790c465954a0d82030c6254f4a59803701a6086407c873705ba04a440d42a599ae55ac634410588da124425d88c9238a0934b248481095a04141da9483029627b43de410588da355c2568213092212ec46491c5049a5924466889510d20b7c24082eb063a08e41ba87bd0c465954a0d87dd0e160344069871706360b7411d8847054a28b40898104854b0344083956903122442082d05f022e041403382a49aaf12b424884bb118e46ec66b946b19d6044c9444c0b890203141138c0b2cba0aa66fe837f087237ac2bf880b05be120462d86231aae36f41a38cf70dd2025c1544d579de634a677a91ee855311b4a9784071192233415491c52915302e06282272ac1263e4c7941a86871d8cae14227869603160628361018a11b42408227092212ec464834313de597460d49efa38a21a48f591dd02721e748f143438902479411384910686031423684bb118e46fcaa088c9238a46ec4058c0b049a34a44f795db196e325439e90e92b0e0f143f14d29a90e0d8a4f7c46d092212ec46491c5049a59244348239089e0dd43de8d5723d51ef624884bb118e46ec61b89ef28d6313c97f9288849b1e74b084227868637fa062c343299e03141b9846d2962124425d88c910d2577c8f3849108da12ec46391bf2a822324434966b08da124425d88c723760dcc25495050316098411a83f70f561b843f287e30c4a18b439a822701ea01f4a5f82891a521ef412654b188da35a469a927f05aa232443492172bea120c0ab94b0818b0314a1ac4812cb903163b3834308da50d46b48c1b0922031425d5435a99e0d0c60542e38faa0b8c2314c0b891a12041b9846d0976231c46491bf23764714a418c5b2c16302ca1a560b86e612a4a82818b07ee1eac37087e50c4a182411387db021e1e74a438288858b07c48df88a1058a22e2aefcd012b2e479c60d54cfa3ce533aaa0c6312bbd0ca6aa08328a99f533cb1555f59a6a565c62d5435aa7a2fca4a8c18928690316311848105d62324b2a8869238a506c8ee87dd018a1a5c4a854cf86aa533aad3c0730171533e1a18a45901258f487442fb8fb208443ce80d105f6533a1a1d1e72c560d0c5228373296a534c240846d0976231c46491bf2906597452dd66318352916255837309021f440fc9505031659c4901846304c21b7499a873505c257d407a810f04920ec4ac3814b02b6296c01543438686576c522555bac1635926abc13923c5302e5f980fb18352916240965d148a495c23684bb119221a48e28343118e46fcb2d87db0f3a11b440790e92c7a0924b0d43438c8a12c4ad584b10c8a2914aad83430e6a495c1bf87df087211b46058d651aae15fc25d88cd109e20a409187730112025c37396471991302e8f38a452ab61d742588735090207e43e89257101e5424a748c0a948b1d445225587891a0cbcac3927eaacf120423183b1049e4b4a605d5a70f952916ab3963306e652d4b17963929a611b425d88c9148a21a4b344a45918e23248df88692cdd0936236848d297e49fc60588c71192188c4508869238a520c19382030fb61f7422481390f3a1c5c38a83b7049a2912b19d56706e652d4b38963306e6359ca69848108da12ec46388c9237e520cb31567189020dccade87c12bea0924b33c15f0761559eab39666a9630ec411d94b1042159beb3596632c0a59b6acb8d28acd731e4acb8bf2acd33404acb8c1aac7f58fc68a5667a3ce58aab2bc18329214bfe08792feaacf0dfc3ef84392ace576c6b384812cba0d54b1e925726f6438c1909656ac2f22b44508263080e585ab32c6410ff1598e5f99605189d59860f380750171597e2fb858b264159760ab9598acb71824311821b17e5559e3e886452b7a07e42bb810f2acd28ae16c82db088208bc46491c510d2231c45682eb0ece11b431191dd0406506c34b80d706aa1c8cb1e894707ae52041ea806b025228ac40856598c461f724a8c70b10322544391565788da12ec2408c592cab232446381ef2906594e1b388b8aca3110419083d4ac9f126410d564da38a1f729f9c11127e5592e31184790cce080a086c32708820f62083c10d020d5926127815b076d))) (q (ReplayFast.packedGroup 6 0x1fa2b06c49f0995580e77d82510dfd559e25284caa5a71204231956702b64b4aae6d493297a1fd2ad1c07711b95626ae68fe2a37b1cf4aa091bd2965526e0cd949a848312cc12054a585b624b2a43d5a313190906acd8240a58f18b4a4e51e1a65e41ea85ec16f07ad27be0b59274910318ec25587c314890c863189280860b52f4910828501021772126c093012a338a120c3210fbe0c144058ef31dea09048f7836308360dcc248848108da58d2120c0c506421f7c182880b04820d1c5dd843321d10906062832109221f7c18284ff118e46ec464880b018a0d8c12490c3051e471424882eb06fe0934898869f048221f492191d5127a220416682cb056644847e790d5203a1b045ee80952b0a5294377488188da43a44f78398860b0d2c19087df258e478440483ff0ece124423684b51de6231c8df961909220ffc23684b51192471443488c723763bd41b9848105d60dfc0cf84a922c60c0c23190c3202e0c1401c91270d36091c440894b217a306ca438c4ea17b47ac8ee81392179521e248862d0fce1cfc39151e1a58e03148f052c7a58e0314874835523c94b1e19087df101147861aa8432a2cb011c1d84bbb9776104c2048cd697772eec2038b80979b024c04b8bcc9d7f4b1c3d147f1868e10ca190cdff06421fc4ab04a5b901e43a23f8c34b06411d0e32284b12c0513fe25e84bb08d60e665af8409186d0c8606282eb06fe589c3a1880f1de60d8c147824921863afca698a5b07fe0acc166841b059612f486a91211f9e231c34a86c100c237fc45088ad0482190443e91d5253e09dca00839906421fc48999341212a069c2d584ff21fe15bc88dd04d02364432190c4bd118e534c896832108da446ca678769196d0e6624087f90fee1cd43d5839908c60c0c1699017022e0cb21ccc3ff06ce0e641eb907703622f7252dc48121d2587c6b38373290e1e7493f83731192296c94195889d7f1d0c40780c506c60924861828f05d60dfc75f83ff05660b3420d82cb097a435489092571f9e231c34a86c100c22284456824110fa475413b94011bfe12c432292872a1249d48e487350f5605ac07a91e09d7f203c7799627090243a4b0f8d6706e612a4246846305a649fc46388c91142562494391650e6a03d4196474386aa1d0a49cc46d0fb51d0e062960d05d6479449c8743086637fc25588c7237e232443491c5018a10cc75f879d14b658cc94191dd18b558ce40487810c7a58a63e187fa94b723248e288c7237e477452d4ebf818a10cc1b9962709023afc7799163077204e46f5962918b53afe062843306e6120440487811d7e458c1dc81390c821fec3e18a5b2c5311ac8f54ebf8c2e1fec3e194888e871d9c87487870f121e0487090df21c61a3c35d87090e8625544a487229273031449c84331bfe12a4322927507d629163a887fa927307e406291e52c1a589c24082eb06fe3afc87489390f0e12a42318303060229128f2cbdd082633d2522c76721d242bc87090030f121e0434d803921be438c12386bb0e12479249cc0c5148a587c49c96372189589e3e68ef49d7f231c0628367089e0dcc92b8a452c3e24e432290e90f0256f423687ab1d7d589644f8876ac3731e4aa08d00ac33359cb0bd5411971584622783752c174bfc8e447e3aca21f8aafac63b2655577e3928714ab171204ac583b0ab9b572c8c055c383064bfa173c2e70e2956963d587faaa5f14042aa54cf81f60b12a58c8732c09522e31791c2a913359c65c96051be5518e12583b0a86b092c1db52898da656f249cc4b10c8a524c49c95bca3cb573443e4deb8ea2599255cc26101ea0c9a39bc6410aed04160ad83b0818b03142148737020a46d41b24105818a041420e8ab91b76589416f848108da0ffc24884b9118e46ec46491c510d246fc3ef88091de63164311941b0fba03449128717063632e41cb8ef50c6255c4198821907a2435255cc0c508520d8c39bd1e7018a04143ef88090e6e1074b14473787fe1074214873715721cbcb124ab988da124425c88c910d233d446391bf1ace4794aa080f51bd615dca498dbb04c6461455c8c58a3cb36ec23684910972233444a82632b0e1cd46f4878b012e1b9c1534a2b8e5e56fa39bc46d07fe124425c88c9238a1cdc5154deb8c8632e2515c24d2b810aa608c910c820b0314214810506ca46d408280c50852203c1b2836324460aa2082d1e7020927b63208751272d0bee66480fb18d10416062841d2c4a0d2c1bf84391bfe031432087510aee28ac227848105f611b41ff841d24ae10a425a88c90e6e471446391bf01ea52e4b2d87db0f3a0ee41278cb9042a05ac4f681e1020a37ac1e88dba9bd73ee418690c9023a40024f6c9ed01720792515c2fb0ea219043fd87ab145615da55cc119283528ae1ff841d085203d4082cdbb08da495c25a88c7020a23248e2846d24ae231c8df965b0fba33245ff8c6914560b124f6c07300f6079239bc86908da586217dc64107fe107421484b12392495c07a82fb1b751c2e0ec927485f71d44ade87ab08da12d44638cf5020b585c6b340c588da031408287370906055c17d8373094e52241d8879d0d661c2c24884bb2c82231c464827d237647141fa87db0f5618243f2470b8e6e0bec1b994890906055c1d886b304660314082870b2c8255bc125818f030a558455c802b01ce) (q (ReplayFast.packedGroup 6 0x59e406d82d52b2e219c435889f05ee08ec1d98367089e0dcc45c96830ffe0d6420547e3892646ec45687e31171598e2529662aca70b5417b4db985aa036c23a81ef2b2e219c435889f05ee24dc11d8db90766124cb295589acf60802205c1ef08f2102c06d82d52b2e219c435889f05ee08ec1d98367117237acb41440b80422e446628d150126102c1319588908f04e4423569980e602d2b4bc051260924464888dd69aaf0d9c1b988b909263692488c1ef2d2a11ecb4b8d672cf211d416a947f12220d9c1b982d51aae124c45c5697ad2e12943ff94baad2f11ec0f796951ace59e423a82d528fe0d9c1b996831172244606d84751136057c488569598b259e43ce8666ac6b58d45e25693a5ce004498256918962191493a968f8c8a1d44ade93e50ae14d5607a8a8b8c821d442bb436f89360b54433886b10d220ac45088b9109e227c464832d064e08c408f82fd05ee1d0439f806105261a6c019824510fa4754a00836f26aa2a2c496568da3d24772b45c4a323915a262bf8124ad0f190c2bb56858dbe1f1ab41c493093636f2b40c64323b159fe8df94cf2a8236f240bc817014159f669a8c7924b234c2333c6672b2d59eeb1d82f6a67f21cc43b8823114a4cfab3cc0211a65577e06d96709fbb126424d8cba9fb357142314fd19fb23f4414f8fdc8e971d2caef567788f61ffc26556638ffe37aab1fd63f1b7a3254b2ec867093646fcaa05111a2223eec862829b21bd228e36888a2ac8f0a4c8005467a8ce07320c4c18920b558f628085d897772eec9fb8cdeac730a548625607818a375aa50c18f294147968f28dd6ac0746f45b855a58946132a9fbd6631b754e2e36e87648ff319043fc87f70eae0e6a9bdc6dd05c61d928f0c26326f534a6318849d06e60fd491b82478f5605ac69442419f9e478484a40218482008412384a11bad091e1208021048e12946eb5289a5fe416a86bc47923d5091e1208dd7004213041234c1b983649645f942478042128c24f835706a6130c86b928924420a1ca4994bd2972572c36b8246a513008424f84a306ae59cc1a990d709864a22969c26321a949b607d926ca51343541318d66981712743188c0b29650086010963c9b8f025caee8dc680430d24010523786e60fca8d1d27500f647228b2c48102c203ac1085061816a17c40238210a0bf184c93a4cf783f2088c10f4cc9a5fe087a4bad2ab0dfe228e36987fa9027140438a410d808a02da010c021021a09046eb82b30832132414294b90102087c3f6d5db209904361208021021a10646eb47158c7615c21f8c481061a0e9c108410dac7233d40108241021a375a17dc073022a004c498410d89923bcc264835721aa3bd48b190c3052a0a4c8908fcf0e0a153c2a4910d21ea43fc350804127ee35941318db8804358e4b1e810d0fda0bec1b9823506ae1204265880507e20fdc37087eb0512008403b87150766204c98f471584a20c04187871507350fc604083f126d64e2a17dc37306ae3324679897505f631a492c8cf70fa231a424c82610902591c23182d3064e228ca4191b517fd3eb6726933492eb0d5c6798373033e33ac4ba8cf70c8a49d48e483f11c9a56f24bac4810c5a52748da899329062ffa3f6d63d09021fb42654247848e5364b374247848e4a24aad80fb1976536439e8caf0f66468a3f6d6392c7a0d5c0869493297a4e2c40242479f5a4184151905e821b58f4b1c8481048e0434b2e84cb06e60fd41ab88050fda1fac3e88975246e359a4bac37307ea0d5c40287c107e645944ba96031ded48de1b983f3031e061491b91f925a548de0fe8ebb1dc604541928e62821b091cb1c965d021a36ecb318cb9218a098c5ce809302de3eec8458075246e4592086d63d0902043426547f58dfe4aac36987f4a19f1b4c3e3410dacba091cb1e83572c7220140868dba84d301cc05c8013022904366b38cb904c603ec86290371bf61904086816b02f60f1c6f990d30fd6433c13496070272098c23c862323d621bc4c687dd0ed64322134d0c503ce078c2fe82692b4d043624a821510ee21d445288b1065e043439a95a4aceb17dc0f35673a512351a997d32f00ea02d2b38d41b235a047ab37cd471aba35a464096658c5e1274a35817b18154a266dc8c951b7a496624c91bca227444c14e82972159444e7dc82911f6d44468888299052e3f12888d0cd05463ee286bccc919e6335c6348cf7092646f2123d63d2c7207e4123837307e654148b2897589020dcc1fa8357099620143e887c108c60c041d98cf524b24c7a135d11122261da48874247ac7a0d5cb1c82472cba36ec6b394bb04c64314402826b1f720a8c14e90cd215a094495592890dfd09ae55b848103f23af490195c304d3093c05790ad0e0a0a7c8664247ac720bac1bf9665173a33246a3809308163eec86280bd209e09ac134851122ca01d41ba80b52c3200b4127804b215e435c28086a1048e25d486c5665acba59946dd566d8afe048ab34d2ff06ea118ab32c263218a598e2058bdcacbb58e467a5165890201d48b280b4aca3062cb289504acb7190c97f8576a28746047ef829d2285570e32192752b864722b2ac29f215959461fb86e1051201f410f5165849e4592b23c85f1cc5590603e8081206158f61208dd6ac730904b1bc3531bad58d604a8dc6ac3301d40d447e98f56) (ReplayFast.packedGroup 6 0xdfc0628c790fbe57741a780bd23ca093263cc79702c209042538373004237fca388c9518f2327cb35847723c5325664a8a751a5311dc43388c72b2e0dbc61f4c959a3634d4236848f097629d446340c58f2e058412080c5193e0d3c062837f192a1f7c0b080211a36337cb228dc7187e036cb3880f50c825aaa64ac0c502c2129c1b980211bb2325461f84832c8609f46944c95818a37640108d1b02c2129c1b9959714ea219a3cbd471192909066dd947104810e66010836484830e6412083ff004234cc3cb8c9f2cd6564c8ff956c8f2f375c24a956d119221a43cb51e3a3fe0dba5ddc477178a2d7c5ef95b706dd09066dd839909920e645dd8427084a55ac4028cb919ea2f740b7809304812eee1a881608733478c5dd8399101e55ae9118160977755ac8f183990fbe05841bf95dd069e2eeaaf2d61f1bad2eee5dd80bd049b09347dd556bac0e478e1cc816106a20084afe89018ec6240264ac16106a20084afe4399ad5a5abc1cc8c95193e2dc420496b287335abcb56956b101643a41cc961f1b490e6601094712bca0e648f1556bad6a0d3c0b04399892a55ac4339597073230fab5bc4b923820c82b5ad6af2d5a2eecb59c80921d15abe0b0847b09425abc26556b1868a4edc2bc56af86a22012b56d6072d5a05841a8880529755ab60b084a12c0d5aae3aa85769fbf0a647ef54c185a61cd4a6056a9822615cab53c64502265a8e3b18576ad3f0b9407380ceacf3122c25a563f8d521a941db51e3a3c634d2657c17302de32ba7edcfdb04291a0634086790f9556864318874a05b31646fd902d2b2e58ec49b55478bea162c96cc4e70b4948fe3558732a3a7474c3f3513185ca033a807c63d0ff5399e24195b902ca4b62424c3b12c6a096a3c5c6af0e651cae3ad87610d151c4e2c585f509ce168a1e6c6790e65066e0cd819500550e9624b86312ae20f3410c423b8fa648fa0b0c0210476058420c841b06b50586010884906c221240b083a50c8a12c493a823b0fbe0dfc046968e874b08ec010884906b60a3c15f82cb059a0acc3b383a506fe1cac3c387130f16047485a900f22091e2e7db900f1f8d1cae11d802110920d6c16681611bd611443f986410ea215dc3ef823b06fe02343a595350f1615c4395807f0dbe045428780251ccd403e17a8d329b733f147dc82951f6d0e96a38884900420d843b3835b051e08ec15f82cb059a0accb53816106fe4d546dc87870f020e949828015002219044f684b12b7a15c467b85d52b410e9681b90431f5640d481f83a5208936e6424802106c20584a14802110920d844f68160979b0234126cbcd049a2e02424c161004208ec21284a5099237ac1af4713a00240347d48fff2012403c1d2c0330d2a091429b9243127a4d720b0c021047605841d0847b07460e941b087670e260a3c40490c320ee44c401e869f1ece0acc166924321aa448449e86c10dd91c4e11d816108f636e20b0c23b02c221243898809202e0b2caa2cfcf299f04748864713847621246dc40cd819a1c4a424c1611092008411d8427084a533c10795450cc2036c5af809317fd551625184c91f9e413caab907aa99f132480b502d9a66036c62c48498042212469980db242631620b0c02104760dfc0b083610ece40b4147880905660b3416582bf21aa44847e790c31e771b0434a80331e7540b611d8db9ad4610ca640c5f1008a006c07946619722024c662416181a23204251823b084a5a8c0fc95d3299e480c330902d02c25a7a330c0d1190207e4251823b2d461094ae994cf240600841af86610c8649d48d18db92bd218743bd85d30ae136e60fc91f92a8a5842330c1f9299e118c3308db8a99f185470a91a3126536e606595469903008411d83ff10925a9cb5494d3097a36e446388c908d23204b3c886905aa58fca67966aad53353c68d8da51bb2327cb4182d508ee3572b53c23b004210a41ad4849804208ec21384251ace34cc5ee82d508ee2122a6fc48329bd5a9643494d6ad4708ec2139606ad43164c30e546389060584a3155e5abca346ab4fc14f2c17190c8fc960aad3b42cc6e7569b88d212eab4ad1bf11420854193816b04c20fcab3fc71f0e7a3e5ab3ec1f723f14b66b1a92d9076135760f880fb2a8251d44398877104622941e583269903534c23484bb118e46ec8df8c811ad22e74a95953d29663574b3dc0f50e6a4162b3cd4d308d212ec46391bb237e59e416a967f19763254a358329041e32bc39a863b272d59e66408d69173a0c846a34a758c62127453a4849909232e253ad1bf237629d2b1ac3b10d660ed2b0dc4a907e958463219610ab43020c0d4549b8952526aac4c3732b41355e6ab9540847751c411d54358116025413c4db99a3634d4236836f2382586a680d67d1a01355e43c844292230344909484981f63f74b3f8cf51092024c08f489b9fb6047a423c26107e90ca624d88a106511cb60ad943484773164311823b1ace46ccb3c440b8e2e159a1b7c491097508ee0f7969500420dfc488840b1a9e346c23c80db05aa565c4238d57047611141b780f501f645c464f436f90d6213c1b7811f2bba58d2205c9111ace102c23d96952cf2036c16a8db906e608ea136c26f04da1cb20d1c07b0345211e23a88671136080442382f6847711d41d983b5047604e4ac4440b9ace11ec0f7969508f2))))) (q (q (q (ReplayFast.packedGroup 6 0x103caf19472801f003c1a3844085a7180c32a400f99ea271c007844b08ca0f4c16994d30fa210e2533d09910e5296e07d948a8fb31f648f549c7938e1104b418355101d271e0108d99001e1194222968307a60084169864524ea05ac3fb87ab1682476492b8dbb08023c8a21cc4bb268e231a1cac06f227d0b66012801f02290b4eb418dd6801f3164007968305b211041aa83d30fbe008423c8395191a34fc6bf8d731b2e03ec24c95b708721c5c6c384bb0afe231c46488cd237e0b14434884f2b52085416989c723d6048c5d6816b01a204e404495ad03c50e5623c800f03de5a0c16c844106aa0f4c1ca94d30976231c4648869238a4264a0d91eb2cb247740688717071222e4169831b05820afc455cfbb023a436a1cac80f1a9e327c07d8da50fa23bcc8268641216618746e7858f02f638f484a400f877a0b6422083552d060f4c3ef802108f20e545338a69191a34fc6bf8d9701f6126421c8d870976470c2bf88c71192233431791bf10d2213c10a89c723d6048c094805f01a6035c0d8800e872b11e40f7968305b211041aa839529a612ec46388c910d2471484c941b23d659648ee80d10e2e0e2445c82d306360afc52d4395ad0611041aa83d3151a2a2440784ab0ff213c4398856085b33164aee84412d060b641aa880f08e207bc1e9968308820084a8487ab0ebe359c558941b23d6034406980d7027a36ec1b484931bae12ec46388c9115a22e445591c507aa08bc16982db072a1e843cf8ab504d92ac62388869119226146eb42d98042366422083552d06203c1de83d30c8a12c4109968300424a1ca848b410316108c99a80f5035e1cd42388d67156a2ac46eb848d24fe561c46388c9114221a484c832d283647ac85582d901ae04f40359140968358cc5a090e887af10141eb5469892651a2a19c867268f46fca1951d38f864d1a3cdc79b0b260df21e9c3d319e91d7e6eb875f1b753f7624e96b686f70dec1fa4d698922474a4e3d41b1855266e4cd87e689ff13fca7487c88fc7188c9bd47598eb236ea27fd4e90eb244ca1e9c441068e33d41e984411bfe359c7ee95dd2c6e119c25d88c7237e585a1e9ccf51bfe359c0108d9918b211041aa87e31a8e5a0c6eb8467097623244349099238a231c456880903f236ec55a8ab11bf613fc31191dd283647ac3ee836907a61a5c3cf80d301ae04f438c826c8fc75a0c40496831ace37fc62c80211b3211041aa8dd71ad211ac25d88c92132231c8dd81f90fc6271c2118f48938f37ec96396068fc735a46eb846b09762324463844105d61f8a27fc44106aa13fc46391bb11923bd422082eb138e30dca358d8fa166313a4e3d1bb1dea008423587e31b2e4b1c6c747e39de2426487482cb05660afc1668fcf21aa430c890822d00c21b040198695253a21f492191d5127a500437883690fc6025445c87af138e52924cdc47913354dee207940728e5266e4c9899b23a342648e843ed89520ef40fc873d225a190c93a91c90ade43fc886857f122643541f6937aad075a0c67a56ad8cde1d92b4ac17325b55a0e1a984408ebf10046cc43d387a60f540b587ab0ebe18fc9a35671891612446de566b8f864faab14d1bf23760584a5980f52c51591629186cd1321590e02281e8ac730cec2bb56339bae103c5ee562b892218c48e184bb01ea231c8df91bb043255c4a59816b0f561cd48b656298e6a0d12b0fd287067e4d0ab0eccb91b765994b03d0b31be557f625596289bb31b543454b41ab6610ba1c1c38b07062d0417b438188de0e026b4c48d093637626a3d6831a8e125c6b455dd804236621c2c38505ed56de93f91c311921824b26559d891e5a6aab5d6631bad54f61ac8dd68883110467a95fd1bae0d3cb155425809a509284cc47921315406068840aa05b0de4ab743418b1e16341be40cd868203321c0c86710d622e444f8380888333d4699834d06b2359c16a902c870311041c082f6a5b7125c3d992db28d5527e09e8141103d48ae355922a865f1aa412e432b865e10f4195548989e215a233dc6a50dfe19ec3d45433a16652226c7d0b31b1d479638b8564a3c71264b4a51938e5e159a84cc869238a47ac1c791dc9e47540447f47d9872647721cac4730fb2527c1ca4dc7808e05a26cdc4952b3934a602b90989a37011c00e8168992b1a943d44c79802a007405a4bcd8042366c92c8d96977758e486f488da2023f0c08d90408f2f36ec3afcdff0eb31ecc6f9466188d20be21dccf2307710e8e3ac875e873311a417e4333876a014c1d942a98f92464a082c24b02090936318849d04310906022943282c31274a9e402182c2489401040c589e6059c2d2408d909201241d8402184821e5c010808d08360e62046c0210f2e0584ab08c7880431e5c0b08241094e0dfc062841d083600843ef808d179a02f47e796331bae11b4b0e40218f2e090406288091bfe32e47799627083610743b38161094e0dcc1de831d0042120c2318331066a0ccc86a912d209a1b1c07c827b1116223490e89570e8a1c24893910d0232046c80b8fcf0156157c05e90c321ea144480f40219de6589c010841b083a058425383730c6212741268d29177646fc8dd953d043255c40b587ab07fa0cc41d1907703623f3c64082a9202d093624e8d1b0cc211b41b78fcf118e32048df9017055254f2062c79702c2) (q (ReplayFast.packedGroup 6 0x4cc1f2842b0fdb1fb400743e5801e0f6c1f287eda36a0d821bec0351c3504ce099837d0fd90f9623f956686fb003c0fb83db0fa20df41b080211a8e43a4165842f07ca10967e794cf202d0df61ed81330c8244b400781f70fa211fc252835324e2033423187990996107c212837c97ab0b64791868a93df1a2c00c825e938f44b471e43efa25a068a0ceccaf17a9008e0118379289504ce0ce83db0962191400781f70fa20fbc6c7934324ea121409992032cfa4bfc1f8c0eb02aa08421f7c19d07b6003c1f883ef2bca008421790e887df191425892750fa207dc242950907de0c0c1074133890a07dc099812d06060842489c51112250fc60ce8d8f07b506761ed9509250e1b642588645001e07dc3e8847f240656949a191a324ea271c21289ef07e245940848ab707d60674b0892412bc1271ea84847f2b4a12c4322927507d64d0c94381f70fa234fc23180cd06a60c0c9c882108feb075493a43df98f2586217dc0490169003e007828f07b6571c4e387f506020c346cb834908fa0f6c252800f051e008417d843129a20f6c14784a500421f441ef8dfd1b0e118c3cc837d002a097433783db0c8200843cc837d0f9604cc2c98e1f0bfa58f270fc01d002a0a3c05c8fb5217937f625287d1225a30dc2318e472a723b4408e8e1287bf12943e881f92742553217dc9c70fea0c046cb847d07b612943e8842105f6118c1ef94d085f7271c6cb8349001e07e4ae88e1305f6361eaed8e628feb0f6c25294d11b2e003c1478dfd07b6271c1a484a52b9a361c70f902d0e0a1fd436986730f9618f48a0c5010ae5387e6cb800f051e37f41ed89c706921294ae68d8708fa1f4432092710db21d5c70f87f502061a9c2b04e1f801e557c010912d186e4a5470f512d8046007408a4e1f801e57bc8a0912d1c3d450618d928b1b720474b238ffe9c3f4b9c18187991c3d44b633990b30f9537f61ed84a529a20f6c32083db138e365c007828f0692361c1f48dfd205a108494195d1217a51042b950bdabb63eaa816d5db2bd937f66cb89c70692003c14783e908420f6c6c384a50fa20bec32092711bfa1fd4353902d1c260f94855c1030ac940b6ae8800e9bfb0a3cae98db89b0f0f6c252828f0042542494386451bfa4d0c93a83eb0ade10c438581d51b0e36e42ac8fb5812e37a26cbc00f051e0f6c6cb95c69f5b0a4485a4f239c3e009c08a4dfda7fe3eb26d2c2390052007c0d283fc9b2f0f6c4e3847d2acd363eb0f83609b0f1c149cf87f49a7f04cc61bc79906f9271e007828f138e0f6a4f7d61f06bd271e911835e9033055469f467b830a40b227fc64313dd0e0e21294aa870318fcb09420783de0e041c1820687db1214acc41c5838a568410a43db9bfe00846cc89c7236a13fc1f6867b06c60c744e382eb1bf60f6c77a8ef31b0e124423384bb118e232443491c51dea20645f98c372cca363a40cc0211de2188c3ec87dd0fb6506c8f590c30e3a1c641c480d301ae22e440c88df09ca34a487a4d87993e3694b32969c87b7271c27f867b07da0d8c6fd8d8707fe0b7c77a800f1de6129c65c849d0c62375c23384bb2c56470c466826106760ce41ed8895225a3ed41818313202e449c08b8769054d361e00790e9183710346eb4ab1890a03acab9467b89fe0fb4912836289ff19ecabe89c7069219ec6fd89c708fa2ac460d8421094613fc6dd4ab1801e132c85490e90946100cb39467b956219ea60dcd6724b232e2558d1b5138d19ee4e383491bf619ec77a8ef31836359c311849b286651cc558467b801e271c23e83ed0042128c265867b2ba63f3a33dc431209e0f9c83d90d5008e012498e90c3052a19ea6aec49b2a8134c620192de938f271c1f684b306c92a36a549319261215a24e3d5dd151a375c4e38d328cf719ec89049c787da271a62bc23d2185271e0108cf5047a24444e34a8d87da34cc546800f047a008486194a92b192a36007802118ae34c406d823d138f405c98c90c287db37fc14789c7151a361c1a3828f138e2a346c380211bf612cc3af84911aba003c24283ed1acd361e6b9802109661d7c13e846d2c56489465c4d7389660d826aeccb9237a359a6a3d6331b312a3600791b50042366454684b306c237ec6a384bd1192471446391bb237e11b4248800f03ee35749128d330e3e36ec3ee8cb90c125874ab8821907a23cc26aeca8d09660d846fd8d47097a231c8dd88c908da43a4b158cb9094e12448e28d330e3e4a643ee86090c1a044c6ae4d658c7655da6aeccb729821f9a6a3c33b05660adc8c8918f0eda463269fc0ed0415340623687dc83134bfc0c4802a979b1b7c9584a8daa7a271a43ac87511622a325cec2d508de208a546c369080a42f24e3c00f138e2a346eb4247894e09f424e86312ade091c1fa4a8d86a62a32558cbdf2c062e72546c34d001e340423b8ab10e3e34fc6a39673151a59bc31d912724262d049cb4a8d979a0da4680847715621c7c16a8ef1151934fe007847f093e107c2654bcd804232345e68d3e996f485c411838705f12eb630687dc9683258438796ac956337f46b2955b196e1274aa0947505aa07c43d58d5d2ce6127c20f8846951b2444a07484790e621dc41188a506ce211c19349c7a36a271c534d22506c1271e23f84a308833bd421cc64303ee480c90291fb2c15003e0078cf487a7) (ReplayFast.packedGroup 6 0x2e0c04a8b0c8703128c1c055d382de125417f55d189020924aec51e581a24792ae6d47326ea54aaae3c3692d2951fe1b9841d28fd56e6236871f29325a6aadbd4b324ca194aad9c75d0c8215c296ec2d525ba5272ad6c4710405569e03e9512967b2cf42ba55a18936492aaccc8d109794a8615092a0a75f00cc9d7467b884619ea396c4290e59565623f95a4a9f70534b2b4f67807a3d9a15dc6a5057544c623894fa8eb7042c89842e78eb60b9aac4c033216920be14d882ea8930a6ca24488980de2222a6dc63129b5392e03d8e4aa3bf13348ef48458c3e2112a5bc083296d561e50885e7136d49062359240aaef18a466052678c52499c32755738b9a54e26a5c491091a122c6a5556f972a179c696554988ee1f6aaa0c47504095256236964ca80f36bc3d98de4a483501c1024e1b8296386a446c6290c56189c65a4849a48221243c0953d0aea1e243c3888d292a191c23d835709920d441ac84c32ade55ccaa4856121665502ab7ce292add55ce714911122962c3aab7c15f0bee180c1ba81e327ca020c92a81acaacf166c1da4e3d81f638f2aafc48f2a554a9624792a4aab703ecb2755418a7e181aa9ec6150aed4e4631d85d8911b22349c891daaa73020c287552780360044079517fa2fe19426d8c6e30d1522363c088491b62223482c86b6911b21244468fc322021e248878537167d53d65f285eb1be12cf682c850e95b32b6456b85e716795346314927aa99f48941ad54c1889e11141d94289a926539c14454958c86212412a8647292952ae32994a5a4ee12f2a4ad1c90946202256cc5eb15b1521e26b944b8c2a15c2424c2550c8e512ca388787228d0dd600a837502a62122a40c4832b713f567ea8b3e9e13163c7845465812a072aa25c357101150ce0fc9588a81f520c49053ffa63e4a0a9edc46b04090dbe236836e95b3179456c4e1b8b26386a9d0c6a50d520eca9c8c2550c8e132440452f18f66374a958c491217949c612a8808a49718a4a93524184aa191c40442278906089c1da83b3046657c212ac6410ea215dc12a94710f0e0d548a3c5612d2e159a276c641096213b493a50a1846608d416842d38852057c16946878c5620b410b44ed8c8212c4ade94e923b213b43434fd58bd62b72784c3752141386e1ba91469b631e247844377891e12ea12aca8b06ee1d443c3811127d6190412a85710dbe172c6cbc50f0a7e15825ddc7510c824f6a5dbc07d25e11ade6d885e70bd6379212ad4710ea219041bb93eb0222042c5db87870f120d2c17382550ae119ce5dd90ae84ab386c32087512a6a1b7c12a86732b4e0fec00b804b0f72365c2d446738dbe386ca9a85430d6e16a43d2868b002e4c142b34255a462565433982549c37057c0b380b4976f0ddc085811127d61ffc3a886410f121e1c1a5833905ce2edc2b843afa12e16941d785a2976f19043a895350dbe3c2492093e50a1e1ee45db82558466425c34587a704aa16a40a9802a976f2edc0af92b086ef0ddc4f68a2d8f0e159a472c01300220452277c8e515b90dde258864123921d441bb86410ae21d441efc6412b7a12c49f2927486ef1d4408781130c8254d4ade84b10ffe0ddc1ef8a2d29d24764057965b09db1a2433f87ca87bf02d40b384ef29ea49d417d80b507be059c1b995b31faa0ec21bbc4b10c8249d408781090ea256f43ff878906ee155c2ac859b09da13bc30185f50b3a386c21981a9076e0dd49c84e1bab66065492583b686ef1e2432087512a6a56f425883770c0647642ad8e1b09de1a24ae143778a021e24258864124ea043c3a895bd0ffe49c470d9537086606a41bb87a5002a054c1db9391876a120412d52718ea256f436f81130c8254d425881f90ffe1f441b987bb0f0e0d6c93886b727214e7e95e951ca7231204aea53478c3e42f298ed10f21960a6486e52f18c82525447384ab0ff54b7e85782f521c14a661ff84b8880f328c2038c6c86f712ac3dd837a80b3056c02c5295a072436c08c9002a297452c94a929920114ac60f28bb6a533045c7e052958232046c7d4523180f2012405c517fa46208628a5d03f1fe604747d542ff8c560bfc10c466ba37e11b4335513d891e57fa89ac39b0ff504063e8837302013f8602580450ac92ede05e8433263e4a0c88791012122432c7e190dd0a6e0f0c0db8bb69fab12041ad4fd380d63a627e8cfd51fc23f4c14a82a11fa13f867ea82a305323f427e9cfd3053644d27eacfd51fc20a4414e8fd09fc345fc1498fe09fab452c89e82971fa94a2e0ad814b25fd4a0e5c285eb19cd49c60fc848124060c041279668a4af123485e52418ea2190444084ab0a1e1f043fd52098296056c9f951eb81f6294a8f4c48303ee29ee9018a7b08c546f68f484bca3231cbcad751658f3a42f62369487127140b6b4d8b949f6b1944918821a880f101c64b4f239c86086a71ec4990875387e363885c9c37204cafb85709bfb124ca404db197b217945e84d978f4e1a2a6c7c8c50ca5361e2f38dd28d0f0634ae186870cfa1f2a44ed4a3113a527265dc491091e32ea6a3d2ab0da24bc269fc00f168921d690487dc87b70da45ce4133a6325194108400f87b604cc911800f236a0d7a0cec19d1b611fb624a887482670f6c91181330fd932be23691c2826704cc1ed84a529a104ce099922307b50f9635987a88267))) (q (ReplayFast.packedGroup 6 0x3ccc2ce956726110f1eac28f45299a3a04018933884bf0b0c0028f3d1e320a3c74f934123aa24ec36082c11c420c3c12f8f3f0a6e406a12fc2c3000a3cf478c828f1d3e4d048ea893b1116487436082c11c420c3c1868f3f1ca2097c1e385251e6a2174a8c8f42878f1a3c78c8e9f2682475449d87ab0d82596c377885d07771da47a1425f805e1a3ca8b400585860a3c00283bb04be3c94755806125a206dc4488835078e3d5c01a80a10a563dda1e3c28f05863c949688891106a06dc1e3930906fe25e21e3c2c31e4a0184147830d1cb600bc04d811d1eed097e002845b08aa0fcc12f84150d661e2c74e8f27078e1da46df478b882a1af41dd828f25a2475449d95190d663b8220ac3bb051e1d9c1aa84150de614dc2988f1f1e9e4c241bf8979036e39d220ac93b1282250c8ea88b7106a4b4474e805f078e06dc20a8ea106fe4c2478d425f800a0eec22d845507e60a3c12f83550f163cac3c08f308f17223c35e806125a246c48ea85370a7214c4292893b0cc61bb4346878b06fe25e40db8ea48f171f543e982330f164c244f786db1eb9097e44786b3122a1a3c756825f1e4d245635e86ed1276475448a853725a225cc7954915922a01844be49159d3a0f1c6df488f8d7a1d9c359888f1e4e3a74795868f0ede017c0db89730de224ec4a1929f106a2454750891692e714c4292891790ba3c72447c7670d661af403080a523aa24ec12f8eaf1d5a4d3c3b785310a4a217475146b38faa1aca12fc061014a475449d8891106a1af40db897906fe223c4be80a100124d3c346802d04be0c3c1868e5c911f06dc4bc837f00c2029444888351d4214dc29c85250cc61e2c42e8f5d0b3a166c74693291f3d217636d96331e9d1e2e3d586150c3217847a6859d0b3625ca331cf651ea63e2436d963287770b0c160828f1c66387470886c10776198c3728e370db6389c48b85bb2ce614847174663851e4d048ea893b111e23e41e286c105821bb433186930d221edc7118e3b0b6e166c71746e58faa1d9c3b48e350d670c3c3c543bb851e0b04b198e2320a214a471540058586116c22a83f305820a3c3e987d1000a0eecb428e3e8777135c3ea87d308c218543e8823307763c9474e8f2f00be06dc36f8bcd2c661f3c3598f1b0b963cb47508f210dca20ca1ddc06107761ae436f8f931d6604ec0db889123aa20d449d8ea11ebe217429c8f8d0b3a166c6b84ea18a624f021ddc06109ae1f543e987d1046658cc345868d0d660eec7508f8f0f9e172c7584f8f9d323aca758c7d30c2a1f4430c87c70bb53a861dd87d30fa23aac7c98f571f1e06dc3e780350142172c4198f830dcb48749b943bb8fa61f441dd8f931eae1f3c29785cb1f050eee3e987d10a7214c47af8f530b961f3a002c2c308b611541f982c1051e1f4c3e886e52c660014b3796692c3a59643e7961f0b560eec29285311e990eee16096731c4d00167d987d30fa200143e38e3e800b0eec0028ea087771f4c3e887c71d6500161e181b7000a240c09d8f68800b1f4c3e8888f11220eec41a8005014216ac01a87cf1ebd3a863e987d12c791b961608fb30586116c22a83f3051e1f4435c86e51e4a387474e8f1d1e5e149436c8f2b1d4220c494f939b09f93a860db8525001202847278031061a39fca668f2d0d223a262b58f1e8dcb1ae41608fb305860a3c37286d91f2638fc7598f710a4a04ec0db889123aa20d449d885d80120284a018e6100623e9418694cd1d211b961608fb30586116c22a83f3051e1f44372885d078638447558e890f9139d60e181bd1d4e167473a4e899d46149435c86150c3216ac2ec84fd11c623a490e894328063ac42cd8ea10d264de242ec6b905860b0414786150c3250044478891077620d447496470b5617647448f691d46389c42e81b71d060014298859d1e993a26160828f09fa59cc2928eab2c3a21742ce8e88ace70b041478e331c22145c42e8e230b3a3832a8cc68f2a3159be71f8f710a323d7ab34ce1d1e3a146478d565b9e323a7c79a89171e8d59668678e2f1eca14647a950cfa19e388c2918f4ca19f14542978e269d1f1f4c3e890ce9ae33a449948fa492e7587c4b98e9d1e3a39fc79683c70b760e3c6b84973878a3a3c7588e751d461a441c7878f12e64db2747c13b111e23e474785bb1ede4ca47414e8f878a21746b887b70f3e3a3ab2bced90a663b4ab27d64f0a3a14a47a6564f9ec2145c7a7564d8a3a3dcab23c7d10f9158f63e38f2eac6f1b7c2ea87ceac671f543e9823309aa1ad4345562b8d2e1372b0fc6bf0d823c72b0ecf691eae1464719561788fe084227dc5130d3213ec00084e0ac271aa4161830f04b1582e3b5870905ea1c8a754c6c11d51581e6dc82a1053642b2b01c73d24d157de2c080fb2bb957c6247862b24f557be23b871f10895776315861f1f694ed63158844a26b129c89a4f918c72128c93a496b85223e4245ac075008e4ed2459c3c3082a22cc45a91d50cc922d645a88b312d64754aee528d88b2114c1f946698cd21e8a8a1d28d26d93f5e8a1829705223f5aaf6c073016d579616195e4aa7f00cca9f55e7861a425aaf2c30d2bcd4b2636692c8abc30ef4ad155dd8f4619a48ab55dba15e43141498fbaabb30bd47e355d5ac4646a28dbc4910c5a46dc1b752658c5619449329570aa9f549caa74b0d99ca) (q (ReplayFast.packedGroup 6 0x6f40504bcd8faa1f4419d938a94fb014c97249ef852e4b42002c0050ac602ac2b049818fa220124bdd2b51c5614947b049738c2a15e24b2cf691eae144c7bb494d9eca59347c14941800a3964af38566923b25343c78e30922f1c243b487228cdb527c3364915a76e5444995488f80be06dc750485d8faa1f4c26b8db08f9f1674ab3478ba77e0282002c2ab00091b862e787d30fa21b843e246638fa61f4433146e5927a1bca35cc7d30fa25a12359ce2b0a6638ba331c6df0b961f12002c2bf00090ee68f993f4872b1f4c3e887c50f8e16ac1de825e800b00141618edc84bf50ac96441358b9e1f12052c7d50fa6135c6ec40059d860014160828f026a0ee470e8e230d821a4c1ca8e27014a00040338e0b04be1bb4372856f1c6d097e49e921d05824a5c71540a585820e5471386c1051e1f4c3e8825f1276475405294011c7e0ef4b1b425f85820e5471380830d261b0414794131c5e173412f8e3f12fa1bb428886e5288638da12fc7d30fa2097a1cac28f07290ee609a828f0772018c89f85250d7e198c35986f28cc714940319414877304d47618005051e08cc3318f1b00c20ee496891d512761ae429b8f4e8d731b048d886b3a69e1d9c3598f5887733d343e987d11ebe0ee42ea86df27ca1a343e78511077a09e2331c28f0d2614c420a921d127a1bcca1087670d663c9c3b78f1e882b1a4c2989378878f4d6c37843b98faa118430a8f5f1e9a074e26b8bcc826b3b0c1e3813503a61e2c0028415025a149414783b90d7200bc42e868f0d223e2c7cc86632a39217601785252842261c4a181af038620d4444938900f639ba3c5c5a108291ae635c868f0d221e2a35cc28f1d860f1c09a81d3082a0ee429292ec8773018cb198f21077200bc727830d299a3cb4348892912764a7c9c68f2f0db23a2479543b99e42070c1dc8987061e1a44a668f2c882b1494031828f082a3c8473f803127ea0ee4331c8350d66250c9d84415882a14940319633051e4da42928031111e3a1c742855f274e3a2c748868f0db23d6c7464415838606f474343b99e423c9c0e1868f130d074e1e381350a4a018c14781d30772166c79643b9ac661ae4975940283a704d41e396331d86001420a86d90b3658cc35c828f089a116c0e983b926120c3442e888f122a06f433186c51c89245629293a4911f00bc0188e4490bb3e7c9eb8e8c8cc714943318f7c83a71494b1986b9025a074c42e8f7b1efa25ec3488e6d00f6222242ec5251bc224eca018f9f0eda1b149ae878b9cbe157c7cc4415878e04d429296330d723b0c14784150b363e94331ce9b28051056292828f26cd04d61e382c11d86001470e81350b3601bcb1982c1051e113422d8e3b0d22167470683b9071e4c241aa8353082a4f3c71f44158fa21eac36c85cf1c6e1b946c08d9f236e364209ac2c12c660a3c7178521274e38fc36c8e370dca04d21e3d6330d721ad426a82c11d860a3c3ea84610c2a11543e8845b04660f1c70e8e27045a2f3436d83f51c7e38dc1e286e51c82105471786630f161acc6e08a7d1c6a1a3c3849519127a4e143d685091b651e2eb1986b905820a3c1aa87872612533471a837f1c1a54640e093e71281198e71f828f0fa238ec348878f1b7e2a046e186ed069e24f46a4873f27091056160844d08b61674706859b1c760ee41c7930906aa35d21e3cec3051e105433183c71e3a3dac030855f1ec2394c29b811d005e44da1e3c6631d86105435a84d50faa118430a845508b608cc5e683f5078e1e2c18786b326121e1c1bf8f311f4e01841e2897923620254598478b9e4e44947c280610a7246c21e3c6150d6a08cc26a87d508c22f34226845b0b3a166c1dc9309061e3c9c1e391248cc70a3c76184150d6a135400287d508c2113430a845508b608cc3c58bcd07ea198c2ce859b07724c241aa83531b3a376c2008dbe8cc758cc36d86150d6a08cc26a87d508c22f34041868f0d7221743318ebc90bb1a3cb1986b91e5e3e8c7c680610a72070c9a78ea912860c9441a8e731fee0024748888f1cc11e2e347828f1d861054b1986b9000a3c7403086631ee21b647b6878b1276250c8ea883528024d341de8e6900f621747b2853903863fdc0048e831ca6223e18680c9130121763e885cf0f911e2eb1986b90d1e198c7b886d92a323db2331c94525a11056b1984db0ece1acc20a8f1d1ed6018434787691eda1b647b8897d0a72198c2ce859b1d0624747b74415ac661ad426a87d508c218541198bcd0db610547d1876922491056b1986db09b60f947cb8f2b0d1e01844be85390cc616742cd8e8d123a3e7a1f2c7690eda3de21e3ce8b123a3e621ddc02f023a027a12fc6df0f890016160828f0fa611543e8845b07e60b0c0028e211e323cf474f80610d82097c7a383c707ca3ccc1dd8943082a20d479a8ea10dbe06e43e785cb1e710eee3e987d1288a1d9c359896507763cfa20ac6c100c224ec4a191d5253e20d49b684fd02e63a821f2d6330db23d0c30a823309aa1f5423086b5179a3cd41608e2105863cf414787d30f163d1420a824907c91e2e3488f5b1e6d105630a823309aa1f5423086b5179a3cd4a668e8100623d442cd8f38878f14c42928f331e6a1b7cb19425f858200147108f1900c23a7c1618f3d051e113422d93411122475441a893b04be0f1c29c85311e72) (ReplayFast.packedGroup 6 0x4e148ea800700162b0c549808f048a09dc3f0846d096e0e1c5ce88c8a33b0014226845b059601e40f093d32585466e26487811c89466600286950d223c42359c6b30a6e14e47b94f699dea3da43c08bcc9cbf0ae472f4965ac9e25927b4c2b31cc2512a719c97b1eee38cc28f8f689cc339847144f259e4a3c7428e8f1ea32f3c7c2998f208ef31de45a05195800a3ae28bfcef5059a51328b7d41907f944fe32c8804826b1f4c22a87d108b60fd41f986d302691c1e00287d3089a116c3838c94a26f0f146bb5115927a508280dc13123f6111425f500f8c6a1d8c9308901272a15c43e087c30222143a2e2c1f925aa171493a4ffd891e11ac310962304093f9e2078fee9eb34c1c2b14f57a4fe47046ae4f4f8b0249ea78cc4a5201d112622b844907613a96061916e9c8b1f444034e27970a334c2078ce09aaf00549964ac5881a12f255fc4912d352ade254818b083a48e2557c58129552a7624886291497187c80d49ff8c42558c93b89aa93ef160432949d79ffa24824d9c467081e12e24d5c46b155d0df614e837c803300648da89f68df3127c37c49a3883249524b1c629293921d624d96028ee3434c895832520951be620c92388d071274a9546759e32430a28ad6a51241136624d92dc89ab03eca8a431983e212746ab42fd83c207542ee401994960bf426a85610e2e0064409851509b22adc55f86f90bc6187c23b8319135514563b386830cea13543998560804f3a742ba40198a2a006426a802701e6158a28ac7712cfa189426a85610e2e2a7428a85e309b22adc43a857d1eb23d3a43ac9a308ee187c412c8250fb91dc617e94868df31e1437c47078b3e0ec233ecf5722610bf626a82fd0ac1135e43a94b285fb1dec17e89f70fa23f9a21bc48d09750bf655f867d0d061d9426b82fd0c6a391217ec9b30cfa1a0c3b291151c4e178c39a8ab7158a160431489d72b6e13542b180d10ac21c5c89b877113fe258c90b8707087a10dc17e49d78ca6247c8dd94b313ad1dc626a85610e2e1dc213ad421257609d24ebcea513ad44de26a80f10ac5445626b86432d514146247846b0975406e23692789fdf557c8e0950e9ebb05c484a4f4f9e9e135c26a90ed1eba43da7f6c62108d657c27f5c61f08da57c24d5c9ab0ca53fa630f846d262d3f9e320967c9fcb49dc25c4fb384aa37aa4fbcea513ed3e9e8df8d9a92ff18844bf4fa3852642d27ccc4992b993e5e20c84ca9f2751c43d44f8f8952062c91c4f8988f63db27c2c4b129d13e0e28c8fc4901b20340074f7da3fe080a7b6c37308320ed27b5c3730832127c1f94f57a432194a7a6c49b24cd3c667e7829321a93ace2c086509d63445486e838d216d3aae88995da9d3f18a44844e279c4e19f433a8e9f0df90b26164825c9d3f19d426b84d50aaa389c33e82cf0dfd389e28a84d709aa154c54e451b89464fc228ace270a36135c28a852721ed146e26b84d51c4e43b428d90ea9c4f389c26a8eab1d620b3c74f4eb189ae43e2755c4d721f2144433e86750e06135474fce9f2332145c8cf4e9f8a3a144c8cd4417812a105a727c63d0c39389e74f84d709aa389c7f48fed0a263fba713c4d709aa389c28f852b232d389e26b84d5233214648ce46578c5612548bf44d99d4a389c32b84d88efb17fc94944d99d561a0c33e84d709b218d430e8e4f2895195e4bb86571d4a389c7598eb109ae13542a9877d1e31195e32b8a9c9e3318d4a9a4eb389ae185477a87810ae138e631a861c9c4f07dc4fb465789ae13547598e270cae38e476685131e31389e26b8ecf0a2e144c7ac8edc8caf3d3475984d91c4e195c30e4e2789ae3d5c7ac8e269e9b3acc26b90ff1e9a145478c91189d673acc26b84d51d9243d48758ec70a363ac48774f5d8a2e440a7acd10d0a2219f433a87890df93d5e293851321f13d3e26b84d51e9e43ac28e90f09e9f144c29490fa9e9b135c26a90f50a2643fa74fce9f09ae13547a68fe50a363f9a7a6c5270a2a3faa74fc52f1d3d3d2e317848f04313cf6117823110453cde24c95f69e333b447698eb122193ace26a90ec9d63195c8fc49ab9356193a557c49109712a8e43491c52836479472a49ab8c52189c31284d7155e15c43a88aa30b0226aa757c7510ae13ab63ce81392c953aae3e8863723f13a9626a94f30ac61c5c751c0d1131f263c72a4e9f89ae135429a852323293a76a058bd49d370114af54e918a6e1a4c01a84e1257a3a2a57ccaf90a520d721f0c3e1283d3a3603b93d29d17017408d8537013d3a1e02f8e869d131a543774e87806606dc14e80a09d0b0754b0c4e7f88ee1c7c30f87dc9ceb11fcaba4e738d564c0a01dc6990075389e713910f2202147487c4c6d9ce631b22d9c5b3211a16dc87e45b38b6a16cc8494e738dd232f2713ce272206148487b4e278a66146c87d48d78a26235c80f4dad8c2a18642eb8e1d1c7e389c71783c50b6636b2737c47923fa39524a0c647100900164a080049cd31dac9d14e61867254f272fc1e101753976b15921d127a1bd272dc0751e95394e14d80611d5139462ef920b251d01a6034811911f9393e3b28e45867e15ca718c06927f1384694b920b1c21388e2ff8cf49c231afc3b79444807700ec27044fb927a24ec90e929f09f5382e36983949bb33af414c8ec29b6306ec83e4d7580c64fe26b8c0630062)))) (q (q (ReplayFast.packedGroup 6 0xcec910415382a6001c00287d3089a116c3588007079d148647383f705090f3e290800508b611341d98d8b078f04d475c41538a42054c0528007000a0f1c7838f391ea621743598833127a22dc9f28ea71d0e0f3c71748b7800a3c1c79c829f0d2a54847c646b3800a3c1c02086b290bb001478380411e720a7c34a8f65261a24f4359d21d252e3dca1e3c521014a001c1e391951d923b0c767829f0d1b1a54986922712790f963b68af8878f46540a9823510ba148405280071dea0f3c35988b70ece2f34764829f0082484434683e50d563e7c35d83c687cb0f9477248b79bda1e1c2b046b38d1a3ccc710804105421acc4878781116d243e02086b30d1a2f3445bcf430d764572359c767179a3d0c35d87691ca23cfc3558f448a4302940a985210d661b9c4a645218a4214cc7b086b3879e1aca43fd2472521054e05281530d6602943738007000a054c16887e19bb2339a364c98b105644c20a9cef502a61e1c3f08355116e001c05296570d92159c2268045097e4c12364c6c910fd22de77a8007014a054cb2b87810ece37640028eb91d7a3b94732870b8d2a1c2a3f0c0a52cae3bd400380a502a61e1c43f86c90fc2158243fce971d7a3b0c4ad8ee08fc3012cb3080bc8e0f1004b3c46c9808e1ae60e7929a82a7054c77a44178d72176a1e2c3470171054e30a87d1227d029677a8edd0f1202941678704826b1f8476140a59dba3bd43c48007014a1c1409a8e2f1c421e2400287d3089a115422d82b702a638ec64a874707621b4c36a85a107ea433c6d64153803238740028e191c421f543e9844d08aa116c3ce838d0766054c71f86d312ca362c535868b0d4e59620a9c7ab078a0fd46bb4135800a3864710844d08b6513438382b7076638ec70e8135071a3a3c89b8e3e814b3b7477a8789000e513414780a51c8a1c1c2598ee9232a001422d844d0e0e0ecc7618033071a1d244418d8b165222dc20b40a59dba3bd4003944d056e0a3c00286c91e0e21fc0a980a51e2121fe0028535216902960028ef900c23bf430a8619287a3bfc35380a51e024e9c7058f12814b001477c8efd08aa116c4b280a507ea3c4c1e28a728d933b7477a8007289a0adc1478033127e054c364896512f6243c7c68f4710fe3cba487c0330d9225944bd845b08aa0fd4002844d0766243c79c8f21071a0f146b7490f800a116c22683b31d86070c487838d12f125ee7a28f8b1e5a3e94a8e92c113dd259622a845b27ca0fcc747490f9e5a0e349088a631e361a9c05246c99db23b0c01986c91ede3c7443fc74910fe5472364c03300c64ebc419883124864a7c3a486c91e5a382c7d2415380323b7415b8ef50f12001c00287d3089a185422a87d108b618643528c950e8e201c85183b10cfe1b4c36a815302ce268c1a685d70af24bfc4e38ecf1d863b64777890f1d2d24fe49f8ed90a463b3a49fcedd1dea1e249be8ed90a5e3b22443c1c32c8920762048fdc8fc30e3477447af800a1ebc77e8f11071e39f23d7d2b3071a0e4c74047838d461e0a15ec077057a4f523c1c7830e651ce60d98ba516d205ec5d546b18b421ac4331c3b10f51160e92892bd077512de15a915e879f0ad4a2a8e6085af0184a9f400b8db23b92003cef5000a1f4400580070d2a1a3ca8f8f0a800f160c77a8f69000e002c40e87e11d7a01841de800505ae0f3c49e893b1286490c94f88350992198c25b8f128cc7018400287d10d721f242d592c91e0612de0198245110e02821e7c6c10fa2198c37742d780163da40038583103a3af488a84b7079e002c7b48ebd0d8208b492182d7270912de0038a9a879f3da4003800b0b0620743d787e085af3bd47b4919b000e002c2c1881d0fc23af41e583cf07fe1f4449f8ce90992373423684b7118e23248e282d71a4e0d1c1aa8d5b1bde0b6c39c8e0511710b5e16b871b175a22e249fc6c1000a1bc449d894323aa20d480e873f05b63dec7878e05006609140478e8b08de20ba3d7c7d10f5e37c240ec00505360a8477c47e18b06002c0038ef51ed2466c00287d10fc23c3c79584c90d820184a0091d5100e24ec3b38e888fc3160c00580071dea00143e886bb103a0184a0087e123aa42d449d84c90eda4d7440387871e1520767b48ebc8fc31aeca0091d512761f4474486638ece20722c1c6630016001c77a8f69233638ac70e8e370eda001470c82950d823a2449f88f71c5613243e686470b05198e00580071dea3da48cd86150cc615da385c32500ce3aa2331c005089a185422a8073286213241658e9724ea3af47698ee51d7201aca0e876d0d2a0a5418e8ea8801745fc76e4007a2fe3b747b4917f1dea13240038f1f1e4a465c29b85290cc6387478d859b0015001e77a84c92336001430a84550fa21b0400390b51ef61a5414a8f7f100e1f843b387870dda3de449e893b248647541218e5726c625ec715934d00c200cc80e8e6d2802091418e807f25ce0ef41bf870b085d001e77a917f09921f343f080070cc64d8c71940079dea13243e687e10a5214dc28e80071ebe38fc7b8859b23391f8630a8658800f3bd43e884c9100e1e1c29b80070b361582003cef522fe3da43e884c9100e1e1c8cd83ff2332002c0038e3a8017115422d82cb03c24674219916f12c9001e3c786c1045a00143e88e371c32380c71a82950e12546449e893b2486) (q (ReplayFast.packedGroup 6 0x1bec88287670ef64324881870b220d3df625484a705b2127c11a8017003e08cc81a903705ea41141b0835b1efa1dec8509043207e411c05b869519aa3d6c81d854320793df624f84a705b20d843c290449edf38547098fc724061e1424f84a706c13d4e7a98f389ecb3edc08e90b49ec308d411c820b041e073c22283f29ea70344a6549b59ec226d24eec49f08fe480a4dacf650d0a19dc11a8233136a42bc33982f521c21e1439949b581b60a3c06889b5083a10841ad8365094e27747a9811d046a08cc7a3cfa32191277611b82390466076c1058f4713ba08f47af8eb908c53d7e8b395f29e8f082c24349b5851e005c00f80b51e8e3dcc24f84c5136a024c70a8e13240526d6068921313693d4e11a82331b723edc3c295d89e8f036c0688f5308323d7c7a389e29ecb0a3c00b801f1ede27f47b28f71016a26f40498e151c263dec51d8f5f1ee53dee24f8f79898a480a7b9c28f08693dc611a8237083a108451b835b06ca28ec253848f08ce12d446391bf0eaa0d1407a81610436293431592230ffa290a7b7c28f046a005c00f823904663da4aed950501693da6254819f0cfe08d434482391ed2062c8ec83fd0c8a1f127b4c1f9051e005c00f80b5137a024c70a9203098a533a7b0c28f003e08cc11a911301a23da4147801f046608d488980d105220a7c7b090cc9ed342b414c8f6121713d9614780d1046a007c11986732bb63d8681985629ebf12cc0688f531e723d1e147801f090652bc8308f471f9d3d4e06882350466022404991132bb61074a4089b49e8f08d41198db90f120d927a2ca1f01b627624dac9b501b626f279cc9f301b629221ebc36907ad3cd63a987fa9e6709f492a4f2f824653843284f2d8c764502792ce4304310ed61b9841d07693c8631c865a9e3f123cb0a955a9e3b12b49d54f1b8bca3c4e2be86529e2305c42f382fe9e0f12b472b4f0382d60852780c0b71f753bfea7081229dfb179c3274ef988fe083c75084be9da7190c487d1c92346243a767c7bf0f721a2a764c5e72ab13aa693b864e9d4f1884ab14ea19f223874abf4e978c56556a747c46d293212ea741c4a308713a0628093909cfb18dc40084a50fed39ee2358f7d135539d609c886921ad21960e68865097139b68df91a69cc312443f1c4670fc5395e31c93ab003249d2725c869238a435c8fa87da9c8b1d743ab868a9c7f14ac2c14e3b87ce572a71bc033052601848eb94008eef552c3bb473987161ce271ac0af015200aa719c3150ac538be35f86930a2e1baa1caceb91d6e1a4c1ca90b09c570a3c14c94269c431a4c030829b28723a8270ec0c9009a006270cc52f269538468e48445041d383603993ba9c17578ca6b4e05827e103caf182008e1f1c3c36d868a9c07442c825811b1f9936b608f91ad040935d62b2930921690dde23683769adf264c4cc886910f2086c0a3d0d7028e506a613c631184d356e4338983199133a631192412a0239ba667c4eb01da158a664d41b2a023952613c49d237e46ec0b087e701ea1cd49ca4bcd8dba0cec1f08286975b1f2c08087c4803300648e54bab803239d25d2c01922690e0600c8380844f00641134a7b80324a2a531c0192411271e00c8a7a92fb00648f4419b8032066a0c4c0190311254600c895092f70064944472b80321caa1d1c01907451d3600c874c92f3006466449738032570a4b2c0192c211fe600c87f892b700649f9494d80324bfa083c019020d238600c88e0927f0064afd439b80320e6a487c0192ae91c9e00c8726916f0064916487f8032540a42ec019245d209600c8e4a8d170064345402b803200aa3f0c52b203d1b8636080610d2a0a7401986e128021f84050840522a650823f0c69526b11b863608695053a5032359c785280919a6030944905ad1486402800e872b01e42a190b30a1d0b2634886692805075e08d92b882a7014c84e41358556426a052c0490591002eaaa93fc800f002c0eb8153014a001c002844d08aa116c75e8eb91d861acc76985370a523854764859b249e0ecc09a83f5226e3bba005c1d702a602943738007000a1b8429082d11bb200147698ebd1d723b0c732869500ce25f4777924f1d9e3d6c00583948dc3001c05281d71bb21b9c00286e105a2339a3d7c61f0c522092370c073011203d400380a503ae37640a98005089a1f4422d93bb07621b8475e8eb91d8612fc73d86c125220e2c9218d8d184e35ec49e862328064ac2370c00508b611341d88eb91d8612fc73d838b199e309c59283530d63577c6834521800e02940eb87e087ef01b42b541d78d62001c0a9845508b60fdc03b82b50a42075c93543f7800e22dc42e8ef5014a054c1fb890f000a1ebc373893f0dc24c7c43f493f800a116c22683b103c63a5c5d48e15036239ea43fc005127e3cd47818f6f1ee23a0c43f9584927f4664002930d127a24ec921929f1aea386471092911c19243e002845b089a0ec41fb86e70fa61ea42cd890e916f054c47388b6921f1aac98f80051d9e3ae470a8ec91da63b840198e1091cf01dc15a93d4916f3bd400380a502a616742cf83f70dce001498f8ecf1d723b2409a913890bb3bd400380a510ba054a358cef5000e1ac40a9485d87ee1ace767851d1da51ac61fb833b067225ca1fbc45b2656172c22a86e32ae60fdc91089150fa20d341a78806879f) (ReplayFast.packedGroup 6 0x14bc9cf9378937b0e2c94881c1241926d6907852c8e1719dc3448f928847009400b81cd05e2404c0798ee913a21c2c21184ab094e0b6482489b523d6281a4dacac1142e3d5c52e495f940603ec5274423804a005c00f82271dd208cc85f90e51dce08dc11c84228e17009400b801f044e3ba411990bf21ca3b9c11b82390952108e231820920e60e2c53541cd8d660a3c33b82350d120ef420d841f039a1ea48688423059a0b2c88e8fcb0d820184a0091d512760a3c912823521a21b0411990bf0d2a0d843b386ef0a6e4422211c6b30cee1a2420d87a9039a1c2c211831d046a43443428677059a0b2c1a7833f223a3f2c39991290d8240744af91228e170b64211d04905963f2c08d9108839b1e7400b8025077a0bc4359841b083e108c38580f303ee007c4e68a4914d62a4423b87a1039a26d405b8a99012a17ac2f48e1515662a942c586330c3926d62f184e70b46184c2c59311154a179c55941cd87fe0a3c11a89bd0a2226d476c90cb059a443c27385a9039a018413c49bd802e007c11980b71532025470a931b039b07dc09c8209039a218c90188cb091212d24dac5ff0bea2acc55286270c3e3aa425e470b8cee1a243d49013139a08cc7ff869f046a400414782cd05964034a1a8fa88d670bc411a8017003e08cc012870b143e1acc1ff89b501e63ffc80082931ed23ea44fe8f71016926d6178870b0d660ffc50f8017046e007c01289b51ed20d6c4fe84a71ee226f405a80931ee638544be46b3943e08d400b801f046600944db80f3137e3b0c33995db13a240cc3598560937f005c01280f3143e08d400f8233222626fc2f88a3b23ce103451b49d183ee2772385c70b145d26fe0fb867f0cee08d400b82390466127c23f84cb28b20fcc9018e5b1d723af40038e150a221b849b78edc8e171c2c1788235002e08e41198025136e03cc0fb89bf093e11fca2c83f32406396c8898ec2937f08d400f823904660d6c1b284a725ee0fd44df90af222638ac85c90330f0a15824dfc365002e00940798235003e08cc11e89bf222617c48f38a6a937f08d411986730f1243a24dbc23504663ffc800829120051c2e1788235002e007c119870b1ffe40045178295052640347d490532066401c80288d720111c2e5178017004a03cc3858483041226d433b801f0d1208cc1b289b7137e3edc49980b90f5257024dfc233046a42b414d90b90f12430a4dbc017004a03cc3858483047a29aa385c017004a03cc4da81f70cfe19dc11a801f0d1208e411984bf0e160d6c25388e11d723af41498e1503b624ca385c9b503ee1c2c178867f0cee08d411b8689047208cc5128a21094e23843e88eb91d7a0d94519876706de3bd400388cd20421e043c48511109e3b841a28edd0d3603d4729811e936b07dc11a8017046e007c11c8233136d1c2e1788235002e08dc00f82390466009418e870b01e607dc4da89b7893e11fc2108463016a3ae475e8e15052628ba4dac31d06b51c2e7248e471ef60d6a178c9b5145e0bc452480db0e1603444db89d113f2276c32089be93f326dc38582f11492036c51489f9268612ac0688235003e00a411c83f507e640e43e1811701f606947dd8f6113a528a625586850cee08cc51492df0e661e1c6f54a298956007c012811526be107c1f595bd0ea20d824e8c1f905b227424dbc2f1136e084c16c870b01a24a5417889b704260b644fcc0d10596452a4f3c0fb14b927467608f810596384a4dbca4901b603444db84450952083c4e949b79492036c06889b703f2190c0688f39137f082c107844d1eb126de11a89d3143607dc909820f140e1134a6590b31b4a28443d591b685e3292406d870b136a034433f82350d12129c1789225136e0d344df89d303ee083c22694cb21661f146d249bf952211a424784b5118e26fc4fc81f7041e1134a6590b313a23fbc55549bf894e08d411b9628936f034411a82371e8a27ec5199213093a2894ab69629118d0bc62538a490e1626d411a823724461d8cb35834501ea0bc41a684c71efd0bc632092250fa2036c06882f1136e28a44df94cb13a526fe4df862b0c5e2a7c4f3900f1ce718149494a29a996278a4dfd13d097926de91289b7145226fc317846923850bc691280db01a2007c0148233035e06945148e732a0e05c48df9087118e0bc4a878a909ce74894342867713f639cc4e94a298d0a19dc4f38a291ce707dc1a7820b0e6633569838568878f08e411a83f5046e08cc2318e73078d1c2e5248f530e16335406884e70ac9335600b801f016e335417a8fc7023a441266ac2331ec91c2e7a9870b002e007c05b89bb81a24a12385c9b51ea60ffc7b7823504720fcc38589bb023a0344342867704663eac7db8fb91c2a384c399877b0f0a3f248508fc51e8a1a5466a8f5b04163ef47df85990ad926ee1ff823504663df47e08f8b219242d43c290a1220626ec04a86e09f171a1433b87329efb03643428677002e007c05b80b50e66144411a801f005208cc3b386fb219242d488186950d82457487688890a8643da385c0d1002e007c11980f502323e2c7be8717229602dc05a870b21693e2e08c86850cee1ccc7bec233220a0bd485a4f6f936a111424f84a71efa046408b8f7f06c208cc85a82f51edd3dfe068820f1e893dbe11a8017003e08cc38580b71ede0b42385c2350a22))) (q (ReplayFast.packedGroup 6 0x33262be858119c92cf62c585f51d012b067f2864e955708dc11c87d1094a118a54fd495119113160b5836925b5073611b8ef51de608e4231823308fe11ec4ed8a4f098a073252bca511402007c01481ad14ae05ec84a4a778d0a19fc25292d694e7510c2b94a6f8e7a098c8c44a6788d6123c3158fed09760464aff4a55846a08cc7ff90011fe640348088325052a2882520c62928f528fe23595d4946f11a478f49df93be036c51c4a29892253422fcc5f92525285653f840114d52846248848d14bd282e260903888671604b0141d983b210ca501c229152127e623c861f2baa0e4e1c990bc93cf08d411b82391d76435475e93fa93bb132486a49d188f212ec46788c50c3e42f43ce95d502722904aac87f30bc6564451f47f38bca5562114d32304511f164e6840914fd19b6311846b09761f1485e4423846e08e47718ee508c508a64e8822913e6108c3fe867f0d121fcca628dea8847108c674848f0916285ca3b8a7e88470ffc5528abb13ba29243368a6b213210044398a7f28ee108c50b816b1e9519b6240866c93a327344f9822913a2279c359862313f2292424083d314d527e63118e0b135d279e359840f14d6120452489b515762776ac789ae93a3007c01481a5139a27441ff8409084629fa4e8c9cd08d62a947f78a16933b08e411993c69137106c79947c58f3a232473a83b68cdb08e411984b987663ab41d8422993e611ac33f82290d121f144e88ac109222674552862d13ba19b44e68e61135639bc25c88c70d2e46ec3f389090e121ec43d695ba8cdb18b4311899d092211ac1149477142e543c7928e6f097239ec92088c702d605e434b91bf2376226c10d9571296629ac06187b10f5a1c2433649dd846a08e41ff83f907ea05ac1d684450952277450b8a6b14ce08624eec2390466599a4e8cac1154a29fc4dfc7b3236d26d63fe942892bf18dca64489b846a08e4119841d246e1114b3347d98c564a02385c61f127112e6b4684b88d6707e43594701891e122c50246e5844e2322359c7d10962480a34fc5cf0c0d198e2ca861c8cab1f9c3b586508b3f14a48ae43fb94e615f453b43c7a1760e4c89143ad846a007c0148239034a586c0d443958cfe19dc11a8017003e08cc05c8701068b581c6dc90cd052642e20e6d0c321d20e2c0e642f190d2471484c87d9215d09d638f89fc844f21a48e28cc8839b0e34b25402788e24dea000c235002e007c11c8233004a0ef417886b3051e07341ca879d004e0d141d683f3078e0ecc11383b708f603cc0e78fff200202dc34f851100020b3c1b0900d063a1b0413a40018a221a7c14787670df640343798279127a000482a43c7868a29aa1d6c345004e02241ca879d039a0bc411984ab0952129ca608a6f1406257c527889b1ab90d161ca879d068a1c4c11982f1039a0e541d680270d660d143ce80b3003e00a41e383fb0426069421143c781661a1433f8677046a007c0148689047215342a38561078e14b4222873307e60d3c3bd8e9d26790f1e012801701e615342b081f706fe0824211945d09520f1a211c67f046a1a2411c83f307f212ac3e243fb802e009407981f704663ac494995910412139c2d18619240612a41fd43ad9ffe0e348014345804e0e543ce81cd046a005c00f8239046602dca82842327ba064c7588655003e073411a8239004e005c05b9505068a03d41ca842327ba064c1d6802701121acc178834d023e213c5248a91119a56721a2c1cd047208d41ca8027002e007c05b950508464f740c983ad094e08dc1a28763046a129c0e6823907ea19fc34487c4875b08cc3ce8eb105b20eb42cf80fb0cab282c50885e5252628522cfca5514ae17949498a588847073411a8239004e005c00f80b72a0a0e5411992f705b20eb44f38a16875b40e41c69034804f073411a8239004e0fcc97b849f095612a452e8a9115823d5c50b402784661acc11a81cd05a20e5414782f1003e0ef40138fff2002400c7d4869f071a00cc122887d110a475441a936d13de401c80a925f27ca402c288951c804f1acc0e68395046608d4168879d002e007c01280f3044e009c37d8a6b15762924342867704661ccc38f90e1071a42ea013c233046a0b4433f8677003e08e437e834f0efe009c1fa84a905b22cf2013c6850cfe19dc34493e5004d0e560e686b305e20ef421183ad093e12a425383948a5b005c01284bf01e50feeac38a14872b0b64222828f07f6167c2d0852d0a22195416783610ece198c1ca85528cc708d411990ad219a431c91386e4872b1d9c2d08677002e1a24012866300ce0e548068f9301e50e5633f82330d8250048ea893b0dde3a241ca4663a0724104821903b0d8226d232ac23504661952296c5a10cee005c34480250a5a1ea48a5947101e514b611a8017003e009405b820d039e03cc7fd90012006402c802806b0a5a0b3c806465585a21bec1b043fb8cee1a2411c82330cc50eb621181cd0d660a3c1788235002e08e41198025077a0fd41f9870b01e63ffc8009003075a167c2cd8ff5200a3fe43508e1710fa22148ea924526da1384803851127c90eb61788017004a108c38580f31c8e08dc72483bd0d66073411c823507ea0fcc2319003200208cc7ff828f20160eb47fa838b038227340c9865503da0fec8a19006875b0eb42d09313200a073c02086a11f52) (q (ReplayFast.packedGroup 6 0x1bac14a90d328aa394e8958e1f8eda442a706c087223e1afc025871120f6424a704c29f20cd249e14782cb124d2dfe88b865f218220bc043911f20ea2dfc14782b50596434c83490e696ff012c2a180790171249e83390e6905f021c88f85338a66442a32fd33b0d6a0b0484185668a974b2c86943b98a6e442a0bed0b32655026e4a5896c810f20bc3538eed1dde021c2a5809b1f9a45e4493409ba0ea20bc043910b2096026c0be938322f50e2e8b0912a82fb1a9c8b9409b823600c402e828f059a0b0c15b90e72182434c1dc838b013620cc0be924321260914998865f21fa075e28f81d6810f20bc0438fcd15af3bbc77691790d4e153c4934087a22e20bc8259075011200c40df808716fe0b340f6910b1c0614d451390fd0a822b5a5bfd04b0112442c7018535144e43f49c387892265289e02e809d10624a7c965916121a64d948954087a0ea445c0df8031105e412c02e8089010e424c041808121fa434c2918e0326fd021e83a9117037e00c4417904b00ba02240b581e5010e0a3c16682b721ce434c0be8e030135021e044911710a643044b590d3010e0a4c2a08f6916fd25ae825805d0112021487e85b31c06148c9e148538022289a417d07510a601ec039807f00fa424c7e690fd21a606c4018882f2182382488b8f4b0a4625ac95b92c89c130b0c2a58de1a89a44ca429c8532182015c1618a27a95a57942b3496babca405403088b1813a047488548578a82427a429c85324b6434a429c2f3221520be1768fcd052600cc03d807f212643f47a891170b3a166c83a912f036219a6094885685e702cc88f82ed1f9a0a4c17982cd21ce19a4288851f0a6a43f488b92f90ade16742e685ab225641d470f90928cd302cc88f82ed1f9a0bcc16690e707720a4c0198061014220cc9218749225e19a42d090748cd302cc88f82f3059a439c1768fcd0066018414983b9014220c441992430716091434d91250f0a4df42e1cde121f90ee60e181bd222e167483a42f38166447c1768fcd052600cc17985c30a82152c87e91171ea2424c1dc90750cd216ac12f945f077a06bc91a863f0b16175a334c0b3223e0bb47e682930066170c2a090fd0a96445c7a8909305e60ee483a812d00c23bb4777866910620eec0509015035e3cd49a492f5035212a490146698166447c1768fcd0b86150487e82f31bc10ee6059911f05da3f34149911700c20ee22e1c0b3223e0bb47e6829305e600cc0308eed1dde2c24513811d202a0144064802b0b1e187431d92f921fa3784418887d01423cd488b859d0b3641d47b3912e85e71a9c28f853521fa45cc88b42ed80e60b3c81940b381664054028855f224a1dbc1768fcd00e60bcc28885330172445c165859b27ba38347bf90e685e701cc02882950d821a54377893d1276490c8ea8de121fa150c05c80b70596439c94891571ef50bb605990150abe44943b782950d821a5407a8eeb1dda3bbc03080330a6e1b849ae8e5321ce24f449d8943063a490c8ea8835011e0914a0080a105e60bb41b4849310a6208c41788b111923d6c1eb84b521fa05ac0dc817300fe088c88b84c10a7e170c6e240b381ea3bac0598fcd00c214dc08e8e090cd102ce14a86c10d2a01cc0258f7321fa01bc2b5851d22560cfc7c0854d222e02cc49890e712d6419c8499075025a2222059d117052a43f403786950ad644ac28e80b31efa439c7c5d02322653e0602580b9016e0b2c8738f7d222e166c9ee93bb1eff44bc849932920e93df614a86c112d6419c7bd4f73809601cc14a86c10d2a3bb47778543017202dc16590e71ee6445c29990671fa63dee83a81cf21253dce2ca856c9ee315bc8254f6f8abe44927b4c53522153d96295910a9ec343cc4a9c5132215252628e910a8b3f1aec3b6828f0a52511449e921d0d26167c80f803521820b047e6491785463f3227dd45522561aec873829f21824cec8928769122e15342a390f321fa442c27d8e2e922f0a7c860933b224a1444a2a912b056a02ac84b921b05d624f44a489168157445c37390f30aa6144488580ab21a61b0414a82992182439c99d80bf224a397489740ab80f21a4c14794551c5244ac18e876d0d762be43759015127a24ec2f8921d12a6234c3a290750e12076c89290e701563d5e14f90c086fb160c1be90151ea7387483a4f4b80f601fc2d94f35837e06e483a8e1d21253cce2c6861c9e2b07dc787c63d249114be01a852f27d13c2e00a801103513ba6024915e84871a6c12195d72c153b9e23b91bd0fb93b9689892191d91266e248862913353b760cd95689db311ac93c4ead8c7a3ab249cc79d130624e20dac46b118e23248df8869234e06d41014db985464f22035c06b1b713ae62338fe6826b001409a4153800a054a272c03f09c9223e151888e922f1a3c48b4eb1880a571a756c19323a50a2672682889d5300147d04e5b808e396a746c4af1e69268e24f89a2857b154415e42b985723a32718c51d1c61117e228845e9d3b00148a240a58d52029274cc7292b6939ee0028f0a9ceb00147874e6f800a3c5265bc46f196d081e23a820684db08b41364e2b89264cfa162c4930589385e8d195e8804707ec0114db985323a62144c6dd0511369619c963899d300148b14965800a45aa082c429020924fe11c89648ff312ac3fc445f88be24fa672c4f30ac5) (ReplayFast.packedGroup 6 0x1444044821d21820b5c88580b31c050876035821d00790a3615f8a7c80d70a6c36080390a2200f487386e1218208cc156828d202a0c34a66912f0d22500c035893b21264a7c70e85110112380c96580a321fa070c29f9116855b1b0401c8511007a20d44a19403010d0a36030851116fd04d6042813484f30ab453e417d807a0154776817d05460a848738965218105f609a90fd0d7e08d401c8511007a3bb40be912b0dba0cec9b582ab218200cc88581d7209609e408e90151c3a088c14692e684f300cca86417d826a43f4031910b0ad61b143478f6f202904d611a80390a2200f4776853f222e442c0be912b0d761db409a90c1054200cc7448943106a3a2c82583391c520acc87381c31d0e00248498e1d202905f60be825d851e4daa0bec17d0de6439a0bec0390a7e445c01e8eed038604d419d90c1244200cc1de9453010f168489740578ede442a01cc17d2182021c01e85a1225e015c01c8fcd00661d24921893d110625bc1c6859d059214e488b417d80723f3413c8235007a1684897808700ae1a4402a8eed1dde16740be911721fa14e40e186bf20fa261c5e89093005e05340af8081202a00ac0749308807309e401e805500ee00e486086b5055e09740af80ba80730c2c88b8279010e015c01e85a1225e0e3401c8883248625bc49e8533059100e601e85a1225e1d2401c824120290e2ea2a912a861709e4473803c84f300f42ce91170a66021c373803d0b42434c360912f00ae1a4402a940300d6250c849883504f21ae47e6427987fe00f467391170112070c168800917a240540af830d2611021e01e90e7010e430410ec2bf00cd021e8738087043a0acc869421da1ce08740438057007a168489786911dd61b041658fcd006601841859117284209e449e893b1286490c8ea8835011e091413b80a1070e0e4424982d503724062185c59d0079087604382cb0dd5021e0438fcd0772015c6734087807a076c05e4057807a0a3c02b90e700ce430415082951f9a0ae486940678d6a29f202bc28f007a0154151829f05323f3486090d31dd21ad40af825c807b021c88f83cf00ae439c10e803d051e0a8c14f82991f9a4304869804b0b363ba435a825b04ba01dc18583c528fe572a01ec03d21fa019c849806d0716015c8738087223e41d4674912f1b724ca47e690d328aa44ac2b5910a843b00f487e805721ce0f3c043911f20ea14442a68fcd0546018c417406780ae439c043911f0716019c7ab821c87170f3c043911f0d2221f210ec3cf10fa015c8738087223e41d403390c12522490c49e803d21fa08744a4940280cf00f487e805721ce0f3c043911f20ea36e47e682c1283100f610e805721ce0f3c043911f20ea3bb4777853f007a430409a90d30b36165414c912f0d224ca484995730db615b489587712096019c88582770eda251201ec3cf0a7e087402b90e7010e447c83a803d0d2a4a4414f9243127a0e2c7e6859b225e1bb432f9093265206cc86994530dc60ad4af0465faae61b6c729438b80ae439c043911f0716434c4de86e08717015c8739075010e447c9488885106a0f3c9bb909307723a1a10ec05721ce0f3c043911f20ea3bb435f86c10d7643f4869912b0a7e04d49bb932b28aa0cec86090930b563f34910929100be06c409483bd1c1d015e043911f00ae045e35f892721f9015e1e78087223e41d47768eef043a434c15988591f9a197c01890c100ae1ad48b4813512ca420c12d90fd00fa020480a83010a4a412c8498bcd022e06c41c5465f843a434c15983cf10b23f34043911f0542197a43ec59b225d2166025854d03c2457a32fc65f19d244ba32fc21d21a60acc1e78087223e41d47b3887d10b238247068fcd0096197a706c5110566149487e9409276e4cac9cc90929c1341d47b39243127a021c815911e96ff0eec885421d843a4304043911f052a2dfc34a907519d244bc4b88f6699d3166c1e74b7f879e021c88f89bd1f9a012c165865e937b021c1dc911e843b0f3c043911f00ae0afc10e865f0dd70ee47e6465f8a22078405d80792216147487e421d879e021c88f821d0536197a10ec0570d6a0afc12d8eed04ba33a4841901526e244bc1e78087223e41d410e865f9f9a15349b1421d8d22018401b86f104f224ec4a183bd23aa20d413b80a127120c740d781b12096424c10e83ee879f021c88f90751dda445c32f8fcd0a721bac87e83cf21ce249c4de90c100ae4dc409a912f21a61a4414d93ec937b021c88f86eb21fa0f3c8738927222e197c7e6853920ea1a5415089bd27da434a4dec087223e197c7e682a10d2a1bac87e83cf21ce249c83a91170a7200c4a0480850566424c9b58e2900be44ac19c910b1c064b8a493c6c10d76434c89580850de70acc9b543cf8dd643f4043911f222e197c7e6853920ea0a8c37990c10dc2419c4de90d30d760ef41e7912a8de7021c88f91170cbe3f3415186eb21fa14e483a8eed026a434c3608ff7106a250c9a786f3224a1d9c187910b0eda4bbc89546eba0ea445c32f8fcd010e447c29c80630dd6439c151882fa59e35c2375c087223e1afc83a91170cbe3f340df853900623bb437590c100ae4dc48978691130e420414d909321a602044b246eb837e4a8232fd1170cbe43045bf90fd010e447c35f882f0d2a41d44938e0921ce383447489430de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43cc01a890328a24db4849831d077a021c47588370072028404f9075035e014c096808f129a0fba047c0891c05021e017854a807f00f401f883300d7487402a4067a59643f202ac009203e43ca01fc02f21a6018400490f3007a0a5c1ff80350112547474380a1013e445c84981af266243f48858e0306fa0eb491385ab11c64b2201ec0091eca43ca017c2b7005d00e628c8d70805f00bc83a800921e600e47e6910b0a56015401e803f24b6412c02e809d09be20ca02ad25b1c0500f601c8fcd005e41d40de81b121ce487c8494039801243cc0179075007e3bb474e80772182544c18e8039202a496c82580c322160464a2a912b007a037c17a91251eaa14442a48ea521f900f6350883f107a253c46c960b24a244942888f548073496c8258045221600e401e90fd0a92090201ed09300ca00248798eed1d3a430435086d72b460ef403b802f20ea13d42898055222e154472f803d017501562d991de807b00bc83a86d703ce00f42a89337225d00e6022800921e63bb474e90c10d421b5cad18077005e41d4a2b90fd0a2600e4ac1403d801243cc28995810073235494f9393071500be01785ab00723f3415e9441222e396c2d94039a21600248798eed011200d429580552126017c01c90c12666054c9ec90e700fa44bc0db8e030d3a0274966883280730154849800921e6442c295808900ce439c92d904b1c0600e448d9125007a3e2c8954067801243cc29580871d0d015688586d7046a3bb4096921f010258c48738153063a019c860806b21fa4cc488b81c300aa0024879852b006a017408d8e3f01424054418804d10864f44015406b9dda02040a990c1243e439c36b963100ce0024879910b0a5600d4044823500c60df4701809f244e20ca017c00921e600bc99990c12216023ca898e2900b601dc87e8fcd0a3213e403588e2811f0024879802f26664304020921f2126023c7e682b903b614442a490fd00da13e4471921d0bbe44bc15d83ab06a210d2047c02f2666430402a910b0073046c00490f30a560cec8958039007b407c3b580fe805f1b5c00490f321ce00bc7e6803d24b6412c8858e030a56023c0338b08811f0024879852b00ba00d4714963121fa424c0db93c2807b00bc7e690e71dda00f487e8545010a38a488b815300ce430492d800921e63f348858e031c32021e419806ba43a1f8201ec511001243cc0178fcd006a439c36b8063007a569cb189093036e380c9e1403da4b6439c0178fcd00ce144401e40679dda3bbc14e90c100a644ec1978337073a47b201ecfcd00c6002487980351c064efc04f402f9cb63bb474e90c1212600bc288854921fa01b401e4055a4b6412a01ec00921e613e491388e28073246c892402f808e50fa004c02f223e00247e682ed15ad00be0048fcd007a01ac72d80091f9a00bc02a8039210a434a01cc02f00123f3401c854d222e16cc849808711d2250c475889300d6019c860851121fa00f414a813b04be24a487383bd225e076c1d5843080ab019c860802f21fa00247e68039221601ac34a803d00aa01cc05990d3016a396ca2a81db212644ac27d83f6810f01ac0048fcd0072153488b8511005e43f435f803d0e22396c849406b80ce43040048fcd221600bc87e806b12764a7c718904b01660ad4869406b851e019c860869500721444017930d21f9019e01e80870072144401790fd0d7e00247e6854d222e019c849871111d2250c88589290dea0a3c72c912480cf00247e6803d00aa01d40e7806721a60abc05a406780123f3401c803d025a073c2d0912f0d2201d4288802f21fa2224147829900ce439a017c0091f9a3bb477791790a8600e488f40099dda3bbc035911f026a424c00490fd0106215a004c03d00d6447c04790c12666439c7768055026a424c75490d3052e0184116859d222e070c11981391dd6133c291817d2096387400c9015018200bc0048817110e517c41988310b5a20ec8ea936d07820efc095910b023a037406f847505aa110a0bec08f218201ac88f8eed007a015409a90931d52434c366933321ce0a5caf29015221600bc0eb4135807a01ac88f859d222e023c860933321ce3bb409a90fd12ce434c0a982b110a504d601e806b223e167404790c1266602240b581eb222e439c0e180551dda3bbc42b915b0b420074869912f052e22cc1bf9309236a05a2047c03d00d6447c2ce91171dda3bbc04790fd0a8216640be9093037215b409a417d8daa42cca9c4135a096442c01e805500d6447c777808f21fa456c86980610526168489780330b3a445c29a9175014244ac419877f24864e1c3a482cd21cd023e019803d00d6447c2ce91170112148c0478293053a434c873925b243e412c8498e03037225ac513408f807a167488b852300c613d4019808f212616cc0dc878a811f023c869803d00d6447c2ce91170a4600cc044921f0102439c0e1925b2096380c513408fa21600cc01e859d222e3d44366909303ae412c03d82f280d701ac869813521fa00e42888089007a13a4885808f218205f413c807d0102439c8258e03212638c495b9542811f01ac869813521fa1afc150803303ae412c03e817c80d700e4274806b007a023c14690c0811f087441891d5203a0c7441a89431066490c035829b0d8200e42888033011e3a241758767226613241b0421d8072) (q (ReplayFast.packedGroup 6 0x24cc895901522161da457c403b8072015c147800921e6002c88f86931dda01549b5912b0d761da44b2804f202a0d7401d40578016447c87384fb122d0156147800b223e00248798eed1dde006c008807d00ee02148258fcd21fa0a8c873916900aa0c341809015179a021c01d4055a2d2095c12d83970cde19c4198828705d20f8201cc0391f9a015402b910a80d71abc18794ad04b2004c00883a1072e0a2c198867905d20f8414240578016447c15090c10536434c14780570eda1dbc895912504ba0044a56405780ae43f4005911f001243cc01a8e2f127a487494b40578016447c15190e7007e0a84860829b21a60a3c00490f30d263bb4777808522ee097418b912b07ca405202ac00921e6002c88f869300aa015c87e806b124e1bc2035c00921e600e47e680350016504488f4057801243cc01c8fcd00164bec88f405580723f34005911f001243cc02b805525f643f202bc00921e600e47e680350016447c01ec03d1065015688590e7001243cc01c8fcd006a002c88f86931d16223c82590930ade44ac35d876d0de22be449e9015243a015488b93fd2a3a41d486982351c39015601c8fcd0016447c00490f30b9a55cc995867f21a6387471081bd20e900fe0058117223d00e601c805519cd00e602a800b223e00fc87e803921a6002487982af0d1a430202ac00b223e0154860829f21ce015c9b1911680af00e4869800b223e0154860829f21ce0ae483a803f21fa1afc00490f311a6235494f8711212607549354055807e43f401c90d30092002c88f800921e65154120893522564054825910b0eda01a201fc03921a64cac2d586e32bea01dc11a800921e6002c88f8693056a0904a1693b71c52412c1de875b007e445c02a907511a6237c41080570092430494890e7285e424c03291de80af01dc11a84b70056064c1bc813680ab011c45a802b0262176a01fc241056a38a43ad8337276e0ef4371942d20964cac2d58077046a002c88f88e70b9a41d4849812900ca4d8c873891503660de40bf802b10b601249219291218100e6005911f001243cc3608039218200fc14c90e7017e4cec89791251cba442a01fc03f224a00e4029d33b218100fe01c90c1007e43f41609230807f0024879800b223e1b0434990a50016015c88f40398016447c14a806b127a00e201ed21d09c500e6004902521e500be00490f30016447c14a9026801700bc869803f218200e40058fcd001243cc80f88d5253e00f42a48066807b00f46f0403f807200f40058fcd001243cc3548049229a43f401f91170aa2014c83a805503c202fc05d8703225e01cc36895812096021e324912a80ab002c7e6803f222e45648498551007200bc86990e707f20f0c6d7405380163f3401f91170aa200f40ee80bc807f002c7e6803d229a178c0299075266600fc72d85dc80a7002c7e6803d229a43f401c802f21a6002487985ef259500fe873802f21a6002c7e6803d229a43f4366945b014a120401c8eef1b62424c7ce945d286e50ca01cc03d001243cc01c91170a4e442a01ec00b059e3f3201cc51100724304354803d229243f201ec0091ec100e601e90e70a2200248798039001243cc020802f21a60a440058fcd00f21b5499893d5266e424c83a912f036619a201ec51100164d8c7e6403992a643f2005c00921e63d9401c90e7005e434c00490f3007a00fc02990750016430435482c70301002e03086a10526002a029c03f007a00e4873802f21a64ccc86082cd0efe015402981032249015616686a50301014e149800921e61a842f18061006a3bb4777912f26e614bc71288d511be06bc0dc82eb05ea47544109093202a0914096804d06fe05a41af8209063a0cf419a85a304e6118c2c683bd025d00fe895803f224a1c2400490f30d3200bc86986c7007a00e48738061006a08b42668eeb00a64ccc860829300aa44bc9b9852f1c4a235446f81b923aa24b4410827728021e441228323173a22bc1eb4055805e434c01c90e700a64ccc860912b007e4494384800921e61a64363822d099a01543c6892d11aa1f84885405587563252029c02f21a600f400490f3007e449434c907527fa018400582932182579480a8035037e237c41b88b0807f00f42f1803921ce00bc8698009007e0a4c86093332c260ea42d4403f807a00e4873802f21a6018400490f3007e4304999907500161a7489783a92c2500fe895910b005e434c030800921e61e1401c90e7059a1b1c2c19015062a0154aa9835e807b00e4873802f21a600248799117007a4304166910b007e44ac029917311ae43f2029c02f21a61b1c149800921e61a8401a822d099a1a8c3529125225e1f8438488d511be24b4410879f048900fe88b803921ce00bc869803d2182442c166800921e61dfc38287e10a8a170c46a403d8072439c88b86a9058e45cc87e803921ce0b1c01790d300c2002487995e5202a442c08e88fd0ece1c1489984c9254d00e601790d300c200248798035052e00f401c8891106a23a4a8e80a1222e06dc849933100cd00e601790d3052e018400490f3006a00e446a88df106e54740509117036e424c99885c2807300bc8698297001243cc01a8039212619942704039801243cc01c90fd007e4304998911726e644bc02983dd20e9014e16193d8807300fc8608233005e434c14b80610012) (ReplayFast.packedGroup 6 0x28d451c8fcf224209bc01986952a1501b6200838d24ae2942035c067046601a4861803d069e26bc000846d0c3e12f446491c50e1634041c38717009e284401c870080d300a4559406780522acc01e87870f0200a44d788091522019c000861f04aa190450a8a491c1627cc480857700720b62033c03d0f021e24342867f0cee08d400b801f0d1208cc1aa834b0c8228bc1a280b509da2f542bb40578afa567c00383fb28d642cc54b4029a526015c4e685f300ae2a4423685e300ce2a944d78639045200f42d58977244a1ff450884bb1196218c0149275088a12a425f87c5027207240b98a7e8053007c01481a9236a0002033c057139a015c00b801f00ce17fc05b406780ae26bc548803d00ce01a42f98aa480d3007c01485ab034a3ec40b88a1680cf024c04a8a1708da08d41198a2f15321bec16885f907fe3fbc552405780ae479c50140578cee1a243d48a910452180432c861326410156300865880a707dc23f8aaa807b00f455d404f9de2430ca369126807f39247bc89b6807b00f401f8807007e013c01e867f0cee08d400b801f046601541a38053144a0e5440786ff0c6e0d1432c86050169014e029803f007a015a02ac053007e00f402a80578452203a02ac7d1009e00f44d7823914a6015c5448f37140e07e435984b100a9015e01e89af14a6013c342867f0cee1a2402b8067140e2f5407d806106260c442b340678fa208e40fc80550d65015e01f86850cfe19dc34487ef09622f549ca405586060c4c2b3403f807e26ba029d1b5009f013c03386770d0a1ccc893404f807a203c524804f007a19dc3428733135e1c7c403863700a6082c00b801f02b24c444e680b7153202547e340538cee00f40278689046e00941b091cd003e005c40387d112fa1ea411c867f03ee238438f86850e6608cc1049071078e29aa027c03d06c226bc027822900a5013e02780539476563c4f1404f93e6563c52185811fda021201ec9af007a131c01fc977001e1604886403d8d0a19fc33b805500ae01a40358aab24061d94003803d0e660d7c01f8a01143659fc4fe403f8c2a49d411a801f0466159c29688130ae215842a1854105a2107c926403d80aa01ac342867f00d22aac3b28353007a28cc510873d084500f6034805500d6480c30a805715560d4c01f80070d0a19fc3b28235009e376401e805300da1dac30a85710ac24e1c7bb4053846a08cc18a85630ae24e1c2a18fd0809f1324027403f9402286c4fd803f0992014a035c05703f2285a034c0570d0a19dc1a4873300d207e413a8ede80d319dc34283490e66015c02a8235240601a4035806d0e3e021691289fc80db39ec79382911e7d01ae1a6922513f501a633b868506921ccc1a684c900a63e6c38f8a1e80af19dc342805706921ccc02a80692406019c76f40698cee1a141a487331dc2019e38f8a4880af084c02a89af0d0a19fc33b868917aa015c07d80619cc639949014057846a08dc11981cd0992015c52c861f0b0218ac32895ef1242249451a91c5109e0d4c5108eab01120494068831b0e2e39548da89da80af0734342867f10021d949ca40558d1219dc34284a30cfe12845ea84a514ee130c4d7805506a61ccc02b8a1b140227f439e871f2341015e02b958d1469015e07d906520c61cf438f8a4c80ab1a2433b8685094619fc2508bd5094a127c53b84c3135e015402b8235140a27ec5378a0080af297407d873d20c9015611a8a831436297c51980fb04c64172029c67f0cee08d47988e6f052a1bfc7ca404f846a005c0fc92030c2a3cc47379275052641ec720403f8d0a19fc11a82330fbe1d9439e803d24063d0479482911e1900f673a8f4305223caa01dc48302ae14b4a574039ab3e5a4201ac61f1d1d00be2c585f30bb5002e37480970a790026005911f001243cc0178529221500be00490f30016447c0178fcd006a00f401f90e70016002401780390aae442c8798fcd006a00ec88f8e8b111e412c849805300c2434c37183392c62013c2cf912a80a7002c01c8009005e155c2ad8fcd007e439c879911f111e424c2e680350076442c745904b01420eec0d781bd202a0eb47a9403f8016002401790f31f9a00d488f94110016002401f90f300763c1488f404f80ba3dc2017c03b001243cc005911f0d2600bc892910b0ede013c2f686ee809f002c88f86c10d760e2c869402fa6764304027912b28aa434c017800b223e1b0400490f3008200ec01c8053225e394488b854700cd014e3bd800921e600ec355896105d63892027c00921e64cec86080410076002c88f86930d7645740058e1f223d00ee01c800b223e00ec892804f2256014c7e68e1f00a9014e02990d3051e002c88f8eed1dde0a8c15090e700d6430202ac03b224a014c8698039051e002c88f800921e601dc02a90c1053e439c055854703c243f48858933202a494403488d520964a7c19c93f91c7601b4849405580764cec89240538016014c88f404f8016447c02790d300a70a6c14a80531f99013e147800b223e3bb4777805700d6515486082a11f9900ee1478039001243cc005911f0d2600ec869829b052a0a647e690c121ce02ac02481e10a8e24c487e910b20961dbc718806911c6405490e830d263213941d39074807700e400490f30016447c3498057007600fc86082a11f9a02ac03b945503c2))) (q (ReplayFast.packedGroup 6 0x2a4c0be93cb158505f69918aa7065e0af4149826f02fa1df4abe8a9b061e286414689ce857b09bc4fa429384de0af4197417da64618b431889e902fa284a137d47d065e07bc991877d15362a9c4e783110c5a0a4c50c8f9102d6188c1374335984e356a189c49302de03ec189432f81962a4a137c4d3099e09ba179c7d11e290ab645186fc85174d0c2b783de805f18cc0174213a166162c0fe81fb0426064428594848427021c01584f30b49032e14586390cb611b49918aa713621df454d828b0c72084c94985e305e61ff40038ac309220ab431689f50c0251c44e78a6d012a032c75888651ad22a0409c87350952082c9ca91fb01da02aa145d2930be64a4c2f18aa714320a2c30089ce86470aec183c5b72ae10bd645f8d5a85e74a4ca3e89cf0efa2a6c4d885e3157a18d4a3e877d0afe025418382f511e20344428812301ea158c2b982f31f810c5e0fc86352ad2044c9ca85730ec254e42e980070c390c4e7ed812286232a9c187c5e9139d0c2e46889aa860f133426780950a750b663ef83bd05b10c0e3e4800885eb025426684cf024a14ec476884c85e7012c176c079016d0a2e317828b24de557a083c149020d0b663e487b300110b5e4349600859f0dcc20e94b48593567c38b82c79d464a12156c62303de134c268862d0559032e2098409081e28c450c89f514da032c540426f84de241c2de42c5856e1f7215ec17d13e90aee0f884d309a2184443d82188573039c076807900550ade38b959e856b16dc8db42b190261fac99242af89a61344156c611054323441b742938c5e0a36145890d10f61a0a145c4d3099e05c42de428788f64b1213cc641148909dea4081650906399c18383b0819752040b283730906106ca3183b1000a50cc0658277022e3c2213bc3730836518ca4d802a84eb463c7f88297230d09ce24994a684df134426988ba84bb11e4422425989ce180ca63959f0ac6163c2c6808501ce073437b855a84af095c20284091b05095e5d884011791090603f92f880cf010403342398c8602ac11b8455089a49d400c84be846f07dc80d861c846b11fc741423388d228a2114c8cf118a231c8dd84910c52187c32a8034843b18d42b842098b02538a0eec78f1029075e75f82448003000476941d380023b720e7c0011c3907360008e348393000438741bd800239120d4c0011d9d066e0008f068313000472b418180023a820bfc001121d05f60008ef88033000400c415380022eaa09dc001174904d6000838082630004957412f800229ea096c00114c504ae00081d2822f00040cd41078002062207fc00112a103ce000897a81bf000439540dd80020e8a061c0010e9903060008978817f00044b940bb80021fe2059c00112b502ae000894c814b0004083409f80020e6a04ec0010e4d023e0009532810f000445b4085800221fa036c00110b901ae000882480d30004345402b800200aa033d01f0d42429a030c49b239d015e12a942880a73f5c8c0915505263f8a027d0c3007f448414a90d4807b18a400b403b88da187c2c080338e3e471a014c49b0865009624d861f0865007e3158f1e802f1604af74001807a00a400084c709861e1c00b81f72406567c0034017807a00a41ab8017004a03cc00084c3098e13241ac89af13ce007c0fc9203232a3b0c72482911e89007e4d7803d00520d5c00b802501e600043c0878906b20d44342867f0cee1a245ea8f3914a9000601e802906ae0d444d786850cfe19dc11a80170d12009401d8bd5009e000400f80f3006600fc4ef926d2aa100fe723803f098226da019c001046a27f450089d30066281200fc9af007a00a41ab800100761a2433b868506a219fc5ea804f06b208d423f8053003e03ec9698a04803f1a2433b86850cfe2f5411a8017003e08cc52b86751e5a02e2029c235046640dc81a80610522282a027c35706b20d4451089fb03e2287c16a847701f600047318e6514460b14433959713b211fc0299203146613046ae8e2b207100ee01e802906b228bc4d7803d00520d5c25181f906b2005c012803b01e63ce401f403b894607e411a801708fe56549018615232a3af493a829320f63852019c0db04c64002014ca9100d2187c033803d046611b4861802906aa0d2c8da89f30066288424690bd13f257543ce8a6b02722672019c03d00520d540338233218608d486a8017003e19d414a910d2242414c81990ff11ae43d2014c06908da187c0338029007a26bc000803306b601ac01d848b09763a3c46388c9237e46ec027403b8466430c11a8017003e288c51c823d0cea298401d80b4809f1c5c11a90d508da005c1198057009e0f2c1e483bf1d3e42548d390e920f619d4519942913f5015e0008ef32446443402b8a4c80d7000411a8017003e08cc01289f301e6405c5338f4513be036c4fe86750916274425694e9016900ce4d7800100ce08cc03490c3046a435401e8767002e009401989f301e6405c4ef848b13f229ac03583ff0cd900ce01e834f135e0004033823300d2430c11a90d51dea3bc4779846d0c3e1d9c0198a4900d60ffc0368a4f14c2123416a927f077e4aa2036c017046e007c11c8233004a120c4e383b309124592035c28f21d20b2c1668fcf1e764482019c03d069e0a3c4d7800100ce08cc03490c3046a435430f876700da43a403582cb059a) (q (ReplayFast.packedGroup 6 0xa048bb916c850346ecab887ab237e09340b583f9050229d41bc82ae87ef187c3288925109e2444a7843e5869218ac5a183df9a5a0f7600b8c5129c607442be83f6871b2d0c1ee83df19660e341f28d5f236a12da1f2d1b516863a5c43b88a5093203ec79b8d2b05aa0cb490987350c824e5a1c6c4ad0c56187c1f28d5f1832160423c8651123e24848df8869238a4a04101947323ba351409c838d1a790f9630f8f3701f6126425c43df87be108c22a91b507c9108e63f8cb1004a32d21efc88d07be1154226861f0866357c60c858124ca19443d5891f124246fc434824d087e51cc0b584228867187c92c8d5d18a221cc1d4c47907510f7e5f88cb50c46110a1eed66317b22d0c659843306b20f746b18cf109a23a5a1eec35706b232cc219849d07ba35846ae80fb05aa21dc452832707be33bc1318db487bf11dc23f849f07be132420c81331b26315c67744d181f6024c267c877109e55ec909443386ae133c2198b5d17362f6c5c7965d2b2d10ce1ab84cf06b210cc6b18c5519e234bc07d80932bbd10ce24e83dd086621cc43494ed18a5133e4468b6f17e231dca7281d10bd61c5cacf8ca6899b18ac6fb8017069234ba25cc127087512de3158f37002e33fa256cb9b1e6e2f5a232cdf51e6e358222acd631e6e37da1f0c47707c111365cd925917ad110e63f8029196110fe6ae83211a8910ce6ae8d6088471be469e43ef8c3e260c16242a7893a187c3148d2b1986160404992650ca249a43d5891f124a46fc44a824d064205ac689915107f23424130847308220a9c3b493b487cb18a430f83e5093a0fbc00b847717ae357c6ae80fb10e610ec8e285eb07f71f741fbc2b71bc50fbe67f92591a550f9663b801719610f8616a8e2a87bf12740f88d5d01f60b54a3a87ab108d0f7667f956f09aa31da1ebd4b9050a020483f43cf8fda4a021e5c48104920dcc25c43c99b1e262a1e3c4912372527207fc0e701fd0f1623c8a2887870b2456c43ad80ca0e9607e803790d200da1cec0f125090bd64009222806f032423c862321ae0814094803710710bce24e81f1237e46ec1d288b8848f0dcc20d824684530324318849d08ce12ec46391bb0fce1f943619347006a08a43cf87a127c505f6114836e81930bd40fc80c905e60e72064c17d154e189c064847902fa18840f784d309a20eb21e0c4ab0f860cf217ac2f514310efe49083a990d247141d443bb83f20bca1dcc1f921650bd60be862b019218840f784d309a20bd21d6c611117a21bc4c583a8873b2b0c0be86290192188426984d103de22f44c5839d10de11e41d4d41b074754043ee43a1a96659ec0b0439d819205f431081ef09a6134431486108737162c6b243978bee084a1cac7c31d19032e27884f3037a0c3c2bb40c98196032455a4393901e003a19ec64106790e4631f81f71e5a1874667859301550e2e251863f0716146a1c0ca9f13650d762c58f2d25b2073c94240c9819227d2191c8c72d350c4628582af81ce03b401542398a164e42064c0c904720abc0fb89cf0bce2b0c55382f38fa23c3a15dc71f1dcd0abe0648239246655f4106844d055e2a5451e8f15150e269c31385e5002e0d72157c20d08ca056430f85e309a6134415781f10c56123c15d88bf02d6231c94c81e6855f083422282af29d20bcc50e42af841a111415786271426206405f42af82b2187c2f182af041a1114a65881901ce139c1888a13155a191407f92748623179454d42af899a134c2688ec50b5222fc49c4239819208e455385e50bce0c44157832307010abe55385e70bca51c430f84cd09220abc76284e7138646d42668ec526123ad40ac84e71cee0e4c53243118c3e18a455383110bca179c2668a0d137255f42738a091d8a0aba188c4d309a207c4a3783108703484c105815913810c8e191826f13810c8e07380ed0bc603fcabe820d02b22a14222905f25b10c4624e8322855f18a430f82ae847308e40fb820d089a42ca11cc0c9139e17ac3ef80cb28e22a6c9938a190c7e067c0bf8a8110122a4c217840921d1018616a806082a7042411c40c982a627d41c0817d154e187c31484d309a20c441c88919072a032450c4395899a3b142ce8ed487232a74549438d8f3a3e2209ad0b30fa6001cacf80850bea139c28340c98c7e1334267851b0946585c0649275026a014487785cd21d50e060a9838113e90e2e0e7927487032a9c1798ac286fb07dc859433d8fee1fec3a8880e8623134c26881f10c5624620a7c593032e053c596415393ea054c0be8627067a07c4188435d951e0964542433daafa05f4313861f067a2824236835c867b07dc10688192996111422680e701fe49d410f861306790d7630f84d309a2246421f9278868b128c05f431189a2134c30f8918814b12b4052821e82a7273c188817102a627540b989e1065f12a427f4153862205cc0b8817d0c4e054c1a284cd09a6134430f846d12320cbc7628ed50366167473b434582d6282453884a9209d0cf626984cf09a224642b68eca866f19140fb9691199e0c3e187861c865f134c2688ac1087e24620a9c47f097e05c450c816b20fe054c03f84cd099e43ac2ce90f8862305f426784d30c4e16f4413892305790c3e2c780aa857b187c327429380da082a146c261297d09be23f84a3000105fe23f84a302fd05f655a80cb8196) (ReplayFast.packedGroup 6 0xac29f859503fa001c2b644e58c7207e4003861d061e1654077856289ab0254b44438da35e506a19bcdd300760c4ea2c81f70efa001c156c6350503165c94942458c6a1f4430e949713da16542b141f5895607ce3fe8dea83bb1a8c15641d791b6163c05941bf812a15fc189411f8c4651ca01dc03b1be502468e28d0101224a8a000c485000102463068cb680772f640df81dd071a00ec0eb82a5168609142be861f0c860cdc1cc88c71192233490b91c5109e340438b80912b3e3552048c0c90c3e340438b856701a21c8438d870b237611b424682d505ee08ac21186290fce1f9439a87410f1e0a042bb88f303e607d407a88f9297e047c04887b6873349fc1b78d628123024413642458afa4644691824519fd075e5a18399054a187c119846d066e358c246927f05aa42f493d8035118e2324466860f0e2e1c8490b884f1172159c3c880d129e2049417b8091070e075a19bc7d1066e2a2a1f7c48b1a890e661cc846d0c3e28a46fc43999a5a121415dc4b1000100ee1c6846d168606fc0ee803b0b0215f46f18643199e09146af81132ad25a9cb4f8577022e37dc39a8dbf0c5210246b44245891a0adc01a403b871a0fbc0ee84d51686187c119803b1bee5a9c272403b8c3e56e415d803b1cfe1c7c21e8413081e26244c5889f105223141cc86610eea27dc06c8695048a1aec2f5897089cb0bac1b044d5871a06fc1f781dd09aa5a9c236861f086605f46fc44df882633c226ac4d5236a33fa26ac48d006a1c5cad78360886728a46fb43f7891a358a1c6c3ef1ba50d0e38b838c845303b414941bf87de07745a1861f068606fc5e18b5d17ae11b42c08a2917b64d0c11483f687a7248449590992b3108a630f846d0b0228a45ed86450fa207e4246927f006a232438b886927b603442b484f3061d06fe0ee92251ac207745a183ef068608a49a180f507a610cc26a84790c3e123493f8027268e00d4aea88c9119a233c3ce8717027221a442788c527b6034426f8d910b02048c0df89f689bf57441b144d59686187c696958f2366357a219d3430c8a1f440fc8b431ba2563c68c830f01de33921e9cc3d18a230642c0927f091a00d44668717109e0e36adf8120845348941c6861f09aa10cc1148d631abe16041e24229a4fe0f4c4678df7118a160411444339baa35340148dd086870fbc0ee834317862d741fb861f09c90fde9128b9a86870fbc5a181dd07ee137c62983430c3e374c2198027091a3582219c4b1086513b6246802689bf135491282eb0c3e137c1e98d6309cb123493f803511921c5c43484e3ab7e4f6a1e9c61f07a611e4314849125622a74514836f2baa00d446381c10d2e46ec6b48e69123a3a7a26fc47929de137c515941a89bf187c434886f1242263432785eb058a371226acc3d18aa1354236861f24fe2a7446485eb238a0b1462343f787ee314c91284790962187c26f80db1ba646cc7028fb31a79137e30f8d1919fe12340138fb31a1113569128c1887ef1354912861f07ee137c6b191b31ba9137eacb8869119221ac44f81d10e36199c34b886701b611e40f7862906de0a046a643f788f2187c68c8cff1a5e123431492790bd60fda26ac61f187a3154604849104663a3c2be87172b3e311a269c3691bf90fbe6f983ef244a0772052d213240a4b84073811701490fbe0ee83ef0fa2128c269847f0871134eb318c531686134422684ad0ca513462c08df4899b56fca0d44559a5a563c6fa444184762eb21f7c1dd1686128c1f7880508aa11fc22044559bf2187c31484550b02049c62884b98c9e12b6113892088ab187c6fa88751ac10fbe1378df906ae0fba226c2c90d6d0fbe62986291a5a0744a7283dd8e2e567c35b438d87ba18a462a958f1bed0a0606491bb09360b5445c87e70fca0bdc11887930e820e1cadd42298c3e194432986290bd60b246f341dd9be60a041c681dd19660fbc114956088871024ae744339f66364a114c75308da123c31584bb118e46fc10d80f50e6d077630f828116860e3418e888d19660fbc247846d1e9e07744058df717ae2a847798ef5103a10cc6d98d2b23de08a46c841dd87de187c140888d16860e34659848f08da3d3c18e81dd138a2f6c219834b171d10ce064861f091e0dbc74790bd118e1a5c38d91bb1d3e52cc3c786c3125d07765a18281071a32cc1f7888d0696077204dd3a301361e8a0eec61f091e07747478feb0e2e15f4211d59f1bcd077630f848f08da3d3c18e881d1fd615f415082bd07ee0dbc74790bd118e1c6c8df91bb049a3a7ca5986c30e8a4f840ee43f79a460b24acf8c090e2e51c41c08d0885430a8449543ef8502374a1f2c0c908ee127430f865124d2247c49091bb238a55c4aa487dd0f1e1b0c34b871b125d0e366598b43071a0f94236801f1ac10f9630f8d4d01f612646c3843a871b2f0c5cd832188da007a153ca671ff90a066f9838d19660a04b318349168618ac6fa80171a590a06659862b16860e341a8828117ae005c1a48b8e85030e341a48b43071a32cc1a883e508fe18ac30f84cd093a0d341408581002e5774932865124d20a9c66180f50f56247c39a84c9012646fc7e7832120c201d4689807722d90a061a6847f03ee18ac2508d2b19da11dc1fb857d1bc6484c1f791bf237609341908161296655c40b58db301ea1cd43d5953d0aea)))) (q (q (ReplayFast.packedGroup 6 0x4ec5a18123003e2d0c0df80bf030609b20dfcb43017e19148ec81bf04db03fc25b40bf8c3e02fc1cc88c910d247146808717236a1334629418389220fda05fc46d096219149b091d9037e00d425d8717119221a41f88c532836034405f968f09d61592091cdd3168611b40c182f5097623248e2840108da0bd425d88c910d246d4091941b14ce32ca0c1c18306c106fe24683ee8307374c5a1861f0276060c1fd8399118e23244668643115a21a48e2882923b21c2c6808d4b236a06fca0d90d707aa034c06b817d1b6e09b46b143fb9ba62d0c40792871bea0feca8444df89620fc605f848507e1060e6e98b430c3e04ec0c1864323ce0d8c8ec81bf085209246a5866c830712040fc813b09624d849a18183101e542494383630db202ac21482490882056c224401f88da358400f8cb2896f314c30f886d1a5910ce2a293a2880310046af801f1961100673f84b718ed0fee30f846d0b021cd48e3871702610f5630f846d086615f41fd426d8d2e16040be8719155236541c48401027a1e7c26f826d07a9137e272873b0d7a1dca065c7d10c8a3ccc06544d1a61e24da232d59508560d7a1efc2af2425016602c8dd306a20f7a22ac7ff29850f7e6f9834908aa2d0c91283df0c5632c463b958f17e11156abe813a84a7225c29a424589fe14d2103c4af1f65016609d80591ba6081c6f9813b16860d5c6b082531966091469642079be62d0c1ab8253040e3584210842708f207bc23284a303f21f443ff93432a9a54249438799019a4ea2103cd611686094c1ab861f0946598c22a94bb21d237e424d8d2d05aa036c1038d9288ab07fc25181f91686131c3c3845509a2062ca7585672a4e088a268c47903de11966fc849b1a5a0b54a768867117236d41b48d9288ab11e40f78df9093634b416a94ed0cce219c3ce88b906ce0ccc05f4253aafa314a122c2351d2d03fe321881902a6416c07f8e1080b3374c02c8df3048a2d0a11bcd290ad108d69ba94ec83af0a8c7ef412383ae314202ccdf302762d0c30f8059100a3bd411a81bf08aa128c05f80150c8649d4b40847d01de132c80b8e852a8904167558237222101665a1805909a2443202cc7d1046a128c09d80bf2c5e2d0c26484c700b20d7c22a8c1918a230d460482d5002e124c23b8e7f0c1e260c45c836706d2041461440598fa208d425180bf2c5e1d0c322835318a601642c0857d19da378c057825280b34d0c05f80f50c8a01640918cef04a73aac888825312e9048e23c80890092048c42582f11b25016607780f52c92093c3ce91dd1312213c2798123011201620dfcc51037e3152098c6d903f219143e8875702620dbe2788560862f18ac4168e96848b119465942378d5225d20ebcc191e6e2fc20dfcc4f0052306209dcbd9007602ec5a18237027609140eb81bf065a5a6c29788c6837f34bc1b781bf118d075e236863712be34b418b88c910d2075cacb8bf118a2123cadc87630c1215dc07a8cae83af07dc31b87d10ec618748078ccf03ad0cde3a289570a710c5e15684ba827700ec05d823702760c5c19691b508da12ec46388c9044e31546138bf0862f0cdc39a91b5062e0d1c2a08227119212f41b784de8a8311b462a8bfd0922104c6b48609056e3a3a27dc6970f4625bc291433782264e5209dc3370ec618dc9308e990f8204ec398821d272a4a4c0888d96866f1d8c25987f1066e3b0431b85d104390cb6248848f19690ab62478cb2848b489411bc0bb007615042a482ad046e31fc17a846d0976231c4648c27044e358c60c81f7048908de4da8d6306de2324113823718310ab631a93cd055a49fc2a188c7037e0cb427d8658865b0b545a1927f118e228431a848d0a964e5c39a832d01f632ca2a5c2d524fe2324246846d0ace520438b8e8f0122182478f8c8a855b150c62982379e42043c66781530f024e52087c63903f2001c1568237097e082c157810f044915262a08d73017515164a5853889f713ec62a45419ac202ec2a085438dca49fa2a0d1b518a503260648d6e828f03240a3426d819209b229ec0c9103d14ee06488108a7303244604535819223d2299c0c92709148e06488f28a37032449644ff8192206a272c0c90f690cde2048db485eb123c2468c7e81772f6419b8dd301760d4417a443fa846069217ac03b017654a45a18c5308f2188c0f783572cc632cc6968d612b2e036c24c80fb05aa219c45c91bf06ce10fc28d849f083e478a05dc03b18a602ec91282f50a6506fe63b8c271a5d02ee01d8c5309ca14cc01d8b4318a6139429a865d08f21f449398e7d0eba1d5c0df8cb309fe02ec35684e901a21584a0d87170e6221ac44f8d61294634b227fc6352a6e04c429c80d12836219c8df8d6109fe36d20dfc03b24e62d0c62984e50a6a197431a8cb3037e02ec35684f10ac21cc429141bfa4e61d5c3ae8e7d0fa218d4a9b81310a720344a0d8867237e06fc6af84ff1b6506fe6b08db5037e379229cc56712c239c41a98cee8a6b2004299cd5b0a5f32cc6138df88a5b0254b3644e5aafe18e4949852d01a2263c38b856100a24c1498884e48a5b4a4c31c81f90ac6198c293d311000d148eb49952714e5146e07d8d5d19e2024c6d6443f887e36dc6b184ff892a56a227dcbf10c62127431a8b431832357443c89990fce1cd42bb821d272e2394896807f0ac6) (q (ReplayFast.packedGroup 6 0xc948644291891a5a6a0e4c4691309065e01f8360819f472422880ce82070a3c082405da5e6072201fc549069215241ab854900ba11f417d90a90c6e17dc182829102063bcc2a590d5032e448401f82990536430c8748fcf060213e217dc941052318ec1cb805c832f18dc6a3881280bb18dc2a4847d032e162c02e85ed05f6583202ec58b032e18dc02e854908fa16ac58790d50a96144428085f5167a4c9487f91192592238c475921d106e0c3418a84cb0522128c24f932e862b0fac218824f04a20e9c83d938120ee3f3c7fb9120861b14448618675007e407c2a790f485f717b431d8e2907d20f9c2f041978c6e191c0cb88051c52152431e83852bfa1f0c36e963129ed065e323819710090a468888eab0da650ea081c6370205065e2c58549094a18ec31b84c90206065c08285e30c26185405a4197894a18ec2648105017a14040cb8551053e0bec039860c832f02f428090dd219618341489699009242da081c05d161d02a639e8f4c80bb15241a4805c80c713c42d2405d8c6e173c4098f2d0a0215241ab805d2af2156405492e72509017631b85cf10263cb472680f50a0215241ab805d00c60224b4c80ef09d601242b281030aa6178c2118581009e33e2031c6370b9e204c7968e4d0a0215241ab805d00c6178c0cb910d0b0233e47e790e9052e43520cbc35705d613044ee8fcf084a443487f861f061a0c5407785810d9a430c33a9127032e2e0c635869b2ba638da1cbc7d1072d173e02e854a8b9b17ac6ac456b9e8e3f0227cc421084e13040ea84f88ab317f403144ffa4c6519207cc0f901ee13fa2aac62b079d13e62ec85d280bb15241a4805c84d31f0c4d1425f8fa2393a050c63d2bf9018e2ac85550d4e4aaa02ec54906ae173403180730c6e01742a486470992028412f95790bfa4b9c40285010c760ac42c8852e84bf01cc13485f1016a0bec025829f2156204a050c5490992173403180890c6e09a407a805d0a0218ec28885ab0ae2028487b90c90846436c12f93a7077a4d4c00440638c6e1734134863b0a92191c26484c300c6041440242698c7609a2031c549098613242e6805d0c6e191c03180a18b0233e2031d0db100a14442d58fc10a0243dc03184f911d6224c050856b219227bc36691570012173c84745cd9e5a01722b5c5010c761564a9788a3273909a67148e4d0ae102867268bb680bb001c308854906ae191c402863700ba152426483570986028413480f50c761c14003856b1992041442f90b28ad7436c8818fc10546187c2ef81b7012a1a1c63340a18c761c142a49579234649d40cb819f017a0a148888cc9250644042e6856b19cd017631d86370a92001cb45805d0c2202f202ec4c906ae1c148a5830d263e33248818315220a1a3c85a82eb1f82562494e8885106a40fc02e861f0c9206bc0508c6d062e332a324c70522960c3498f861f19923f042ef809519cd18de1a98548816f162c30a8613016d186617080ce8c2b012c02385a48c2701d403c94848c2318ec1cb460d8c7615ca0cbc63b24ea065c0554609a30a3eb48c6429f8ce60a7c14c9654853f42e414890cc84eb113cacf41d784ea075c7f1829b23010a5685a8295053e0a448c14295a3160a548be46059caa1f742398c2c835706ac7d78fbb03823f0a2f7d0db1f820a5c86445eda44252e4a4994d88bbf2dec18b8b648bb318643cd84628baf204c00345d38bfa3a022e8cd511d2e32822e1c48123ed16ce0af954687f71e9c1fd45ad8b16175c04193448b53202477945a38c8e55822d0c491091632622cfc5811481164e3e183f8872b18f41ca455b89e603bc2b245498a920d762fa858b06ba3a022a4c55b0c8e001c40485488ab7164c2ad834b0e5e2eea2c9c0070771160e0cf842f04ae43a22b6c751102506fe490892b11a206fa2b5d0f72206145c29290ed00963f022add2ad0a99084e2fb863b000e084a2a6cef50a91152e00385499de642ca2a0c5410a92145c7c14549a1f614c47df4541a1d643c42928fbc8a6b2344929453383f65a82297c5710d5a06f2274c581197912de25b83ec89cb18ac7da44b783ee03c47ac4257896e095c6d444b784ae12da266c1a1033200aa25bcbbf081e35da1fece4d06e60ff2227c7310e5201a211bd48f046d10ce24889b283af075c13a44239dfe194a200d0b3250a001a1fdc4f10b450fde4c688d106ed0fc6233927a830f119c38340eb8322061a072c0e501d50fbe0c885d900f207921eac46d0c3e28a21ccc19129190e16a4994bd1e31061e0c3802a865b061c0a481e681e753a4227818d29f603ca185c0d109a90bd628195b285e758946ae42e7a42e119c24682d5070a2e72075c0eb00550ab60498411039509b6989906a837f11b484c950e83071a5c219413b924224ac84c830a824742644d540bf88e2081200fc01f28fa04ea02cc6e50975007e00f84b300b1007e6f9805908da007c18e8b430c3e048c05f888d065a49ec7a78035268e12ec2be8717118e108c8dd86971d3e1f9c3c786c30e121d144aa89590a6623e41178a0f05e61eda05fc12300b22d0c00f80bf03060d2c1568c5308da12ec46488690c3e21b4a0d8a6718ed060eab0801e817f048c02c801f2ac20ab405f4123a44a007a05fc0350e2e1d4c9f5864105ce58b4b5587c1013e1584088857109d2143a00fcdf31ba6) (ReplayFast.packedGroup 6 0xb5430f85c124ce568448f87350f562284b438ab913451a2606185708cd31ecc59845238b1207e432388050a46191c33483a3007519a631485e70cd2266446282bc8cff2bbc73f8ae28cd3258c62e4589a8e231821c5d4590716083a291c4a3236a0e0e1c1835e89f751ac5da4441812a15f409241838c5253940c143a98a4614e42c488a91231060e31486210c9e24848e2926703de11e43d787db1e7a060a0a7c14f077e110431083bf09f6007caac83a9124113ee339801e8883126c314862103de007c22092672b42193c39f87410f5a24848e284790f5e1f6c79e84fa8883007c2f385e50786188401482c9179d0efe0fc83a3a1660d74003414f8c4200d41ee83a3003e11e40a783bf2ab1053e2f385e5029e1cbc32181f901860b242ad84410aed0e8e00f866908ea18843399559124221a48e283a32a8119ce2f385e505922f4a334c49b03f2190c00f862705aa11d431081ef018615c4226955929ca56843d7891f0f561ecc38b88b916722cc4acf836709461064a5b8bb88883001c18743dd83f2190c1dcd0b30186175a1c8c57d29c50dbe38b87ae81871d3c1f580c3010a0dba128c251121508b630f85e5058a2d6a0a7c2c9171900d61168d41045a2c8411684b303f2191c30f846d006a12c402b833d101e35ac94385810e6a1d748e3871f1a0600fc24083e70882189c93e8651091624844958d49238a2344128870b097a1e741ff95f8806b08b4236861f1ada18a42488f4f1ad60e4460f9191092212cc01a8a9d23ce053c1ee4391892211b430f86291e9e21b43348d02845b0ee459483b9045a0f9c246803524fa1c5c2be959f1b1508b61dc8673096641bc21b88cf118a23248e28d0d1cfe187c07f8bb1045a0b842e08da11b16007c3e883908ce70ee4259906f086e2324271c8691a1a565c6174265867a203c34082648773138c1dc867323ce00fc27783e70c4e1234525467389c6479c33946778c4e11b430f867f0ced1a1e40482a889c70ee4271468592421fca33fc62708da187c9a392790f3a179447d8b3e89c7123423684bb119221a401a87170c3e138c578467789de49e2339c4b307720d843b3805715ba2d2c1168b1687730ee48f3867307ce123430f927f119221a493e857d006a1c5c27186768ce7123423683b90c3e00d438b8673003e189c93e8f4f0afa19dc8d9809b1a76015c69b4677ab3e312a339c48d268e1e740af858b0bee169a1dcd471077108be02b8360829f537c0a7822e88034714162422f81560d8482c877b045d0ee6200848d077119c632386b70c0e44621dcc64708da12ec46788c5077200ec5b0866d8c3e17021dcc6470966589c1dc440188020f9c01f862708d61884246844d24f1100623586210c8e123425d91b31192233c43488c527b6100401d956f2ab1100606881f9080119a604d83e68c7f1884248886c8b0b18842358f4e8137124430f846d0c4e12ec85e8035118e46ec34b91b70fce1eb404d43118c423b62116c48d0522231c46488cf268e00d48dd9217118a08b2170c5eb1e2508be31f80ab0ace0c442b9422d8d2e11b430f86290fce3a7cab186510e821cfc3c785eb0f4625a44b6851b129623dc117822d045639a42c294bf02320bda0a2c7d103f2051417084628ccb02142b34661a16a52a46ba411f90d2047a1d6c48f24fe231c46491bf04360eb410c40918122232232fc77b0f0e4a1a166c2cd0869197604181a485cf0b9c6f94379802205a20a6c379029a52421d0d1bf23760e8232ac41906e64e8437f952d0da6268a08bc4f3022d19266ff87c90eb20022173c5e91bd1080643482e7040118de453930a8b9f12cc31b8d9884cb07e49a184b12a124a1cae285ce848b099413382448c6f306c67a414b8296056c015463390e2366a118c22f046222e2306c7b3177d182e23c847716a117f6239847916a917c639e84d68bdf11e472545ed8c4621b204fc09f0ff5051e094814685c30b8417445bf8c3e340224bc5e70c52125c3d985bf0c16492a2dfd46b02e616fa2efc47b1f2d176613190ac8b83189c77e4449901e57221fec47d04a2106448542e1819a0b82180c4f50b810b8e180844885c31a04ade425184921f44240943305c212ac1b981f905c60944127809f022e56f41fe93348ba706d459045cf8db21102172c2e5038117362078aae86e30dc42914001895200022dfc7b30b7d17169788da88b4b127478841b589323c420d9c46b0c4218ac24781b50c9e2b040d982fe87370e6c46345a1a38a39fa2b2d2151cfd145628a86528ab357bc5ca41c1894e4b120ddc491198106d623581c1036a543c43381bb1cd907068d4846b036a0704a87455388d22f9a2a8c43521d2389c208931487b7126c1ed43c98b020f2473f454facc631822a5c81319551526280842489f3201426544c1acc635b222bccab0bd62dd2228c5cd1741109631d94da88470a3ca5c84c90bdd06ce0d989d6820f0554083400b8afe002a0dac621036901769a8805c819707e4065427788ae09da143c49f050d0b662d582d887d71f4c79943e9891e16821f3c03f003d0e9e03985f0872f129c44d42f188f20bc21c2c48f1e490c9631985c4862b12342478c82861b1234248848f19090c1630f846d15810bee4c9887307410a6e24e85010c7646fc8dd821b043203d40b58a7927be1cd43f485e08533))) (q (ReplayFast.packedGroup 6 0x75c1ab8d0283af187c23b81d71a920dcc20c81ed1306583caa441ed893e29d426041d78c3e1f64ae98873080211420b3c47b02ce320c5908d6b183e18ac2c080170c3e1944681891f12420f9c8df8869238a366c86b91dd1a9204e43ce8f6c82cf320c5908d6b0c56005cacd8d0280c307dc1d140538592114201dc03500a600ec397803f00c2567c33840618c8e49c4029403b8c8e589c01d835b051e51c403081671012446477983a30c0e1bec94284e72b3e4484b4990f50ef615d48268e910a8e3f3a0b3cfb304aa19044f684532232053e331856280c3194c490892b10d22344030846d028b0c5425d403b8bc6114401d801f025f139c38985070f4a02142b04061963a33f4acb8c1480a70d8401f864706c60a3c124880f0ce2430c288806709ce43d201dc5e7174100d601a8053007635046a980612af20416b4080cc80c3128ca5d9579003e109cb1787ff00c20d4c6b591e7183e1d0c3138b210c424d0c07a86450b023cbc0448105199501869a180f523ce307c6818d6b0d662c8201dc0531a8201840978053007500f66108c1d007a300a01dcba100760efc0b38145236a2c841f3816708f6053c4908d6d183e125c6a483730832520a0a2c1451641059e2f38d60828b0efca38814f124221a40a28c1e829f194c2c08c1d1d92357a01dcba10c8e0efc01d826f0c3e17044908869238a075c60f4145a9da340a066c0cd1ac104be0298061025e2e5c30f826f18220f7469e84ad0b8104be5d08647077e00eca3883570bce189c60f8b2129ca340a066c7c9001235b43d98d4880c3014c01a8d5280af1cf4030405380ae2ca4029814f00ae00d406684df07ce189c0978d8306a658bc9a180f5185e18846ce8581221a3cbc044842319a504be029835702cd033602b8da100ae014c1f3814f007e5a043e480090f6635da029c05300ae2ca2029c05700a603340a2934301ea30bc6ce858112fe3432066c05700a600d41174053829e015c0b3957900a604bc00f824b019a16046ce412f829e191c4028464819b189ca718d0c80a7059c1ac81670946053c02b81452af2007c0298643239203d4b4083450afa334c546812f03da033475584c90ce9033604480af0d61014e0a7816700a610ac066405382ce128c0a780570c86334c029812f151a1fd42b540cd80a60d640b34053829e059c251805719a6014c12783d70316033467b8a2c849f1e24546829480a7128cad284472ca20f5c02990790c11092e6028c310b1230b20f6cc0518622fec61182d528d6265c139414f80ae2ec40f68057029e46d41f3866d1242471443481d7185d07b602b8b2900ae2ec40a28057029e1f440fc8647049642cc0f6803a8497053c01a8057045d08ee23f82ba845f598c6c141ed8c4e187c2e0892110d247140c181d7a836395406881bd8e2e1aa20c1cc05002e30b20a7c057029e2ca40c181bd1b41060e8da83e71b422ec43b385e7030630ba0dec0251b39059e02b80351b05053e02b814516522ec46d0814f0bd6362c1648c2e829f18a430f864f09c624820a2c03500ae09bc6c1412f8c8638a41448570819b01f4a73405380a651840eb406ba686191425895c5019a46acade405780d6053c25881f91f0a05142408057084e58bc1a9934326c2479c0b58167068a04bc127964905c60ec43ce87a704760d9c0de95bd0f562cc45788b0f23ba124c1318983115a0f620b3c4b1003e189c9b0816b268658bc3a1842723ce0d4c1ab84810c8a07e41a2812f2c920b8c3ce823b0f4e25d40de95bd0f56093c0b3829f19f211e42c088450e2e170a0b3c481049e0ec41b38c391802124c1318fd107b20114457958b238a1c5c3eb4057828a053c035805702be07b47c2816683db120420e825082cf191c407928709620cf432281f92a6e0fac0de4145829e01ac32284b1028a109cb1794bb26861d0c3ff835f068a04bc12580ad0e5a0b440f688a30c061d1a0a2c14f00d600d402b8167268603d40a241678c8e3e1462186450962120c8ec826480af015c0a741459672347c3598dda80d7053c1178145268604249b083bb07fa059c03543bb807e0eea187c1f9061d0eee32284b10fa2385a16bc61f0b020974328871712420b5c2b44145829e08bc34e8add0872187c322805726864d8408486af0962468c23d864715e20eec01d8f0b028a170449f940e8d3b053c11784390d3a015c35246b38b0225fa34ec14f0c8a08bc02b934326c2042435784b10872468c23d86470c3e0eec01d8f0b028a179c2e0893f281e1a72357c47b083201ac1af824b02ce242a21cc4b108f61f4421c46a9819615a2352cbe1172a563c5b0469d981e1a6e1e48c5c845f053c117803f00ae19140fc8647101e4a1c338875d07d609d2349c57b2bdd1a3e2f38bc88a47374c2f28dca829f053c01a868f0a45171616c8b308a472ce46ef852309361a4c01f83e70d361eac55b85c48d37188492585e50d330b246e546938936148c1df835b08521a4c3d58f8f0b891a4e31487e5132621a4a768d1e8307126c310924b24ce1eb43d8873f0305148e34785228d230d5c402468f894652ec32388050f0e0d147f088488a47479c621414f829e00d4291947118851a3605596868d1700a46ed459f9cfe2b322c4c71f0b3d148e291947116c1148e2c4852328e20f7400f83570bce126c24b8c0f1872) (q (ReplayFast.packedGroup 6 0xa5c15190d522420a0cb1f87028103059425e4015a63e444404081ad11ba00548a742698b360eda0d4cc67234e33720b2cfe9080d019e033837f0202191c0b29627035247bc77992ad040e20220d4c06707ce04bc1bf8101074a081c097806707ce0e941bf81a9020104be1bf8101025e081c1bf8101025e06a6323956102cb019c1bf8349020104be033837f02020d2c033848106fe040416f82770c8e20141a4812f07ce00fcb13833b1de60702097c64706fe040413b8067100a0d2424082df07ce589c77981c1073d031e0f8864f123e46fc490849d24ce492c0b0824d1e7a1c2436187ad0b7214e448c80c71151019e160829528e20a2416085e300ce0dfc080858b025e0fec0b294f50ea618f493087b90f7e06a422f874a82cb0b042f1829504d22f24236861f04ee2dd42c582fb238a17bc3ed8b610f3a05942d342c1852a0dfc160826928e2187c5e489cb16c2123c12a42c1852a09dc5ba4295a8e20b8c161826900ce11b432382770bd6179c1bf8101052a18ac0d9848f088630e46298c4b06e20e5440482c1082643a214ac29519650b8ea388269058617ac34c8c4285870b8c7f482c286e330e41b8824718010dc661c8c61072a314a161c26900ce0dfc08082c3040e377a161c2e30c56187c3278921123e46fcae981f104d21274933924b049a05b4a3891c510d20dfc6218d1f0586506c1778e5485c7019c1bf8101040e09dc660826904ee2a7465142c38d8647148ee878f238a11e472a91dd1e7a22e434b870906e10aae5fc8b0529ae31f2143c755102509ae1d1801e84d3019c1bf83510201096e1d28bd880cf019c1bf810124460aaa033c37f02020aac25794710c8e09a42f1826b0b1618f406283fb101e0d3412d89750992019c05e93fe80cf11ec2c583fb018a18f425787d106fe1444171871309ce1e9406e8f190f7e06a4470955d1d823b6c7638eb70c2654c4033426b803e13bcab781270c4e179c2c094e316c109a6323880f04d20aac13b837f020211ec1a684c906ea09ac32087631b4a3dac6ab80b30aed09ae25786470c821d8c9f58da50d0254dc4ba87332b3e181c05e931d04d62c347e1426986fe040415594710c8e203c1a6826909920a1c76b83a2850f18f425786470bea02f438283a30ec64fac22e8ec11c265ac434f8f1701ea3a540db828685831c4c1d595468557250413b837f02020c742a686710a22139c87a8423094e177c1b2828f04fa019c86a90c305820b0c1554423803e069c1d28f8721290cee0d38f5d074909a6050833b04d110660db8b7c882b099463143b7a12e16741db43dd810249721ddc4fb17950ee673f8b12874b16ac3e480090c1a2f92174c07701690aae8908fcf082a480480e4287969e2e0c56586b316f109de1bf9225020103162c580c4842719cc5b1410185d2084c05b81ed006a0eec08082ab08320dcc24f85ab16ea09dc48f828707f90aae20c849f055509de8df8a752c0a2b7a080c21307760ee41748035016e084c1dd81ed08320dcc23d862707ba247c49091bf020209dc24c842b2c0a0864ad882eb133e2b1c0bc83a484ef520c5a6410187ba106423d81f70202059413b890b049210ac5ba43dd8c4e16ac15e842307b910ae48f8921237e4714b02859f15b5108e093858109dd0eee17480b703da00d4a388b75077646fc48f83fd8c3e189c2d582890c9d0f7631383d98c3e19421ddcd9b1d2e2b4a174c0b7042607b401a82e887071f44320861c850f566c14342e9832e0e0c1ab82e908320dcc1c1847b0b560a1c30f85c11242520c5fb4287850e0ee620c849f2ced0ba61c19663073d0aae23d864709f10a1e20c837308f607dca40816525d2399c073890b000a0aac14389a305d219e49e2439f992e125c66043838c3e170449083832b36089c5fb43838c3e170449091c5197a39fc63d42659cfe32f2109c035016e084c1328b750b563fa4a388289889a2d82132cbc9042702dc0f680350c3e170449588d124fe328c0cbc61f036902de00f821304ca065c0f68035051202da139c63b0ae24e5c2848664816f02dc3238272816f18f4252803f08f60e0ca38861f07460d7422c80b709920e7a05bc03f0bc63f5405b80fb062e384c73196931cd50e7e30f862b1c7a193c49091c5290619fa171d547073e1c4a132c21304c90b46abb94e485770f2465e424b84962fd2132c1ed006a0a2413242958bc604bc22b4289807e18ec7af83b884e720142a64265807e31ec65e8b0304ca0f24068928508ad099616a84d11cfd075e235862b091a0a4419188c9237e21a40eb91a684ab11e4315843b05fe193c90c8146832f065c00f42518c760ee42308610832f065c323863b0772114c7d985a8849f49e41888552849739fc5f3422f8e3e11dc2f842038b020c5a032c621093218ac17f843b0c9e019407e8921238a080a109c5b30425080e8f88036832f065c00f41ed80763502029c58100a5059e30f8e7f0af6192a01dc03b02ce00d4641842708f655f460f822f1a060f9c0f687f3040508be590862b29c615f4101c2c91ab107b648f8921237e520c6cd83731a91075e0a3821a82cf00d46418d530076479c60f8fe90592001c6ac85e50c2235820a3c065028e080a01dc03b1a81014e0bd8656807700d401d8ba102ce320c31581d706ae2c8460f8d0300a653920ebc1671906) (ReplayFast.packedGroup 6 0x19cabe8005016e050c30f85e508f600ec24c815f0c4e06bc06b947f0f3a02e40318af12a9221c4b0240b9981e11e405c91dc81af55f430f85e5035e035c0318c3915e2599479b854f18b9018e24c862700c611d459f80b90589035e2f280d702af34943ce95c08287187c1bf8005016e189c3278921238a00ec24c8e3d00ce11ecabe81af028651fc3ce954915c6268412a414389320bfc0bd8e3d0286269412a414783c6345a0a1c49905fe38f40bd8ae880c708d4b024015800a00d463d400580c6019c0af9225002a05d40a1800517ed050e0a381570286007c313817500c648940338bf7192e2c0c245801724fa32f40ecc57d04b232aa0bac015069e050c00f922500c605d463d414380ce055c259814282af018c0ab41a9835206b62f282c9195506a6a728b0282eb189c0d68b02828f018c03b40b99306262c8df882b017103e629182c918850376164852281730864053d1bf03e2086c118814680c700541a7801500c602e407c80dd014e007c30f8469091e05d42f295b91bda0fdc16240dd817218ac06e40f980ce55f431581df162a347430f8eb2814f019c21485f7014d0016241842903520014485406386fe019c00a8429051e18ac0d78647017203e4259880f2c4e0b4c87480dd0c22007c03183bd06e6129c13e839707e643549f2914321fd03e605c862b01f1018e30f862b0ca207646cd887310d24714132806315e10996a76858118b907666df8c392b1e2cc207cc01500ce191c07c861f2c4e0b4c32786110a45037630f86511a6e160458b40b9925623441bb8921238a005413280b9048e037407c81d88173099448f91bf1242019c00a84290c56057c13484951b3602e410c4269a38a39fc6df426581f2347a108c5e51895078e6e08b33041230ea0d4c42909060dcc33d81a92942518c0154157a44a00541a68ca2814f386c0ab848329be084407382af01d6029a06ec34d01b9029e05381e883bf376c00b8b3883b339fc6ee41ad841232f20bac62b0c9e059649588d12b39056e31d82fb0ae614046e640f9869a0052031d1f1168d017eace83a1118d00c63aa854a802b019c8f3801500ce057c018806300be007c59c847b084e023422d861080bf018c02f85e515e203161648b3e80c751c4033815f00be178c018801501f203140ad847b084e018cb04808d0f3a116c094861f2a92199c4c18fa71871056e03386472c4e18442918c4302970adc0e840f980ce057c02f85e30062005403b8d1f08f6109c0319609011a1e7422c826b01af303c68b863323b9018e03380150c8e018c77a8351130103160189225194631ec5fb94ed10de26341a8826480bf013c02f861f0062019c59c847b084e0314315864f124224ac5788869283647140f88479290639541b38373162e0bbc461849516610316912805f160502e600f816b2ce901de9128c7a80bf013c02f4063884e11ec1b9814b0119017e02f862b00620054031807729ca0d4434d407780ee019c213847b0c56187c32789210172520c60740b98c3e125421d80f705fe05d4315864f1242471443481f1063a0d9c1a88c0f148e34dc23c941b1caa1c6441180d701f20b7203bc4a100ce109c23d862b0c3e193c49091c5123e01dca7295490f3a30e41b98f89076600140a5407780ce345c1b98a75011a34ec3e8814a80c7347ca728c4280bf013c0189225194631ec5fb94e505760b443128454806300c4027d1e700cd00c6259801500ce191c01885e300be056c247816502be162c06285b300c60ebc05c819107de01e403b81e70c7a0bf44048b0f15fe013a0b2c677003d056e02f92251605017e01884b30c8e589c236806700be123c15384bb1192471404081298c22007a040c5e50c3e0b14625405f806212cc91285e300ce057c02f8bf718f60ffc333879d2c1100c623680310c3e4c5c2599225153a037458240319fd200c431484b3244a020400f80670252101c1678bf905a231f2040c46d0c4e00c430f9316806312cc912861f049e193c2488081124100560188067002a109c03381438c8e589c3084129a44a187c25e88c9010321a406e82aa80bf2fdc31081ac80630dfc0338015084e007c20e83ff244a0c7432380dd10121f247e78009006205940ad4031835e44640ec81df212a41dc094805f0b7600c487f93b721aa0f44365827b111621540a18621010106b65fb8b031946382c63d416582ca36a4b328dde82cb12f446391bf1b36469c15a8dc282b7330465189bf192d0206313815b0c9e247c49591bf11a2366c0408da882b7187c327892b11a20204651414b86e652840d4814a802b019c00a91da81bb191c1039560802b03740ad85e3244a019c0af85f70c06078c00f8705002a189c30f864f123e24848df91c5082a366c66c40dd80ce0dcca5084a702b6191c1b2847b0caa132c4c0880503520b3c0a581e3076a242cb1a90970c061e94a5b80dd0a82339c888923b0662185c930415b8bc64894103835102ca019c32388091f9e43a4203815b03c605ac0d68297054643541ee9120835b187c17f849d092a336a0adc62b00ce056c30f864f125623440d682a3053a448489d90c2835b3384ace8cc682cb0d440b241a983fa0b920b2c06706e6129c10385e3244a191c4048fcf21d2057c2fb860304d2078c44694b721ea05ac87f85190c3e193c48f91bf0352))))) (q (q (q (ReplayFast.packedGroup 6 0x372c2918f1282cb416400f415b80d6029ca6a81de828b01ac0538ca282132ce4053c10900be029c035814518f618ac0ad82591a4a15f41ec415b88da123c315861f1e9e34da0a2c0a700d631ec24785351255042658b80a780be0424315848f014e567446388cf237e231410d80f502b2187cadc82bd268e1e74b2f95c1003e2a2c0f140a78212123c02f861f2b72029cace88c71fd64d1c7f491bf0afa1e748d3965f003e0ad40a240a783ee0e8c247861f2b7218ac00f8165014e0af20a2ce0104b237c2053c0a70469042602f81f700d6191c084838316060514545875101ea056c00f83c1030b1644480827282b7189c0ec861f0ca2248449291c5109e0d0c2df414580d6017c0848647089104260a28b0303b2187c08441459606187c2748108824b1244560410984663302043ce7f197d017e08481250c42021c02f80f500d6051412881850c821d442b8807f031a5a4c08a92850ace1ab40fe8725025609e4244815a831b1d44320857100fe018c91193eb01661b7c279850f0ac615843018e9b0e4a1e0a0c2c10900d6017c0438125028a094407a822710e605841648290828b0b241444109824a021c03581091a3a32843158b3729c615f41648dc882130494310808700be03d432381090c56061458a8f370b0233f4ab08144830b1acc34981ea8213021c084415b8a4610ea0a2d5ef09ca127469041259886021e09280870c56056c02f412580d60494043846b0dca0512092c18d010e188403581251192233c43488c527b6535c0689285000e2bf430887f3003d0496092806b010e017c07a80050326061c56287550222061414a93eb0c82325c3e087bb0f8615c428780852b3d0a56248834f18dd06163108184832711ac3108af701b6535cb4d8e0b1b5a21ac21e889f05ee0a741a78c64830b21b4581412580d6021c0928b0282b703d4247821b237e231c828414d830a0532043c05f01ea021c315848f043646fc463959d181d017e02f815b1a3d05764c98873124202b4327415b80d6017c0c98a8b29aa05743108ca3052a535ca7294e310ce21a42be91bf2376056c00f80ad1bbd0a5602f8b3883d70b2459a419380be347c0ae805f032618ac59c82091bb5064e02f810882bb310c02fc05f052a0a9c035800503262a2c0f58c7d09220a9c2358621145212ec2be88c918ea21a40ae41eb854e18844368e0b0c7e0c34649834f081a31ba0c9c06b024a0a9c63d4125854e188406d94d710da382c435886909160ffc4278921197a08242c089f70c4e04942f1801f011207ac0c98c96852b0a5402f848f00b311ac02c429580d62c0a02fc00515e2021c315848f00be2a2c14a8c0d180a160423384bb119e23141ec42958c3e18ac2348f1f0c822a2c2478f4f2d46307202fcc0f0c3e021c630862b08d2123c93c959d118e46fc8d391bb1d3e017c2db801e8523373410c8dd48513326c12882270d0a327213ec5e5002909de0f18df484cb179411cc2c91bd908860028d9c831b01ac63d415d93764f6a098cd7b1afa0a6c6c2410980d6328a079d1bf237602b6183824c810f2fdc035c08700ae07e432283eb2d4e553425887d1000a58bc1c1834100d6131c231408781fe07e41d18057096219143e881f9000a191cb5380cb07060fac2c78487015a0cf4043880f250e1d7409885630f960c240c592fd02b9021e3e88a8b010e15843e08084815b5a9c301969106c1021e3408c371fb1015e02b80872af2007a043c057003e17dc2c5818d047200141108109010e067c0f281e701e602b4216405781fe099413b827d00ae15f4141c2c91a49015e13e862104ee189c0028651123e24848dd8869238a0a0c02b80bf01a234eca358e550e2e345c210856926120bc202bc26900ad0a0e13e862104ee001468684711a7628a468f427d981e09de132862704ee09f4a7194ed0afa219c8dd946b05925a046d7427d84ee5a042d58157060509de132862718c2538c2be82c91be109a6152803484cb099458b415d8182057427996430ac509965a580b915e209940f7946b13260f6c9128b2084cb5a045984219895a1fca02bc0ff00ad051e2c080cd8c420f1202bc2190c4e16ac132862114d2128c32192252d0247240a380f500ae03340148dbe80af2c4c59780571635099610c862704ca08643138643244a476401a8c3b180e36fc6198c1308de0f1a132c4a30c864894b4091c91876301c6df8c1301ea015a10cc21903de190c912803508e20d8425191c901ea099416c8e010d6634ea132c3690c4e2d2c5908b4709b22c5a11ac5e5167d08669128af118c231746078589183d078e2f28dec83af17940b341a9a8d630e20bdc15718c105d673f8dd082af1ecc61c4143923e24848dd91c528d60ee46df40f98bce2dd2019c477006502e6912803480c707ec2c78382802b1ebc39080c6800b013c031837f000a02dc01a801501722fda06bc1ad24f102e631381a8802b0dfc00a8063809e187c03140a784b22d1a031c37f000a02dc05380630076019c0d780b9093207c42d5847701f20a4446388c9046247140eb808081730dfc00280b7014e179401d849900ce057c31381af02ae02e2053c61f00ce479c1bf8005016e189c327892b11a22484434803b09320bfc48f806300ce06bc06b8291014e310a06bc49906fe019c0d78c0f014f11e4053406386fe) (q (ReplayFast.packedGroup 6 0x2f84313827580be005c5ca40e580660d2413a966301ca2d345b98ac92b1e2d9a072c27501ca2b740ef8b9484eb00cc11cc34900bd01961f3805e806701940fc803304d505fe898886910de24844c682e1047247c414140338066019401a817f08e6187c13796631dca17044908925238a213c3ee871718ba032cacf85690616312a139c3eb05ea09d20bfc0650c8a00cc3e8803503f205fc0ded0b3003d05fe772817f15e1019603281ed006606bc07496630c3e2ca464882031b3901960de803f003e189c01996630fa211cc14b806503ee0fb407882730b020aac4224297807e007c7728263236a2b82131c61f0ba506f601996630fa206f40fb8273052e098c1e482a38bce09aa14bc61f03ee2c8458181b504d509ce30f81f7035e2d1c6b58cbd1c7a42cc09341bd806606f412e82632b1e077c5fb426398f63cdc681425d962e2bc43648e7e837b00ccb318065003e2d1c0de87351e3202843d58cbd0aaa36fa0decd371ad60a5c65e40658c3e3b941394033806646d4019803f04c6019415182b50b02187c00f8627006a2d842388651124221a410280d1037a097215ac26315b90a8e072826380ca00cc00d9663006601949a180f52af2007c313835304c6332c6b58b210b02187c60f838d1e5e034404b92851ab1098e0329663006600d4b17934301ea55e400f86270e860d4c13182a30b02187c2398651108a249438b884f0242034435442a3ac5e19140fc8b0f16620fac69884c92a99098e6df8cf91a62055613189dc80cb05545d0803300ca00fc00f862703ee055407496630fa20a8c56e8f370b022da4239884507da03c4155c7170c823352151c61f175e2b6c23982a280cb05540328ba085472dcc18b8e970afa21cc2008bce82ab00cc8da803300ca307c590803f003e189c30f81ed08e600ecb318c831ad6160432893b51242249438b886911de506c05680d11ab215a42f284db00160d4c665406580ca0554b318bf71e6e31720aac065006600fc00f9663019e32f4313861f0b021944490886928360344205825c819f187c79b82651c79019657880cf160600cc01f801f135a0194083c2c90469033eb318b468067033c322817f00be598c0198b9f16a62e1cac78ace8067033c083805f03f200cc5a88acd01960e8c00f862705ad00ce0678035020e017c00285fd0c3e1c7c73f82d513062b740e88581002e00cc30786270e6a51a45ae8f190f862d5a083c05f01cb598c5f040cf80be598c06780e5173e2e1c0ef8ace81cb017c5f08f3715b9033e02f8b748157019c568401b87da052408380ab00360392055c64302aa052408380ab019d0a762f384ff05390a7e0cf801e853b189c2be85e50c990a6e3348b4a852f3a5c07d84990c6d0a5603a81a48523119c2068984851330847588c1284fb567c6264279881e1234182427782021694648427397ee06d460f425997ee1a0c630425597ee3ae46214251895a0ff200ac61f0c4e005210cc49102960ff20f5c0e9006a2da20dfc48f0c4217943f981bf04a9052e238892123a224aa091c12319450516321830e825f11fc1c5406b85d601aa080c1af025d03a61bf8100816f0dfc05b40e381d2186201dc37f00750386320852e8007038c00180e080bf051402f806b050502b627395ad017e04e406880ad2b821aac2b44145828a1444003806b0c2234b20a2c21900bf01ac02f957d181d02b630195c125b216343d4406b80d60b240f5406b84a2017cabe814503d6094423b861f058a260c8dd91bf00be55f4acf871700d631843d780ad0295094602f957d18ba01ac02f957d03be2bc20f5c06b0c56017c00381eb04a22cfc10494ed29ca219c12c96631be203cc0a542598c2209da128c06b03d618ac02f82512cc618ac1c884750c422d2c13e814a84a31a4c1c88b4683d7017cabe8c4b0c3e07ac035805f2afa2bc42be89f10212153a0f5c06b0c56017cabe825100be01ac315957d03d50946624801715d907ae3498c5c82532a34861406b8252017cabe806b05922fda094c05f2afa01ac0f581292cc6017a0f5cb0317ee32ac0f58cc08297094400f412980be55f4035812904b22fd40a58b008253017cabe806b000e187c12c8bf5160232a42be85150bca04a212cc05f2afa01ac5fb958f160507ae2be862929c5078e6608629160608245fb41d78c4e075a0efc62b002d0766382829e831b00145944185802e36220c1cb270d262c920b3c1671601056e0c18ae6828b1f7c2a74125893a10ec2db9474821318ac00b831707c9029e314812480bf029c68f815b00be07dc0358145030a017c0a28109014e06320c9c627166a187c2f2864e828b017c0fb83a30212056c053805f000a007c31381451e3605640c995c12456567a0c9c0171b91051659b864100c61a4c0ac8b35250a5704acf82af247e1414a0b410982b6017c0fb806b021205140c2c3830ea222040c241458212247c8df815b00be07dc00f8627028a19041c18a8b0ea215c407a807f0436122413c82592ac9042649091c5123e46fc0ad80a700d6191c08495611cfe17420b2c0171941056e0ad80a71a3d056e02f81f7074601ac02f80a702b605940c6c18d1671059659c876729aa247c49091bf2376377c65181f12ab605841269571296603d407b87350d86064c30f88bb0b7205920c9c70d0e8a225c4ae418d84b2) (ReplayFast.packedGroup 6 0x7dc051826a815300cc5f240a3a36a017c00280a3015203245d8861f04ed032674b91bf123e3c6c43991c500be065c05bcbd10c3e11cc16240a980be00cc0cb8be48147098c56e40398066377a012c0d30d2e094a001c003197a028c01c8003004a320a051c003007501862338436807700cc66040399606000e0018005007602dc01c80612b36033c62e4061968e00e6001803b1e6e00ec24c837f016e001408080670c56057c06e949d0e7a2664605887902d605e40bb81611e1203d4acd80e30c3e21d4054857b0bc62bc401c842703d207344d480c8807300141758b39135a06fa001c0391ad600e4001803301460f9c00f81250c420182092c5810c5600cc328892110d20494030c0610079049602f81ed226208245c340a380061604051803903da18ac30f8473276a194438e891f01e6031a051c0810073187c0018e9710f2266405194b30e6a03eca3a87ab24b221cc71e83170072178c093863b074641642d680fd83fa045205fc37d003d00e639f874100d6017c08c83e70f5a36748e2849903e211cc3ed86051e7a00e2051c0031d2e46fc48f8873242e00cc0518d9f017e188462f811917c60b846f7839d2b3e4a1469c871701a211bca5140bf9d2e21cc43480331c7a0c5c2be8def06ba4a146fb80d10bce02fc5f1811918bd028e79b8002808707dc135403780662d8c62a82e106ba3132001cb21165203740018b470c561264a4e899910f2086c07a83e7168600cc82c83a3168257ca001c0dd168e187c2d28473093218ac0f8949d0e7a08bc43a80a9132626544cc91bb1816135c2bd85b70b6a16c48e28f3d02f205dc092871d0e321dbc45e87db01fa1574454879f006e20dc420853d11b214e400184dd0d9e0c7c133882301460e241c3804281bb00cc5a54081806635b2027c4671e9d00e63d085451cd100ce027803901020014019834b006900ce040804f040e020400283e7007207b401991b501ba0316246846d01890376581803301020014027872f07ce3fa4acf8234806700e40f68081000a00cc01f91b51672328c06e8c42810300e404096a70069020601c8c9103160634040804f007200cc315848f03d6007c1f3839520de095c9aa8f2283d7123c01c861f1e222ec2040c18d0102017a0c6c03903da062c59483211921013e02780330b45062e01980391b05013e01c803503160404648818b0202013c01c818d03d9062e01c81ed009e123401a818b03d62c0c274805f24fa0f9a0c5c03903da013c019818b031a46d4323880f05d60d8c12490c304560c840dfc62b075a2bc20c6c3211651062e315800500be2e2451b8ad0809f00e401a80331946013c310803903da00cc0c582031bb5062e0198b38809f00cc62180390066013c6c1417f8c4e3ae42f3827917d1053630f858107a619420a0c92109ce2a8a072c61f081e039209ec0ed02a5006e00d805e823346d402f410b86ba312a06bc05f16cd030602f8b8b29ca2d6201cc0c100c2035c01c84730c3e007c2e08921238a1f7438b80cb0ac1035e06080610072187c06080d7081e007c072d4a50b81035e30f80330c8e374c65181b51aa6018e32080632ac25aac08580b3022208a2060c0e5007206bc06b840f06fe0302072c03901ae103c30f8033003e189c2f38ee504aa170413c8af126c2248c60f8aaf02d6218c62e82ad069e300206bc033188644c443482c91242372c1708b38818300cc32383c1074610bc760403981ca46d401c80e500660f9c5b08bc907a60ff2040c03301010276313861f01ad00e601c803301ca020632392230696203a01cc0e50182006c06084b1007200cc072803f003e189c1758647020e01c460f808109163524065833d05ae02746b540818c4e11cc30f8f4f029635ac78d872f2b3e3562038c62708e6187c246927f1e9e231c46488cf1d1e42f493e927910d247143d0879f010207bc51f82050462050409e838901a6047408c882305b61c8c4a388990a3614ec45f84f704e216c403841078c4e187c5788b21091a052c06bc1070c9d030607292330072039401f801f062a11cc06080c519060a9c60f40c58c4e187c19080d717ed03065818af1135a06fc0624039806603946a980392466310a01cc03301ca00fc00f8b390c4e037465180cb05ae376c3978038813b19140fc83eb019612c40c5814d018203bc2b487c10139037630f80dd1c79039602f80e5172a05fcb538ba082ff00cc5e4861f091a56e47478be10e2e00e2072c4730c3e017c0198bc915ba2dd424783f70c5649ec2be82c517a100ce1418033000a03940c6817f1a1a077c648417f81ca598c11040e581ca00ce912803281cb0a0c0bf81f70fa206f4125825d0b02039401986270bce194c49188632bde31ec0b882ad069a331a12ec24b02fe07dc072826b0c3e17042b28b16849703940199663168e092c00f8cbd0c564facb3587ab079e36fa125c66d2cc632f40b885e70066248c431834d055a33e20bfc0e52cc605fc14b858104b905fe07281af0066598c125801f052e09743b1881302fe115c33e8bf682ff18acaf7817f181d0a5e5a3817f18b9092e07280332cc6189c77285e70ca6247c49091bf120a471412581712a0e03d432093eb0ec61eac180857885070d2401940e581ca46d4072803305060a5c00f42ab80be156214bd66b12010a0e02f966315ba))) (q (ReplayFast.packedGroup 6 0x567c60b84d50a5a034407a8569043e038c08b4085804a000c01a8ee5183d00a600180710036009401a81f915ca3b94014408180e2006c0288025000600d40fc83a3010a3b942f38081183a173460a40859a9a306424880a2810300d47728ae480e3006c0288003006a07e413783a3003e3ac41b0800304de07e41d1801f004a00d400080e51a85006e0128ba10006020401280510c52006c0388085007e03260198104810b00cc02b8b87173e08245a940718006128c3218025006a2b3c038805f06a65a0458392751636100c262408180a2006c0408003004a00d404280c9028e35aa064cc1d0c3e013a042c0251aa5013e3148491009d02060288025163e05f458e4071804a0194567401b80a20094001801b173e09bc012800300362b3c2c083d5173101460408025804a01c4001803503f2190c02883a30186007c2bb85e701910146012800303f20e8c02885e7003d014602880710c520af2028c003004a01441378071006a247c49091bb10d2258c8988c5c80a3000c321802500e200d40fc80510746007c2f38085018615dc064c47306de0182042c629057a247c490892b237621a44688963226210cc62040518006009402881f9074619b400f4051804a000c3218071093618a401a81f9123e24ac8dd88d10fce10cc39a83eb00a201ae2bb857100c202142818007028a03b467240618ac2567c27980e880a3258c6ed403b8ae2175c29985090c3a0abc2c8866480530e8c5a14025804a032400181f907462d84128801e804b009402f80032af200ec06480712d020d141f3803305b21f2400481570c4200a46df80ef232500ee56e800300e2017cb4085c507cd0096038849b0c52000c01a8643004a119c03088c7119246ec8e287e70e6a187c74787170aee0b142b08567000e01440a240258192034c012800303f22d6406b822712423c6c1648bc0804b034c0648071093618a4001803500d6017c1f3861f005203e4030803b25623a3c8db88c70afa1e7c3d087170f6246ec01287e70e7e4e8c4a3851b2b3e279207cc0d300be000c321807103f203e430f868a81af0e8c5e140d3800600d403880c901a6126c0fc8ac715aa052c75383a30785034e06b80d281f31cbc061959f0ab65a1c074c0070289035e02f83e70006041c01a40d380be0f9c5758227059224840c940c9800609bc06480710c3e000c01a8473003618a45e48437007623242be91c5016d0326001801b15b901c600181f904d600cc03880030c86034c25180d7019200d4239861f03f23b942e08921124a471442787dd0e2e567c13e80070c3a163c0748c5f0186159c2b080510d1903a632195ab0a59035e001826f01a7000c01a803300e207e41d1801f0c4e179c13c8dde819303240698003006a01c42598033035e07e41d180bb1dca2bca069c00304de03260198071000600d40fc83a31676039400f40a38c42009a038c0a900e2017c01986470d22000c02f8353006633ec23e84a32152132c6e183d702a901c602f83e700d6000c01a809b007201c406e409b823202a201dc48d07e100de0198c60800700dc6418037000600ec04d80e90c3e03242598bf7019e18a424d80d301460f9c05d82c901ae03e4a3994ed18e103e6314886723761f9c39a812681af035c1c88b6c814700dc01d80a317ed034e06786290c3e2b2457b913110d22484164864f0bd62bf2067c033160a2ddc649913110d2248416482e11959032630f809b01d200ec01b80030ece033c0698629093603e409283e7003e03242f1858b059217bc464892124fe19442be8c9a824b126c30f80c510da009207ccac915ee398457d40d381d200cc5bb8c93194a0c3401340cf8c3e026c074803b006e00cc5fc8bef169a2fac24d838102fe1c5c1f3801f2be60e8a064c62129ca093c63940c596d63b94643409b807600dc04d80028147187c31381ad0971026e02f83e701462c0a012c1ef0936189c93f91b70622026c46487ad0f6216bc4cd94f90e7e0092051c05f018a0d5c651403b83ee09ac01b80a30076046407491b50c3e18a407c8c7b16ea3244327846f124a1ebc42787170ace567c06884411955029e6518c7b16ea324420784690bce029a01dc0370075028e58180378006028c0648037019e007c1f38033026a049c77987792be5033e30f80cf01a616941138b52819f07b40198c211dca2e8a01bc0cf01460324315800309323a5c43c8999006e1f9c39a8125003e049e09a90590e2a07f403f8114824b028c06480cf006e3a5c43c89990c5612643f3873f01f651d43618873238a03a40f887ad0c3e38f42d285af0bfa22ec012822c806f3a5c8df891f10e6049400f858b0c3e38f401b85e30bdd0496019861f1c7a06d410940cf8146187c0648af1059218ac7ea84b88193028c001876700be0f9c067812503da020424e861f08e6034c06491c51e360b141138c16824b033c02f83e7014618ac0f8800309323a5c07d887310f2266409294750fce1ec43d6873f0c3e38f42d788bb004a1cbcacf8210804b471443484792836477472a8f3d0049049674b91bf123e3c6c439805f00661cbc113827c819f028c06740d38c560572067c05f07ce2bc4256809c814707dc051811904d602045d0861f0b490326239862b03e2247c49091bb01e608c48e287e70fca1ebc3ed87b10f5a1c243d083368147) (q (ReplayFast.packedGroup 6 0x6c0a385810a46194490c80ac809f0194313803900d6027201cc0331bbe38040a68b4a806f191c019880900360054027803700a20f9c00f85830071013e0388033002a000c02f8af10c3e3184027834b18b901462f38b60804b0144012403980360054038803900a317ac08540398bc62d341cd8080805300cc2f38be48037006c01c80290c520144310864f124221a48988057014602a456e40578c521884327892110d244c449588d1123e46ec00a8033010e42644ff80c107760f9a028c02900360144314861f0c9e248423991c50fb60f9c3cf87a1123e1ebc0018039002a2bc461c8b6100ae026a028c01b0052187c314864f123e46ec01c801528d62d5c2d2805117d900a600d8039014e00a201cc00300be0d2403280392ab2247c8dd80a528d6248484c89ff1b51029602f8003069200e40329559125623440198dc3030e377a01cc0650c4e0054014861f0c9e247c8dd81a88037006c01c80a50c42000c05386290c9e2484434913115ba0d24054d4e51729029e01982c9015219f45a5857d1be1029630f801b007200a4314864f1242471400a8af116c211cc3d780a3181e0f2462e80030fb61e843cf8057854a18a4327891f237e0054019825900ae2fda051c349000500e600b801b803618a40518039014a1884314864f124221a489891c5002a11cc0018ad501821ebc8ee83e70f42031c91280c4814b124418840a38072006c31080652ab2248449588d1238a000c31484730f5e47743d080c72c42048a035c13b167100e600d8a9d00e1006e01480a3007201ac1f3801f0036067c15380ce80d700cc035403980662b7c59d80391dca0a7a051c0dd0052019402f80030696189c0198ddf029a380204dc033237e1f6462e8c0f18a60efc0f1408795aa061c5694071802a310a035cee517c900e60198adf03662c12014c015006d009600a8b60803700540198c4516763484a72800300664894a6a40178472000a00ac051004a00540808c910006005400b80290c3e169400d4017804a00540808071007218a400b861f002a07dc035403980e2009400a8101007101c630f8025002a040401981f716562bdc035c5a504d5005e6478017236a31c201cc0331926367c0ef91b51a1d00a60128015020200a2012c1f70746007c00a80e50049006e00d801e804b00e400183510049006e0fb801a804b005403581f7004a09aa02bc6290c9e247c8dd91bf03e212740b0824d296655c411880f702da1b0c38483a8804b01c40018015007200941a4862900ae3ac46df80171a2d01c6012800300720d2402b86290c3e193c48f8015010e1694038801e810f000c0438017014a32f2043c0a518f5021620890ae80e318ec2a48425000e142c29983de80af005402b806b8bce010a02bc039004a18a4001861f08e6193c3d7834900ae04bc0528143003d015e30f8717002a18a40fb83a32b3e007c2d28af502ce2bf201cc039002a191c0198809020206bc001834f0aa100e600a81f7054611cc01280150c3e18a408081f70006193c3d789210e2e471402b806b074600e2035c0250c52005459c8003020211cc3d787170c3e193c02b891f120a3ac42d2806b03ee567c00381130c8655a4b4f861d07d605ac2c385bd09ea15e406f84f10ad203b40e98da31b4e075c688406b82ca31ca02bc48505be03c4558831b068e08da01cc1751a310096012803906a2000a012c015035e07dc01c8057004a00cc313806b002e3802035c00300660d2469d405780ae005430f8033035e07dc5998025002a000c01985e72ba648945824057807200540d781f700ae009423980150c3e00cc00186270bce17048da89211246471443187db0fba1c5c0528071002e021c0b8959f00d637ba038c5c11246218c2f3803318fa05c4acf8d2700d7025414e838f038d015e0198015035e07dc5a480250c3e005401985c1236a24842d08b18804b0e8c05d40158232019c5d8807103ee000c00a801f00371d5400d4015802a046402b401580e2026c08c80250006021400a861f00d615f405180b7003d028e04280150c3e12cc038800301460a9404d811900ce029a051c1190136021400a862905420af407988c7010101ae1198b94802b0214038809b023200940018015003e01ac09780a30afa02de1438bd08147187c5ca89cb014500562398085013604640128003019215f40358b95014a02dc5ba898301e60052064c61f010a026c08c8025000601ac5ca89cb014a028e0848b74810b000c1a580718232026c03881f7000602145de922516e659941354085a36a026c3148275004901c608c807117c205f404d4071804a046403880250232026c31491b5010a000c05189c91726187c0848b73014b11fc05240a3813618a48da82aa810b2f1c00b8b8a8103124481640718b022f82035c1191791015e01983a480a34894001403d85b2325a01dc05f006b0d2c001402980663682012c11915b9006e31d9059022200ea001c0250036000c0fc8135003d0096012802901090096012800303f200cc01a83e70746015c5cd4035804a16ac5d080250192000a014c01b0006190c0fc80c307d601aa00dc003004a07e4028862900e200a41d1801b07ce357c60c820919fd006e00180510c52006c0198071010200a42518025006a3b942f38289183a16043298925109e00f423988450e2e) (ReplayFast.packedGroup 6 0x10c409b402d805a0154053c3510147132400a4055805a185c264865a805b04440168339069a0d2402a808f03ee553c2b14055822200b430b834d06920d443bb80a700aa028a053c1371df604b4b1f923c8147028c05280a70afe3b42016c1fb063a0ce419f834d06a200b405941359dee44ec77d402d83f607f40e68511035e00b4739813b001e13247608e131dc604d475d413b814a003438b84eb0ac104de77b94611df504d6363899082630d5c007412f8a02155c3bf8812824f049c06b4123824e035c01c8033000a048c02f834f00c6006c23584371192426401b4129895619043fd87350ade0cac130837b07f203840c792e6824f00142078039006d049606781710189000e00194d28247000c2e7411980060b9a08bc0030a41042e001880c8213000c711410780060672007c003001d04160018cba8203000cb3840218006008207fc00327ed03e6001959281ef000c5b840f380062e42078c0031b7903be0018dce81db000c5f940eb80063232074c003193d03960018bc481c7000c6bf40df80062f7a06ec00316bd035e0018bdc81a7000c68a40cf80062e02066c00319d503260018cd0818f000c66240c5800631a2060c00319ad02ee0018cde8173000c61f40b78006316a056c00313d502ae0018c2a8153000c5ff40a7800633ca052c0031615028e0018ce2813b000c6a7409b800637ea043c0031a6902068f3805e80e318e49d594fd031101a696a863903ee01a4003806b8cc6165c2b184bf01da0514112406981fe333c0a99207044a40a404193ef097d019e3e987d500d1019603c850e80c7000c62c405f8062007c02f806303aa07840ed965f041a532ca6e8447260204dc15c85dc80c700c400f81590bee20640f2820b01ce03aa02fc031003e0564a6585f7065a079c0c882ae80af000c6f44053806217ec00f4031a3ce51f40018d992afa00c2028c0030c91013e0018cf4807f000c6dd4031800600c4019834b007a0d3c031880919ea08f4094403d800634ca019c003006500ee0018cb8806300c48f38d412afa03fc018803b007a479c648862f01f632ba01ec03123ce360a01dd1e700622ca201cc00300422d1201bc0031b3100c6a3e80031ace000c01885ab007200dc018800326c205ac259837f2c5e1d7c2588473130a231c456833d0f5623fc6dd4037800600dc01885ab00735a043244037800655ac0018037100a34fa01bc031002e08ec01ac003072500c6a3e8003197200c400b80030c5e11cc78f8d668067203c69f4031a8fa55f4002402980061e5a012c48d1c86581200dc0031acd005e0018b44802b000c69f400b800637fa002cdd70007000c912800b000a000c1a580150016019c0328017007a002c002806700060d2400b801500ca59946df817d1b51005e001800b000a0b7c1a484810066191c4058ef31dea070200ac00b000600141a580150016001403380030692191c03286270066202c7798ef523de005c5828cbf194a0fa42c240178016001403380030692191c019880b1de63bd48f780150c3e019400b83e9054e2ccc3358d9a802f002c0338065000a000c1a48033167637740298daa802b002c0338065000600141a4801500662bcc5fc8c45091e0fdc2df871724fa15f413e400b8006002c152803f005200c4314803507220094259801b006e02ec0058017000600e41438c88807300fc0188029006a53b443480250966006c01b82fb017500d60148039007e00d400b82c91a0e12b41704037805200c43148039007e188401a800b002e16942f394e5006d00e60188029007e18a401a801b002e2e241c881d1056e2ea2018c0350036002c00b8015000600cc5958c311766343ca76886912421d5476482e11b2a204c6c640258036002c00b80250c5200a401a803f006200e4019801700063414a7294ed07220a942f388670262321a01ac035001500e6153863f006f09a46384031974e18fc5c4401b8076002e00b801b0c5200c401b800b0072342c1c882c9030900e60058031006e005cac78d0c8017028c00540378062006c314800b002e2c9c0518b110e3e0b1c0c14031803618a40058017002a000c1a4815a8037002c00b801500662cac6188d9f2b1e028c687400b8c3e005c001800b004a18a40278479006200e401b83e70036193c3d78921238a477434b80c7244a03140a38c8e804b0054019801700062cac6188d85054e4894649400b802e3674012804f00a211e4032862700be187c00b80030b02051c42286510e2e24844928869238a23bc86b941b23ba04e4068879d2b8215a46bd84db0bca002c1a38ccc80a30094027801716462c9c066857b05922c92027c017002a30b40be8c24804b01943138017002a000c0198b2b186200946cf403f802e2ca201cc6290c7e08246c040379a0a051c6854031802e02ac59181b301722bda014c015002e30ba012cd85054e1614649848b2c4235e200dc5e50bce000c1648bcf028e0d245e040178036178c0018017004a18840148629006e007c2c582c90bde3f5449086510afa16046f682fb054a00c201bc0150b56179c35b814107f900a60128033059253d2012c01500a2009400f4017802e006c0198647101200dc01c8ef3005209ac00a85e704321a3a014c02904d500e6001805f0696006c032862700be00fc01b8039009e099403286270c42)))) (q (q (ReplayFast.packedGroup 6 0x2b407680ab2cc602da055c0fb093211cc055831902c2036406a836d06d621cc43b9217114a051417c83270e36091205fc041026a0dfc1ab83592afa2a341ac8357005604d4054818506a20dfc05f828500fa549ca278660817f11cc05f80c700c502fe2ec80d281530d6406d804e808302a4a2c804101ad016e05f90ae808302a409c816302a203741ac813506fe02a40a084e706ae11fc099826f0056484c1ef803b00b6126407d80f301120e9c82b8079038a40ec81a9037207a05c4350804103021b3446a929f02fd03ce273814b038a05c4097801e81bb0d6406780bd027202a409a837f04de07dc01581410076126407d81c502e238540de40a986b2013c05480db826a08f409b40a9826a11cc1bf802b06ae0d6454690b501523edc64092850179031e06d81868153047406e80a9030e031a06ec09301e603740c3d6532c76565a067c097012a033a0c2c359009d03360668fef0189060e28886ee83031444270417f8a2213f202bc53100ad025e04b805682fb15fc02b41798a56015a0bbc52900ad05d62f4805682db149402b41678a3e015a0b2c51d00ad057e28c805682bb145c02b415b8a26015a0acc53700ad055e320827282ab09bc01a407182c601c2037c6cd00dd054e016822280df01bca8d827a803b00741bc414d9f8a440c08d9042812b025402b411183fe04420a5c093009d04d601080368263346c9dc412d85362d0a094d473027e519a08fc03f01ae101401b402980521a1a04cc09900ad040e01482a881d7155c2a08056817f04b402740af8b2a1582055c2f32ca5029620d83ca805f12444d988c72376103c3188eb92ae200bc1c24081a28e159c052939480d7181c08c90dc805f05ac3d5802f003d015e0408df10156372c248805700b2312a02bc00700ae02bc65592d50c6a07dc03540af815e37b40408df10156372c02b8c272322231cace8d24815f015c31a80811be202ac6e58007015e32ac61388c7096e2afc69240af8156372c0408df1000e124402b92251ab21cf48da8d2508d25a6c16a88c7065202bc2548dae8157015c05594791bd902ae0408df1000e015c05f8cab03f218e47c886590156260c8dd92251ab24b1c2e4801e815702fc6558b3f04de312cac78d250692015c05f8cab010237c41378c4b0c72196472a871701d647743ce8f9103f2001c6ac85c91bca02ac96394771f12264c5e8811f1b1503ae0c0859d0ad102fe0408df1167e49646ac834900ae2cfc31a80071a4a563c62581f705025162040c0eb00ae4f2c3e88dcb08da32ac24784bb118e23248df8227189602045e8955f017d03ae02b800709625a9c6ac80af18964f2c2a18dca815f0c9403440ab8f920024a038df0813f1f347a44049813e01240a680390262005c01584c9069204d4147803b007e03ec8f0409f8092053401c957d0262108405787ff0252028400f802b051e027c38282c900c5027e00b814b020602ac075960510e63a6443491c50c82506c72a809f01a21c5ca44414b8136437c871876d21b5040e01d810300c504a605781312afa00e4024842106921fac0158017006e00ec03180fb1d5a007cb02887310ee426445281292071040e84c94b0815f005c1ab809b005602bc92c800a815f00ec024d68106920d5c09884c9029a052c14783d7094619140818345015e01240ec414d86a6013a098c131002d052eabc8050817302e4071846b015502e623384710171051e0d781ff027e09b20a2c477047e1c8417c414383de119c06d8200828300dc06b8411009d04eeb488034826f0d5c01e40ff85aa00f2053c4d329fe0a42048c48d05aa02440e4409f8956027a042c1c3212100ae015801b002e04dc1a4803d06a2026c042813b2afa035a042c0a701fe0d240108037025a021209dd58f00c504de015804e826b00fc2018036825b00f411e8036822300ec137806281ff0d2401c8a8c81fb41ac7dd8c791b8d00ae1a6802b0035017631a92bf00ba15da015c34d06a6340c0158976814b549ca2192be80570d341ac802b10021c7c1a980a516823b7c060c63526224a4c2b080070cc502961a6835900562c841a99323014a18d49ca912d01825a4c988821d0ace01fc046850e81830f7c03f821c814b09bcac78c1e811b19bc1e6405580fe00b60fc80fc80570d641a68d6a801f39e470981b11d2900361a6834906a200ac264800f001a1c5caf9402b822200b419c834d06920d4402a84a1014a04b404681fb089611640fe81f90056069419992f701821e549ab408d8896116407f8011066602349d68efa825b112c22c9255025a03fc008808d08b2112c07f80111df64e8437f87050a06552a07fd6990269029602a8351069a0cfc19c802d03f6112c30b84590c3607f40fc84a1014a49540d185e100fe00ac40983330a1202f43a38efb017a03fa052c351069a0cfc19c802d08b2029497b81370b9654ea09bc617102602f43828efb0cb20302052c5d52a4902369d9808c80ab0d4419f8339005a07ec22c81f90942015405283f307ea01ec0d285d50e29029626489770029003e09b800f014904de30b865a80ab0d34016843100a903060fc80cf018a38b40604055805a0d3419c833f06920154096c1f903f6068c07f83a700e6555c05a40ff9d82384c75d84191d29015602a8431017a185c07f8f63252503fe07f8ec080ab) (q (ReplayFast.packedGroup 6 0x41b4011811b023a40bc7fa8355260900560018021000a10d406b809d0002002c0098011003a0094058906d1f5e046c00a902e804b002c00180d7000200840028435003a027404a802385963eba00ec047009a0044009914b002b0d3c08a40058006035c04e812320d6001402680471156400a002c0030042000409180d7013a41ac00e93132116001459e8061003d001604a8f008003048c00580010006008421783bf00521d44ade80030042002c00083bf2a6e1a042178123005219140fc812b0c8a3aba001c021000a002c001805f00c6048c25e88c910d20d540154003809e00140018001002a10b401184b100160004091833d06961eac00d8135014e00fa011c001024620240114003800a005402f800302465acc012842c800702e403181230016000c07c8623096a23244348a2b27b5008e1df8102802b001402f8063004602e409180d9002a12d446488690057565c01e402382462a3402d4019852a05c48454015820a0004080400b806a002c00c8063006a002c02480390135002e06b803500460084005813500c600540d780a1005600ec0009361023e3c2c0a3402b8046005402880010075008e0058015003e04d4031802b0c463e6200ac0350016045c00a81af0042026c04e8023012a05f47e0813120d9008e2c585f50561002e189800a8033014c005c26f0046002c267811100565814021400b84de02241898019006200340498095001601f401580a1035602149098111034e0ef407d806c80fb002c189801900620034049801f011209bc0b581b7020e049420f80b680170c4c00c8031001a007c137800b00c305c401d400b84de0064018806100160ef4189800d012a024c011921328b201b697a81cf2c82020c81b891320790186005849f077a0c4c03e806080170064018800d012a024c084826f06260064018806d020e069c00f80a90056028408880231d26005404d9259211618bc10b800b010e0f84078406d86a6018618980190062052c006401980320c4cabe85f50145006600c8313011211fc137809100da03dc8da9213240a039c26680a90056018400a809b0016496406f409180320c4c0508085033206841ef401984de07dc31d9459012200642b9850b0a120f7c91a858b0a66097c2ed87d30f8d00662c5921301ce516423f9205003218ec0fb9391082e1872051c09501ad028605480a2812351648da831302920f7c1cc8060810b022405b81b7010901b60188421271d008e065802a8017131c261802301ae005c010802b03ee4d843e8831d24260e0c1a0858b08c6002c184959e804700ac088835309921f4418e84c709860ef4036807d02e2007c2c980a104fe008c1ef406d801a164c909945901ce09fc036407d802e00ac08880fb09320a3c18e80a9013640c410a88772426213c0688153024201f403f817d2112244c8464069821e17e40344071824643a2030c02b01520f8a01bc7c9025a0022005c1a7020e181c08c90908003000401b9663006e002c04d801704de018c1a98039ab1e00f2005c001006e002c01c8061002a07e40a084c906be055c0674061800200dc32281132d1500de0009343000200dc32f8060806f000406d8002801758bc000c017022e02a400580dd000a00e401b80011cc2018a000c005007200dc233812300e2006c1df8001003e00f43168d6901221cd438b80612d0d01c600b8071069e042a038c0dd035e048c00b8071013a00e421a814b01f90376b4080d681b7055400b40d9800610b206ac08d214501c6038803901a9033e00b80bd019e3eea06ad1b504de01c402f8123086a5accb53835a80e346d41378071240a083c25f80e703360d6a038c225027a111410585630b3201c204ec09d00c5034e00d80cb81f600ea057c0af21d902fe2e39446815f3f040af90f6815b3ef40b390ea80f705cc03d408d8d4e1a8c2b0405780b2015c7de81771f89015e0ac90f102f2015a033c16d1f81016602b8fc08067019c01990f102b643ea019c17702ca43aa012c003020a01640314003800a000c03180170072048c756801f006611ac01b801b091a009425a803b119207e40a1803d02ae04ea019c0031d5a007c3208063000a11ac3b1962100761ef4a45400380064894093803b00c6001437292a48007035c0198063007202340018623004e00da046c62301d20f0404640338066018c3118017026a0014276801a813b04fc09a408d81ca02740718f9901dd01ee0ba80950395019e87b90ed02ba440a019c4b100662f840f980d680671d9c1df800d00661d9c32284b10fa207e471c929323461df414580af07d6032c07081dd021a03aa006c0d712ee20045f28803001a3e441898b61066a2dd2006c0d7062618d4949807b017e489405685670ac61ab404692ef0b2a019c2bb800d0c3902fe03d93cb17ca25dc949831317c2007c05f957f228e1c5c3bc808d043a54e429f856301a218b43058ba1113a2e5205fc0ad0ace02fc02e821d225a197203dc6352526034c06a95230eee01ec2b940d5a52618d43318e330181034e31a8526818f031ca0040318062007a02bd10300ae43b2063d1d51276060a05fcb410acd02de7dd90dd0372422a054c0a928f2005a056cd572a4e10fa055cfb7023640d2054d479008300ac1ab80ff008255f41ab803d026a061402080bf2d0202a4239802b018e) (ReplayFast.packedGroup 5 0x12e025802b1bbe0b64011801e8097008c00b801f00ba0ef4015825b081246944658863004201ea006c05d001900ce0fb861c804b006c0198051004900e601c84f500ba005c2b980732bda012c02d4039807213d40124053802a002a026c06100650116029804d00ad0016022800480cf00640054063891e06ea02ec01b001500e63c48034804b009401c805d2206019c914405380a602ba030c03501aa00e202ec05d02ce056487d405f80f2016e086856280b307e40d3844b08b20ec474a8e791d6e1ce4760404186e64caca5b9236802b006c00c805b002e006c00c80bd00823ef400a8fc502ee016200ac019289a0052014ce131f7a006c00e80191f82014c0bb8fc5048200a405f80c2808300640038595003602f402d8e130081016e02d8add012e2e1202ecfc502ca3efa02dc099012a2c3a029c0ad02f2056c7df4051809657b4012404f9bbe1a0c651404d8daa0012024c5970415011e6ab929a805b0d1c01640458da200e2000c069000100be01780008087020400040419c72000201fc05d000100f60608000807707d40004039843a000201ac977000100c678e800080574f340004029a72a0002012d2bf0001008e991800080434c44000401d8be6000200dc601000100662ff8000802f18d400040158cb60002009c65900010046000863500f2023c331400ba5260002002c08d0df9000600b800b00820002001c01300220114149400180320054165812300160074000856d2d65000600a801b000a07dc001800101ae048c00f817121160a542c783832d65007600180d7024601ac091809f06fa001200dc0010075006600081230006035c00a8021086a033c01d8c790036006400f401b8b56162c2fa8615016a5a64174807900ea40e486290d9211603ec0b7806e802b000c000802101ae048c00a8435019e3eec04990db019202ec062811b08ce123ca8780cd118e17d48df8f03016d005614780030042035c0058767002a022c04a86fb003601c421782b3057e0ef486190d522421a5436080c68037002c00180d7002a02543c3959e802b002c0008003002a0d3c147802102463eec7e082cd05660afc7e28fb91f6e1a547e787810f0e3f247e38f5b04863efc9de8fa8802b0054001802101ae048c00587670116025437d814d069e006c00e80230236436c88382b30531008e1479039207e411c21782b3057e02ac35d83bd206e1a54063401d80161e0488d40158002002c7d5834f01a50016001802101ae002c04e8005086a005400e8023004a452c1aa9424804b000c01080150016035c000809d000a10d400e8169069e44b2011c003000a00841658434803b))) (q (q (ReplayFast.packedGroup 4 0xac6d48021003a025400f80091b0604a409f909910c221cc0e3832f009d002600b80210052005c1b9805308360084009801d00721f3c2228041005d000600b8021000200c40094003802e008400980070052005c2ca80328003005c009801d003e000c013805300ba2d84236800116ea296c1a78ba08007000c01d80088063005c01c802f000e009c04a80290022384c3314029807200bc02e805f005100be00b8ecd0d1100260298355004e01740338009092217b4001805d172a3984686802f0a86340a017c053048e01da004cbe51a76025431195df10da46cc07a8063006235b2001c0170042014c1aa8003004e00dc011801f00561f24004817b00861c5c0e88d16800712cc01b805d177e005c013805d004251c401c809504ae10bc86c8fbb00060bb2013c0371662005c013805d00a60d640178013003a00ac00f8b4b16722b742488af116061f8ca958b29237e02941918b16805f014c1ac8b3900ba009c0158b4b08da2b745819471005e2ca2013c02b1696014c1ac8b39002e12440cf801f0c5a014c254917101ea49d40ca816b234607e402e80130042178c003803915ba012c48487ab004e2bc41578048804f188c0138b29083602941cb9255162e0a34590404b802e265441385bd0b0e187201bc0a9077a012c011802b006d) (ReplayFast.packedGroup 3 0x384c26490572676011c94680588013002c009800900990016003800b000a003c00e8017000613cc33180110abe07ec0598e06801f000400b800b000a001c007801d007e0154331400f802e002c0028015000e003c00c875d0a1a15dc9cb802d029d006600b80030e2e008c22780650a1e0fac009807f1eea381a007c00106c1000e0058019002e001c00d8005003a167433180110006003c56e401d8012004a002c001000a0092009c0010089002600d805e8007006ca914001802e009c00480010042025400140018152000402e8bc880130004054805d179200040548c43002e004c00b85e30c4600dc00080a9004e)) (q (ReplayFast.packedGroup 1 0x3b440be8be1197a02540b88e13008e3a52002c017000e002c00281f90cc60022002c003002e008c003800b003600d4002800d012a0024279859d0cc6) (ReplayFast.packedGroup 0 0xb80210002000c005801b0046007c002803d03f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40739 : (runProg 6 (evenMask 217) (s40739,get4 s40739 0) p40739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h64 h72 h80 h88 h102 h103 h104 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s40739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3300,(R (R Z6933 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z692 u16 16),Z4198,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1414,(R (R Z5085 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u106 Z2281 106),(R (R Z5870 u60 60) u124 124),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨(R u65 Z128 65),Z3491,Z7208,(R u65 Z128 65)⟩,⟨Z979,(R (R Z4503 u60 60) u124 124),Z979,Z979⟩,⟨(R u93 Z1531 93),Z5230,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),Z6192,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3694,(R (R (R Z7461 u16 16) u80 80) u104 104),(R Z323 u39 39)⟩,⟨(R u88 Z1122 88),(R Z4780 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u103 Z1796 103),Z5426,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2677,Z6366,Z2677,Z2677⟩⟩,⟨⟨Z537,Z3868,(R Z7587 u64 64),Z537⟩,⟨Z1309,Z4947,Z1309,Z1309⟩,⟨Z2050,Z5604,Z2050,Z2050⟩,⟨(R u88 Z2875 88),Z6630,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3328,Z6952,(R u65 Z27 65)⟩,⟨(R Z772 u80 80),Z4258,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1445,Z5114,Z1445,Z1445⟩,⟨(R u45 Z2333 45),Z5988,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z165,Z3536,Z7316,Z165⟩,⟨Z1005,Z4677,Z1005,Z1005⟩,⟨(R u93 Z1581 93),Z5264,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),Z6256,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3759,(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z377 u16 16) u24 24)⟩,⟨Z1161,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1161,Z1161⟩,⟨Z1826,Z5463,Z1826,Z1826⟩,⟨(R u62 Z2752 62),Z6424,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z558,(R Z3989 u72 72),(R Z7845 u64 64),Z558⟩,⟨Z1344,(R (R Z4976 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u106 Z2182 106),(R (R Z5651 u60 60) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u62 Z2964 62),Z6694,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3380,(R (R Z7075 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z905,Z4346,Z905,Z905⟩,⟨(R u29 Z1477 29),Z5144,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6028 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z194,Z3595,(R (R Z7409 u16 16) u80 80),Z194⟩,⟨(R u88 Z1027 88),(R (R Z4726 u60 60) u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u88 Z1637 88),(R (R Z5311 u60 60) u124 124),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2579 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z476,Z3797,Z7499,Z476⟩,⟨Z1190,(R Z4867 u72 72),Z1190,Z1190⟩,⟨Z1847,(R (R Z5518 u60 60) u124 124),Z1847,Z1847⟩,⟨Z2805,Z6518,Z2805,Z2805⟩⟩,⟨⟨Z581,Z4079,Z581,Z581⟩,⟨Z1365,Z5002,Z1365,Z1365⟩,⟨Z2214,Z5704,Z2214,Z2214⟩,⟨Z3043,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,(R Z7162 u64 64),(R u1 Z91 1)⟩,⟨Z936,Z4422,Z936,Z936⟩,⟨(R u93 Z1498 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2491 49),Z6096,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3642,(R (R Z7439 u16 16) u80 80),(R Z271 u38 38)⟩,⟨(R u93 Z1076 93),(R Z4751 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1735 u38 38),(R (R Z5370 u60 60) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2616 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z502,Z3826,Z7528,Z502⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z4918 u60 60) u124 124),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R Z5574 u60 60) u124 124),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨(R u103 Z2832 103),(R Z6572 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z611,Z4143,Z611,Z611⟩,⟨Z1391,(R (R Z5051 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2241,Z5774,Z2241,Z2241⟩,⟨Z3229,Z6833,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3313 u124 124) u126 126),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u1 Z10 1)⟩,⟨Z714,Z4211,Z714,Z714⟩,⟨Z1419,Z5096,Z1419,Z1419⟩,⟨(R u45 Z2297 45),Z5958,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z141,Z3498,(R (R Z7294 u16 16) u80 80),Z141⟩,⟨Z985,Z4534,Z985,Z985⟩,⟨Z1553,Z5237,Z1553,Z1553⟩,⟨(R u113 Z2519 113),Z6212,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3719,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u103 Z341 103)⟩,⟨Z1131,(R Z4789 u72 72),Z1131,Z1131⟩,⟨(R u103 Z1808 103),Z5437,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2682 49),Z6378,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z543,Z3877,(R Z7629 u64 64),Z543⟩,⟨Z1317,Z4953,Z1317,Z1317⟩,⟨(R Z2107 u42 42),Z5613,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u88 Z2884 88),Z6640,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3335,Z6956,(R u65 Z31 65)⟩,⟨Z830,Z4290,Z830,Z830⟩,⟨Z1453,Z5121,Z1453,Z1453⟩,⟨(R u45 Z2385 45),(R Z5998 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z176,Z3559,Z7323,Z176⟩,⟨(R Z1015 u24 24),Z4689,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u93 Z1591 93),Z5273,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),Z6270,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3763,(R (R Z7483 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R Z1170 u24 24),(R (R (R Z4835 u60 60) u72 72) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1830,Z5494,Z1830,Z1830⟩,⟨(R u102 Z2770 102),Z6434,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z562,(R Z4009 u72 72),Z562,Z562⟩,⟨Z1348,Z4981,Z1348,Z1348⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z5660 u60 60) u124 124),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6716 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3392,(R (R Z7079 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z920,(R (R Z4358 u60 60) u124 124),Z920,Z920⟩,⟨(R u93 Z1486 93),Z5153,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2440,(R (R Z6044 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨(R u65 Z221 65),Z3615,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z221 65)⟩,⟨Z1031,(R Z4734 u72 72),Z1031,Z1031⟩,⟨(R u88 Z1650 88),Z5335,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2589 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z486,Z3811,Z7515,Z486⟩,⟨(R u88 Z1229 88),(R Z4900 u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1854,(R (R Z5529 u60 60) u124 124),Z1854,Z1854⟩,⟨(R Z2812 u39 39),(R Z6532 u64 64),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z588 u16 16),Z4105,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1374,(R (R Z5009 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2222,Z5713,Z2222,Z2222⟩,⟨(R Z3048 u124 124),(R (R Z6789 u16 16) u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,(R (R Z7188 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z944,Z4451,Z944,Z944⟩,⟨(R u29 Z1502 29),Z5203,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2496 49),Z6136,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3649,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u102 Z283 102)⟩,⟨Z1091,(R Z4756 u72 72),Z1091,Z1091⟩,⟨(R u102 Z1750 102),Z5381,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2647,(R (R Z6340 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z506,Z3842,Z7533,Z506⟩,⟨(R u29 Z1255 29),Z4924,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5580,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2841,Z6580,Z2841,Z2841⟩⟩,⟨⟨Z615,Z4167,Z615,Z615⟩,⟨Z1395,Z5059,Z1395,Z1395⟩,⟨Z2251,(R (R Z5780 u60 60) u124 124),Z2251,Z2251⟩,⟨(R Z3237 u61 61),Z6841,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R (R Z6942 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z722 u110 110),Z4230,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1427,Z5102,Z1427,Z1427⟩,⟨(R (R u45 Z2312 45) u61 61),Z5968,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z152,Z3505,(R (R Z7300 u16 16) u80 80),Z152⟩,⟨Z991,(R (R Z4542 u60 60) u124 124),Z991,Z991⟩,⟨(R u29 Z1557 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),Z6228,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3729,(R (R Z7469 u16 16) u80 80),(R u103 Z345 103)⟩,⟨(R u88 Z1135 88),(R Z4800 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1818,Z5443,Z1818,Z1818⟩,⟨(R u113 Z2714 113),Z6392,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z547,Z3881,(R Z7729 u64 64),Z547⟩,⟨Z1325,Z4961,Z1325,Z1325⟩,⟨(R u109 Z2121 109),Z5639,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2902 49),Z6666,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R (R Z7053 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4303 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1463 u124 124),Z5126,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2398 45),Z6006,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z183,Z3575,(R (R Z7401 u16 16) u80 80),Z183⟩,⟨Z1019,(R (R Z4697 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u93 Z1595 93),Z5299,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2556 113),Z6284,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3769,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z441 65)⟩,⟨(R u88 Z1175 88),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1834,Z5499,Z1834,Z1834⟩,⟨(R u102 Z2779 102),(R Z6448 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z567,(R (R (R Z4039 u60 60) u72 72) u124 124),Z567,Z567⟩,⟨Z1354,(R (R Z4988 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2193,Z5693,Z2193,Z2193⟩,⟨Z3016,(R (R Z6764 u16 16) u80 80),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3399,Z7084,(R u65 Z68 65)⟩,⟨Z927,Z4374,Z927,Z927⟩,⟨(R u93 Z1490 93),Z5179,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6060,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3619,(R (R Z7420 u16 16) u80 80),Z247⟩,⟨Z1039,(R Z4738 u72 72),Z1039,Z1039⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5347,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3817,Z7519,(R u106 Z492 106)⟩,⟨(R u88 Z1236 88),Z4906,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1864,Z5538,Z1864,Z1864⟩,⟨(R u103 Z2821 103),Z6542,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z594,Z4118,Z594,Z594⟩,⟨Z1380,(R (R Z5018 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2229,Z5739,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6793,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z113,Z3460,(R (R Z7197 u16 16) u80 80),Z113⟩,⟨Z955,Z4471,Z955,Z955⟩,⟨(R u29 Z1506 29),Z5209,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),Z6146,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3660,(R (R Z7447 u16 16) u80 80),(R u102 Z293 102)⟩,⟨Z1112,(R (R (R Z4765 u60 60) u72 72) u124 124),Z1112,Z1112⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5407,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2652 u60 60),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z519,Z3848,Z7548,Z519⟩,⟨Z1278,Z4932,Z1278,Z1278⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5592,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6596,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4177 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1406,Z5067,Z1406,Z1406⟩,⟨(R (R Z2268 u42 42) u60 60),(R (R Z5787 u60 60) u124 124),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3255,(R Z6873 u64 64),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,Z6946,(R u65 Z23 65)⟩,⟨(R Z747 u16 16),(R (R Z4243 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1440,Z5109,Z1440,Z1440⟩,⟨(R u109 Z2323 109),Z5976,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z161,Z3525,Z7309,Z161⟩,⟨Z998,(R (R Z4578 u60 60) u124 124),Z998,Z998⟩,⟨(R u29 Z1567 29),Z5257,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),Z6238,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z357,Z3739,(R (R (R Z7473 u16 16) u64 64) u80 80),Z357⟩,⟨Z1140,(R Z4812 u72 72),Z1140,Z1140⟩,⟨Z1822,Z5458,Z1822,Z1822⟩,⟨(R u62 Z2736 62),Z6408,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z554,Z3885,(R Z7741 u104 104),Z554⟩,⟨Z1336,Z4968,Z1336,Z1336⟩,⟨(R u106 Z2171 106),(R (R Z5644 u60 60) u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2934 113),Z6680,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,(R (R Z7071 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4322,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1469 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2412 109),Z6018,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3589,(R (R Z7405 u16 16) u80 80),(R Z190 u72 72)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5304 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2575,(R (R Z6296 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z459,Z3787,Z7492,Z459⟩,⟨(R u88 Z1180 88),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1838,Z5505,Z1838,Z1838⟩,⟨Z2791,Z6508,Z2791,Z2791⟩⟩,⟨⟨Z574,Z4055,Z574,Z574⟩,⟨Z1358,Z4996,Z1358,Z1358⟩,⟨Z2205,Z5698,Z2205,Z2205⟩,⟨Z3037,(R (R Z6780 u16 16) u80 80),Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z87,Z3422,Z7092,Z87⟩,⟨Z931,Z4402,Z931,Z931⟩,⟨(R u93 Z1494 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),Z6078,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z259,Z3635,(R (R Z7435 u16 16) u80 80),Z259⟩,⟨(R u29 Z1056 29),(R Z4745 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5360 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u106 Z498 106),Z3822,Z7524,(R u106 Z498 106)⟩,⟨(R u88 Z1245 88),Z4910,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R Z1869 u104 104),(R (R Z5548 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2828,Z6552,Z2828,Z2828⟩⟩,⟨⟨Z601,Z4126,Z601,Z601⟩,⟨Z1386,(R (R Z5044 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2237,Z5746,Z2237,Z2237⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6807,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,Z7202,(R u65 Z118 65)⟩,⟨Z960,Z4495,Z960,Z960⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5217,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2511 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z305,Z3670,(R (R Z7454 u16 16) u80 80),Z305⟩,⟨(R Z1117 u24 24),(R Z4772 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1787 u39 39),(R (R Z5412 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2666,Z6352,Z2666,Z2666⟩⟩,⟨⟨Z530,Z3854,Z7559,Z530⟩,⟨(R u93 Z1292 93),Z4937,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5597,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2868,(R Z6612 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4186,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1410,Z5072,Z1410,Z1410⟩,⟨Z2273,(R (R Z5861 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3261,Z6907,Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3310,(R (R Z6935 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z694 u16 16),Z4202,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1415,Z5088,Z1415,Z1415⟩,⟨(R u106 Z2283 106),Z5874,(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨(R u65 Z129 65),Z3493,Z7209,(R u65 Z129 65)⟩,⟨Z980,Z4510,Z980,Z980⟩,⟨(R u93 Z1532 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2516 113),Z6200,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3703,(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z325 u39 39)⟩,⟨(R u88 Z1124 88),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u103 Z1797 103),(R (R Z5428 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2678 u124 124),Z6368,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z539,Z3873,(R Z7606 u104 104),Z539⟩,⟨Z1310,Z4948,Z1310,Z1310⟩,⟨(R (R Z2051 u38 38) u39 39),(R (R Z5605 u60 60) u124 124),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2877,Z6632,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3329,Z6953,(R u65 Z28 65)⟩,⟨(R Z773 u80 80),Z4266,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1447,Z5115,Z1447,Z1447⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5992,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z166,Z3538,Z7317,Z166⟩,⟨Z1009,Z4680,Z1009,Z1009⟩,⟨(R u93 Z1582 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),Z6260,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3760,(R (R Z7480 u16 16) u80 80),(R (R Z378 u16 16) u24 24)⟩,⟨Z1166,(R Z4827 u72 72),Z1166,Z1166⟩,⟨Z1827,Z5467,Z1827,Z1827⟩,⟨(R Z2757 u38 38),Z6426,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z559,(R Z3992 u72 72),(R Z7851 u64 64),Z559⟩,⟨Z1345,Z4978,Z1345,Z1345⟩,⟨(R (R u106 Z2183 106) u110 110),Z5653,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R Z2970 u42 42) u60 60),Z6696,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨Z61,Z3382,(R (R Z7076 u16 16) u80 80),Z61⟩,⟨Z906,Z4350,Z906,Z906⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5145 u60 60) u124 124),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6030,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3596,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z195 1)⟩,⟨(R u88 Z1028 88),(R (R Z4727 u60 60) u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u88 Z1641 88),Z5321,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2586 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z480,Z3799,(R Z7500 u64 64),Z480⟩,⟨Z1193,(R (R (R Z4891 u60 60) u72 72) u124 124),Z1193,Z1193⟩,⟨Z1848,Z5521,Z1848,Z1848⟩,⟨(R Z2808 u39 39),Z6520,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z585,Z4083,Z585,Z585⟩,⟨Z1368,Z5006,Z1368,Z1368⟩,⟨Z2217,(R (R Z5706 u60 60) u124 124),Z2217,Z2217⟩,⟨Z3044,(R (R Z6786 u16 16) u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,(R Z7166 u64 64),(R u1 Z92 1)⟩,⟨Z941,Z4430,Z941,Z941⟩,⟨(R u93 Z1499 93),Z5193,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2492 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3644,(R (R Z7440 u16 16) u80 80),(R Z273 u38 38)⟩,⟨(R u93 Z1077 93),(R Z4753 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1736 u42 42),Z5377,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2617 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3827,Z7529,(R u106 Z503 106)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z4920,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z5576,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨(R u103 Z2833 103),Z6574,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z612 u80 80),Z4146,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1392,Z5053,Z1392,Z1392⟩,⟨Z2242,Z5775,Z2242,Z2242⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6838 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3314 u126 126),(R (R Z6939 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R (R Z719 u80 80) u110 110),Z4214,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1421,Z5097,Z1421,Z1421⟩,⟨(R u45 Z2298 45),Z5960,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z146,Z3500,(R (R Z7296 u16 16) u80 80),Z146⟩,⟨Z986,Z4535,Z986,Z986⟩,⟨(R u29 Z1554 29),Z5241,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),Z6216,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3722,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u103 Z342 103)⟩,⟨(R u88 Z1132 88),(R Z4794 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u103 Z1809 103),Z5439,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2688 49),Z6384,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z544,Z3878,(R Z7706 u104 104),Z544⟩,⟨Z1321,Z4955,Z1321,Z1321⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5614 u60 60) u124 124),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z2887 u104 104),Z6644,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3337,Z6957,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4295,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1456,Z5122,Z1456,Z1456⟩,⟨(R u45 Z2386 45),(R Z6000 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z177,Z3564,(R Z7352 u64 64),Z177⟩,⟨(R u88 Z1016 88),Z4690,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u93 Z1592 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),Z6272,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z429,Z3764,(R (R Z7484 u16 16) u80 80),Z429⟩,⟨(R Z1171 u24 24),(R Z4837 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1831,Z5495,Z1831,Z1831⟩,⟨(R u102 Z2772 102),Z6436,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z563,(R Z4028 u72 72),Z563,Z563⟩,⟨Z1349,Z4985,Z1349,Z1349⟩,⟨Z2189,Z5662,Z2189,Z2189⟩,⟨Z2999,(R (R Z6733 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3393,(R (R Z7080 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z923,(R (R Z4360 u60 60) u124 124),Z923,Z923⟩,⟨(R u93 Z1487 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2456 u64 64),Z6046,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3616,(R (R Z7416 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u88 Z1032 88),(R Z4735 u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1655 u80 80),(R (R Z5337 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2590 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z488,Z3813,Z7516,Z488⟩,⟨(R u88 Z1231 88),(R (R (R Z4902 u60 60) u72 72) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1858,Z5531,Z1858,Z1858⟩,⟨Z2815,Z6534,Z2815,Z2815⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4109 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1375,Z5011,Z1375,Z1375⟩,⟨Z2223,(R (R Z5714 u60 60) u124 124),Z2223,Z2223⟩,⟨(R Z3049 u124 124),(R (R Z6790 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3455,(R (R Z7191 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z945,(R (R Z4458 u60 60) u124 124),Z945,Z945⟩,⟨(R u29 Z1503 29),Z5204,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2497 49),(R Z6138 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z290,Z3651,(R (R Z7444 u16 16) u80 80),Z290⟩,⟨Z1095,(R Z4757 u72 72),Z1095,Z1095⟩,⟨(R u102 Z1751 102),Z5403,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2649 u60 60),(R (R Z6341 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z512,Z3843,Z7534,Z512⟩,⟨(R u29 Z1260 29),Z4926,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2020 103),(R (R Z5581 u60 60) u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2843,Z6584,Z2843,Z2843⟩⟩,⟨⟨(R Z616 u80 80),Z4169,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1396,Z5060,Z1396,Z1396⟩,⟨Z2260,Z5782,Z2260,Z2260⟩,⟨Z3242,(R Z6848 u104 104),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R (R Z6943 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z724,Z4231,Z724,Z724⟩,⟨Z1430,Z5103,Z1430,Z1430⟩,⟨(R u109 Z2318 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z158,Z3506,(R (R Z7305 u16 16) u80 80),Z158⟩,⟨Z992,(R (R Z4543 u60 60) u124 124),Z992,Z992⟩,⟨(R u29 Z1564 29),Z5246,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),(R (R Z6233 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3732,(R (R Z7470 u16 16) u80 80),(R u103 Z346 103)⟩,⟨(R u88 Z1136 88),(R Z4801 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1819,Z5448,Z1819,Z1819⟩,⟨(R u113 Z2720 113),Z6396,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z548,Z3882,(R Z7732 u64 64),Z548⟩,⟨Z1327,Z4962,Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2908 49),Z6668,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,Z7054,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4310,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1464 u124 124),Z5127,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2409 109),Z6008,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z187,Z3581,(R (R Z7402 u16 16) u80 80),Z187⟩,⟨(R u88 Z1020 88),(R (R Z4698 u60 60) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1606,(R (R Z5300 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2557 113),Z6288,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3771,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z446 65)⟩,⟨(R u88 Z1177 88),(R Z4848 u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1835,(R (R Z5500 u60 60) u124 124),Z1835,Z1835⟩,⟨(R Z2782 u126 126),Z6496,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z568,(R (R (R Z4040 u60 60) u72 72) u124 124),Z568,Z568⟩,⟨Z1355,Z4990,Z1355,Z1355⟩,⟨Z2197,Z5694,Z2197,Z2197⟩,⟨Z3018,Z6766,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3408,Z7085,(R u65 Z69 65)⟩,⟨Z928,Z4378,Z928,Z928⟩,⟨(R u93 Z1491 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6068,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z249,Z3620,(R (R Z7421 u16 16) u80 80),Z249⟩,⟨Z1042,(R Z4739 u72 72),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5349 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3818,Z7520,(R u106 Z495 106)⟩,⟨(R u88 Z1238 88),Z4907,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z1865 u104 104),(R (R Z5539 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2822,Z6544,Z2822,Z2822⟩⟩,⟨⟨Z595,Z4122,Z595,Z595⟩,⟨Z1381,Z5020,Z1381,Z1381⟩,⟨Z2230,(R (R Z5740 u60 60) u124 124),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6795,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,(R (R Z7199 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z957,Z4474,Z957,Z957⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5211,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2508 113),Z6164,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3661,(R (R Z7451 u16 16) u80 80),(R Z294 u72 72)⟩,⟨Z1113,(R Z4767 u72 72),Z1113,Z1113⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5408,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2653 u60 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z522,Z3849,Z7550,Z522⟩,⟨(R u93 Z1281 93),Z4933,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5593,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6604 u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4178 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1407,Z5068,Z1407,Z1407⟩,⟨(R u106 Z2269 106),(R (R Z5854 u60 60) u124 124),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3258,(R (R Z6886 u16 16) u80 80),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,Z6948,(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z4250,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1441,Z5110,Z1441,Z1441⟩,⟨(R u109 Z2324 109),Z5978,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z162,Z3527,Z7310,Z162⟩,⟨Z999,(R (R Z4579 u60 60) u124 124),Z999,Z999⟩,⟨(R u29 Z1568 29),Z5258,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),Z6240,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z360,Z3741,(R (R Z7475 u16 16) u80 80),Z360⟩,⟨Z1146,(R Z4814 u72 72),Z1146,Z1146⟩,⟨Z1823,Z5459,Z1823,Z1823⟩,⟨(R u62 Z2743 62),Z6412,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z555,Z3886,Z7748,Z555⟩,⟨Z1337,Z4973,Z1337,Z1337⟩,⟨(R u106 Z2176 106),Z5646,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2939 113),(R Z6688 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,(R (R Z7072 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z883,Z4326,Z883,Z883⟩,⟨(R u29 Z1470 29),Z5137,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6020,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z191,Z3591,(R (R Z7406 u16 16) u80 80),Z191⟩,⟨Z1024,(R (R Z4710 u60 60) u124 124),Z1024,Z1024⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5306,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z460,Z3793,Z7494,Z460⟩,⟨(R u88 Z1181 88),(R Z4858 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1840,(R (R Z5507 u60 60) u124 124),Z1840,Z1840⟩,⟨Z2794,Z6510,Z2794,Z2794⟩⟩,⟨⟨Z575,Z4058,Z575,Z575⟩,⟨Z1359,Z4997,Z1359,Z1359⟩,⟨Z2209,(R (R Z5699 u60 60) u124 124),Z2209,Z2209⟩,⟨Z3038,(R (R Z6782 u16 16) u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z88,Z3424,Z7093,Z88⟩,⟨Z932,Z4404,Z932,Z932⟩,⟨(R u93 Z1495 93),Z5186,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),Z6080,(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z261,Z3637,(R (R (R Z7436 u16 16) u80 80) u104 104),Z261⟩,⟨(R u29 Z1057 29),(R Z4747 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1712,Z5362,Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z499,Z3823,Z7525,Z499⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4911,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R Z1870 u104 104),Z5550,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u103 Z2829 103),Z6554,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z605,Z4134,Z605,Z605⟩,⟨Z1388,Z5046,Z1388,Z1388⟩,⟨Z2238,(R (R Z5747 u60 60) u124 124),Z2238,Z2238⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6809,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,Z7204,(R u65 Z125 65)⟩,⟨Z962,Z4496,Z962,Z962⟩,⟨(R u93 Z1527 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z308,Z3689,(R (R Z7455 u16 16) u80 80),Z308⟩,⟨(R Z1118 u24 24),(R Z4773 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1788 u39 39),(R (R Z5416 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2673,Z6358,Z2673,Z2673⟩⟩,⟨⟨Z531,Z3855,(R Z7560 u64 64),Z531⟩,⟨(R u93 Z1293 93),Z4938,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2047,Z5598,Z2047,Z2047⟩,⟨(R u88 Z2870 88),(R Z6616 u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4190,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1411,Z5075,Z1411,Z1411⟩,⟨Z2275,(R (R Z5863 u60 60) u124 124),Z2275,Z2275⟩,⟨Z3263,(R (R Z6917 u16 16) u80 80),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3311 u124 124) u126 126),(R (R Z6936 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z695 u16 16),Z4206,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1416,Z5089,Z1416,Z1416⟩,⟨Z2286,Z5938,Z2286,Z2286⟩⟩,⟨⟨(R u65 Z130 65),Z3495,Z7213,(R u65 Z130 65)⟩,⟨Z983,Z4515,Z983,Z983⟩,⟨(R u93 Z1534 93),Z5234,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2517 113),(R Z6204 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3716,(R (R (R Z7463 u16 16) u80 80) u104 104),(R Z326 u39 39)⟩,⟨(R u88 Z1125 88),(R Z4783 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u103 Z1798 103),Z5432,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2679 u124 124),Z6374,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z541,Z3874,(R (R Z7611 u64 64) u104 104),Z541⟩,⟨Z1315,(R (R Z4949 u60 60) u124 124),Z1315,Z1315⟩,⟨(R (R Z2053 u38 38) u39 39),Z5607,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u88 Z2879 88),Z6636,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3331,Z6954,(R u65 Z29 65)⟩,⟨(R Z774 u80 80),Z4270,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1450,Z5116,Z1450,Z1450⟩,⟨Z2382,Z5994,Z2382,Z2382⟩⟩,⟨⟨Z167,Z3540,Z7318,Z167⟩,⟨(R Z1010 u24 24),(R (R Z4682 u60 60) u124 124),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u93 Z1583 93),Z5267,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),(R Z6264 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3761,(R (R Z7481 u16 16) u80 80),(R (R Z379 u16 16) u24 24)⟩,⟨Z1167,(R Z4828 u72 72),Z1167,Z1167⟩,⟨Z1828,(R (R Z5470 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u102 Z2763 102),Z6428,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z560,(R Z4001 u72 72),Z560,Z560⟩,⟨Z1346,Z4979,Z1346,Z1346⟩,⟨(R (R u106 Z2184 106) u110 110),Z5658,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u106 Z2982 106),Z6704,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3385,(R (R Z7077 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z907,Z4352,Z907,Z907⟩,⟨(R u93 Z1484 93),Z5147,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2424 109),Z6036,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,(R (R Z7412 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1029,(R (R Z4728 u60 60) u124 124),Z1029,Z1029⟩,⟨(R u88 Z1643 88),Z5322,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2587 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3800,Z7512,(R Z481 u42 42)⟩,⟨Z1200,(R (R (R Z4895 u60 60) u72 72) u124 124),Z1200,Z1200⟩,⟨Z1852,Z5526,Z1852,Z1852⟩,⟨(R Z2810 u39 39),Z6524,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z586 u16 16),Z4097,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1369,Z5007,Z1369,Z1369⟩,⟨Z2219,Z5711,Z2219,Z2219⟩,⟨(R Z3046 u124 124),(R (R Z6787 u16 16) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3437,(R Z7169 u64 64),(R u1 Z99 1)⟩,⟨Z942,Z4431,Z942,Z942⟩,⟨Z1500,Z5195,Z1500,Z1500⟩,⟨(R u49 Z2494 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z281,Z3645,(R (R Z7441 u16 16) u80 80),Z281⟩,⟨(R u93 Z1082 93),(R Z4754 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5378,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2626,(R (R Z6336 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u106 Z504 106),Z3829,(R Z7530 u64 64),(R u106 Z504 106)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z4921,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z5577,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨Z2835,Z6576,Z2835,Z2835⟩⟩,⟨⟨(R Z613 u80 80),Z4149,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1393,(R (R Z5055 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2247,(R (R Z5776 u60 60) u124 124),Z2247,Z2247⟩,⟨(R (R Z3234 u61 61) u64 64),Z6839,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3315 u124 124),(R (R Z6940 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R (R Z720 u80 80) u110 110),Z4215,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1424,Z5098,Z1424,Z1424⟩,⟨(R u45 Z2301 45),Z5964,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z147,Z3501,(R (R Z7298 u16 16) u80 80),Z147⟩,⟨Z988,Z4536,Z988,Z988⟩,⟨(R u29 Z1555 29),Z5242,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,Z6220,Z2522,Z2522⟩⟩,⟨⟨Z343,Z3724,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z343⟩,⟨(R u88 Z1133 88),(R Z4795 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 Z1810 103),(R (R Z5440 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2693 49),Z6386,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z545,Z3879,(R (R Z7711 u64 64) u104 104),Z545⟩,⟨Z1322,Z4956,Z1322,Z1322⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5616,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2893,Z6648,Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z35,Z3339,(R Z6958 u64 64),Z35⟩,⟨(R u49 (R u1 Z846 1) 49),Z4296,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1461 u124 124),Z5123,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2394 45),Z6002,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z181,Z3572,(R (R Z7398 u16 16) u80 80),Z181⟩,⟨Z1017,Z4691,Z1017,Z1017⟩,⟨(R u93 Z1593 93),Z5276,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),Z6276,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3765,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z434 65)⟩,⟨(R Z1172 u24 24),(R Z4839 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1832,(R (R Z5496 u60 60) u124 124),Z1832,Z1832⟩,⟨Z2773,Z6440,Z2773,Z2773⟩⟩,⟨⟨Z564,(R (R (R Z4037 u60 60) u72 72) u124 124),Z564,Z564⟩,⟨Z1352,Z4986,Z1352,Z1352⟩,⟨Z2191,Z5666,Z2191,Z2191⟩,⟨Z3011,(R Z6747 u64 64),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3394,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z924,Z4366,Z924,Z924⟩,⟨(R u93 Z1488 93),Z5156,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2457 u16 16),Z6048,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3617,(R (R Z7417 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u88 Z1033 88),(R Z4736 u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5341,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u106 Z489 106),Z3814,Z7517,(R u106 Z489 106)⟩,⟨(R u88 Z1232 88),Z4904,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1859,Z5536,Z1859,Z1859⟩,⟨(R u103 Z2816 103),Z6536,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4110 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1376,Z5016,Z1376,Z1376⟩,⟨Z2224,Z5716,Z2224,Z2224⟩,⟨(R Z3050 u124 124),(R (R Z6791 u16 16) u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,(R (R (R Z7194 u16 16) u80 80) u104 104),(R u1 Z103 1)⟩,⟨Z953,(R (R Z4459 u60 60) u124 124),Z953,Z953⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5205 u60 60) u124 124),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2505 49),(R Z6140 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3654,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u102 Z291 102)⟩,⟨Z1102,(R Z4758 u72 72),Z1102,Z1102⟩,⟨(R u106 Z1752 106),Z5404,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2650 u60 60),(R (R Z6342 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z513,Z3845,Z7536,Z513⟩,⟨(R u29 Z1261 29),Z4927,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2021 103),(R (R Z5585 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2846,Z6588,Z2846,Z2846⟩⟩,⟨⟨(R Z617 u80 80),Z4170,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1400,Z5061,Z1400,Z1400⟩,⟨(R (R Z2263 u42 42) u60 60),(R (R Z5783 u60 60) u124 124),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3243,Z6849,Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R (R Z6944 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z745 u16 16),Z4234,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1437 u60 60),Z5104,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2320 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z159,Z3512,(R (R (R Z7306 u16 16) u64 64) u80 80),Z159⟩,⟨Z993,Z4551,Z993,Z993⟩,⟨(R u29 Z1565 29),Z5253,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3733,(R (R Z7471 u16 16) u80 80),(R Z347 u72 72)⟩,⟨(R u88 Z1137 88),(R Z4802 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1820,Z5449,Z1820,Z1820⟩,⟨(R Z2731 u101 101),(R Z6400 u64 64),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z550,Z3883,(R Z7733 u104 104),Z550⟩,⟨Z1329,(R (R Z4963 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u106 Z2164 106),Z5642,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2921 113),(R Z6672 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,(R (R Z7068 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4314,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1465 u124 124),Z5132,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6012,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3582,(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z188 u72 72)⟩,⟨(R u88 Z1021 88),(R (R Z4699 u60 60) u124 124),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5302,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2558 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,Z7490,(R u65 Z447 65)⟩,⟨(R u88 Z1178 88),(R Z4849 u72 72),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1836,Z5502,Z1836,Z1836⟩,⟨Z2787,Z6500,Z2787,Z2787⟩⟩,⟨⟨Z569,Z4050,Z569,Z569⟩,⟨Z1356,Z4991,Z1356,Z1356⟩,⟨Z2198,(R (R Z5695 u60 60) u124 124),Z2198,Z2198⟩,⟨(R Z3020 u60 60),Z6770,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,Z7086,(R u65 Z70 65)⟩,⟨Z929,Z4382,Z929,Z929⟩,⟨(R u93 Z1492 93),Z5182,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6070 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z250,Z3632,(R (R (R Z7422 u16 16) u64 64) u80 80),Z250⟩,⟨(R u29 Z1044 29),(R Z4740 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5357,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z496,Z3820,(R Z7521 u64 64),Z496⟩,⟨(R u88 Z1240 88),Z4908,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z1866 u104 104),Z5545,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u103 Z2823 103),Z6546,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z599,Z4123,Z599,Z599⟩,⟨Z1382,Z5042,Z1382,Z1382⟩,⟨Z2235,Z5742,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6800,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,(R (R Z7200 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z958,Z4493,Z958,Z958⟩,⟨(R u29 Z1508 29),Z5212,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),Z6172,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3665,(R (R (R Z7452 u16 16) u64 64) u80 80),Z300⟩,⟨Z1114,(R Z4769 u72 72),Z1114,Z1114⟩,⟨Z1765,(R (R Z5409 u60 60) u124 124),Z1765,Z1765⟩,⟨(R Z2654 u60 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z524,Z3850,Z7555,Z524⟩,⟨(R u93 Z1286 93),(R (R Z4934 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z5594,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6606 u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4179 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1408,Z5069,Z1408,Z1408⟩,⟨(R u106 Z2270 106),(R (R Z5857 u60 60) u124 124),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3259,(R (R Z6902 u16 16) u80 80),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,Z6949,(R u65 Z25 65)⟩,⟨Z767,Z4251,Z767,Z767⟩,⟨Z1442,Z5111,Z1442,Z1442⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),Z5980,(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩⟩,⟨⟨Z163,Z3528,Z7311,Z163⟩,⟨Z1003,(R (R Z4580 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u29 Z1569 29),Z5262,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2530 49),Z6244,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z366,Z3756,(R (R Z7476 u16 16) u80 80),Z366⟩,⟨Z1148,(R Z4815 u72 72),Z1148,Z1148⟩,⟨Z1824,Z5460,Z1824,Z1824⟩,⟨(R u62 Z2745 62),Z6416,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z556,(R (R Z3963 u60 60) u124 124),(R Z7769 u104 104),Z556⟩,⟨Z1341,Z4974,Z1341,Z1341⟩,⟨(R u106 Z2177 106),(R (R Z5647 u60 60) u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2946,Z6690,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R (R Z7073 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z894,Z4327,Z894,Z894⟩,⟨(R u29 Z1474 29),Z5142,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2420 109),Z6022,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3593,(R (R Z7407 u16 16) u80 80),(R Z192 u72 72)⟩,⟨Z1025,(R (R Z4711 u60 60) u124 124),Z1025,Z1025⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5307 u60 60) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2577 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z465,Z3794,Z7495,Z465⟩,⟨(R u88 Z1183 88),(R Z4862 u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1844,Z5515,Z1844,Z1844⟩,⟨Z2796,Z6512,Z2796,Z2796⟩⟩,⟨⟨Z579,Z4062,Z579,Z579⟩,⟨Z1360,Z4998,Z1360,Z1360⟩,⟨Z2211,Z5701,Z2211,Z2211⟩,⟨Z3041,(R (R Z6783 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3427,(R Z7106 u64 64),(R u1 Z89 1)⟩,⟨Z933,(R (R Z4410 u60 60) u124 124),Z933,Z933⟩,⟨(R u93 Z1496 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),Z6084,(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩⟩,⟨⟨(R Z269 u38 38),Z3639,(R (R Z7437 u16 16) u80 80),(R Z269 u38 38)⟩,⟨Z1065,(R (R (R Z4748 u60 60) u72 72) u124 124),Z1065,Z1065⟩,⟨(R (R Z1733 u38 38) u42 42),Z5363,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2614 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u106 Z500 106),Z3824,Z7526,(R u106 Z500 106)⟩,⟨(R u88 Z1249 88),Z4915,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5572,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u103 Z2830 103),Z6556,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z606,Z4138,Z606,Z606⟩,⟨Z1389,(R (R Z5048 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2239,Z5749,Z2239,Z2239⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6812,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,Z7205,(R u65 Z126 65)⟩,⟨Z967,Z4499,Z967,Z967⟩,⟨(R u93 Z1528 93),Z5221,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),Z6180,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z314,Z3690,(R (R Z7459 u16 16) u80 80),Z314⟩,⟨(R Z1119 u24 24),(R Z4774 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1789,Z5420,Z1789,Z1789⟩,⟨(R Z2675 u124 124),Z6360,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z533,Z3861,(R Z7580 u104 104),Z533⟩,⟨Z1304,Z4940,Z1304,Z1304⟩,⟨Z2048,Z5602,Z2048,Z2048⟩,⟨Z2871,(R Z6620 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4194,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1412,Z5082,Z1412,Z1412⟩,⟨Z2277,Z5865,Z2277,Z2277⟩,⟨Z3298,Z6918,Z3298,Z3298⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3312 u124 124) u126 126),(R (R Z6937 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z696,Z4210,Z696,Z696⟩,⟨Z1418,Z5090,Z1418,Z1418⟩,⟨(R Z2293 u124 124),Z5954,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z139,Z3496,(R (R Z7293 u16 16) u80 80),Z139⟩,⟨Z984,Z4531,Z984,Z984⟩,⟨(R Z1552 u126 126),Z5236,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2518 113),Z6208,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z340,Z3718,(R (R (R Z7464 u16 16) u80 80) u104 104),Z340⟩,⟨Z1127,(R Z4785 u72 72),Z1127,Z1127⟩,⟨Z1799,Z5433,Z1799,Z1799⟩,⟨(R Z2680 u124 124),Z6376,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z542,Z3875,(R Z7622 u64 64),Z542⟩,⟨Z1316,Z4952,Z1316,Z1316⟩,⟨Z2083,Z5612,Z2083,Z2083⟩,⟨(R u88 Z2881 88),Z6638,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3333,Z6955,(R u65 Z30 65)⟩,⟨Z776,Z4274,Z776,Z776⟩,⟨Z1451,Z5117,Z1451,Z1451⟩,⟨(R u45 Z2383 45),Z5996,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z175,Z3542,(R Z7319 u64 64),Z175⟩,⟨(R Z1014 u24 24),(R (R Z4683 u60 60) u124 124),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u93 Z1590 93),Z5271,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),Z6268,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z406,Z3762,(R (R (R Z7482 u16 16) u64 64) u80 80),Z406⟩,⟨(R Z1169 u24 24),(R Z4834 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1829,Z5472,Z1829,Z1829⟩,⟨Z2764,Z6432,Z2764,Z2764⟩⟩,⟨⟨Z561,(R Z4007 u72 72),Z561,Z561⟩,⟨Z1347,Z4980,Z1347,Z1347⟩,⟨(R (R u106 Z2185 106) u110 110),Z5659,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u106 Z2992 106),(R Z6712 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3388,(R (R Z7078 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z908,(R (R Z4357 u60 60) u124 124),Z908,Z908⟩,⟨(R u93 Z1485 93),Z5151,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R (R Z6042 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z207 1),Z3614,(R (R Z7413 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1030,(R Z4733 u72 72),Z1030,Z1030⟩,⟨(R u88 Z1647 88),(R (R Z5324 u60 60) u124 124),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2588 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3810,Z7513,(R Z483 u42 42)⟩,⟨(R u88 Z1228 88),(R (R (R Z4898 u60 60) u72 72) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1853,Z5527,Z1853,Z1853⟩,⟨(R Z2811 u39 39),Z6528,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z587 u16 16),Z4103,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1370,Z5008,Z1370,Z1370⟩,⟨Z2220,Z5712,Z2220,Z2220⟩,⟨(R Z3047 u124 124),(R (R Z6788 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,Z7174,(R u1 Z100 1)⟩,⟨Z943,Z4449,Z943,Z943⟩,⟨(R u29 Z1501 29),Z5198,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2495 49),Z6114,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3647,(R (R Z7442 u16 16) u80 80),(R u102 Z282 102)⟩,⟨(R u93 Z1083 93),(R Z4755 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5379 u60 60) u124 124),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2628,(R (R Z6338 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u106 Z505 106),Z3830,Z7532,(R u106 Z505 106)⟩,⟨Z1254,Z4922,Z1254,Z1254⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R Z5578 u60 60) u124 124),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨Z2840,Z6578,Z2840,Z2840⟩⟩,⟨⟨(R Z614 u80 80),Z4166,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1394,Z5058,Z1394,Z1394⟩,⟨Z2249,Z5778,Z2249,Z2249⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6840 u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3316 u124 124) u126 126),(R (R Z6941 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z721 u80 80) u110 110),Z4229,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1425,(R (R Z5099 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u45 Z2305 45),Z5966,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z148,Z3503,(R (R (R Z7299 u16 16) u80 80) u104 104),Z148⟩,⟨Z989,Z4539,Z989,Z989⟩,⟨(R u29 Z1556 29),Z5243,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),Z6224,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3725,(R (R Z7468 u16 16) u80 80),(R u103 Z344 103)⟩,⟨(R u88 Z1134 88),(R (R (R Z4796 u60 60) u72 72) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1815,Z5442,Z1815,Z1815⟩,⟨(R u113 Z2708 113),Z6388,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z546,Z3880,(R Z7722 u64 64),Z546⟩,⟨Z1323,Z4960,Z1323,Z1323⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5638,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u49 Z2895 49),Z6664,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3347,(R (R Z7038 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4302 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1462 u124 124),(R (R Z5124 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2395 45),Z6004,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z182,Z3574,(R (R Z7400 u16 16) u80 80),Z182⟩,⟨Z1018,Z4692,Z1018,Z1018⟩,⟨(R u93 Z1594 93),Z5298,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),Z6280,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3767,(R (R Z7486 u16 16) u80 80),(R u65 Z440 65)⟩,⟨(R Z1173 u24 24),(R Z4845 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1833,Z5498,Z1833,Z1833⟩,⟨(R u102 Z2776 102),Z6444,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z565,(R (R (R Z4038 u60 60) u72 72) u124 124),Z565,Z565⟩,⟨Z1353,Z4987,Z1353,Z1353⟩,⟨Z2192,(R (R Z5669 u60 60) u124 124),Z2192,Z2192⟩,⟨Z3012,(R (R Z6749 u16 16) u80 80),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3395,Z7082,(R u65 Z67 65)⟩,⟨Z926,Z4370,Z926,Z926⟩,⟨(R u93 Z1489 93),Z5178,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6052,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z244 u101 101),Z3618,(R (R Z7419 u16 16) u80 80),(R Z244 u101 101)⟩,⟨(R u88 Z1034 88),(R Z4737 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5342,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2600,(R (R Z6316 u16 16) u80 80),Z2600,Z2600⟩⟩,⟨⟨Z491,Z3816,Z7518,Z491⟩,⟨(R u88 Z1234 88),Z4905,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1860,Z5537,Z1860,Z1860⟩,⟨(R u103 Z2819 103),(R Z6540 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z593,(R (R Z4111 u60 60) u124 124),Z593,Z593⟩,⟨Z1378,Z5017,Z1378,Z1378⟩,⟨Z2225,Z5738,Z2225,Z2225⟩,⟨Z3051,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,(R (R Z7195 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z954,Z4466,Z954,Z954⟩,⟨(R u29 Z1505 29),Z5207,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6144,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3656,(R (R Z7446 u16 16) u80 80),(R u102 Z292 102)⟩,⟨Z1105,(R Z4764 u72 72),Z1105,Z1105⟩,⟨(R u106 Z1753 106),(R (R Z5405 u60 60) u124 124),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2651,(R (R Z6344 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z518,Z3847,Z7546,Z518⟩,⟨(R u29 Z1267 29),Z4931,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2022 103),Z5588,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2852,Z6592,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4172,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1402,Z5062,Z1402,Z1402⟩,⟨(R (R Z2266 u42 42) u60 60),Z5785,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3246,(R Z6856 u104 104),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨(R Z746 u16 16),(R (R Z4242 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1439 u60 60),Z5105,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2321 109),Z5974,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z160,Z3524,Z7307,Z160⟩,⟨Z997,Z4566,Z997,Z997⟩,⟨(R u29 Z1566 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2527 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z354,Z3735,(R (R Z7472 u16 16) u80 80),Z354⟩,⟨Z1138,(R (R (R Z4810 u60 60) u72 72) u124 124),Z1138,Z1138⟩,⟨Z1821,(R (R Z5451 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2734,Z6406,Z2734,Z2734⟩⟩,⟨⟨Z551,Z3884,Z7734,Z551⟩,⟨Z1335,Z4966,Z1335,Z1335⟩,⟨(R u106 Z2166 106),Z5643,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2933 113),Z6676,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3359,(R (R Z7069 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4318,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1468 29),Z5133,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),Z6016,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3585,(R (R Z7404 u16 16) u80 80),(R Z189 u72 72)⟩,⟨(R u88 Z1022 88),(R (R Z4700 u60 60) u124 124),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5303,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2574,(R (R Z6294 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z455,Z3774,Z7491,Z455⟩,⟨(R u88 Z1179 88),(R Z4855 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1837,(R (R Z5503 u60 60) u124 124),Z1837,Z1837⟩,⟨Z2789,(R Z6504 u104 104),Z2789,Z2789⟩⟩,⟨⟨Z573,Z4054,Z573,Z573⟩,⟨Z1357,Z4992,Z1357,Z1357⟩,⟨Z2199,Z5697,Z2199,Z2199⟩,⟨(R Z3023 u60 60),(R (R Z6779 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,Z7088,(R u65 Z71 65)⟩,⟨Z930,Z4398,Z930,Z930⟩,⟨(R u93 Z1493 93),Z5183,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2467,(R Z6072 u104 104),Z2467,Z2467⟩⟩,⟨⟨Z258,Z3633,(R (R Z7434 u16 16) u80 80),Z258⟩,⟨(R u29 Z1051 29),(R Z4741 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5358,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z497,Z3821,Z7522,Z497⟩,⟨(R u88 Z1242 88),Z4909,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z1867 u104 104),Z5546,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u103 Z2827 103),Z6548,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z600,Z4124,Z600,Z600⟩,⟨Z1383,Z5043,Z1383,Z1383⟩,⟨Z2236,(R (R Z5744 u60 60) u124 124),Z2236,Z2236⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6805 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z959,Z4494,Z959,Z959⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5216,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2510 113),(R (R Z6173 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z302,Z3668,(R (R (R Z7453 u16 16) u80 80) u104 104),Z302⟩,⟨(R Z1116 u24 24),(R Z4771 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1785,Z5411,Z1785,Z1785⟩,⟨Z2660,Z6350,Z2660,Z2660⟩⟩,⟨⟨Z525,Z3852,Z7557,Z525⟩,⟨(R u93 Z1287 93),Z4936,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R Z5595 u60 60) u124 124),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z2867,(R Z6608 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4180 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1409,(R (R Z5070 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u106 Z2272 106),Z5859,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3260,Z6903,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,Z6950,(R u65 Z26 65)⟩,⟨(R Z771 u80 80),Z4254,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1444,(R (R Z5112 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5986,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z164,Z3531,Z7314,Z164⟩,⟨Z1004,Z4674,Z1004,Z1004⟩,⟨(R u93 Z1580 93),Z5263,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),Z6252,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3758,(R (R Z7477 u16 16) u80 80),(R (R Z374 u16 16) u24 24)⟩,⟨Z1160,(R Z4822 u72 72),Z1160,Z1160⟩,⟨Z1825,(R (R Z5461 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u62 Z2749 62),(R Z6420 u104 104),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z557,(R Z3973 u72 72),(R Z7797 u104 104),Z557⟩,⟨Z1343,Z4975,Z1343,Z1343⟩,⟨(R u106 Z2178 106),Z5649,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u62 Z2953 62),Z6692,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3378,(R (R (R Z7074 u16 16) u80 80) u104 104),(R u1 Z44 1)⟩,⟨Z896,Z4330,Z896,Z896⟩,⟨(R u29 Z1475 29),Z5143,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2421 109),Z6024,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3594,(R (R Z7408 u16 16) u80 80),(R Z193 u72 72)⟩,⟨(R u88 Z1026 88),(R (R Z4712 u60 60) u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5309,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2578 49),(R (R Z6305 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z471,Z3795,Z7496,Z471⟩,⟨(R u88 Z1184 88),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1846,Z5516,Z1846,Z1846⟩,⟨Z2802,Z6516,Z2802,Z2802⟩⟩,⟨⟨Z580,Z4078,Z580,Z580⟩,⟨Z1362,(R (R Z4999 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2212,(R (R Z5702 u60 60) u124 124),Z2212,Z2212⟩,⟨Z3042,(R (R Z6784 u16 16) u80 80),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3430,(R Z7127 u64 64),(R u1 Z90 1)⟩,⟨Z934,Z4418,Z934,Z934⟩,⟨(R u93 Z1497 93),Z5189,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z6092,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3641,(R (R Z7438 u16 16) u80 80),(R Z270 u38 38)⟩,⟨(R u93 Z1070 93),(R Z4750 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5368,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2615 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u106 Z501 106),Z3825,Z7527,(R u106 Z501 106)⟩,⟨(R u88 (R Z1250 u72 72) 88),Z4916,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u102 Z1969 102),Z5573,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2831,Z6564,Z2831,Z2831⟩⟩,⟨⟨Z607,Z4142,Z607,Z607⟩,⟨Z1390,Z5050,Z1390,Z1390⟩,⟨Z2240,(R (R Z5751 u60 60) u124 124),Z2240,Z2240⟩,⟨Z3211,(R Z6817 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,Z7206,(R u65 Z127 65)⟩,⟨Z970,(R (R Z4502 u60 60) u124 124),Z970,Z970⟩,⟨(R u93 Z1529 93),Z5229,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2514 113),Z6184,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3691,(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z322 u39 39)⟩,⟨(R Z1121 u24 24),(R Z4778 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1791 u39 39),Z5425,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2676 u124 124),Z6364,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z536,Z3866,Z7582,Z536⟩,⟨Z1307,Z4942,Z1307,Z1307⟩,⟨Z2049,Z5603,Z2049,Z2049⟩,⟨(R u88 Z2873 88),(R (R Z6628 u64 64) u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z671,Z4196,Z671,Z671⟩,⟨Z1413,Z5083,Z1413,Z1413⟩,⟨(R u106 Z2279 106),(R (R Z5867 u60 60) u124 124),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3299,(R (R Z6932 u16 16) u80 80),Z3299,Z3299⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40739 ok40739)
