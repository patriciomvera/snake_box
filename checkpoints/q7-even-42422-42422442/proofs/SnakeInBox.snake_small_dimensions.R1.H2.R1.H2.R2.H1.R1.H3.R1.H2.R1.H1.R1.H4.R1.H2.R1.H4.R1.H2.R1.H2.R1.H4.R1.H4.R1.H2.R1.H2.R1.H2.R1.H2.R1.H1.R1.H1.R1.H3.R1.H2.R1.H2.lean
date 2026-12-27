import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s34347 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 9076842994153359736840) (lf 57349)) (node (lf 1269787) (lf 13422362691) (lf 1153052362329145452) (lf 1269787)) (node (lf 1515577) (lf 8264916056523206393896) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 1130494775464869902) (lf 2056413) (lf 2056413))) (node (node (lf 13356032135) (lf 3162439) (lf 9932505108) (lf 13356032135)) (node (lf 96218610196615) (lf 774698306382430224) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559213) (lf 8855355984270085161004) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 12349300792) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 783705504496336912) (lf 107764488110136) (lf 95118293049477)) (node (lf 26941055082509) (lf 6715425574329711493144) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503909063) (lf 8855446060660679245876) (lf 15503909063) (lf 15503909063)) (node (lf 110016382146554406048989228) (lf 127553751547952) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 83418980840614172431630340) (lf 918826693899681832) (lf 9003056034351061729318) (lf 83418980840614172431630340)) (node (lf 91882494649641645491159056) (lf 864776895999770652) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1974497) (lf 131956428636256) (lf 1974497) (lf 1974497)) (node (lf 974903) (lf 1130538762775740532) (lf 974903) (lf 974903)))) (node (node (node (lf 1597575) (lf 3522847) (lf 108861046964236) (lf 1597575)) (node (lf 990895282651873428) (lf 15033983072) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35737953443865) (lf 100066832859176) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820701) (lf 1130538755930636302) (lf 6241820701) (lf 6241820701))) (node (node (lf 110510650499207) (lf 3375457) (lf 10066722838) (lf 110510650499207)) (node (lf 31339370061863) (lf 8264952072126085890064) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953575607) (lf 7379517380278345973806) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 2097403) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 774708756306296856) (lf 129755660517446) (lf 87420906365067)) (node (lf 1062944631225090188) (lf 109961363914776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 110514274869385) (lf 112162400469046) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927727) (lf 1071957876786708536) (lf 7449927727) (lf 7449927727))) (node (node (lf 47830836387863) (lf 918828892922937388) (lf 1071964470836232240) (lf 47830836387863)) (node (lf 64324987297813) (lf 6346436652957855711262) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852433477) (lf 891797947497889800) (lf 7852433477) (lf 7852433477)) (node (lf 974905) (lf 6124994647185017716744) (lf 974905) (lf 974905)))) (node (node (node (lf 4630814725) (lf 3522861) (lf 1107962482066325516) (lf 4630814725)) (node (lf 352291) (lf 7379400270195359711248) (lf 352291) (lf 352291)) (node (lf 864792845495894168) (lf 131952670539816) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827031) (lf 1130531059751780372) (lf 1827031) (lf 1827031))) (node (node (lf 7379454313395251101828) (lf 3309933) (lf 1153030366324899862) (lf 7379454313395251101828)) (node (lf 89462576903014139050622984) (lf 109960827043856) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1153027620231151800) (lf 109962840309806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 1130534359360454692) (lf 16040911047) (lf 16040911047))) (node (node (lf 6420178585566483398790) (lf 810737553593761820) (lf 747687701318516772) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 8264852999531353325596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249052438445024641036) (lf 112163071557696) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657386792527921200) (lf 1107993270875504708) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 118207768879239) (lf 95668451049518) (lf 140753863868464) (lf 118207768879239)) (node (lf 9002857885867424759956) (lf 810734799982854174) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 1130484879725854732) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303352131776) (lf 8707601867903835865096) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 134149948997646) (lf 4764803079)) (node (lf 99517145063557) (lf 6420223621556246741008) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564827) (lf 819749695819005996) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 1130511268676403222) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932933) (lf 3416479) (lf 107763280150566) (lf 42333143932933)) (node (lf 1044928033423917192) (lf 8264852997332330070040) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 97926090784102505085681668) (lf 7379562419573154644020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474212521) (lf 1130531060959739942) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1543675923) (lf 819744752982736926) (lf 8707908128071660404772) (lf 1543675923)) (node (lf 62125695688745) (lf 783712102706954268) (lf 62125695688745) (lf 62125695688745)) (node (lf 1827015) (lf 8855401035659521736776) (lf 1827015) (lf 1827015)) (node (lf 16577880243) (lf 1130533264412213352) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759301641) (lf 963870386754863158) (lf 9002902928456405270596) (lf 31337759301641)) (node (lf 101717107957927) (lf 8265060166213724373022) (lf 101717107957927) (lf 101717107957927)) (node (lf 696393) (lf 1130531059214909452) (lf 696393) (lf 696393)) (node (lf 3178761) (lf 1107960283043069960) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155655) (lf 3211543) (lf 1153055654153191432) (lf 155655)) (node (lf 1302683) (lf 13691543628) (lf 1302683) (lf 1302683)) (node (lf 3825655861) (lf 7379481348182792060968) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 882790748645785614) (lf 1826971) (lf 1826971))) (node (node (lf 22541666230281) (lf 3293511) (lf 129752305074196) (lf 22541666230281)) (node (lf 100617059360903) (lf 6641611572038928285712) (lf 100617059360903) (lf 100617059360903)) (node (lf 12684992669) (lf 1080958476085788716) (lf 12684992669) (lf 12684992669)) (node (lf 7852564517) (lf 13288824902) (lf 7852564517) (lf 7852564517))) (node (node (lf 6346382602072256233604) (lf 900827137522073616) (lf 130854232637496) (lf 6346382602072256233604)) (node (lf 90671650296583557193433100) (lf 98966247473176) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 4899528773) (lf 864791189650931766) (lf 4899528773) (lf 4899528773)) (node (lf 132507057627309) (lf 130852286480432) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86321931657349) (lf 1080971124227833896) (lf 1153052357631524902) (lf 86321931657349)) (node (lf 12148170899) (lf 7527172387765978988572) (lf 12148170899) (lf 12148170899)) (node (lf 16174915785) (lf 698139315229851656) (lf 16174915785) (lf 16174915785)) (node (lf 135805189939383) (lf 140754334695542) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1335443) (lf 3309861) (lf 135249326424076) (lf 1335443)) (node (lf 10551816850382935736334) (lf 6420151563962208682000) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 101717107974313) (lf 8265006128515753967656) (lf 101717107974313) (lf 101717107974313)) (node (lf 14832738461) (lf 1130493676355878932) (lf 14832738461) (lf 14832738461))) (node (node (lf 84122371432581) (lf 3514795) (lf 17181098006) (lf 84122371432581)) (node (lf 57728185999399) (lf 819734302656217104) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819292319) (lf 8264961095818015064110) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 137999715532836) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387271) (lf 900827138058944536) (lf 134155988795496) (lf 96216999387271)) (node (lf 1433647) (lf 963853888913047576) (lf 1433647) (lf 1433647)) (node (lf 15638012101) (lf 8265105215404137693238) (lf 15638012101) (lf 15638012101)) (node (lf 16175194343) (lf 1130538758749208632) (lf 16175194343) (lf 16175194343))) (node (node (lf 47832447049751) (lf 1080958479508570156) (lf 1044943972181000240) (lf 47832447049751)) (node (lf 93091568025198314593222676) (lf 8264898036627138740254) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 1062934733338279944) (lf 1761367) (lf 1761367)) (node (lf 860217) (lf 91268592222216) (lf 860217) (lf 860217)))) (node (node (node (lf 13221568645) (lf 3506479) (lf 8707691942095406694412) (lf 13221568645)) (node (lf 1400995) (lf 6346391609265000529936) (lf 1400995) (lf 1400995)) (node (lf 499755) (lf 7379481350381815316524) (lf 499755) (lf 499755)) (node (lf 193520556818524) (lf 1130534358286712852) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 1138699) (lf 3285391) (lf 91270471270436) (lf 1138699)) (node (lf 101716168335525) (lf 1080943082922999824) (lf 101716168335525) (lf 101716168335525)) (node (lf 140750441906360) (lf 963865983540953134) (lf 140750441906360) (lf 140750441906360)) (node (lf 15503777959) (lf 1130538757407031332) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 918820090991370268) (lf 1153012775078117412) (lf 26939175854089)) (node (lf 855780147877691534) (lf 7527028272577902870556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13758980237) (lf 117660629778496) (lf 13758980237) (lf 13758980237)) (node (lf 141303419363561) (lf 1044943975603830854) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118209782145171) (lf 1080959579020197934) (lf 8707908139066776682552) (lf 118209782145171)) (node (lf 1499191) (lf 8264961087021922041886) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 738675560435449868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 6789149491433807593480) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 1153012773601722382) (lf 2617434119)) (node (lf 6641602578041397330052) (lf 7379454313390888255504) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 2056371) (lf 864785692092792876) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 1130531059885998102) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720907) (lf 3441023) (lf 134151559610406) (lf 86321394720907)) (node (lf 1400875) (lf 7895963151853741735960) (lf 1400875) (lf 1400875)) (node (lf 1026932878649893058) (lf 105565196386356) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8855486620552901755048) (lf 1130534359494672422) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013723795) (lf 963859941058854942) (lf 1153052357497307172) (lf 12013723795)) (node (lf 35737416605737) (lf 7379508363183486566428) (lf 35737416605737) (lf 35737416605737)) (node (lf 1958031) (lf 131954818023496) (lf 1958031) (lf 1958031)) (node (lf 7852679221) (lf 1130537662458789992) (lf 7852679221) (lf 7852679221))) (node (node (lf 3825410069) (lf 12214362166) (lf 1153051260133146692) (lf 3825410069)) (node (lf 135802505339063) (lf 10603888670) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510157849) (lf 1098963530625744908) (lf 6510157849) (lf 6510157849)) (node (lf 3293449) (lf 1153022668803866632) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 666609713886167052) (lf 1106053)) (node (lf 10478020865789331144716) (lf 1335380) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825655849) (lf 95668786282536) (lf 3825655849) (lf 3825655849)) (node (lf 2056395) (lf 1044920335231418382) (lf 2056395) (lf 2056395))) (node (node (lf 79790579942186610048679940) (lf 3457357) (lf 17181081620) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 7527055287578597376016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592287) (lf 123156845821996) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 15838961772) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980775231620) (lf 1080953530431176720) (lf 108864805060676) (lf 7527046286980775231620)) (node (lf 90673421238059478307602444) (lf 100065759117336) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 4899528713) (lf 7527172402059630149686) (lf 4899528713) (lf 4899528713)) (node (lf 8855504637150434525356) (lf 17181138992) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6641530511650192507012) (lf 878297596391964716) (lf 1044936275599491120) (lf 6641530511650192507012)) (node (lf 16308920467) (lf 112160655638556) (lf 16308920467) (lf 16308920467)) (node (lf 16175079625) (lf 747682759421771784) (lf 16175079625) (lf 16175079625)) (node (lf 1112522164304265398) (lf 639585917098639368) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 7231871351402665394188) (lf 1409359877)) (node (lf 86441664369572064459407374) (lf 684626313834856464) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717107875993) (lf 8265042157312772997160) (lf 101717107875993) (lf 101717107875993)) (node (lf 794719) (lf 137998641790996) (lf 794719) (lf 794719))) (node (node (lf 110511187370117) (lf 3342691) (lf 7305658333195195957270) (lf 110511187370117)) (node (lf 57727649128485) (lf 864770298930003984) (lf 57727649128485) (lf 57727649128485)) (node (lf 11806208975238779568176) (lf 864786791604420654) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798663) (lf 1130511269615927332) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745239183) (lf 10201096216) (lf 135255768875116) (lf 11745239183)) (node (lf 25841409253391) (lf 8855401009271242670104) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044945627757707400) (lf 123157516910646) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080995317913796782) (lf 1044942876092203076) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84023517546408279848181766) (lf 13087637548) (lf 1107994367903711280) (lf 84023517546408279848181766)) (node (lf 103916265447573) (lf 7527046288075924013086) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 1098963530357309448) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640652350) (lf 108860778528776) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074183301) (lf 3309873) (lf 1153003977508569102) (lf 11074183301)) (node (lf 88253503491431971867082756) (lf 7084261372214724771856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11584834534455200006170) (lf 95669054717996) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 843877) (lf 16845553686) (lf 843877) (lf 843877))) (node (node (lf 13624254603) (lf 3408241) (lf 108862657576996) (lf 13624254603)) (node (lf 128105521160359) (lf 8855446040869469945872) (lf 128105521160359) (lf 128105521160359)) (node (lf 680003) (lf 8855446057362144362542) (lf 680003) (lf 680003)) (node (lf 7584161833) (lf 137999849750566) (lf 7584161833) (lf 7584161833))) (node (node (lf 1225005488064806920) (lf 963859940924637212) (lf 1098968476816900132) (lf 1225005488064806920)) (node (lf 1071961176664227982) (lf 6715389547731715719196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832738445) (lf 918844280784126024) (lf 14832738445) (lf 14832738445)) (node (lf 16175177961) (lf 1071965573368102982) (lf 16175177961) (lf 16175177961))) (node (node (lf 6715326495144419672198) (lf 819754099167117364) (lf 9003074058645175894072) (lf 6715326495144419672198)) (node (lf 65424633258007) (lf 8855301933377975222302) (lf 65424633258007) (lf 65424633258007)) (node (lf 794711) (lf 137998104920076) (lf 794711) (lf 794711)) (node (lf 3260675) (lf 1153012773199069192) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 1153022669206519822) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 8264898028930557345808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9224227824150015983770) (lf 7527172396562072010796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 1130538756467507222) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093899) (lf 878285499884830736) (lf 13153894448) (lf 112710479093899)) (node (lf 11745468587) (lf 6715389545532692463640) (lf 11745468587) (lf 11745468587)) (node (lf 1026932878448541828) (lf 918833285667848244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 140748629696550) (lf 1925227) (lf 1925227))) (node (node (lf 15944596496403) (lf 878296496611885096) (lf 891803990382477350) (lf 15944596496403)) (node (lf 62126769446957) (lf 8264952078723155656732) (lf 62126769446957) (lf 62126769446957)) (node (lf 1071978770662473870) (lf 123158993305676) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 134706416615604) (lf 1130534364192292972) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 101715094462601) (lf 105558753960000) (lf 1153049061244076102) (lf 101715094462601)) (node (lf 135801968418967) (lf 131951999451166) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 140747891376140) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 1153029265873731592) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 90169349013516) (lf 1597573)) (node (lf 85837127663780156267462668) (lf 14362001475) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543157) (lf 819747496795750440) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 1130534357884059662) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605869320014209030) (lf 3391835) (lf 140747420860436) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 8855220860888101011472) (lf 26940786663461) (lf 26940786663461)) (node (lf 516151) (lf 810743596075876398) (lf 516151) (lf 516151)) (node (lf 15906676901) (lf 16846323828) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204103) (lf 734173610880778264) (lf 134153572876356) (lf 17043571204103)) (node (lf 130304812884133) (lf 900803493995544600) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 109963377180726) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 891813891691561016) (lf 1957999) (lf 1957999))) (node (node (lf 810733704834072708) (lf 864785697394393132) (lf 140749836845104) (lf 810733704834072708)) (node (lf 29140480991253) (lf 10469670940) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080987069563076752) (lf 828747552714588168) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 974965) (lf 6051198663690790535176) (lf 974965) (lf 974965)))) (node (node (node (lf 2483134469) (lf 3457321) (lf 882782497342357516) (lf 2483134469)) (node (lf 999903581552459918) (lf 6198808649475800924176) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288604825) (lf 11274977320) (lf 106115288604825) (lf 106115288604825)) (node (lf 778271) (lf 1130511268542185492) (lf 778271) (lf 778271))) (node (node (lf 110512261177481) (lf 3342697) (lf 891795194289455126) (lf 110512261177481)) (node (lf 31339370061833) (lf 7527172381168909221904) (lf 31339370061833) (lf 31339370061833)) (node (lf 1441187618913452080) (lf 105564793733166) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577798375) (lf 1130531060825522212) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911367) (lf 774708756574732316) (lf 17181818990) (lf 96217938911367)) (node (lf 91276186993368266130636814) (lf 131951596797976) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 1071964473856475204) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87421443301511) (lf 900815593925050414) (lf 140753058463792) (lf 87421443301511)) (node (lf 134702859460757) (lf 94568603549726) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804653068487) (lf 140747891343368) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419248833) (lf 134149546344456) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1105927) (lf 3359031) (lf 101164599672846) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 8264852992934283558928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548443) (lf 8855247897879028072492) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 85222217875478) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 3424633) (lf 135250937036836) (lf 24740957921293)) (node (lf 128104447385737) (lf 8264843990133075312664) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728707) (lf 7379517383576880857140) (lf 1728707) (lf 1728707)) (node (lf 132506789404873) (lf 1130511269750145062) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956873) (lf 756694358199435294) (lf 8707691955289546227748) (lf 9731956873)) (node (lf 26941189365777) (lf 7895981168451274506268) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854107422429315212) (lf 1008916274136907848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 1107994370387132486) (lf 7986913395) (lf 7986913395))) (node (node (lf 1253401) (lf 1008905283517022260) (lf 1153055657374416952) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 7896107270340352737310) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 712729) (lf 1130511268005314572) (lf 712729) (lf 712729)) (node (lf 3449251) (lf 1044909887320358920) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 1153052356020912142) (lf 11208351879)) (node (lf 88859811120685952419553314) (lf 6641602564839673528336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4094074925) (lf 8855337969871575646252) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 16845684774) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 878294295977984016) (lf 15972810800) (lf 112709673787525)) (node (lf 15772016811) (lf 783709903683698712) (lf 15772016811) (lf 15772016811)) (node (lf 12027736542807803314182) (lf 1008905279020630068) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9224444023324234301610) (lf 107762541953072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801155093) (lf 819747502097350696) (lf 140748628820006) (lf 46732801155093)) (node (lf 62125695639569) (lf 7896026204447548293148) (lf 62125695639569) (lf 62125695639569)) (node (lf 1679505) (lf 15033172052) (lf 1679505) (lf 1679505)) (node (lf 16443539636) (lf 1130537662861443182) (lf 16443539636) (lf 16443539636))) (node (node (lf 101165338640532) (lf 918844288233209928) (lf 1153055658313941062) (lf 101165338640532)) (node (lf 9076653869361651925142) (lf 7084324435803647606824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955020955674) (lf 10403037198) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3244303) (lf 9076689871766028861448) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3195157) (lf 1153049057083326472) (lf 90117)) (node (lf 237595) (lf 13423370312) (lf 1153055660864077932) (lf 237595)) (node (lf 35737953558581) (lf 8855211866882985787432) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 85221681004558) (lf 1810587) (lf 1810587))) (node (node (lf 7305658333200028598407) (lf 3211591) (lf 101165002326036) (lf 7305658333200028598407)) (node (lf 127005338443943) (lf 7895981161854204739600) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559197) (lf 112161729380396) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 16845832248) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093893) (lf 864780748316999696) (lf 108863999754296) (lf 112710479093893)) (node (lf 59926672416805) (lf 7084360455804573614104) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430036103) (lf 123157382692916) (lf 14430036103) (lf 14430036103)) (node (lf 132507057873069) (lf 138004279394352) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321931657363) (lf 918841537642201128) (lf 1153049059096592422) (lf 86321931657363)) (node (lf 3691421747) (lf 7896071240443822080028) (lf 3691421747) (lf 3691421747)) (node (lf 1843345) (lf 698134917183275016) (lf 1843345) (lf 1843345)) (node (lf 7986667575) (lf 140753864188020) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204363) (lf 3178789) (lf 127552744914956) (lf 1204363)) (node (lf 990895282651873420) (lf 16107462768) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362543145) (lf 7379562412976084877352) (lf 4362543145) (lf 4362543145)) (node (lf 6241755165) (lf 698140415546802196) (lf 6241755165) (lf 6241755165))) (node (node (lf 92919001325703) (lf 3408225) (lf 101165136543766) (lf 92919001325703)) (node (lf 26940786663433) (lf 98965710602256) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575599) (lf 7527091332868290822190) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 747687708499165220) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387275) (lf 783715955561054232) (lf 135253218738246) (lf 96216999387275)) (node (lf 1062952877763674252) (lf 918817892505059352) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15638012103) (lf 963870381587464246) (lf 15638012103) (lf 15638012103)) (node (lf 13503521126143666995246) (lf 1130534360702631992) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47832447000599) (lf 918841537910636588) (lf 1098986069003108400) (lf 47832447000599)) (node (lf 93089501971846011145191444) (lf 6420223629252828135454) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5704818709) (lf 1130512367248523272) (lf 5704818709) (lf 5704818709)) (node (lf 958569) (lf 7305586267904576503816) (lf 958569) (lf 958569)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 140746883989516) (lf 9463472261)) (node (lf 417827) (lf 702640712344371216) (lf 417827) (lf 417827)) (node (lf 864792845361676440) (lf 6641611587432091074604) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14967038111) (lf 1062934734143586324) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379454317793297612932) (lf 3342701) (lf 1153052356557783062) (lf 7379454317793297612932)) (node (lf 89464347826477860678582308) (lf 8855355968876922372112) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1153027620231151800) (lf 918829987132964910) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 1098968479434702884) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 864780749122306076) (lf 6789149506826970382372) (lf 1187857)) (node (lf 131403384971431) (lf 6346436651858344083484) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124496039062568972) (lf 963875879145603136) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507192107241) (lf 1130538759554515012) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782161559) (lf 107214061338670) (lf 140753998102576) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 8264952079822667284510) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 698140415009931276) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303352131776) (lf 9002749773083725561864) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 135249460641806) (lf 1543626759)) (node (lf 125906229469349) (lf 6641584550441164013584) (lf 125906229469349) (lf 125906229469349)) (node (lf 2056383) (lf 7896026213243641315372) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 891797948437413910) (lf 1876131) (lf 1876131))) (node (node (lf 42334217805837) (lf 3359103) (lf 127554489745446) (lf 42334217805837)) (node (lf 8560118005452542083208) (lf 86871619387416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681079912863791333380) (lf 864790090139303988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789159081) (lf 1062940781927301158) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10134659219) (lf 864780749256523806) (lf 9003056033251550101540) (lf 10134659219)) (node (lf 35737416622097) (lf 7895990175650529263644) (lf 35737416622097) (lf 35737416622097)) (node (lf 1958087) (lf 117661166649416) (lf 1958087) (lf 1958087)) (node (lf 16309182643) (lf 1071984265065775208) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910025) (lf 963877534855512118) (lf 1153030369411907652) (lf 1677910025)) (node (lf 101717107957911) (lf 112160789856286) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704851481) (lf 1062934733606715404) (lf 5704851481) (lf 5704851481)) (node (lf 3211529) (lf 140746615554056) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548871) (lf 3277079) (lf 78074720927756) (lf 548871)) (node (lf 1269907) (lf 13690830915) (lf 1269907) (lf 1269907)) (node (lf 35737953558569) (lf 783718699776720936) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728715) (lf 1130511268139532302) (lf 1728715) (lf 1728715))) (node (node (lf 40133852274697) (lf 3342663) (lf 130851816718356) (lf 40133852274697)) (node (lf 127005875364007) (lf 6715398548333900709904) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564735) (lf 11543412780) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 16845946950) (lf 6778560549) (lf 6778560549))) (node (node (lf 7526974222789667537028) (lf 918841536031588368) (lf 134152767569976) (lf 7526974222789667537028)) (node (lf 90673421238059478307651620) (lf 7084369463003828371480) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259987013) (lf 7896071254737473241142) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497500845) (lf 138004682096688) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339658901) (lf 11275624488) (lf 1153055656166457382) (lf 99516339658901)) (node (lf 16308936883) (lf 900805693018800156) (lf 16308936883) (lf 16308936883)) (node (lf 13758963857) (lf 10402988040) (lf 13758963857) (lf 13758963857)) (node (lf 135805928259798) (lf 76974940848136) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 17181016076) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 6715299469142098378768) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 101717107974297) (lf 8855301938875533361192) (lf 101717107974297) (lf 101717107974297)) (node (lf 123160135041180) (lf 747682760227078164) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 92918464454789) (lf 3539297) (lf 7305649325995941199894) (lf 92918464454789)) (node (lf 57727112241161) (lf 8264961079325340647440) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819226783) (lf 8855256906177794457646) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 828752501791981604) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956871) (lf 918823944382414872) (lf 135255500439656) (lf 9731956871)) (node (lf 26941189316623) (lf 1008889885857841176) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490495625) (lf 8855401025763917086774) (lf 13490495625) (lf 13490495625)) (node (lf 132507192058031) (lf 140754334187576) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517438318590189256710) (lf 1080971124496269356) (lf 1062958370958917680) (lf 84023517438318590189256710)) (node (lf 101716973740197) (lf 8855193846986918133790) (lf 101716973740197) (lf 101716973740197)) (node (lf 7986667591) (lf 1130533257969762312) (lf 7986667591) (lf 7986667591)) (node (lf 1693418338862825528) (lf 9127198728) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 10000375941) (lf 3178801) (lf 9002839847275296391180) (lf 10000375941)) (node (lf 1466531) (lf 6420178585559972954128) (lf 1466531) (lf 1466531)) (node (lf 516147) (lf 7527055302971760164908) (lf 516147) (lf 516147)) (node (lf 17248821471) (lf 1130537656821645332) (lf 17248821471) (lf 17248821471))) (node (node (lf 1006739467) (lf 3309935) (lf 11006246948) (lf 1006739467)) (node (lf 92919941079177) (lf 9664364560) (lf 92919941079177) (lf 92919941079177)) (node (lf 565315) (lf 1080959575597416494) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 140748495478820) (lf 1908841) (lf 1908841))) (node (node (lf 26939175837705) (lf 918841536836894748) (lf 828752495148138532) (lf 26939175837705)) (node (lf 1071961176664260774) (lf 756690504942682140) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 8855446067257749012544) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194345) (lf 1130531063107223622) (lf 16175194345) (lf 16175194345))) (node (node (lf 100615985488007) (lf 1080971124630487086) (lf 9003056044246666379320) (lf 100615985488007)) (node (lf 31339772698647) (lf 100066161770526) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272597) (lf 747682759690207244) (lf 6510272597) (lf 6510272597)) (node (lf 3195139) (lf 7305658325498614562824) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 828740400520232974) (lf 4764917767)) (node (lf 8412526040113757855906) (lf 7527028265980833103888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1400987) (lf 7896071249239915102252) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 1130534358420930582) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743115) (lf 3473791) (lf 135251071254566) (lf 95117487743115)) (node (lf 3154485291) (lf 8264898033328603856920) (lf 3154485291) (lf 3154485291)) (node (lf 918844288368394372) (lf 900818887158333492) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1049465172316979368) (lf 1098969578946330662) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161207443) (lf 10940039198) (lf 1153055656032239652) (lf 14161207443)) (node (lf 26941055115281) (lf 7527082315773431414812) (lf 26941055115281) (lf 26941055115281)) (node (lf 13624729743) (lf 1008918473160163404) (lf 13624729743) (lf 13624729743)) (node (lf 7852564533) (lf 1108013062084804712) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410057) (lf 900825483422752832) (lf 1153052359644790852) (lf 3825410057)) (node (lf 101717107859607) (lf 117658348077086) (lf 101717107859607) (lf 101717107859607)) (node (lf 794649) (lf 1130537656284774412) (lf 794649) (lf 794649)) (node (lf 3326217) (lf 8707745983091911983112) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 7231790286609372577804) (lf 1138821)) (node (lf 10478164980977407000588) (lf 688195) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 3825655833) (lf 8264952085320225423400) (lf 3825655833) (lf 3825655833)) (node (lf 1663131) (lf 1130531059349127182) (lf 1663131) (lf 1663131))) (node (node (lf 79791760533807327459983364) (lf 3539277) (lf 738671705970737172) (lf 79791760533807327459983364)) (node (lf 8486322021408760414342) (lf 783705505637187600) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 532543) (lf 131952938975276) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 15973179502) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980976582788) (lf 9663963152) (lf 127556503011396) (lf 7527046286980976582788)) (node (lf 95119232770189) (lf 864774696976515096) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 900819986669961270) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080994218401956012) (lf 17181925424) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 702645114753925252) (lf 810742501865848876) (lf 1071957873766367280) (lf 702645114753925252)) (node (lf 8929043885775664726162) (lf 963856087936303132) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101141137) (lf 1130494775062216712) (lf 15101141137) (lf 15101141137)) (node (lf 135805122822326) (lf 7305550239107557474312) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 7305658327697637818380) (lf 2483101701)) (node (lf 855771350710796430) (lf 8264825971336519286800) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288703145) (lf 8855337967672552390696) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338079) (lf 828747553519894548) (lf 6510338079) (lf 6510338079))) (node (node (lf 110512261111941) (lf 3178857) (lf 9076545764274534137878) (lf 110512261111941)) (node (lf 31338833158153) (lf 8265006115321614434320) (lf 31338833158153) (lf 31338833158153)) (node (lf 1441187619047702584) (lf 7896071250339426730030) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798631) (lf 891802896575283236) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911371) (lf 734173611149213724) (lf 17181802604) (lf 96217938911371)) (node (lf 61026049810471) (lf 117657945423896) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679563) (lf 131953610063926) (lf 1679563) (lf 1679563)) (node (lf 1974385) (lf 1130531062973005892) (lf 1974385) (lf 1974385))) (node (node (lf 87421443301523) (lf 810743601377476654) (lf 140750776483888) (lf 87421443301523)) (node (lf 101716973625493) (lf 774706002963824670) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 1130537656016338952) (lf 135804116164807) (lf 135804116164807)) (node (lf 210014640521278) (lf 127552476479496) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 90169483231246) (lf 13221666949)) (node (lf 88255274414894044227608610) (lf 7379409277394614468624) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564861) (lf 7527082324569524437036) (lf 1564861) (lf 1564861)) (node (lf 876645) (lf 738675561106538518) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3457393) (lf 127554355527716) (lf 11476787339)) (node (lf 128104447402121) (lf 123154966773776) (lf 128104447402121) (lf 128104447402121)) (node (lf 1614019) (lf 123156980039726) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 828753601303609382) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1225005488064790536) (lf 1008895937198424092) (lf 1107975676205858852) (lf 1225005488064790536)) (node (lf 8781505959233624260750) (lf 7379472334386467536924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480269) (lf 7896125307828606435400) (lf 15906480269) (lf 15906480269)) (node (lf 17248952557) (lf 1130534361642156102) (lf 17248952557) (lf 17248952557))) (node (node (lf 7895918115861830975622) (lf 864790095440904244) (lf 1153051259327840312) (lf 7895918115861830975622)) (node (lf 65425170161703) (lf 105563719991326) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510272537) (lf 828747552983023628) (lf 6510272537) (lf 6510272537)) (node (lf 3293443) (lf 828737101985349640) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 1153029266276384782) (lf 11208302727)) (node (lf 1368103) (lf 8855193839290336739344) (lf 1368103) (lf 1368103)) (node (lf 4362575925) (lf 900814489111822380) (lf 4362575925) (lf 4362575925)) (node (lf 1990851) (lf 11007123492) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835723) (lf 878287698908119056) (lf 13288128560) (lf 112711552835723)) (node (lf 11611234443) (lf 7527046284777389129752) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 140754334040102) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465171) (lf 783718705078321192) (lf 1044926379994775590) (lf 29139004465171)) (node (lf 62125695672337) (lf 98966515908636) (lf 62125695672337) (lf 62125695672337)) (node (lf 1679561) (lf 131955086458956) (lf 1679561) (lf 1679561)) (node (lf 16443654324) (lf 1099008061853302892) (lf 16443654324) (lf 16443654324))) (node (node (lf 101715094446217) (lf 1008911880586788928) (lf 1153051260267364422) (lf 101715094446217)) (node (lf 135801968320663) (lf 6420241649148895789096) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 698139315632504846) (lf 761931) (lf 761931)) (node (lf 3293453) (lf 8707754990291166740488) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 91268860657676) (lf 1138823)) (node (lf 103914386137229) (lf 15033172003) (lf 103914386137229) (lf 103914386137229)) (node (lf 31339638497305) (lf 7896026211044618059816) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321741) (lf 1098963530759962638) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869320014209028) (lf 3473755) (lf 8707691946493453205524) (lf 79791760605869320014209028)) (node (lf 31338833174565) (lf 95667175669776) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228243487) (lf 7896017207143898185774) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 16510050422) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 878288798956634136) (lf 135253084520516) (lf 25840603766799)) (node (lf 130303739076749) (lf 7896107267041817853976) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028745) (lf 918834385179476022) (lf 7047028745) (lf 7047028745)) (node (lf 7584211051) (lf 1130512370469748792) (lf 7584211051) (lf 7584211051))) (node (node (lf 810733705035423876) (lf 900814494413422636) (lf 891820483057057840) (lf 810733705035423876)) (node (lf 31339638464533) (lf 117658213859356) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 1130504670667014152) (lf 16309215443) (lf 16309215443)) (node (lf 7986913337) (lf 6124985639985762959368) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 891789696731316236) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 6420169578360718196752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864792845495992488) (lf 117659019165736) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101321431) (lf 891797948303196180) (lf 15101321431) (lf 15101321431))) (node (node (lf 110512261243017) (lf 3178861) (lf 1107967979624464406) (lf 110512261243017)) (node (lf 57728186064937) (lf 900799095949033488) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197744825) (lf 7527172397661583638574) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257863) (lf 1062939682415673380) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480967) (lf 878296495806578716) (lf 135256305746036) (lf 10671480967)) (node (lf 91277957943850287122169894) (lf 6346391615862070296604) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59929625468997) (lf 109964048269376) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722695729) (lf 1130534361507938372) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985504407) (lf 900827139535339566) (lf 1071986461069115440) (lf 100615985504407)) (node (lf 134702322458773) (lf 6715398556030482104350) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068439) (lf 140754333794312) (lf 135804653068439) (lf 135804653068439)) (node (lf 17248944352) (lf 135249057988616) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 1006706695) (lf 3408183) (lf 107761669537806) (lf 1006706695)) (node (lf 99517413531813) (lf 8855148803294062952464) (lf 99517413531813) (lf 99517413531813)) (node (lf 2056381) (lf 98967589650476) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 137998776008726) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 3449251) (lf 17181212708) (lf 42333143965709)) (node (lf 128105521160329) (lf 85772107743256) (lf 128105521160329) (lf 128105521160329)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 891803996086911014) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731940489) (lf 774708756708950046) (lf 1153022670682914852) (lf 9731940489)) (node (lf 62125695688749) (lf 94568469331996) (lf 62125695688749) (lf 62125695688749)) (node (lf 1663175) (lf 1080973869248577608) (lf 1663175) (lf 1663175)) (node (lf 16577896691) (lf 1130538759688732742) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 12080930868) (lf 1153056756886061112) (lf 13745439023113)) (node (lf 93696104730989123407855638) (lf 8265042151815214858270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510256201) (lf 891797947766325260) (lf 6510256201) (lf 6510256201)) (node (lf 3482023) (lf 1062924286098276360) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 1153056754067488782) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 7084324422609508073488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094074909) (lf 109962706092076) (lf 4094074909) (lf 4094074909)) (node (lf 7315726437) (lf 393243) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293082253) (lf 774708755769425936) (lf 16375513136) (lf 95118293082253)) (node (lf 1417261) (lf 7895990173451506008088) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 12080283700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 138001863180336) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465157) (lf 864783498371137576) (lf 8560118003799113007142) (lf 29139004465157)) (node (lf 62126769446929) (lf 8264961085922410414108) (lf 62126769446929) (lf 62126769446929)) (node (lf 1843401) (lf 16107044948) (lf 1843401) (lf 1843401)) (node (lf 2023543) (lf 1108016360619688046) (lf 2023543) (lf 2023543))) (node (node (lf 828746454143238280) (lf 109962102210632) (lf 1153056757825585222) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 7379472340983537303592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 16845488142) (lf 1827037) (lf 1827037)) (node (lf 3375377) (lf 1153030365385375752) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 1153051256106614792) (lf 548869)) (node (lf 253979) (lf 112155823800387) (lf 1153055660998295662) (lf 253979)) (node (lf 31339772813353) (lf 94569274638376) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827027) (lf 828747553117241358) (lf 1827027) (lf 1827027))) (node (node (lf 1122313) (lf 3227975) (lf 107762072190996) (lf 1122313)) (node (lf 100616656707719) (lf 8855211853688846254096) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685058221) (lf 963864884029325356) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 13154607172) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 900809545336029200) (lf 127555697705016) (lf 112711552835717)) (node (lf 59926672416781) (lf 7379508360984463310872) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 131953475846196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307900154029) (lf 129752774836272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190675) (lf 107213658685480) (lf 8781713119864653971494) (lf 99516071190675)) (node (lf 7717953587) (lf 8855301932278463594524) (lf 7717953587) (lf 7717953587)) (node (lf 1974417) (lf 1130480481410842632) (lf 1974417) (lf 1974417)) (node (lf 7986896951) (lf 140754334679156) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1335435) (lf 3195173) (lf 129751768203276) (lf 1335435)) (node (lf 8117414155484147122316) (lf 16107044931) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543129) (lf 7527136365566029725736) (lf 4362543129) (lf 4362543129)) (node (lf 15101305037) (lf 10403086356) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187370119) (lf 3473761) (lf 108861718052886) (lf 110511187370119)) (node (lf 57727649128487) (lf 7084369458605781860368) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575583) (lf 819750795330633774) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 1130494776941264932) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731956875) (lf 819744752580083736) (lf 17181491270) (lf 9731956875)) (node (lf 8707709974640019669132) (lf 7896125281440327368728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512009) (lf 1080963973643927606) (lf 13490512009) (lf 13490512009)) (node (lf 16175194347) (lf 1098979474550980664) (lf 16175194347) (lf 16175194347))) (node (node (lf 30238650327059) (lf 963864889196724268) (lf 1107993268392067120) (lf 30238650327059)) (node (lf 93091568025198314593337380) (lf 7379454321087469649950) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433429) (lf 1044920334828765192) (lf 7852433429) (lf 7852433429)) (node (lf 7852597305) (lf 1153003977105915912) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 10000343173) (lf 3408175) (lf 7305739392490930634764) (lf 10000343173)) (node (lf 1351843) (lf 85771570872336) (lf 1351843) (lf 1351843)) (node (lf 516157) (lf 6715398563727063498796) (lf 516157) (lf 516157)) (node (lf 1826975) (lf 1130533258775068692) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793767399558) (lf 3162479) (lf 9076897045045469675542) (lf 7379454317793767399558)) (node (lf 89464347826477860678582280) (lf 112159850332176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140750441922748) (lf 8265060175009817395246) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 1130537657895387172) (lf 16577781959) (lf 16577781959))) (node (node (lf 9346855575561) (lf 900809546141335580) (lf 8560036937906308562980) (lf 9346855575561)) (node (lf 131404458746023) (lf 6715371533333206204444) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124504285601153036) (lf 1080969471202066496) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 141303419363565) (lf 140750642962500) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615985488019) (lf 963865988708352046) (lf 1153029269094957112) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 98966650126366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 10403020812) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303352131776) (lf 1153011673687425032) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 17181032462) (lf 2617368583)) (node (lf 99517413499013) (lf 6715371526736136437776) (lf 99517413499013) (lf 99517413499013)) (node (lf 1466539) (lf 8264961094718503436332) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 1130512368188047382) (lf 1925351) (lf 1925351))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 129753513033766) (lf 80999653353768227677749252)) (node (lf 1044936279962468488) (lf 7379454317788934766616) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 97926681115941660810297348) (lf 7896071253637961613364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110461640) (lf 1130533259983028262) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 900809546275553310) (lf 1153049058962374692) (lf 12013707411)) (node (lf 62126769446959) (lf 8855220867485170778140) (lf 62126769446959) (lf 62126769446959)) (node (lf 1630351) (lf 8855446071655795523656) (lf 1630351) (lf 1630351)) (node (lf 9224480056519836713138) (lf 1130534363923857512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 1080963977066709046) (lf 9076843027138708570180) (lf 31337759285257)) (node (lf 135802102669491) (lf 963857187447930910) (lf 135802102669491) (lf 135802102669491)) (node (lf 696345) (lf 1071941932861472780) (lf 696345) (lf 696345)) (node (lf 3227913) (lf 8560117987306438590472) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3375389) (lf 81373255860236) (lf 548875)) (node (lf 1269899) (lf 123156241842260) (lf 1269899) (lf 1269899)) (node (lf 35737953558553) (lf 8264925063722461151272) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056403) (lf 891797947900542990) (lf 2056403) (lf 2056403))) (node (node (lf 40134926016521) (lf 3375437) (lf 134150351650836) (lf 40134926016521)) (node (lf 6715398561535624495238) (lf 7084333429808762830864) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362592311) (lf 117659287601196) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 15570526312) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046280383705464964) (lf 107212048072720) (lf 135252279214136) (lf 7527046280383705464964)) (node (lf 90673421184014633310388236) (lf 7896026202248525037592) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 8265006136212335362102) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994218402152652) (lf 138005084799024) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 99516071190661) (lf 13087604776) (lf 882806686598234160) (lf 99516071190661)) (node (lf 12282388627) (lf 109961632350236) (lf 12282388627) (lf 12282388627)) (node (lf 15101173905) (lf 738675560167014408) (lf 15101173905) (lf 15101173905)) (node (lf 135805928259766) (lf 630578717843881992) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1089541) (lf 3162407) (lf 9002749775282748817420) (lf 1089541)) (node (lf 10551960982613777399830) (lf 7084234350616960499728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115288719529) (lf 900812290088566824) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826911) (lf 1130494775867523092) (lf 1826911) (lf 1826911))) (node (node (lf 110510650499205) (lf 3162467) (lf 9076536757075279380502) (lf 110510650499205)) (node (lf 31339370061861) (lf 100065222246416) (lf 31339370061861) (lf 31339370061861)) (node (lf 1581121) (lf 100067235512366) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 1130504672546062372) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938927759) (lf 10200834072) (lf 17181769832) (lf 96217938927759)) (node (lf 61026184060967) (lf 1080947480969510936) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 117659958689846) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194287) (lf 891820488761327684) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517546408279848181778) (lf 11544059948) (lf 1071965570347876400) (lf 84023517546408279848181778)) (node (lf 101716973740181) (lf 92369580261406) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839052823) (lf 1071941932593037320) (lf 5839052823) (lf 5839052823)) (node (lf 2056435) (lf 101164197019656) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 9003056020057410568204) (lf 11074117765)) (node (lf 1351717) (lf 6641539514444890226704) (lf 1351717) (lf 1351717)) (node (lf 516139) (lf 8264925065921484406828) (lf 516139) (lf 516139)) (node (lf 17248821469) (lf 1107970730417373204) (lf 17248821469) (lf 17248821469))) (node (node (lf 9597722763) (lf 3342703) (lf 101166076067876) (lf 9597722763)) (node (lf 128104447402149) (lf 8265105194513416765456) (lf 128104447402149) (lf 128104447402149)) (node (lf 581699) (lf 11677630510) (lf 581699) (lf 581699)) (node (lf 7047274537) (lf 140754334023716) (lf 7047274537) (lf 7047274537))) (node (node (lf 10035244958226898321416) (lf 89620667334684) (lf 1044925280483147812) (lf 10035244958226898321416)) (node (lf 1071952929991475342) (lf 8855193845887406506012) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15906480325) (lf 123158187999296) (lf 15906480325) (lf 15906480325)) (node (lf 17248952559) (lf 1062958374113345606) (lf 17248952559) (lf 17248952559))) (node (node (lf 118208171532423) (lf 11678277678) (lf 9076843020541638803512) (lf 118208171532423)) (node (lf 65424767508519) (lf 864777995511398430) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167561) (lf 1130494775330652172) (lf 5839167561) (lf 5839167561)) (node (lf 3219847) (lf 8560036922513145774088) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 882783596853985294) (lf 4765048839)) (node (lf 8412490009117514285188) (lf 756683907872915472) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 2056363) (lf 8265006130714777223212) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 1098963531296833558) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787531) (lf 3506559) (lf 17181229094) (lf 112709673787531)) (node (lf 3154468875) (lf 92369177608216) (lf 3154468875) (lf 3154468875)) (node (lf 8412634141899923931268) (lf 8265042163909842763828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110232232) (lf 1130537658029604902) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7748434236364146507923) (lf 10603749406) (lf 828753594659766310) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 810733700471226396) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966907023) (lf 13690896460) (lf 14966907023) (lf 14966907023)) (node (lf 7852433461) (lf 1130538761970434152) (lf 7852433461) (lf 7852433461))) (node (node (lf 84122774184073) (lf 900827140743299136) (lf 1153055658179723332) (lf 84122774184073)) (node (lf 135802102669479) (lf 8855446048566051340318) (lf 135802102669479) (lf 135802102669479)) (node (lf 598041) (lf 1107970729880502284) (lf 598041) (lf 598041)) (node (lf 3178765) (lf 8781532959386884407304) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 7305577262904345001996) (lf 1204357)) (node (lf 10478164998020038606868) (lf 1597524) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35737953542185) (lf 8855247895680004816936) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 1062934733740933134) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79791760605864921497911300) (lf 3211609) (lf 8707601874500905631764) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 7895990169053459496976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309039) (lf 6715425586424339398702) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 16846274670) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 10939924496) (lf 129755526299716) (lf 1171471)) (node (lf 130303739125925) (lf 7896071238244798824472) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047028805) (lf 7896107283534492270646) (lf 7047028805) (lf 7047028805)) (node (lf 1067481769849749676) (lf 882806692436803640) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 810733705035423890) (lf 810742495423397932) (lf 1098979471933243440) (lf 810733705035423890)) (node (lf 1482805) (lf 1008892084881096732) (lf 1482805) (lf 1482805)) (node (lf 16174882961) (lf 85221278351368) (lf 16174882961) (lf 16174882961)) (node (lf 1112522164304265398) (lf 1152999579059339272) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 1153012773467504652) (lf 4630585349)) (node (lf 999886538786652302) (lf 83572547584016) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288703129) (lf 109962437656616) (lf 106115288703129) (lf 106115288703129)) (node (lf 778327) (lf 1130504671472320532) (lf 778327) (lf 778327))) (node (node (lf 92919001391241) (lf 3211625) (lf 1153012774138593302) (lf 92919001391241)) (node (lf 57728185999397) (lf 8855301925681393827856) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047702576) (lf 8265006131814288850990) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6912794663) (lf 1130512369127571492) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480971) (lf 756694358065217564) (lf 134156391448686) (lf 10671480971)) (node (lf 34637770711055) (lf 8855446045267516456984) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 7527172407557188288576) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946281) (lf 1062957274601717828) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615582834835) (lf 819750800632234030) (lf 1099005860212703280) (lf 100615582834835)) (node (lf 134702591025317) (lf 8264916051025648255006) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1107970729612066824) (lf 118211661586583) (lf 118211661586583)) (node (lf 210014103650366) (lf 129751499767816) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 91268994875406) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 7526983229984559317008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548467) (lf 810742496564248620) (lf 1548467) (lf 1548467)) (node (lf 876647) (lf 747682760361295894) (lf 876647) (lf 876647))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 129753378816036) (lf 7453250302387237781643)) (node (lf 101716168319113) (lf 131951059927056) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630403) (lf 131953073193006) (lf 1630403) (lf 1630403)) (node (lf 7047028777) (lf 1130504672680280102) (lf 7047028777) (lf 7047028777))) (node (node (lf 79724190736521) (lf 10940022812) (lf 140748494602276) (lf 79724190736521)) (node (lf 26941189365801) (lf 7527046286976412385308) (lf 26941189365801) (lf 26941189365801)) (node (lf 121509793800333) (lf 112163608428616) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248952553) (lf 1098987171132375110) (lf 17248952553) (lf 17248952553))) (node (node (lf 7896026202252887867526) (lf 900827139937992756) (lf 1153052358839484472) (lf 7896026202252887867526)) (node (lf 65424633159703) (lf 7527172388865490616350) (lf 65424633159703) (lf 65424633159703)) (node (lf 712777) (lf 1130504670935449612) (lf 712777) (lf 712777)) (node (lf 3326211) (lf 882780298319101960) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 1153030365788028942) (lf 13355786375)) (node (lf 30239724216359) (lf 92368640737296) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575917) (lf 7896107278036934131756) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 16845668388) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720901) (lf 711647910458277904) (lf 15570108464) (lf 86321394720901)) (node (lf 15772000427) (lf 94568200896536) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504451858498) (lf 8855355988668131672116) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040960235) (lf 101165472088112) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 810740302842593320) (lf 1098969576328527910) (lf 29139004497941)) (node (lf 35737416572945) (lf 7527091322972686172188) (lf 35737416572945) (lf 35737416572945)) (node (lf 1843405) (lf 1008923970718318676) (lf 1843405) (lf 1843405)) (node (lf 134706416615604) (lf 1130537662727225452) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 828746454143238280) (lf 1080969474624847936) (lf 1153052359779008582) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 6641602578033813061672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 698140415144149006) (lf 778315) (lf 778315)) (node (lf 3162383) (lf 8781541966586139164680) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 9395634188) (lf 1204359)) (node (lf 846763051944411276) (lf 15033720928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 3825639465) (lf 8264961092519480180776) (lf 3825639465) (lf 3825639465)) (node (lf 6510321693) (lf 1130537656418992142) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432583) (lf 3490139) (lf 1153030366190682132) (lf 84122371432583)) (node (lf 22542605918217) (lf 6715425569931664982032) (lf 22542605918217) (lf 22542605918217)) (node (lf 516143) (lf 8264952088618760306734) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 16846340214) (lf 16443547813) (lf 16443547813))) (node (node (lf 81604190059559036492267526) (lf 756694357796782104) (lf 17181474884) (lf 81604190059559036492267526)) (node (lf 846771849111306380) (lf 8265042148516679974936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13490512069) (lf 7896125297933001785398) (lf 13490512069) (lf 13490512069)) (node (lf 7584211047) (lf 1044936279022436408) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 900827139401121836) (lf 1044942872669356080) (lf 1237015)) (node (lf 64325255864357) (lf 123155772080156) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 882790748243132424) (lf 14430134419) (lf 14430134419)) (node (lf 974953) (lf 1153002877594271752) (lf 974953) (lf 974953)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 1044912086343614476) (lf 2483200005)) (node (lf 303139) (lf 6641530507245635469328) (lf 303139) (lf 303139)) (node (lf 864792845495992472) (lf 8855446054063609479208) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843423) (lf 1130512368053829652) (lf 1843423) (lf 1843423))) (node (node (lf 6198790635083801870468) (lf 3195245) (lf 140747555078166) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 7896107262643771342864) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728441) (lf 8265042160611307880494) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 1130533259848810532) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 17181868148) (lf 11745222791)) (node (lf 91277957880799342247591950) (lf 7526983236581629083676) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928551661581) (lf 918839882737614912) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657386792662171696) (lf 1098986071620747332) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 118208171548823) (lf 918829992434565166) (lf 140753326932016) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 7379481342685233922078) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 698136016963354636) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248944320) (lf 17180983304) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 129751902421006) (lf 1543577607)) (node (lf 95119098552453) (lf 86871082516496) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564851) (lf 7084369473998944649260) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 1130504671606538262) (lf 1925349) (lf 1925349))) (node (node (lf 42334217707533) (lf 3187075) (lf 11140464678) (lf 42334217707533)) (node (lf 828755251310133384) (lf 7084261376612771282968) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 46734412161093) (lf 8855256909476329340980) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608430249) (lf 1130512369261789222) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79724123619464) (lf 783715955963707422) (lf 9076689887159191650340) (lf 79724123619464)) (node (lf 35737416622121) (lf 6641611578635998052380) (lf 35737416622121) (lf 35737416622121)) (node (lf 1958091) (lf 13422461000) (lf 1958091) (lf 1958091)) (node (lf 16443662547) (lf 140754334302278) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301653) (lf 864791194952532022) (lf 8707755023276515573828) (lf 31337759301653)) (node (lf 93696104703966975552176150) (lf 109961766567966) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794709) (lf 1130512367516958732) (lf 794709) (lf 794709)) (node (lf 3514795) (lf 1071931485487235080) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 82473304375316) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 7379472327789397770256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094009373) (lf 918828887621337132) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 1269808) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479126669) (lf 878296495001272336) (lf 16509747248) (lf 112710479126669)) (node (lf 26941055131685) (lf 8264925054926368129048) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027736550504384708614) (lf 8855401024664405458996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722466349) (lf 108862053597232) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801187861) (lf 878307491728326696) (lf 1153022670817132582) (lf 46732801187861)) (node (lf 91880723694654925561987088) (lf 100066027552796) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1974473) (lf 123159664394326) (lf 1974473) (lf 1974473)) (node (lf 7986896951) (lf 1130538762373087342) (lf 7986896951) (lf 7986896951))) (node (node (lf 101165338640520) (lf 963880284506996808) (lf 9076897090125446414440) (lf 101165338640520)) (node (lf 9076653869361651826838) (lf 7527046293573482151976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 738675560569667598) (lf 1810643) (lf 1810643)) (node (lf 3408145) (lf 8707908112678497615880) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90119) (lf 3162391) (lf 1153052355618258952) (lf 90119)) (node (lf 1286299) (lf 963882481382768716) (lf 1153056760509939822) (lf 1286299)) (node (lf 31339772813337) (lf 7084333443002902364200) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 1130504671069667342) (lf 2056415) (lf 2056415))) (node (node (lf 22541129293831) (lf 3260743) (lf 127553281785876) (lf 22541129293831)) (node (lf 127004935774343) (lf 94567664025616) (lf 127004935774343) (lf 127004935774343)) (node (lf 12685058205) (lf 1008900880974118956) (lf 12685058205) (lf 12685058205)) (node (lf 7852564549) (lf 16845930564) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552966797) (lf 900799095143686160) (lf 129754720993336) (lf 112711552966797)) (node (lf 59926403915789) (lf 8264952076524132401176) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 7379562420672666271798) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 138004547862576) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626131) (lf 1008913530189774888) (lf 1153051258119880742) (lf 99516339626131)) (node (lf 12282405043) (lf 105563585773596) (lf 12282405043) (lf 12282405043)) (node (lf 15101173961) (lf 698136016694919176) (lf 15101173961) (lf 15101173961)) (node (lf 7986667575) (lf 140753998405750) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597579) (lf 3227941) (lf 134149814779916) (lf 1597579)) (node (lf 1302559) (lf 6198790635077291409424) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 864783493069537320) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 738675560972320788) (lf 15101304989) (lf 15101304989))) (node (node (lf 110512261111943) (lf 3490145) (lf 135249997512726) (lf 110512261111943)) (node (lf 31338833174537) (lf 7527091316375616405520) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819292335) (lf 7896026214343152943150) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 90170355744804) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365063) (lf 864780748853870616) (lf 129757942218856) (lf 87420906365063)) (node (lf 1062952877763625100) (lf 112160387203096) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147913) (lf 12214501430) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192090799) (lf 1130537659237564472) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47830836371475) (lf 1008900885470511148) (lf 140750642249776) (lf 47830836371475)) (node (lf 93091568025198314593337364) (lf 756691604454309918) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 1130531058946473992) (lf 64327135043605) (lf 64327135043605)) (node (lf 958521) (lf 90169080578056) (lf 958521) (lf 958521)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 8560117989505461846028) (lf 11074084997)) (node (lf 1368227) (lf 6198817656675055681552) (lf 1368227) (lf 1368227)) (node (lf 499763) (lf 7084333445201925619756) (lf 499763) (lf 499763)) (node (lf 1843297) (lf 1071941933398343700) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793767399556) (lf 3244399) (lf 1153055655092715542) (lf 7379454317793767399556)) (node (lf 89464347826477860678565896) (lf 1008885487811330064) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140750441922744) (lf 8855355985369596788782) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781927) (lf 1107975678689460260) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854093) (lf 900805692213452828) (lf 9002758795676143108132) (lf 26939175854093)) (node (lf 131403384938639) (lf 7379454319987958022172) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601103884) (lf 12885590080) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194349) (lf 140754334285892) (lf 16175194349) (lf 16175194349))) (node (node (lf 118208171532435) (lf 1008901984982138926) (lf 1153030368606601272) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 819741999237611550) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 16845471756) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162371) (lf 747672308155727880) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 1153011674090078222) (lf 4764852231)) (node (lf 125906229502117) (lf 7084306408210998558736) (lf 125906229502117) (lf 125906229502117)) (node (lf 1466523) (lf 100067101294636) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 1044920335768289302) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 130853024677926) (lf 81000834017446539126980612)) (node (lf 1044936279962452104) (lf 756688305919426584) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 97926681115943859833552900) (lf 8265006135112823734324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1080992019110461608) (lf 1071947981182058534) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14161191059) (lf 89620801552414) (lf 1153051257985663012) (lf 14161191059)) (node (lf 62125695688721) (lf 95667980976156) (lf 62125695688721) (lf 62125695688721)) (node (lf 1826959) (lf 123158724870216) (lf 1826959) (lf 1826959)) (node (lf 2007157) (lf 1099005862830047336) (lf 2007157) (lf 2007157))) (node (node (lf 1677893641) (lf 12215148598) (lf 1153049061109858372) (lf 1677893641)) (node (lf 105015777091751) (lf 1080950779504394270) (lf 105015777091751) (lf 105015777091751)) (node (lf 794697) (lf 1130534357749841932) (lf 794697) (lf 794697)) (node (lf 3260681) (lf 8707691939896383438856) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 6124985642184786214924) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 123158389325908) (lf 1286173) (lf 1286173)) (node (lf 4362543159) (lf 8855220874082240544808) (lf 4362543159) (lf 4362543159)) (node (lf 1728667) (lf 1130512367651176462) (lf 1728667) (lf 1728667))) (node (node (lf 40134926082057) (lf 3391821) (lf 135249863294996) (lf 40134926082057)) (node (lf 8486322024707362447522) (lf 7379481334988652527632) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592303) (lf 8855446056262632734764) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 16846225512) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582794) (lf 1008895936393117712) (lf 17181376568) (lf 7527046286980976582794)) (node (lf 90673421238059478307651596) (lf 8264961083723387158552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028807) (lf 105565330604086) (lf 7047028807) (lf 7047028807)) (node (lf 1080994218402152620) (lf 138005219033136) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516339626117) (lf 783720904101576748) (lf 891813885987192880) (lf 99516339626117)) (node (lf 16308953267) (lf 918820091528314908) (lf 16308953267) (lf 16308953267)) (node (lf 16174915729) (lf 1130493675550572552) (lf 16174915729) (lf 16174915729)) (node (lf 135805928128694) (lf 78074452492296) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 872488965) (lf 3211559) (lf 1153011673955860492) (lf 872488965)) (node (lf 10551960982613777399822) (lf 7379382255796850196496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288719513) (lf 7896107275837910876200) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338135) (lf 85222083657748) (lf 6510338135) (lf 6510338135))) (node (node (lf 92919001325701) (lf 3309923) (lf 747680004737122326) (lf 92919001325701)) (node (lf 26940786647049) (lf 7379562399781945344016) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806208975238779568176) (lf 7379562416274619760686) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927719) (lf 882795697320525860) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671497359) (lf 10939990040) (lf 134156257230956) (lf 10671497359)) (node (lf 61026184060943) (lf 10201235480) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012041) (lf 8855446061760190873654) (lf 15638012041) (lf 15638012041)) (node (lf 16040911023) (lf 1130512371275055172) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 11543273516) (lf 1098987168514752560) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 7084324430306089467934) (lf 103916265447589) (lf 103916265447589)) (node (lf 7986667543) (lf 1130534357481406472) (lf 7986667543) (lf 7986667543)) (node (lf 2056427) (lf 107761266884616) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 1153052355886694412) (lf 13221601413)) (node (lf 29140078370853) (lf 6715326490739862650896) (lf 29140078370853) (lf 29140078370853)) (node (lf 417835) (lf 8855220876281263800364) (lf 417835) (lf 417835)) (node (lf 140752589668572) (lf 10403102742) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 11476770955) (lf 3375473) (lf 107763145932836) (lf 11476770955)) (node (lf 101716168335497) (lf 117657408552976) (lf 101716168335497) (lf 101716168335497)) (node (lf 614467) (lf 117659421818926) (lf 614467) (lf 614467)) (node (lf 7584161865) (lf 91269867372582) (lf 7584161865) (lf 7584161865))) (node (node (lf 1225005488064806924) (lf 85767544659996) (lf 1062939679261065252) (lf 1225005488064806924)) (node (lf 1071961176664260750) (lf 6420241642551826022428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758931085) (lf 131954281152576) (lf 13758931085) (lf 13758931085)) (node (lf 141303419347177) (lf 1130533262130511942) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782210711) (lf 11677491246) (lf 1153049060304551992) (lf 118209782210711)) (node (lf 65424767508503) (lf 8265006123018195828766) (lf 65424767508503) (lf 65424767508503)) (node (lf 712789) (lf 85221546786828) (lf 712789) (lf 712789)) (node (lf 3227907) (lf 9002758780282980319240) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 140747018207246) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 7895963147455695224848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 2056347) (lf 8855301941074556616748) (lf 2056347) (lf 2056347)) (node (lf 1925315) (lf 1130537656955863062) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049483) (lf 3539327) (lf 12348489776) (lf 95118293049483)) (node (lf 7181033515) (lf 6420241640352802766872) (lf 7181033515) (lf 7181033515)) (node (lf 1026930679425286276) (lf 109963242962996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992018976014504) (lf 1130538757541249062) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1220629) (lf 774711505823563816) (lf 882796790993518630) (lf 1220629)) (node (lf 35737416605713) (lf 7896017197248293535772) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040648847) (lf 117661435084876) (lf 16040648847) (lf 16040648847)) (node (lf 16443654372) (lf 1071986464089030764) (lf 16443654372) (lf 16443654372))) (node (node (lf 101715094462613) (lf 918839888039215168) (lf 9076843028238220197958) (lf 101715094462613)) (node (lf 135802102669463) (lf 123155906297886) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792315561036808216) (lf 1130538755796418572) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3195149) (lf 9002893888271801679880) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 8707529812508821061644) (lf 1335429)) (node (lf 10478164998020038606860) (lf 14362632278) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35737953542169) (lf 98967321215016) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 1071941932995690510) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 1062930883168043028) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 8264925050528321617936) (lf 1384489) (lf 1384489)) (node (lf 4228309023) (lf 7084360467899201519662) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 16375832692) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204107) (lf 9664225296) (lf 130855037943876) (lf 17043571204107)) (node (lf 130303739125901) (lf 105563317338136) (lf 130303739125901) (lf 130303739125901)) (node (lf 4899512329) (lf 8855337975369133785142) (lf 4899512329) (lf 4899512329)) (node (lf 1080994217999302828) (lf 1130511270958104632) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 810731505810817156) (lf 819749701120606252) (lf 1107986671322202160) (lf 810731505810817156)) (node (lf 31339638579237) (lf 1080949679992766492) (lf 31339638579237) (lf 31339638579237)) (node (lf 16175079569) (lf 137997836484616) (lf 16175079569) (lf 16175079569)) (node (lf 7986913385) (lf 81372987424776) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1409392645) (lf 3424553) (lf 828739301008605196) (lf 1409392645)) (node (lf 999903581552459926) (lf 5829873768000938803216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 101716973658265) (lf 1080956277062533160) (lf 101716973658265) (lf 101716973658265)) (node (lf 6376054815) (lf 882790749048438804) (lf 6376054815) (lf 6376054815))) (node (node (lf 110511187435657) (lf 3309929) (lf 828744798566744086) (lf 110511187435657)) (node (lf 57727112224777) (lf 105562780467216) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047669808) (lf 8855301942174068244526) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040927463) (lf 1044925283906158628) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222795) (lf 878294296783290396) (lf 135255903092846) (lf 11745222795)) (node (lf 61026049777679) (lf 123155503644696) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 900825484228100160) (lf 1663115) (lf 1663115)) (node (lf 62129856946225) (lf 1130533261996294212) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118207768879251) (lf 864786796906020910) (lf 1108013059601662000) (lf 118207768879251)) (node (lf 134702591025301) (lf 8855211861385427648542) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164759) (lf 1130538755527983112) (lf 135804116164759) (lf 135804116164759)) (node (lf 1720439936224313406) (lf 130851011411976) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 7231862348606289805445) (lf 3424565) (lf 9529851918) (lf 7231862348606289805445)) (node (lf 88255274414891845003001860) (lf 711647911599128592) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548459) (lf 8264952087519248678956) (lf 1548459) (lf 1548459)) (node (lf 843811) (lf 1130494776001740822) (lf 843811) (lf 843811))) (node (node (lf 1155085) (lf 3252619) (lf 134151425392676) (lf 1155085)) (node (lf 128105521160357) (lf 7379400274593406222360) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663171) (lf 7084369478396991160372) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 882796796832153638) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956877) (lf 10469531676) (lf 8560118002699601379364) (lf 9731956877)) (node (lf 35737416622125) (lf 774704903452196892) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 963880277192114248) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 1130537660177088582) (lf 1990771) (lf 1990771))) (node (node (lf 7896026205551422750854) (lf 963869287243235380) (lf 9076897063737167347768) (lf 7896026205551422750854)) (node (lf 93694038668630720082395158) (lf 900806792530427934) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839069209) (lf 882790748511567884) (lf 5839069209) (lf 5839069209)) (node (lf 3350935) (lf 891787497708060680) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 1153051256509267982) (lf 10134610055)) (node (lf 88858040197222780681601030) (lf 6420241635954756255760) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362575901) (lf 8265042159511796252716) (lf 4362575901) (lf 4362575901)) (node (lf 8929278100447367282850) (lf 11141341222) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 756694357259911184) (lf 15838576688) (lf 95117487743109)) (node (lf 11745452171) (lf 7379481339386699038744) (lf 11745452171) (lf 11745452171)) (node (lf 12027664485213765386246) (lf 112162266251316) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906726059) (lf 138001057775664) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190542357) (lf 819747494782369827) (lf 1107976775717486630) (lf 46731190542357)) (node (lf 62126769446953) (lf 819740899725983772) (lf 62126769446953) (lf 62126769446953)) (node (lf 1974477) (lf 14362001492) (lf 1974477) (lf 1974477)) (node (lf 134706416615604) (lf 1099009161364930670) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 84122707067016) (lf 12886237248) (lf 9076897071433748742214) (lf 84122707067016)) (node (lf 9076653869361651925158) (lf 6715389554328785485864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 1130485979371716622) (lf 778267) (lf 778267)) (node (lf 3211535) (lf 9002902895471056437256) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 101164465455116) (lf 1335431)) (node (lf 990878240020267148) (lf 15033172035) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3825639449) (lf 8855256902879259574312) (lf 3825639449) (lf 3825639449)) (node (lf 6241820749) (lf 1107970730014720014) (lf 6241820749) (lf 6241820749))) (node (node (lf 92918464454791) (lf 3318163) (lf 9003074038853966594068) (lf 92918464454791)) (node (lf 57727112241189) (lf 7527082309176361648144) (lf 57727112241189) (lf 57727112241189)) (node (lf 516127) (lf 98967723868206) (lf 516127) (lf 516127)) (node (lf 15369543845) (lf 2097307) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448974183116652550) (lf 878294296514854936) (lf 127556637229126) (lf 9961448974183116652550)) (node (lf 1062952877763674276) (lf 8855337958876459368472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147973) (lf 8265060179407863906358) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584210991) (lf 1130531062167699512) (lf 7584210991) (lf 7584210991))) (node (node (lf 30238650343447) (lf 918828887084204067) (lf 1062957271447273520) (lf 30238650343447)) (node (lf 64325255864341) (lf 131951865233436) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089988771729391762) (lf 1130511267736879112) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986815033) (lf 82472499068936) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 1098955282677366796) (lf 4630683653)) (node (lf 319523) (lf 6715317483540607893520) (lf 319523) (lf 319523)) (node (lf 833265998702641304) (lf 123156577386536) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101321375) (lf 1044920335634071572) (lf 15101321375) (lf 15101321375))) (node (node (lf 7379382255801213173892) (lf 3244397) (lf 9002902903167637831702) (lf 7379382255801213173892)) (node (lf 57728185999369) (lf 8265042144118633463824) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115624304824) (lf 8855337970971087274030) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 1071946881670430756) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745353871) (lf 878297595318222876) (lf 17181884534) (lf 11745353871)) (node (lf 91277957943850287122169870) (lf 711654508668895260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601153092) (lf 7896125303430559924288) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1657386792662138928) (lf 1130537660042870852) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 100615582834823) (lf 918841538044854318) (lf 140753461166128) (lf 100615582834823)) (node (lf 9002857885867424759972) (lf 8264925058224903012382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 698139315498287116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248813248) (lf 7305649318299359805448) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2617319431) (lf 3473719) (lf 130851414065166) (lf 2617319431)) (node (lf 125905692598437) (lf 6346436645261274316816) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564843) (lf 7527091331768779194412) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 882790749182656534) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888517) (lf 3219847) (lf 101166210285606) (lf 24740957888517)) (node (lf 1044936279962468516) (lf 711652309645639704) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 42336097181701) (lf 100067638165556) (lf 42336097181701) (lf 42336097181701)) (node (lf 132506789388457) (lf 1044926383417786406) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1204243) (lf 810737553727979550) (lf 1153030367264423972) (lf 1204243)) (node (lf 26941189333009) (lf 7527055294175667142684) (lf 26941189333009) (lf 26941189333009)) (node (lf 1663119) (lf 8265105225299742343240) (lf 1663119) (lf 1663119)) (node (lf 16577880275) (lf 1062977065811017832) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910037) (lf 900827140072210486) (lf 8781541999571487998020) (lf 1677910037)) (node (lf 93696104730989123407757334) (lf 918821191039942686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510256153) (lf 1044920335097200652) (lf 6510256153) (lf 6510256153)) (node (lf 3547567) (lf 1098953083654111240) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 91269397528596) (lf 13355901063)) (node (lf 100617059377319) (lf 7527046280379342618640) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559221) (lf 7896125292435443646508) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 2056240) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552868493) (lf 783715955024183312) (lf 2097200) (lf 112711552868493)) (node (lf 59926672416811) (lf 95667712540696) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430052551) (lf 117659824472116) (lf 14430052551) (lf 14430052551)) (node (lf 13429734148749317144620) (lf 138001997414448) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83417800140907063963435012) (lf 900827139132686376) (lf 1153029267886997542) (lf 83417800140907063963435012)) (node (lf 91882494582086001678942224) (lf 7379562406379015110684) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1646737) (lf 131955757547606) (lf 1646737) (lf 1646737)) (node (lf 974935) (lf 140753461534830) (lf 974935) (lf 974935))) (node (node (lf 101165338624136) (lf 1080973874818842696) (lf 1153055660595642472) (lf 101165338624136)) (node (lf 9076653868811560468630) (lf 774711500521963560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 747682759824424974) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 9003056017858387312648) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p34347 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad4974534ba6961c329b5c80110314bb69768878a6d3086c0cc5367806a4d229b2c23f0d6a09f295cc6bd25714bde11f81e107964bdc04c5363865609ea3c8c3c90b521e429b0c7eb26bf21a44459300a6bb012c089535b899a1ac42d584faa6b34a0c4415357913e20ca9aac6bf24c24d4e3368730a6a34b5c459534f865a09ea9a6c70f269719b43b7534989961a1c2d084e4a5bf133444384f68b8f135429092de8b8b171430285c6a68f1d6c34d8676a68b168c272523589a648d29a1c6b10b6213ea9a0c0970fd3227c3f443fd8d8a01d428243fb87f611741fe533f8086055498f533d8d1e1baa91bc23d246d4cee41887f991ae1fe299cc0150022074299bc23f054e09ec97a8096878f232440543c3878e11541e153358c8213fc2df528181024a02999c5290d221b92998c47308ea316a997c1eb03ce420a3bcd13d21b60e8484847739f2e3ee41d08fa68e2f091402682688e271de432f87728cbb1c5c32e8712907f235441f48758eda351a420c87510814cb637a8730a65703340845329826a00aa1f4c3e907ca11c2826c4a707e9412e33a802aa08f41348259046a64f196c992c65d0e6122e643488b8a09b1ea43d3904ca0971e8c82547c98f9222ca12ac23d00720c1c12a532382c6065a990c0cd02814c7e066810c8f271d6c3ba478f8f1e199c3c949098412242430a531d848e0a563638294a637128c948531988ae117c262486791de114443a8866a62f0f6c98ac8e910bb236c42e5313863e0c9c179810a847312ac11c53118f1a1e2c1f985c08447081c111530f89461cc2986c0cd02154b06106820702154afe95f92c0a6170924179802aa5d301849745309a43210e40c85307879a09f2982c4a3097d22063f087c98f92220427c5303803e19da980c6b509f3133427c44e989a613a28ebc7a30f52475a97fc4cd00da13ea97ec38708e14bee22c846b06394be612386c30ced4bde13e92f5a4621f82979c2cf0d8601cc14852f195461db456552ef812a209641292ed91be1f8a427c8d7109d4bae36b827b246222ca425c8dd10954ba626684f9012a4b9e44088dd0fc14b9674e87971d314b8e1788348a5c33c9c1cd8e4aa5bf012427752dd8cee1eb43af8614a5b71adc37348d9891e12c23ecc7d911b1138e26584e289eb133427a52d990464b5e46e8880a5ab4b5496b90e30532434a96bc2b1054a432296ad0cb21ea0a7c86e52d3847a0952968c071017d4b3e35b86e48ebb1dbc3d6875ca59b3a6c3ce8e8ca5971fc441352c985e211c23aec75d0c2948de1cd8681007a095a069c2f101a60502089c1630325043e0878013022517ce25492368a8f081424b819f0459150e32484b50993229c4548870846f082411b419b8a8617cc2a34195832a00540cd44c7848a011c34e83b505aa09ba063c4c908a6131a062c0c700220312963c05309d51f362ce85650b811f2e00787cd0f954b1632487b52587487445052c1a3221e848db52bf8f521e748cb52bd8d2213a295dc693059a1ba295cc24707d60b4414952b78d020952947c14b00c2016c94752b58d7a0a4a959c38f08e14ac60b181d4a55b134c95652af89a6091402a802aa55b13c42b984ee9007237c40148c591ba23122b0c55b0ac216d430a52ab9c32385c30a52a9a54a22d2953c69f00aa13b243ec89f10f94a9646f8824a5470594238529382c620ae02883bb032d1f5e3eb882a81ab083406a48218aca158c1a747df904219243ef88aa902f4a4c40b52a18e320d3a94fc8a10c914a763638292a537091c14a529982d2074294bc16303a112e631384b8a52b04fc1a7529391ca2282948c2f1069d4a3e82b856521e508e63228209027e08e293ec20724f94a3612386c905294a2e24184c4a51321ec3f8c8d70fe149ee103927a900b232440248bf91ae22fa943c75b0edd4a166c0870919214a0e46f8878a5031b24149527f9002228a41ec8e1107949f6314927b8906088a93cc87d113e20a293bc48124a5225643c88df1129483e314920ea4eb215c46d8810a4e70bc4926527190f2237c45a526f89261274657526d8da2093c8a6526b91a61cf2471c8e311ca214a934c2f10695499e35c86e4a4cb196c3c646ef8f461e9c88246ed8dda196c3775263a2161ea489452618d7e1e32469c8e311ca233a3edc7db11a5497e24084bea4bb10e425f525b886a485a1ffc3ff24b311941a952578206088a92ac249049611c2929c2f1064549460fb83ad03f9493e3ed87ff029d203e436880191c2203a3eec7dd1001493612d84850639492e09c8238921305ac11b485591c22152482c909120a00aa924c37b0969491e1c39242a48b11dc5c6524385e212142385241890e48fe0c58220a47b088c10f8487032d48ee1c183daa47310c40fe5237841206ec11b52358d3613ba919c82324632374416522fa4221112916c11b20ad48ae47784b110e71f7c43948ad8f9222b432c5229837e07f2423c8d5108d210e4728842a44f058c0155225841208e2911c86b2443239440b521f91da207e454881ea43b2394471521b88aa0fda90cc433242f11fc25f5215890a0c7a909c4b52423238c472886aa41f081c08384b98912088a25bc20301b2085c0a7880f11c21ff2110c2070441111625c8445096d48361028633092208b2905c0bb03fd4826206848d096d1be637c846b0c29) (ReplayFast.packedGroup 6 0x18a4a0254158d1a1b9aa09c69709e1504625184c2a6af4b5c98048d58dea2352343c68709c94cde13e935709f5194e92588310ca64cdaa07cae5185e06845d2540d8cfe492aa05c32b04f51f3e3e7811ea813012434884eca29b0cac8a654078d721baaa02c4830441500e2528232a80316ac85653ff8576432a9fec4a904654fee1e5935e81a3034408553f9871205b28abc7490dc9450e1698073018145068a0915722860a948a553f78c52087a3e7c7f90f9d4fd69ac84faa2bb16b42d7915ca7e718fc11a52f780ea4bda9f8c04927df1a449cc45358a6a03529f6ceb31d6a18521ffc4a707fd4fae3228234a7d31f4c41953dfa76619fc01f88b52506139258dc5d10bd62c6a9ddc06506561aa413d53b38cfe1b5a9d7d35726c94eae0339388a28b451498053a38d2e13b29cbc0e900554e2698086b5065645129b1c7b9018d4d1e31f9224a677189c10f514d823e4cec13d5145911620d413d5141a28245341509144a2830aa415d9140900b1b0c148400f900a003a9a1c64524494cde4638722a6231b2428252f78d7614120d7c1df035d4bae3639310a56f0a8c9d5526380be4cda92bc2a725ed48f6103923c896f11f425b524b8d524baa472c67b276523862f693968df31ebc37c46ef8dde498a46fc05b2775237639b93ae91b7017c9b148d589a64d1a458c06d271122be2669342915301b49d148a7847a4ada10ac203042908a61028228845f0814117489f8c52495a129c23d04a5096611e825884a308f41284257847a095a10bc203042d086610182188423080c10842138406084a270c4cb09c1139e26584e684630814118422d840a08b2115c205045509de11f827689f7133427d427b847e09ea13cc23f04f12276255924a89fb133427e489b8a2a4f7a432c8a910c921a645488a68fab21a43ea47eb90d21faa3e9c89f0fa5222644f88888fe7227c3f9489191aa224241cc8d510711ffe46a87fe90af236c42b483791b620da431c8e110c51f4647087d0911f2384447489791ca225a42cc8e510b11fbe46f87ee8f8f23743e346599162196244cc8af0cb117e644d85f8912f225c2fc4865913a17e2431c8990bf1114643284508fa3218c228400f8fa2003a3e7c7cf001d1f1e3e3800e8fa71f4c00747d58faa003a9a6c69526994e0e0339382a6cb01b49b243fd89aa0ff29bec51126f94bce12392f284ab1a1412a530180da4c0291bc2b5246d4b1e26992c6a7cf128c92f52bd89a64af295dc6bd257512e610384b882db082c0b647658f5a1d92148c24705210a3e123828e843b081c10e421f840e087a112c207044909c6122827084df0914137426b848a09aa136c24504d90a36123828c89d7134c27544f189a613c2282c4d50a090e4e12583928b3f13642cf4269848a09a211ac209046908ee104823a8467082411944ed89a613b294ec07d25394ec636293b0a57301f495c528d81024a32953c4d3254d4f96232845f07ed0c9e0d9802a86430c8422b8326a7c71a6c2e353458a2a4d129f0c0cb023d4f7e01f9344a7bb008c08452eb854a4baa1d8c6970761491e2539246902b205422888a910c94f6e1ca8196a7b301cc167936e906b21a441a53b385764eca9ebc3e108e14bae11f832d0e724baa962c63125894a7612383f325394f563e58882a7a7182c2e453d1848e0fb4363828ea6df091c9b75345899619fc9a253cf901e12ba9dfc4cd277d4f360b38614a79708fc19b827a89cb132c272427d847e09f29e4c14501290a5603e824707e60a529e3c695250d4f1635384f8a77b091c9de53c38062079c04b53c1826e00aa9dfc5ad09f54d3e11f934ea503091c1f69280a77b0fac94053bb8d524d8a9dcc67f0d461ce436b53778eb61a6c9bb536f8d8e4dba9dbc6f50e1922e63f588b90dad4ed645c87eaa7671cec36b5387a5da025a466c1f3119916e62dc93868adb15b430a53b189aa01fc2de8504917b237c45e48d78fda047c3fac8dd0fe9231e46b88c6a75f0c14341853d271d4eb6416837e870308fc1c048cd808a030a464c72310c320d443488cc89df134c02784ee9017239443084508fcf202c46487e6a6e31aec9b853ab847e0524195809925ea09da9d4c48507894d8e11f82a326c54e9e34686f50e861c429d2c7eb10d2222c27bc4cd09ed4e8e1e59364a6bf01b49af9364a743091c940539f83da030a95ac24725694e460369390a6bf4d7c41a539d8d1e4e6e3a492daa733134c27753978d6a01b426684130bb24d949ab84faa72b13e49c9c11f0ff222129bac6b90dcd1c9e373867705f21c9c1a7487990f2237c0369374909719040b385c0870309ec1c0882d909620b29bcc4a107ea115425f48078d7a0b4c2969378835f00fc2d1816109ca06bc43b88dd100d155630585be8763134c0278554875b0ec41d68470a7234d6c9ab9306a6c34d8404b5307847e4c1a9c7c6f30e014e361db8194a71719a4335802a87c70f8c2385389899a0f549a1936526af4d5c44445558aae13b22a5c5550a9618529b8c69126e14e1e2d98614a5bf202c46492dea70b1ab439153838d5a13e29c0c1c303f94dfe03084f8a6fb01849ad4293848e0a4a9bdc6bb0a3e4de634886eaa6ef0edc3ba537591064c029b9c23f00be4c1e359930681371bd438840998132000404d53718a3e1b929b7c3ed05254ac60f792b0a6db)) (q (ReplayFast.packedGroup 6 0x1b4461a55a9867e211c47595a0898711fc21a84c2ab4f01e414655a5a7624c441fb55a38e3e568624f86390f69567e368836d23710ea623c824f083a0ea2acec53701a9566e0c5821cab331a6413655978946496a9a9c66726a549b61b6926c90cf1e041c188670f6556561408289087d564e2ee8b1885fb0bf41d1559187d601f494b558f86b654d2ac6c76102c94a863db8231a43e08c241dc11525410c2e405883b0615562e03e828cab1345548de869904d5212640f8848ab0f211c13a8338ab0b1c7c3d8558384fe0d2aac0c0fd24f955fe175835b061d049629b812491330a2482647d38fa62262abec7070e0619daabdc4932ab318d4aac542389261eca468c4a128451cf617885f582620d222a2d26b0e7a17d42a288d0aaf310b425f5577a43a545e3189516aaa7122407d821d0306062404e80b52616554aab6c0f72ad955d61c3957384b60ef2ab8c6bd0dc955be38f87b4aadb03ac0154125824a0352ab5c25b05b955a634b9398aacf18e4a8b55658c4e12e4110804b01de060c015556384e60f62ab0c85d1035557e361828e8fb301e41a747ab8f021ecc3ec87aaaaaf1224aab555d8e5a0d2aaadc28902520d22aacc77f0f65555e313950caaab17745c5555381f60874191831d0312553aaa8c31d2a9f1a64137554d8da20de43a0554b8872028c0fe554983160f02aa3c25b077d55163ed873eaa871204a8f5541a62a0f62a9fc27507b154f61c1878104ea0f6442e88e92a2d54ee31d864eaa731db46ae553780f200aaa9ac71f24d554ce28181c10b89541632f9504aa63211c42f552f876e1c4a935d26b0f6915164478544aa5b18fc2f955138956544aa95c49f0f6654a690f822eaa4f05d410a552588ca0c7aa91c4bf2a43117c18f47d98fb223a2a8fc4a309895476251834eaa37189ca0255198f0e1ecaa8bc4990f021eca448c8910a81545623c861f01c608660be8218aa2704b49a355118872031aa87c273069522464488812aa1b03ec111550b8d2e0c74a84c2f50e19541e02993a2aa0b19b438652178942109c90b550380a209a2a80c19d0ef60fe2a7fc27f069153f6349826aa9f7189c93d54f98c4e088a858c4a1085e130a7d1c7ff10393e868588fa300da01ac7d04fa3a1623f2c0348fa2a163017402f806121614b9e02f85110d6a025c97384faa9ef1a2ca4054f58d2653ce023826ca5ef149c97b54f180b6052404854ef83ca51fc4128098a44f01dc91354ed8d6a09eaa75d48102964bba0b2c165072553a603c9426a9cf00cc0a592ef2985539604b928f0131538e35b869329c31d2c3745387806a07ac9c39348a9bf00c49e192ed26891a1e2d38686a66f16a41e49336900b01e4402433580964da40cc9255272d0cc634080330d52016c3f187e1254a48c4453825711be50bc13e838308f20cc419a880b10760c3aa6ec0310a2e5162a6dc04d04d953661cd8250a9af1d2c99954d5855e1a241d0809129a7209412b549f80a2527a9edc68b27b553463219224a99f1a3c16892daa99b141c372536980964da2a65c69f00aa513aa64c07d07d60a4aa63c0510d3a0eec13754c5809e13aa1a2c14925d10d0e1a28342a9871a04a4054c18d3e015427854bf8942496aa5ec86d096552ee3538513006652e634094aea96f00bc97454b58d021a8c39c946529014f26017805b279152ce0b183b3032d52c616493bca95f22e404a54ad8d3e01549cc5431809e50c2a55c31308e152a628e84eea94f1a4429484eea94b01542b6523580a648d2a51c03525d117e644885f8a94314e495e54518a3e4e622b6c2cd28a115ae2b5856ca69f1abc9a7549f85ae1a4ca4ec3b304dd526e35788daa92b0e74a4a54998d1e1b92a4bc68b09c55236357802f028a5232a4ac68904ad524e29486e8a9230e1c1fc54538b46514aa47c6af04f5523619b809529174bd413d46eb8d261baaa44c6c90521521602d9484a90f141c3755485a7064b9c049527189c649c436b548380ca51e2a40c03906024b4aa3fc03f0736095aa3ec5a909f951ee03483cb04f951e60658147229951de34e826ea8eb0e1c25383f8a8e717ec2e154718d26149c35d86eaa8df06dc0b6546d80e207c4061546b85b2011c0399450a8d31a4c136546789464862a32d2a5116a1b5aa31c6910b8d5186020868b28b20e6ca2fc87f0fae095aa2ec5a30602514aa2dc06d0d6a4d3aa2cc5a309c9515e9ab8822a8ab0ac428a9452a2af1adc8ab54538d164b4c93c84e4a6a34d4427d54518d7a1a4ca27c293052209bc923826ca89b1a7c1374a53957a28bc0d08a52a897120425f944988be0c8aa23c69f04d9511602484eaa7ab0584065803727a9510e03881f101794f5626693d5277d51060238268a87f4a942048256a87b4a9412b543b80ea149c06054398c8a08daa1bc0490a5a030260dc40107f60f2c60d54358316121ca19c629044150c62a784eaa7b701049ed8256a85f1aa4155827aa85b191c3e1542b80be0aac9e154298d6a01b41969144a84f0d1c361929a900b0d1c40254018b5a5002a12c4a907f14efe03593bea84710bc25f542180ce4e0c1979392a83f0e1c1de46f18de21c8aa0ec6c705210d0e1a1847085f30be433b515d8cca1c32855d15d2155506e25284c4a5131a0c065803b060a039c94484e2a68712949a154198d6e1a343a186e6a82f) (ReplayFast.packedGroup 6 0x14f4af98613041618241068e43048e00ac26a8570abe7082c1068209028216142bf95fb0056198c4d484ed2be557ee26989ab2be71cdc79c54939322082c10682091bc6379439b832d065e372c6de8247028200ac2c289aa9e0b3c14af98de2a713252c4d1845908d60c8c309820b08c2180c106855909a600ac123834b1362390c4c88f052c1a378a782c301060a3aea721ce43065e0cac7734e438c261824301860f1bfe27e619692aa9363083410489b09297268c22c846b0646184c10584610c0608341048f051b9e3c24753894b060e1564269802b048e0d2c7678991066e380c4d8c5790281268e22c846b0646184c1058603041a26c47828dcf12163a9c183894b0ab2134c01582471d9e268c14b856304aa3bf441186b500da48c413d820912b615a42bc8e03023623ea4d1c2471d9e19ac331896f053e3c043a5949292973a9c183820b041a268429e8ef909a600ac12386631d9e13b429585291b2a0b8414e896e9217373c782845908d60c8c309820b040e180c1068245255e581c01585591df20a5c26a853d0d0600ec77e89a3129603644858e4313f2138c05c887f1b2a1facafd4e438a16143478082d91b2926c622c846b0646184c10584610c0608344d88e430ad20d24b04960b048a4abcb03802b0ab21354b078dcb1b7a375c6ed80652712142c2868ddf05b2360ab07c3052c1e2642b05c46108b211ac19189b10ad20d2472186130416180c106960d060a582c4c8802b09a61564b07c9a10a7a3b5c1958e08ac1b372c6de8dc906560c0c4c8560b88c211642358323136215a41a48e43060a2644b05960d0af215dc47d83671351583610383051272198c4d0853d01b623ec2bf858509da26a439d8f30ac170c144c8866b0cc61d2c4d4836711f615fc37256099362082c10682972c120c144c883612c0e57fcb05802b0e9626a2b05c74b1355581e105820d2c0d582614b8dcb05320a946e494691bbd581e13682450cc200aab02c49109652686105820d1342268c0155603ac060a641578d90ac073a8c1518d8cabff57fc15882a51d4557fe75b82991dbd390e22c846b064626c4105820d1dc6390c01582451d760a64aff8f350ac63d3435a8de3048a3aec180896f040e24e401c86632c06268427680db0a0e23ec97480b91b51580e6f182451d760c042bc856911f6051c70a55ff9dc6091475d82991bc653dc41192312bfe158c7a655ff8d6a01b4aff4e4388b211ac19189b11dc6378c26984d51e6a3d3401d86b500da390c75d83010d160a649698823246257fea0585691c29390e77184d51e9a1ad42698f35007619841368271052e390c7af82d91b52052c28692e89c870a5c77184d51e9a01b435a84d31e6a142c72195ff111213e2affc06d0d6a08341048833277609ec70a83291ee705640a04e4389a63cd426a8f4d0a161b2c14b8ee300da00ec6d482e502960ecc1da80951c863dcc3f192830d0d26c6309820b0c060834123802b09a6135433085591362378c79a8f4d007657fc75d826d052e0b2c1668da91ebe052c28c96018d4e4ba2affc4d31e6a00ec33086c3040e0c044d1893b01b657f47af874b2bee0a5c15786e90a5e36a2afbc4d31e6a1a2c180803b09aa3d344b882d31b521434afb55fd91fa13547a684d31e6a142c15888a7133a25c441480b90fd236a4afdc061012926c6301861309a615644d895f4abf3519445349b1860626c2afbc06129d557d633084d509a6081cafa8305134624ec29e80db1d5e3cb447e826d05960b346ce8f310a261cec4ce8595135557d610582071bae376c6e4868304da0a5c16482cb059a374c6c18ddf006a1464030873b0d4e1b5c45b87e9012e07640f281931b7d57ae22c846b0646378c6e7820b041a3794af882472bd600ac14b82b10cc209b46e455f19bca378c33d845908d60c8c6e7820b08c208346e5834b065a26441818dc9048a4abc0158dd709aa376c036850b24952646105820d1322263c01555eb8d4619ec399820b041a091c01584d309aa375c6ed850b0dae22cc96b95f12bd657ce1818dc8abe3091c105820d2be20a5c15e8d83008e00ac330826cabe3083410592af1bae1a8c12395ef005613543308ddb04da142c165937f1b0557be106820b255e375c016804700a2360c6df851927be1b5c2d388b71bd21fa434e95ef03ca374c16495e8abdf025ca7880611b7a57b62b28ddaabd713546ed850b0afa2672a65c6c90102532aaf4c3b504d5579e0718216abcb2a4c2ed8a8eabc7136426a85c0abc309241238348abbf071c0e6802aabbb12a432181cf046d576e333865b0ee9576625481bb0465575e32181bd0469575632181bd046d574e25481cb0465574630e95c8ab9f1874ae495cda4fe1922188c36b011a054a186c31108920c32ae5d21d2442127cad0822f0e3204542b853d38c824f4c2b855c988fa036410b409b8e8e026aae3c745069508c624f8230896321b425855c588ae5702addc47506ae56eaae1c431050a0b721a8c6410a0615c21a6c35108be0d32acdc4872b35570609895bf8e5a0d3aadec0b505cd56ee175830eab7316043de4cd98832103c66c53e5a7ca0d2a6b0c6272481354e63a8d610dfa354aadbc4b12b6b48443d955b389460d2a147c6c7051d56c62ce816cab53126c175811b0e3e56a2ad7c4a324b956b602280c0ab57))) (q (q (ReplayFast.packedGroup 6 0x5c00c84670c1e015475b893f1d551aae428829708d61184390834b0c061824309860f0df2242c00b801908ce1aac46184db12960ac41568da51b3224fe35e869126de19dc3b285292679230e3558d830e423a4c39b86f30652367446e88bb118a4e146d446ab88d61184390834f0262242c0238f050c06184c024855908b211ac19184610e420d2c4288e93040e182430786ab1296375c15882ad1e623c549ec92b91e82397c2e185af16b231fc06d8a828d5711ac23087211216011c78286030c2601242ac80450e6e1bcc428834b065200b422c83230c12183c3558dc911ba22ec46287230d5a20849f646ab8e6e0a5c22c846705620ab4355853d1bbe36fc29786bd267a1f5e6f483c50b4e0e8462a46ab8d061bcc1038b550e0222ec46088c3118a21f43eb872309ce096435086ab02fa0a4c71983ed1c992146390890b005a214449f894b06061a149698823118a3aec6d680491e713aee194846b08c21bcc39b87230d5a36a402488211e5936a623584611042368249fc45908d60c8c1948461069e184c30184db0ab224fc6d486f30e6e38546c188dd1176208446293851b4138560238e729b5336b40238ebe927f1a0c016820706064b4c41188271052231445f887d1b5237946d6853d008a2d545fe893f09cd36a637987370e46237435695ec98874a94426494b929601540248d8c929736740238eae90a311ac230872106960d3c194890b005a2144782894b0d0a4b4c4118827118a213c621837f0e6e37942b28f5100c21444a754c4388d61184194814b1bca208437987370e461ab46ed485188d61184390834b069e0ca448584590646184c1058603041a4abc2ac88510296379475d88210de61cdc6ed86ad00c21c8c27c88cb9112232a428c051041a082c9578329005a08246218da90e6e385475d830506fe213442888bd0fd223740488e3703b2076c0f28e5f1e2a3b8e1f593389d77375c28695ec9c2b1cdc106820b255e02543f187e52506213c1bf83051bae36fc6f1c68329b936a66f28f39060a14f45fe826104fe0b246298c5f08123c82621c20d04164abc03095ed188615947a84c438e6e0c141bf884d117a23744e5c5651e59252e01686130c12180c3078f051b923afc0a5873706fe213442888bd0fd2237475780531c4e23244a580909193082c10481d903ca076c7558e5307d60742390c8c90e4239ca4dfc14b005a184c30486030c1e07aca7880911bfa252e030856527d91c864a588c90e420a5cb0182af05620a4435e8da48e43252c6c5872111923a4c782873704aa209c42789ab1296052c782845908d60c8c1068209139626fc6fc49cb950a05742bf85651d12144463c47219296116423583231216232474987371e0a180c30486130c1e1be40168dc91b061a1415792d3104648c44e587211b96017c9a747218de61cdc6e48685005a0abc96992a5116a20a43f48823047a005c00c845908ce36a46ef86bd05a2374c3908dd70996310c45687570cee1a3c36f8de9077e0e7462c4c438d5a376c2b28dbd132b07aca7847219ba6372411e80170032116423380530d2236fc1de867707361d5c4ca8c430e4222b26d4c6a30a361b5a4e5c45908d60c8c106820917e6300c1978dbd137f16140a0494b929637124d1c20d04123dca4a5c6030c26242c024855908b211ac19188c91d261cdc782820d0412252c4d18255104e22fc42788dd13563dcc70449ab865e051c1bf49a3809208341048eaf0a7a312c5fe832f015605046fe494b80921cdc4d18eaf0a7a252a4d1c29700920ac414c89a30a7a3cc449d8ed693471cdc4a5cc4b129632024d0c53d17f924fe0578e4702ee2bca464c8c91d2524ee35e82909193180c309820d04164abc2ac890b008e116423583230de61cdc49d893f1bae360c34188c91b960a4435086bd1bbe0af4af748c98546232249fc737060a24fc29e8c4b19022ff44a5c35f0b0a29fa49fc3050e6e36740a5893f1dae0a4436486bd1e5a3cc428982bd17f6300c2ca8a5e927f0cb41518bf292771cdc0288047041a082c957802d052e098449d8305127e367471b814b12963b5c19686af00be0dfc416827a92970a5c106820b255e0b241668f151e620794351851b11ca4ed4a72493f860a081c29e868311ba312c5aa8c5311820cb443e84e309ce05f47158d89059a146471f493b852e1cdc3798047041a082c9578dd71b061a0c4648dcb059a377c35195ee91930cb4357805f119209ea485c45908d60c8c309820b08c2180c10689a31276091412692af2c0e242c015855909aa252c49f83052bea37946eb8ddb1b9657c41a58737065a377c4e582d90dc6360c28689ba927f135430186130ab211ac10384611bc63dbc79a8f4d13420d2c771832d137e038c49f49a18d5a00ec14b82cb059a36a47af814b0a1a018404a8739276a4eca4a5ce9108b211ac19186030c260834105893b255e1564122802b121609344d184612bea0d2caf994929277268c22c846b0646082c230820d12964e2478289a11c2a0d3c1a58247005624ec75d8de50e6e26acaf58ddf0eaa37c275dc4d30a7a3a1249dcf05040e24ec6f18ebb01b6038447e95fd1ebe0564afb82af1b513856782820b041a08244c894932be63dbc75d832d065e00e47718e15048e050401581430cd257f41488f5f052e57daaf9c9911342) (ReplayFast.packedGroup 6 0x29fc1db9283116a4ee43ce87a30d4e26fa5fac6090c1e3d6476d875b25d526fe0568a83137d29fe01a879d0f4619fc3f187e9250622dc27293b90b9e31fc5fa86a714fe1d147c393c71f052fd63f488b70fc24b5c9d98b550e662fd263fcf7b278e3dda5fac7e9116e4ee43f1928314ff19fc53f4b5580c213ea541c5630aca37949e48e16876f0af401a84db11364d2474083b70296539404a81d91506017c1038eeb271a38aa541c3b70296025403094e503c60764105820d048e2d541648bf51c76015c5414bf5840e08245fa43b7840e36fc6f483b7032a07640f7809700ba370a5aac2070412052ca72809503b2078c0308b5517eb56440ca83b71cd92d5671d93bd1c452a0e26a802a94ff00d49b384e30a7226fc53f85631eed29fe34a93c7276e3dea4e5c6f525f126fe7ac93c71ea9268614f8ea6933f082c1038192932b1534274494b80c2017c02e8efd1d9e4ef472c493f852e0afc15b8ef5293a3a9a485c20b041a19cc82548c38a9a13b2428c50727311f5e03082b30fad213615387d783d6025a3abc20b041a4e2a37cc7510dd91aae37c8254815b02b473e437d87362fd2056c0ad1d2105c602e81db012102b6485845908d60c8c30986030d5605c41be87570092156442680ad016621444a5852f0a4a3cc43eb8f2c90a30c1429e8a7f17fa0d7c1bc8c4b0e5a3202426c60300920114309855906fa0c14426853d18fa168c42885631c7521360248e848faf1a1439d82b10d4e143c426475788b211ac191890b0d5605c41be802d0fae158c6d088c30a7a252c6ce868500a636243ab92a5116a1c846d2873b05621a9c28786d6918705c4355890b08b211ac191837d0fae158c6d08305005a21444a58d9d00a636243ab88270fe222e42b48d869173032c0a380e690a3184c30184db0a12156463847d792161aac0b8845908d60c8c1be86130c06214426d853d0ab21f5a428c5071296367434285290a3a36946d0873b05621a9c426d46504a91f5e48586ab02e21164235832306fa0c142b48d87028e057453f47578d0a0934182825504b20a5cb0182b107421b0c6d2933d1b611c9e744850b1d190df60168d830092011c0228dd71e0a37241be8ddf0e4e1adc297874b29311c9e6df8dc91bae116423387d686fb1a0c39d82b1114e4a9445a85631bb6142c35386d682e33714355890b005a1164235832302960df439381710eae15a4708475780c21cec33d82bd0a261a9ca57417180c213340a58305005a032c42687571e6201540298eb71c7e08f415782551046209c41487c70fe21fa4072817101211d5e0a5850d0ead213639d867b057a144c35388b927911c9e016856302960c147a4873b057a1c9c3f1882f109a0dfc194885100a638ec2b48e0d277653c476d81db03ca1b0c94d8e6307d63c62428c6130c061564796853d0a3229fc640859518e11c9e33d861304161824301860f041a4a0c952825527da4abc796853d0a32138a37cc8290fd253921bec37d055e1a14a4088290fd21aac485802d0ac61be4a7593c900c215a470646f98df2144422c830508d60c8c7aa824d08b2119c28b8f2d00a60f1471d83a10b4a315237cc2af0d0a520441387f10d6e052c182802d0d1e1be4073800729d6141c3a586e48df300b437c852929411c8635b94d68df314f434786850d6e1d2c37282af0a0e148ca7580611e590df6355814b060a242c016845908d60c8c309820b0c0608341be86f9052e1c8495780510d26098416b85590e4e214429e8f151dae38dc0f2805f01221f8491893070f263d02428c20716aa314c428817d18f92146629846108ce38cc3b884090eb60fdc62f47278c06184c2ac8c830a7a3c5479e8e37073e316a390c30508b211ac19187210d6e184c301874b19064ccc2ac47218d6e14f4a6b8eae8df30df4182808508b211ac19186f92c06301237cc3050d56242c22c846b0646184c1058603041a4abc02886930ab21be439095e9180a0a8c76b8e2b1dd614f42d38c7c8e430c147698f150546268237cc30505721c9a1bec3050d56242c22c846b0646184c1058603041a1be415c872106fa4abc34985590e4f2ff49cd853d1e890df635b829106520ae4200814b060a116423389bf1d961f949ce884f077e0df420c8bf48e431be435586b702960c14485802d059a15a46fe80cb0e961c843f187ef01ce14f49998eae8e430ae401689948df31be416682d11d551be635586b70296242c00b801908b211ac1918461100a0a4439086930df219b439347578a7a4a22390ceab26de3b1c3a594cf0f323b0a37cc8050d6e0064105820d255e1a4c97c86f91c0a3c5429e948725111be6233860f26de2a0a355c90b002e006422c846b0646184c30484610c06119c30786f90e420d2c42882970d560abc15e82b9127e1d5c75f8f6311863c8249fc4670c1e37246ef8dd311871a4c35e936f18fd1d5e30186131216182430786f908d61184390834b10a20a5c35582af057a0ae44618559069e00b400b801908b20c8c0a58757127e14f44e5493f860a04c453f47578eae3cc434188dd0a7a143445dc8c110fa138a3abc6ad099a0c1437986bd127e3aac78a86930d06237429e86771176267c3ab88ac927f1af4233860f25724dbc49f869318ff19dc541d5e90ec924fe30484f30c1e17247578e531d8e14f42d88c7e9187)) (q (ReplayFast.packedGroup 6 0x1a34235831d1186162c14b8e7d08c225f42b288211b8a39cc7498df90602051c1978f82905b02b422c846b076e19bc0238dac8cdf082c106866f0cc2198c015466f815a0edc461858b08d6082c22c820d11ee00ac337882d0ea20b647a6482d841a082c47b802b0cde02b441687110ea63a7a416cdc5041a082c47b802b09aa02b41db88c30b160a5c73e861308d61164304846105f60c7416582d511f220b47968ed70d4e01b496588c31dae15a4a3c8e0891f3135476f8f490d6a01b447c856928f2384247cc4d50c2611ac3048461259520b626a846b08c223e41a589a31c8626ec2858edb1c1a3d449dd8739105a26aa47cc4d508d611843a38569069223e42858edb1c1a1aa4a41491f80ca453247cc45908c227fc4dd8365097e27b247bc0ad076e39f42358459040e118412282470ce20c74388809b0ea60d2c4d18e43132224f44de80e31be1230e34b80490a56230a2c5d2cf076e39f4235845908c2162c1228247063a57fc4b788f7060223e44d18569069523e61238dcb08c257846de832b12e523de1038935048a372407180d9130215e447b458b876e162c022802d26da39f470a8dc51d0a38944df882910fa4d122c5d36d076e39f4105820d005623e415d82b1054a162c05e8661123d162e9b68e7d041a082c01588f9057619841db80ad08d6116449b858b063a3a0426387a31d2d24de15282b10576030c48fc7571ce639dc740826f08560a4a47cc66109aa4b3c1db893704de25c447c891f12fe25f63938e84923f164c05b8987123e177c4c24971876e39f42308143018202f42be898906f625f249bc207126e13549b68e7d08d6116418e89711bae3dec285897f130637122c5c66f0cc216542c587109307038c06c89830b1623e29b6ce8d259f0edc056861308d61824230868d0ea214bc37486b70d7a1aec965c34b134615c2957d27909c54a2602396069ee7377c1808eb69baf3dcc6eb504b8e9e1b9a7c3ce73055a3a027bbcf771b893e0e05589909ef7184c30486030c1e376c18093ec95733a8c1958dfc815729dc0558bf294832ae452080e314f929ae51c8a6b01c6297a7bbc3011ce53dce1808eae9edf11ac230820d041205042b7834a92fb496c4be4971841608344b7897100553d3618e87109e4b0a8c9b64f1d8d1a1bd43a1870e9d771a343a192ce9c671af43734db585a250626d6c31d0cb9368631c952a9b1307ac7194d87a80e170a6c1c09525ea4d3a663c15d14c126c615c8f1c876f0edc7468cc71cfa02b4235820b08b21184106868d0ea226c418e82451e4a360c6d68d891e9a3684373825d059a00ac6c8834b065a533463f89bb1d76361a6c4cdad041a082c957846b08c21af435d86b90eae36441a58051065a36246da8da11b3a182430785bf0b4616ac6644f259e4a331c30986091ede1aec2b84f6f9e4a11ac663845913620c7405687510d1a3d3479a4f5f9b963b9c76d8c7f1bfd3d36122820b041a1354291802b04ba1ba2792c45908d626c418e80ad0ea21a3479285070dda09743ab86e49e8b00bc01a8dd69e4b1594106820b08b211ac4d8831d255e02b43a8868d198e39f47428e891b8a00d4030814b1e4a222c3f5809505460ae473b8e811d971af47654f259d26159474486ad26fd26c666380ad1e4a15cc3a8868d08d611844d8957106953d0622c8461097d26c666380ad1e4a15cc3a8868d13623cd435d86e49e6b184c304857095332a645428a7b06b62ad2542c35706ca2a1254cca7715320dc45464cbf989232fc1b88cae9e4b02b4775c7510cb93b4e35692e89d970b443734ebb841a08242bf81409c9b4b2c0734e1fa46609ea663c0ad0e8e331c7268e1e9d57144428b8f2c9cdb00cc0178dc89c9b1a3404d86b70ae61b9270fc3b71d19331e1db8cc71d19363623584611505331e35b80ad0dea1d1c22c846b063a1a6423086e7059a2a0e2b48a7f86921cc21dbc0ad08d6082c22c820d076e331c54192af063a29fa541c5631b1a14642898a829b1b36842858d9c998f0edc2838e7d015a331c6c685190a26387c4ca8dd69c3f386c70f89951e71387e2b282bd132a1ce47578e090602530c62189aa9c3726547964d8d998e0edc2838e7d015a360c6d68d8d0e720c0415894c3104e213c4d58d870aca36842858d9d132b1a5c4ca4cc7876e39f4235820b08c20834957851b1b0636b46ce87390a1636842b28d87069e051c1978cc7052e0a94a448d90998f0834105824509aa00ac1038e1b181e2a645b2825d189e038c2bc8cc69c370834105824509aa00ac10385850aee298451d8a9104ba36e60718a769b63375c53fc69714fd36a67968eaf1b330184a5d4c8180da492a63fc0cb028e50825fac067272926fe15894c2876f39f4056846b0416116410683b7137e360c6ce8697255e0c746c682b1296a36b437a8db90e8a1c3a541c5631e5929fe2a6809a937f39f415e80ad041608343d487a30f3a26fc9578a7f278e37a47928ec329ce52d402f805b1eee3bac70d83ed284d29fe15e8ded1d8e539ca5a806100b63dec7ac856f1c3d26fe79e93c71e810ede73e80ad0f461e744df82bd076d26fe6d893c71b690ede0568e7d0f3a1e8c3d4803514fe0edc43b928324624b5c45a93b9137e4ecc63f8a8317ea01845aa85d9012d2fd65fa8f5498ff017c13d8367012926fe73e80ad0f52) (q (ReplayFast.packedGroup 6 0x3bf47bd88a71d650a1e49f80ad016639b474888df13625804055808505c20a1c03e80ad00b202cc7368e9111be26c404a87e125ae1f8c952801f1e023adc6ef8e111cce53dca758c7f115e3cc43448f631ed623547b349b18a22141c7a485191c3524fe46f893f1e69252e6fe93831d7d23e647c8efd1e023c2435192e8927f237c73680ad016624fc47c8efd2c023c0249fc0851d221d1c05680b3198e4bec056808502ba297c1ad8a7291bf0214055808111be0b84230807b08d60d2402c801101663a442b1851d127e3b7c7518ecf1b96252c76b451d8a3a55a249fc0ab00b224fc7848f631d7e379479c894b8a32539a49fce6d25f602ac02c80ad129620cc3f48095127e0cdc5f989b11bae14647b949b19e02146477c494b8d5e4d3c13d83371c05237e055807b010201640598e910ac626c446f8f091df23b3c7018f011b9e1464a4648df8166252c46f8e171c2237fca068e0891bf24143f087e9246222dc6d688df29363d8a6d6cedf1dce4ee476b49b18a3a195a4a5ce910a0e195c28d85171e6124fe70885191c1124169e48dc48caf153495340b39d220a5c0598df111c236b44d080ab01020a5c0598df11b5a268405588e100f237c430986090ae21bd4059829708ce183c47086c3120a532449f82bd055e3d247088e671d6e133403081490d3226840558ddf0042004401780cb25f209bc13683b3076a0bec71f876503b605849e88329023e1fdc3fc87ef0f9622143f288b90cae267404985391e62141c953493f8166241414b88f91cb23bf4780894b056e1a9c75384f90d32268444580ab015a373c3f58011005e024c49f81db1c5d241648282bf057a3bd2482c9b11e011be67af8ece816702cc14b868d0cca1be43a786ed0f76161c38646f98df2362c05986bd120902ce14b868d0165268602689a09c571a3482547d988d611849e887d926dd3856b018ecf1d4e0a746ca4df99b5a362a6f8c6f91b1536b673982b71d19361e34b84e8997f070c0fc4a7983da02f24d0c699063609b237cc9a11cee01cc37c82971cfa02ac65f8f8693431be474082a11cf91be614b8a790df24dbc4d092cc9887154c96049a18d1a267e35e80b28df31be40f882970c12183c4cf88f10d1a149c6c392f6933f23c453c899f153e0a5c29789a0953f055405549a1934203024cfc297133d29e614b806f00e601d44cfc8f10c12184c54f46f9852e184c30486f9133e01bc039807500e2395472c82a51885267e37c829704160824055804301861d5c65f899f1c9e074c0e883ef14f1267e14b899f2992394c72c82b11ccd32fe18d92889887399c54fd4190ae129e6304860f0a4e16fa37cc6f913ff00444d0c0430155267eaff8f0113423b3a37cc99f02b602ac0508073052e1be4478499f9186067414b86090c1e031405e85070a5e149402c806f00e617044cf8a79153e1a64136831b18863cc471f89ff1e91310e11f86a9054a380c6e78efd27aa38ba54fc60f0c1206742e08a9f188627fc7a4829f1d65310e757829f1e612a7e71f829f1c4d29e63078609033a170476d8ed71c5627fe2d685a303be2ca24f6d2ed2785275653c80e3153d26ee91992d29357013c2a792c0934711ac22c8207041a042c087804d063d267628684f89323056c02180c09313082c1068247010200aa4c3c68b00824bbc969498380a606624b8c639045d24de78283071d4d242e33d82ab0dad241678882a31de123f691184b291f33c042898efc91ef0204a4448f3907e21ba478ce7d1d1a0a9473b48e191c23b3c15e8ede91c30a8c1558f00905b18e4ab3921f0a8d1c9e4df866f98860dfa0c0c32d275a4d3a007c00f0301162e34686e8876f078c2d692e681671d4437340ad815639f46e28147029637e40378d8a815702b473e83b71186162c05585070a5e149433780b3059637147428e8d1d1239dc0a3867f190237e42b48e9281670edc05580ad1186162c05d80b30a0e0a5c73e899f1b8a3a147398e2500765172337c0ad076e230c2c580ab017202cc73e846b04161164106866f0056091418e8f7711f519be1db80ab0a4a02b4461858b017602e428382971cfa11ac22c820711e223cc6e28e890cde0c7439380e311f919be14b82cb05aa39dc4708e80815702b41db88c30b1611ac22c8461015619bc18e825f04ba096c382824505b20b543ab890b0cee135441684bf12fa082c106890513aa27b474080b5082e24a2416c0ad076e230c2c5845908d619bc18e825d0eae097c122890b01561c1433b84d505aa0b643848e7d08c212fc4be89ff06f627b2337c0ab015a0edc461858b1cfa082c230820d0cde091434c804705960b64138802b09aa20b490c897d13da0dbc4ce482d89aa230c105820d105a25f4482482d88d611840ac858f1bf20d2490c897d1cee0cac65f466f815a0edc4618e851cfa0edc05688c30b160a5c0558dc5105a14e42358461007639cc18094f7104e1fc445c866e905b14e4393ce731d0a010434592af29ed19be6fc89a30ad215941a582d30e4d02ae056845908d60edc3378047063a20b404d88c30b160a5c73e84611b8a3a4c055834f06961594169897d11f102ae0238e730602268c6fc8147065e02aa416c0ad076e230c2c5866f008e0a5c73e868d105a1d1c47b88f99d1a371473994b51d2523de056882d0e8e11641db866f008e) (ReplayFast.packedGroup 6 0x48c49a7827b0d6a3d424bbc0110156012c0168095012e079c457493f8ea21bd435b8d8c91f31ad48a248df88d611841a580ab041a08240ab814091ab1bd43a187308663026435d83311d2123263a7934c8ca71a2ca77451d8d1651fa26dc6bb06631a343a882018a461b9204cc0990a363a320d3c245009a00aa04cc0991d19047634b804f0f95026608e80851d22069c26a8099005a00d401980311312136c3294099834e158c08e81a70132135405982011312013c025804d1df23ce439c88d5029215947044201823a069c04c820101663a4426d8ed711be017c77c8e0902920cc404a44db8d2e52a2198cef91c8623e2100ce910aa6035c0598201040e08340088059010201ec08892c10636050c28e8eaf012a3b5c1988e088133069c08e80b31d22081c10684db01322324008805900f6154c2b18c430222050c17d831b012a261c7538ab911f123260d38563013219fc26d81a709aa047405988c91d9e017c49f804b29be38ba49fce910aa602cc1058207041a310c01581110286091417d89871d4d232646f8e431192016c47c89058292025247cc7e10fd248c445b942f1b5923266ff88c900be492a46fc1571edd02660d384d5023a262402580991cfa052446f85651be5237e2b180b30292232435187390b464f7a46dd4531bf922be71781491be5026608e81a709aa2624026804b0cfe02cc45780991c5e4ee42b18e46813302cc04c87e32506226a04cc1e70131232630986090c06183c2b292aa915f004410488b5116e4a0c95287e909ca025404c805d03b222bc7118ee31b1122be45788c891ab08247578e370d023ce435186d7116a22dc95287e9246e02640b88f1503b23b8c72f47f58d0e1fd2457c17904ad1fd675f8ec71d861bd43ad869525f1194e7578e370d32268418d827107660b920d3c11d1d22069c329802d006a00cc3fa88818aae3a123fac207041a044418d94131d5d194e74886530fea050c62147f58ca61fd40598e91040e08342a98c4302ae044470682fb0636016c7598095104a229a3e5c55709e1194e74886f50f96154c32947cb809a004405982fb01ee1f2c95288a71ce51f2e3ba8883278a3a223bac20d0412018402f805b1db638341a381408ca70134025804f0166081c104810f0286194c3f180950132018402f805d03b23cb471d8eb31db6398c33f94ef1dc63c62329c0b31d224a943298e371b523abc399868104ae1c441d086951e79194e952928301663a4433f84e50fea38ec759868704ae3d541ca81790d2a02643ba87110fd21d6c39988b71eb21a949d941a7823a3a440d381430ca63bf40308c43005a1a9c0598e91040e01347538553021e0bec4404653828602cc74882070ca6018435387cb0aa6310c087802d009a0bec75f8881914e4b6427c47cb8d4e02cc74882070e721f2c2a992c1021e00b4027804d05f63abc34095f88f971a9c03080b30f924ee2329c0b31d22081c7a88553188626ac087802d009a3cb417d8eb327724aa445341a7823a02cc10582070412194c12387cb034e1fd47a886a30e7222049dc88b70fd2025404c805900ba076473181d107d63c640f2935d1c7522060598e910416083479684d3009e00ac440805929711fd60599600834f091c0598e910416081c106802d000600d401988af0e722204a1087f500f200ac2698da90636069a440c613040e1824301860f041a4fb44408f2c915f081c1068f3911023afa3fac207041a38244408dfc8f9704740598e91040e083447c802d115d194e08e80b31d22081c10687cb0d52194c77e87f525d222be01a80331df23a9c440c55706360442329c6530f951fd601692e88ca73a4c354805f01660cb439c8653269d1f2e08e80b31d22081c1068ecf1db63b9c39c8d991d460c6c02681a78aa6044208ec0b31d2202ac056805911be047403c80770f9626c43fa81a71b963b6c72a802f0d4e02543f092d7277d069e05980ab023a01e43e58e9111be26c43fa807700b202b435488811e8a00bc0188dcf1bb6370c0d38de51b7e320492b867d1ba64ddc6f448818d5202ac02c80ad016602543f09231285e220419692e91df9220605986a9015a4ba47a847f5815601640568f011bbe3b7c7b1802f1b051f2e2b4811c834f377c6e18dcb1bda144c458411d91be02ac02c80ad01663a4408e81a71e923bf47068ddb01961f2c9e487e124621fd49dd8edb023e0ca41978f511d221a6405580210dea4be43a393528f97141c28c86571e59069e0558059015a02cc0d385130d4e52dc3538513016636f444089048f8f14e4143c67f09c5069e0558059015a02cc7808ddf1c2200bc28880950fc248c40d38e6700fa3b7c35a88da834f3a447808e111bbe02ac2888c7f1ec602b446f8085033a020c36181a706521d1c99641a78a220164059802f012a1f843fa93e0823b237c0558059015a02cc748846b08c2082497d8e6d136202543f187e1254a4b5c45784cd050e0ca41a48289069e01f4140811d1e023adc6ef8e111cce08f4a75830101961f2c3288ba1034e13ea08ec4cd015a02ac02c80b31cda02543f087f525ae4bec35384fb11aa37f46e48e53019604740d381a912ee1f1a46ac0ad0156016405980950fc24b5c35384fb099a1fd43f1823d11aa380c6e78e5901961f2c0d3811c91ab02cc3538e9129ce528c6d848af9e92))))) (q (q (q (ReplayFast.packedGroup 6 0x3bd601181d49de309d48bc4ee784ea3b7e7d590dd1db701cc1464ed786f60dbc6474ed384ca0c82767c31f1d8f0eac2384ec386ea0dec61e4ebf884a443a75dc873096508a608d819f04513ade21084448e4b1c9439486769d67121c1104eaf84b60b9a753c48504ce3a8e178831e9d0b13fc2e24e81893a563a736c2af29d51eae24c87aa9ccf1cacaa94e63807a53521efc50b07bd242e354890a909b017c42647d78a221f5a355c0390d55397e15894e69cb30104a2a4e5580be4ada729c49d2add2a161b18a84933b01844ce4e478146570a0b8c03102e1390e24395489c7f11eca934e3b805e539271bc4852a8d38be28d942a9c4f00f4a6c4e23856252d270dc03f28b12c6e2f38b1a9c2f0194a054e1188fa372a6e2c6391b8936fe24c8dbe91ab01d446a4e0d8082525a704c06d29d9381634e95e89c07145c9b34687807e1a1a6ffc4892a1937f615293ba9beb12949a34df38e6e1ab41978df18de61c8a6f6c79d23ad227e103889e913b082444e423b8c8a08ea46fc69911bd262626a89889bd30154a234de585b253d26efc52d2811376e04093109ba7127c910921d1ba5375e25295d49ba718e46e2822d0ef606742e14dcb8c46579a6e4c623279e579a6e2c49f0f65370e13f904c9b7f18d4a8c4dbd8c6a124c3bf95b51b1936d623a836f095d36c631095c89b5b18e4910921d045a0f3c3d9494b8c46252a11dc4ab027e08ea6d4c6c50b6614126ccc4892ac90a0e14186770f5a0e2c921472b81f6566a141c2830e5649a26c6c425088936260e793fc9b07117c663c453063d310e2058444801f032c01b800e834318dc0d0822c97430d9446c4b558c8a2af6097922495734b0c3d94a9f894e53fa264c4c90c912a560dd84a907e929be232845514a7096c18f4a4786960d3c066953694531214a9283be93632dfc06d8d34935718a411149778fbe08ba4a5c0db042d24fe2ee8d3691f3186c32448df809a0c6c13843df806a19fc35383df012e1f8c3f0928325ae13942e78b5487bf1a9c01a867f0bca17649fa84e487bb0f7c22583dc91b7017ca1748d58a4a2642457d2a527b52206020868b09c9175e3489450866301c40b181ed03a9069e105820d034d080634a934a81671534386409b8cfe145492540198032026c6c540a188720b7204dc09b0142029e0378a9e81433a4405080a700ea230c05940a793fe029a059ce850a123a22050c09b13fe02cc74880a708d61824230860f041201d4050807300e2027c04e83490b823024a0785d6813727fc748809b014f0cc4055409b813627fc0598e910c12183c03a8073014e029403780710b820804230846b069208245308a27148e29bc0d085d791aa396204dce910c12183c44080ab015a01d403885c10136175c77e8e59115e16b455e45d78166220405580ad08c201cc235806f0692175c04d80750c12183c03885c11d22082445788d514d2028c52948d59caa0cac6fa48af918625f22ebc0750c12183c03885c1151e298454a80a30bae28a204dc88101563a4475d8075013522064ff8880868b1a2c1a246518d160104328488186623a4207fc0ff0e191f2e0cf8e4e8df301b447c434580820d12328c6870742517a198c15b18850446020868b25a5026e309860900de15c204cc70902150066748801902220cc404c809b1d5508060a18c430159044674880990d1a1d4408886bb0401044674480190132082c1038651005e00c40888e6d1b7e527c6e9819907761e9c6f441119d22026400c8651006600d434681110f963aba088ce910032194401a8207041a0c6c44081108ca3018400c809901663a44103820d0ca21be404d85531886055c088814305f60c6c04a87e125ae252c4c38e0927063ce23bac2cd13411be63288e9101321a3437a87430aa61c32358c02126051946748809901561dd432886f50e861adc35880791b191ac635b86f50e8611ac2308a7f28320b3497d8573274d194603080b3015a02543f092d7246239f474880990d1a1ac437c86bd25d219443568de529d6252c16686e70e9e3dfa3bace9101323aec03080b3015a02543f092311cfa1a343a886b12ae21be627986f91c8653b2358c061015a02543f09231015601e4749934f1ced0d16271927925a5026e2949568803339f400880ab009a012c027802d013202cc23584610662237c35e801901361ac41a7829105a21dd40308345115e079446a80970fea1f8496b894a91ab3ce47048149290922be00880ab009600b472388af1da50d167908e050d5a0d123fac51d03ca4d0441447759e5a38ec7598e0d1e321a2c0a494ee8d63081c00880ab009e012c1988e910136055c2a9810f05f6013401680b31c4a39cca298e8481370044055804f1d55006619880110156013c7558e910132237c35e8011015623541a383310d1a154c04d80f70eea0bec6da804d0096013c01680b312ee1f8c95280191c6e3abca6c8f1480333a4404c88df0d7a004405588d5068e0cc400c868d0aa6026c07b877505f61c64026804b009e00b405986b10292236c45746b181661ac44c38eb28d6302cc748809525d21f8c32886b125064a949698eaf0fea389a46fc9ab06623a4404c80b3127e0044055804f1dae3b6c286802d1dce237c35683451bfd26ae19880110156013c04c80b31d2209cc02f8eab127e237c72189770fc2) (ReplayFast.packedGroup 6 0x1cb41a6548585720af4151917aa903569c146807d27d551fe8a693ea977f1dfc6d04afd99522efc4168afca8f3062c0fa54658f76031a965c49f0c724b2cad04d298efe34a2a2fc72d0f751a9624f86a4a8bb0e1c1fa409981320c72a2cc23700ee4892a2ac485031e040410e50f9a1ba415c19b90f8a8a7010c05e5447a29a08caa17d4271b360aec6d3542b8bf617fc2b854279b2e3bdc15f8f02a84b1e0c8cb542186ce0d7c61e40d381a64c8419152ef983a4bbc5d494138f023682a07c043017d4e6e9cd8fd0a81b239c6df540b8d721e32a04c06f0182004c0a053fd8a5e1bb29fac59f0c294fb631b849f1b7e06a496553c9a7920acc15390c8a7933ea414d8fa6a7774eec15482a71f654eee87182bf1f514d7632f86e6a4872164406470383761c0c54a4f83a2fa3f4415991489dbf191411b935d24491c0e1fc86c7052201e411943dd89361c0a0a8c1511a9a3e0c21a8433084e2cdc61f808907ba128c76f43dda77605446a68f83086a109c6988b370802490c5f7819f092e1a949d6878104e60f72921d3bb05e205446a68f83086630fc9218379252a3602921c20927760bc40a88d4d1f0610d42198c3f166e02242428143279239fc7d5924300e602f41d593e180860c729e4d3bb05e204fc1a453bb82a235347c184350866109c61f8b3701123b7e66992fb06be3b7a7c1cf8302a2485c6a64f83a7764f245f781511a9a4f9c7c146a585e20d2493481150e321a944b853db822a56fa514c26714513e0e6988c3f19a64bec08d835f08223e0a9eac01503a94f260a88d4d090a4f1e25284bea77b01cc14953bb82a2353490b93bb17de05446a68d31277a1eec3c08da1022a046c66993c189461cb494853bd82a2031c6a653bb82a235342529218a76b006c08553958e32217447487b094a70b9c16f80732639054625681510e0f36041bd92788e071c7c77e86a5a43e5682141c6351ca505465298207090a04e40a882f1166e287451087070d4a096c9ca831f1a621c0c14184ab105a2fba9bbc2f125293a9e25592428e0f1c1c75346a582722cdc61f842106ea054452982070d494a562559294a553040418e46a5a55211048774253833e0f6a0a8c139166e1094669848f06c61ccc17d8395088a21ac437921d0ffe1a9414b825b0f7e46642148d310f021ec40a8808b26ee0b4412941519fc60b3c8bc833702a14dde042808b05c21b8c6b346a599a60d8c09c8b37084a111443787ff10d648842478c3f011236f477e87bf1afa2fbc3528d89022a0542352cb37084a11049bb8fe884a745548dc868104a64a9445a86d70d4a1a8c3d853ad8c72151a9ced3d127394e9e147939da51a0a3403e85c4a7373f1414f900294a74be41bd8d8125f20dd4529939b187e4e5625382f1090a096c214827f063e49a43a182de94a74be41ba848502724e741788b37143a28845ce8d31187e294c23b848d04b6252c18f880d0df61c1c381922100320a0c2559394a73b4be49cdc36319a54e565f78639033e08b29c6cefd17dd08a659b8cd317de08a469852fba5f634c21e2c465078917de2fb87b2a7172ed477e8c4ca52b1cb494a53898f86443a9c2c7812b094a2606b924c86670ccc3d84139827232447bdc36f25f118b60de81f882734a245108a1d09264e1421b842b187e34c41ba8781188621ac90e95591b8a1ecc6be8bef0c5a04e40de823519a604547bd5385a5121efc243818b221e108c2078c3f2aea34c29bfc6411bb54dde6988c3f25f6102c76d917ca5132e7423b8493251232441b784b526df21b4400936d9b6235e29b3c42b197d4a263df8e9f173a11dc9b38cd326da4a24698536d8926103c3c084b310d64874aac8dc51afa4aac5f7536788ee124c1b184b510d621b4910921d10023bf4aac894b17de35f46b881bd26ce1dec3c08d31070e10aca1253678f621c7c2bb8d80a6bb06cc8a6534b8e120c82479c8f32b754d167b1894aa6831b4487a4a53890a35c461f870914a54ca60c683bca6231c2418f530388ee252a97dcc3f04ea334a97cc7bf21fd387e0348e1ea5df303408d8ba8a59f01bc03b81f69d773aec4775257a4ae3192966cdc52597487c11652c19b8a540411652b78bfa182c2ac523f90020dbc91f52af8846111291fc86d096922761258f4482731214255959b247e03bc08085fb0c02227409c802a9077568441d8970a55706f411d52a9a48e1efc78952899d42491a93cc7c121fd495eab38bb49dfb18e477e47dd8fba0542927cdad1d750c9e0dc8326a46f01bc060481da49e20728a6c13b26513dee42c884304ea102c7bd444f84b60b7a199c44f06660f628a2c49b045d412e026931e9f0f04f49e0413984160e249214133827204ca7c1d06b2b4e45b27bfc83f10253deea9f844f06713dde132930c9ee74c84008931e9edf1dbc1df4f6b830e063c0154f678ede0f0a7b1c80f09693d7e91184b49eb31a743b74f55891e12445df4f518dea0c7a7a6c46508ae0efa099c13300553d260c2802a9e8b0e240154f3daa8a21ba3eec7dd10e13cb61a58f2d069d3c861108f2104450be692a82f908e13ce61b1836f18993cd603c936e9e5b01e41494f218096043278cc2230442012c98f4f15901e1112788ccb518520d7c82b8f09985232d468695a71e0309d41af90dc87bb55841ee4efd823608ba767c4851d9d)) (q (ReplayFast.packedGroup 6 0xc266488b9d299a0c2423e820317de4f941cccd3117de127c31c84a30272340c61493db10cd0c2664881391a062fbc66994ed09360bac23e8efd271a2064400883d04220e64184484985fa2fbc4248d4d092232446c0837326de2e721ffc27f07fd212617e8bef173a30fc648950f19a6128c23e93e51a62495c42453e980da4fa4704550f823655d442453db85d24f6a9f2c4a704fe10b4a87881f11da3714ad0877b0e324f92a87c42d093e18e40a6822d022a067454f84651b850d06253834085fb0bf45ce8c911a9a124c1b7936fa6de53ba7aac419096521661c68dc285fb30fc09c84a5299a2e74681820308f656d4698838308121e0424c82fd08722cdc0ba8211101a487442c833310161ec41ec8cd305d21c64a8742fd9a6212643c08d0308123d54681838308f6080c6488b372b7e05d4108880d1022202c42b82fcab6b10b409c8d03173a533425281430c8a17cc59b8175083e56d2adfcd03166e101c87755b5a44a407c841804b26551f5642c880b05d208ec09f819d069209cc1eb417b89321e1c98b8dbe82e705cc0bd87d4961f107c2048b0ea5830c7434c92c0ab230bc4929958f863e0134ac2c69304dd55d6910814ca583011c1374341a4424874960846510750cf61a0844d067955c63498320aadf11ec310817d0429559624684b29077127c41d544d80aa5132ab0c68f0ee1554e93a83a6a91b005400e80bca8430134a3b4c0da84252346065537804a005c085411380a2044aa61c04d00960ef2694c7811a514f56a6f886aa65331b49ea810c9b5b15c427f85989b1b56d42224c6d803600440864bcf84c24ca24b8c4991b5a20320a8c639093e08b20a6c49f12e104e60a682392986353409c8b3717de12440a88c9106de11d46c68401095e21ac91081a11afa4874a9b8429179e05340a18c6d0f7e18e44b8872d1f7a37141168115018a1dec0ce84ff27a536360a69537094e0e1ca618d4d02722cdc5f7815119220dbc9608d8caa6f530c6a68139166e2fbc248815119220dbc23a8d31081a54dc257552ba902011c1de54c3a42e2fbc69884972a5610d459b8639275a1e04a6154db8316536cacd4c6d82a231b2aa4d5490bda17946ac55499656178458e55478d1e1dbc33386e6aa8b12cca9bd223275954ae0a6952988fe4c12a43c65d226531b663692789fa30aa47e84ed785ee03c429a4d4b827e521a636ced718da0dcc6a555278e3204541a655199d761ed2a86c2f72b3954061248247069553ae2ce81d0a987487c3d954bbab42127c31c9528a9030ef4a75826ca7171a6438752ef8f0e1eda92bd21d24ae1c64ad05257892e0814910921d12e20f4408a880b05d20d3a778c1cb038a00aa773c13f0476390e19c807d06910f4624c86391b8a0f441164c29a71634c25f0c78116f51cbe3978c0106e630f2397c36b06f2323a19cc72f069d05360a883391c86053421392f897933ecc7d4829f1f4d08a62ff85371e4105360a883391c86053423f92f8829b054419c8e4325f2054419c8e43086a10cc0a680851dcd0536114814d02a20ce47218435086612940a184c51f561eec2be80c4829b0ce421a8151029a3bc457e80d901ba2b845f0927d1a6220b45a0422982a20ce472180d704524be461481510672390c0a18433094a2f24773cfab179f530c59b4bc9a87201c4a29422982a20ce4721814d179235341148c9097930ce409c8437179d05360a883391c8610d42198afd25de2b84044814d1dce2f22721d4bb0866390a479c8f329dd3bc692b8c4c996b1d6c932876e98530ce40a88435027210dc2158e43196a343461487bf29023bc2a7fc781221953d62ce8614a9df11d425a4d8d90d636323aec3c129d61d72a6dd4eb29b60ef27aad10d1bae1e3a114cf5508ea12d4435922104514b0631c849f258153b6a768c90a583488490e92c0a4af127492b54ed86b2334aa75c3bd0d3a0f02a72c77b0b913ce629b857088a3114477e4e439e72539465a4451903e1142261ce4308ba130aa61c089187d52be16f82e700e64a6a0a6c11b093a530c97787fb011205325f0cd1f105a2f82570cb0f295e2b82a73c11b1b413e8e7d1814ca9cb0d8c1ac8c6ca9bf48746e2430f9efe0c3aa6cc07703a10cce24a921d10b20ccc40554d785d60c229c6c2eb08fa080c3e8881927190ce619c94d70f7e2cdc75f8d4ca9af04e46a6433f893a1c7c19f5493894a4892a09c6c50f194f1e32285f2a6db1b1c3c6433988fe4f1c19c4849901a4db219cccd3093a2124a0984a129ae0d641758bef29263bf41398338a9af0544648541399a634c4424938ba8262fba92bd38b103e23b492b54d5894a496aa67c2b522e5212608d8bee8673212419c54cd992203645ce54c3a4423bf29ddd3bb1f5a437c1559104a97752ec1ac835f180152ee606836b189952d6a50886aa76b203c259454586ce127438f85449e231884a5a4f09a64200449864ec39d8630a41bc8d4a9e03514c02193b4979f34346148cb51e123c44780811b051a2f3ca5cc1b927d552deaaf9178a96b05dc10a54af8236504aa54c06f00e60d22397c72f05260d22a51d21d2acd528690e9385892a4e12a4dcfe322f20a748aa52a9890a09949545497890a09949f054938c72127c1c383f728ba4b363bd819d25994d7635c935d0f1952361af837919a1522607780d4a90f) (q (ReplayFast.packedGroup 6 0x2a025fdcbfb0bc22ffa5ecc61b0c3235b2317c6330c5e2f642f08be4962717745894bed8c1615c2568c421081a2992566c7550ddd29de2ee8b2894b3296453b836914c12aae1b7836306ea2fca54bc475150d1f763ee844494e3006c77a4a5986ae0d7452f4a3386be0d5453d483ba43a488417884a71075212609795d6908b007400881988e5f04bcaec44059c22203ca77433d892648acaac430b89522d520d8c0e30dfa21220d1c1a30e5e120c0d88d011826547c64e8aa11466336a0d8c72f0906068c0d6830b15a221149d6954315560e0c538840509322a5c38f836104ea06c45668641067a4c5452c433d894a0cf2568c4a125161cba185c72f0906068c0d68ad104a656045f6951f040a127c6688ec31a5e0e0c18593ad81f60874945845f063a4c9619180512a9d0c2e61e95fd191e11e41aa82eb2be20c2a761c48315411cbe0d1872f1d8634046098cdb264a315caa18a3319394c967618d010346304c3978cdb06da1e04acf935d23853b0e6c0872f03464c9442295431a62334c519c3610e3e3b0a422d3251b0221140d18a32a62b18e498a4a3394663242992c1a3187d4c56202953c8e5f340c3978401018d2af621780c69467093c1b68a32954312842624a33ab1215e4af8472fabf61cba422c1ad15a51ede96d86b72649101e3b695ea8347031c200842d0872068c1298439080e2fbcab388ed103e4eb459b4407885a34c2129c645094a2af20d1c1ad15422b445558a3309320e0c3c081a3159a19042038a591b8a4c5412944078f02126425282370472067454b83db262a4e1219dc71f0c7208141c1849906b6101c17588e7103221143db822d07aa0ceab09c27f0be958461c18406ac1f1c5ca81821c87c311c41f083488613125c1844e2f91b64bd4717560d8d3a1dc25a0cb411a051fd601a87f4ac17025c41292d2804f57a40138676ac13008ca6c560782020fc60c4821c82d30fc40b45603a03a3eac0a290568d6307c411b4023804600740a040278d62009c0a0560185be0b7405d86e482d305a4affc761072557de20491d8aa6304f41a641b189321e1c0d893152a7d086623d8621043152de1468edb00fa07d2761d1bf04ea52da606c629031257da42cc1b510b10f5e9158dbe867b08dc912819d022a0f5ca98833c95b3101424e953c8e5f065456c9090835b1cbc0d68ec321fd1cbe39781ad21fe550c6064efd88f63682614c4a528712e5624e8efc95b32e546148ad8972b05d45ca55fd987a093c647472f835a1cbc87f55fb885e443aafcc24f21951c1e19b9178835b0a5c0d684ad0e0d57de081821e8bef073c11d4333a43a17dc19954b98a06020a96ecfd90a1e3f5a5e1cc6d281d2bf68a694b900552b8636292dc835b06b46a6481b8e2644f2184c81b10ba094a0d6c1ad0906547c18481ac880f0bac23c87d0861304e424184c12836031c21c8afd15c2101c1848bef1dfa206c42e8d310f02094a203cbc3105a336a129c383080e094aa57c69d295d57d623c8da09b5b19046d655f3880e0e9a966c4a704fe127c31c8dc3259a0fdaa0dc483283557c66b88c910dfa36023b1c25d0ec557be0be908cabdb1a6438655eb88f6554cab755e9804a007c0a055e7880e0f6aaf0c71321f5372e93a8e3e96831db46bc4763820a0c721ccc7630b3a0e4a17ec4032ac906b661f82fd035a0e645a0813917de56d46e58d02abb74844ab34dcb827234345f7849f1a9a11cc259886b243a37143c08d309a1b34346e58ce69a1b10642048d0caa8b127caa255b584fe129c352554187060e92a8cc27f094e49a29cac4932a312f8629280be96f712ac09f95e096e343fc83281491f792d0611c81ac961f008c00a810a8fab008c0854399835a0bf409c84a30faa0e645b88b4127ca127c3528b7b17c209cc1c184092a8237121ccc4812a3e2c3c1cc4f7fa442487441d43998f76080c09c8d0308f60e623eac2fd090206b409c95af0faa2dc456c841f161e2dec5f08383093208ec09f819d26364e541ed4b0f89023dfa3eac1ad0faa0bf2471c8e307451f5609c8d032bb6080c24095af094611ecaf3880d2b6a2c3c698849907061f52af3c47b129635c2aedc5772b871eecaa155b585e204fc54f557986ce053a9a5c4731ea94bbe2509578836318d497741ad835a334c0d881391a0506c65ce849d17de3bf440c88012ade35e20d6d34b0f7e56d2004c1b1001206b2adfc363268b11dc9a255b5a696334c6a6836321fd2e560bc8b94aaeb091412382dea6974d2c61f555382fa554a9a5c1391a064d2c5ce550f8086042a9f4c65b0e614d2ea8782fd09024974101847b2aea1eec6698b0f1a622cdc1c1817527d24d2a92ec4a524b9068e0d1817aaaeb0bf425284812af1558e1c683f8aa1f0bf4a76c4a5299b120426253e98f020cca9a5c80d10a6252c10883a31ae2035c126934aa7bb04549edd57510d53d562498f54a71b21ac90e95589b431e046d0536f899a4fa29b4d221243a0534ad081150e320d4a6d0c49908120e0c10286391b8a368443388e9022a0ba442e95630691495e08a8da09eff128cabc44c1894210b426047698ed21dac32c4f7b8d7619da6e5c40f19b532a602593dd26d130a60ba817d16552126abf8f7f1b951d6e3ad95db0f19126e0ba819521010c2624e849919510bf661f82fd10920c246488f7b1a99) (ReplayFast.packedGroup 6 0x2162765c68f1d953ce609b950c98e311ac00c86fb08b20c8a523d501148d306e31c95ca90cf12644334bf9833a306a0d7c4cb035d2c6e03f95a4875711dc1d54a298d1e28a2572c47d042d296622983f88fcf0994af2462f8bba2cfa1d5d3b5042d08a60c287e68047161401140d182364512011c74d01a20eac44e81ff031658540fe819d0452121425f846308c2507401186470aee15f43a9862b0c5e512c32085611e7229621d5c0d1045222743aa8eaf2a52485c2be8ae516364e9c9dd40d18e9a008c5fc857d075650745f68577113a109c21a8a2f16362bbc32085c10ae24ce40684bf98e9a1d54011857d18e210d421b842b27420d345fc90f51f5627ec87c952498e315f43aa822900462274213843309764e845178ae515de4b5447883b5062631c21d5c0230452081c32387bf084e10cc25d843507561d343aa857d263629dc572939d25a9586632085c0845308a4b0c81ff031615dc087857d00462bbc55d4bed8c0a2fb2b01c07f0a092f9600d8011021118be5f2862f093e205e40b8648a0171b2433b4f8b8c665732577d6031f163e3c0a5900a84531d34114467398da088a114d41d15be18cc2bb857d145e08a4b0b810f0c9222844519221100205345778f8b203908a6b0c857d0eaa008c53b86410aee191c24382290ae21efca949217251a0b94339562d94ce1094513529da53a16fab0cc74d283a008cb0c8577113a10d45ec8adf14ee18cc32086490ae222843058dd2ac33008c2be8755113a10d42138433274219ce1a686732c31589623b8542aa4b146c60454db8cb61412605cc0b11d92ae655c8648a95718c4a11547988ba114c1df45558aaa15c2a17c631092611d42a154278c62124c2a1541d8c8a008c3239225094a1efa7bbc24528393c26242831f1eee0c8a5a3c4932589159e2b39426951f01e45a34a5982160994a9294c2945f179c2f58a2e93f73eac87a82ab21b919ce572962d0bce29641aa8a8e8acf50bc15c82bd1e3d008e2bb889d004615f45ec85670ea61d542b2855f0ce658c4242843527ce512c0698f0900ee51e2339d217027e04d4252925b243208dcad389fb16362b9433995df04ca4b52339c4d90ce619a43c685be875712141d583b31d66087430094aaa9033dac1104381865a0e02a37c78d0b91517623b8216a83b092418f5297900221b48b9c49309653f2630d861919851c5634c871498e30ebc7478bfb8f463a625c4c7a321e92d4e37d80188fcf1674a3746678fce06aa25bc47509260d5c25a4023804612dc21b86470f7e11fc3aa82e505ce01e413195af242e4a6c333876f0ddd2bbe57780db2ba2179c6384aef95de03742f38b5295df179c5c444b78aee008c2be81150eaa227423f843524b6485c5ec845d0946569ca6d84b71f922bba5a3d5a7283a5242577cbfb14da0d6460844b7a2e62fec57784b714d92bbe2f38b4694db1774536475d83865172011caef0afa15dc3aa802305ca01e41738261263e02ac2af85650ace191c3df847f252e18ac90c845d094a128cb12875ca52f191c3df847f05ce098498f82e500f2485c90c8223043a12942fe92972c65008e2b285670aee2bbc2be86470f7e11fc90b84bf08ba12942518f730026008cb0494810326088c2fe96338b822c6ab15d2a709d24b1c34d83c2a90b18c43244aef8c8e521457754eb8c621322577c57d113a109cb1586410aee1d542b2855f17b253acb0c8ae515760d7c1b58aef027e58c656f962f8c661924ae588a0a9d7190403c8f35273a16fc2e2813f29d558b61af836b15dd0e063578380ac5715f458d56298c32351ab13d22329dd58960118192a90b10cc3df4be58ba217745f24dc988fa0da46e44fe592de0dbc4bd4fcd890e063c027821c9f9352147e682a505763f227e6d4851f9a0a847f256238c3a1864521489d8c8e1efa1e0c487113a0f041df82451ed55886acf9604852b0a542df55fd848a57f259dc0db167508ae31987df0455587e4db835913315876b0e88ff06ae23eab0ec36f06c6263a07cc0f90055586e33186710e2953ce34c94f2a8df0e24a375619a1ea3eac86e82ab15c9585e30e861b1721050630d8ac48027004c0088140ac2b187430c8b9893f7179c2ee89faaaab179caaa4f4980963d22afec24705b957ee4008e10a55f0d7495755eb808a3d2406155e5831a015a7c5c149028e3e2a5fcc93f17f257942ee835d14d9567e23b847516b529de2f58a76ab1301d402380c0902f205c1164b3d81ba036459e4a778ba229da763c047246d0ebe1d78ec6aa9f07dc1d981fcaa7f06340c2914c95cb17ac2f38ae4a2e754fc8b69173057e3f1aa9fd53f1fb20aa47e9553f85560a9c8c8553d8ba217746a143c58d261a3c9898321063e012c1e253ad837a170298ac29b219548ae23a89ac94b3179c53e4a3394b228ca873c61b1a813d16243820724aa3d14238444f886e113a609c32f0656439a605c8690c912fe61b183750bba302a55dc5dd0bce2aea555c5dd159528ce5558a3318262fe2555cc47180e0dac5464a599556296277ac6670cb61dba761c2451a5f092c6804adf8bd6177456f49ab8bba2fa207ec0fd1355340633a86631edd2b9e2ee8ae699a318cc248897694af177452b4c49891a0f62589c5eb16252bbe62485e915dd24fe2f3893e892b1254a9f4c1386aa0d645334bff8bba)))) (q (q (ReplayFast.packedGroup 6 0x278c7ae48b1848a1a4c7bd93371d0622c43d787ad2cce19dc4948f2f006a246c28386e50eaa3d7248dcedd1dfe067414b87ad13be1dec3c5878d039e070c1e481eb1caa246c118cdc50c7208c24efcedd1eb64dcc426c8330fd22132494c46308d23d1c01a850d12520fdc72d846908c60fdc14b939124c61b8c3c089dea4c759647794e718efe4eba72dc2971e1e3bbc35a8e710dc6396ca148f7c9ce31b944ef841324c63e2419687491ef924a67a3850d052e1eb422d84630f161e342d481c307924ebc0f589290dc639c477953afa75e4bfa7a3cf4726bf1d54b2c5337acba3a0c13182451b4e1a4c7bd8da326be599c99b535f9b261ad40368d97052e11b423184690d721adc1fb8db7069636bc98383cd065a20cc716888928f94cde7bd8da31b264d7c6db940b0d6a01b414b87ad0f164cdc3c6535f9b46364c14b83cd26be141c372965f8eaa36ea7bdc7af0f5a13547bd565d84c61b2c172565b8f5e184423786070c023d0c79784d515c1591e34f8f2b8f5a1dba791c7a51b653b5635f8dae9cd71e5c77a8f269cbb59647954e5b8f5e1cc419486f89caf14f427149fd8a0e52b2458c46908c60fd413182970c0e1834172879511621a8436d86b70d7617244fe96591f1127f67d0846308d20fd44fe8e5708da118c1a58eff1dba3d4c1e6832d1c59395e23684630696396c72b8ee9079e16c4716871f1a55396e98383cd10662224b238e6b1c5a0cb472d4e2d8efe329a4fec46d08c60d2c23483f51dee3b5472e8f1b1e460f542d88e2c93c73d1c2868dba91630914234846307ea098c17286930f2a1ebc3d696670cee0b94303860d09aa1724234846307ea22c44fe965b13c636dc7ad850d1e85278e4f183cd07aa3972b2dcd931dba143476c48b189aa11a423183f5052e141c37188b12cb23bcc303860d09aa17247c483cd13c71dfc4f1565988b6118c738c4bf0f7922c676a8e5d1e3622c479449fd8c0e183426a85c908d2118c1fa89df13fa1e1c7948eef079639c2a05d40b1b3e1444797540b8a12145c6d147958f5a502a131c7ad08c611a416582d504c60fd43ca941308d2118c1fa86070c1a39a62e0878e9c5b0cb465345c78d3e171a3cad66d0f2938862368463069611a41fb8f431db23c5c77d8f3b079a1ce41968caa84c73884131850705aa4ec4b2d87949c43098c3ca8e1d8a0e52b46fbc50f0a2a3cba3cac2d91d1d098e16c82631bee1e547a54df784c60b64b3482cb26ae3b823cac26305b20a5cb34923105aa3c7c1658ee11e061e5473487ad0aca384c19580651c2e09dc98386a1079259bc7b6479580d222a41e5934f1e9609dcb328f6484c759a496b923105aa0b2c14b846308d259ac13183f51c3a1aa46fe879500d251ec9a78e071e464efc2b78f1a8f2b1eb4303860d1cba37dc7108e710aca39942e0806d0f2a4d3c35f8e6a9c430f349c882791cca0cb42b78e6a9c3b0b2c73c4263852e0b2c16a966b2cb222d49418e1d0d421aa4131965e9c3b0b54b34966b246238747168dfd2cba3882b37c5bd0f29597696b829724624d3c13e83c90f521eb479186bf0f2a16a42de84fb1e35388614b966924624d3c16a8e211c0e3c8c2b793571e35388614b966924624d3c96b93071c423df42b793011eb538b670e82cb2cd24b5c71684f91db938b616582d51daa59bcb2e42638596135402387af0f5a0914b3386771db21a741318eed0d0e38b40f69322acdf14949d84e1d852e0b2c16a96692cd6596445a928324621ebc30887ad08de181c3008245000259b4b3784d50d8a16f457096670f2a1a741e48e1d1db24d247764e1d9bfa09e419696711c164d2470e56718ad23a52b37c2cb1d1601b473c566d85aa596ab35c7a91ded59a616a82d92cd23c0c77b87a51e1a1a743cf92871e1d59a645982d505960b6414b96591d1d599e3d787ad048a134c34f8676accb0cac2b78e12acb31ebc308846f0c0e1804122965909aa598434f8ae12cb559863d7846d08c6598476a8f170d524ee49d98f230e661b044108730acc313543d786110f5a11bc3038601048a598457086770d8259943cf8f42accb4ee43cf8f7cacc73dc49dc8f36acc31a6434e96610d521e94776566191ca1e947ba5659acb21ea478d8ed50ad24eac703565f8d4e1aa476e565d8f3e3bbab2dc7a90f3a3ca2b2cd6590f523c6ab2cd6590f523c8ab2cd4290f523b52b2bc67f0cfa3cfab2ac6b50532385c9198110aca701cc16780c0aca30c0c969564f80e6011c16580c0ac9b2b5437e8ac4ac97120c10e56498d6e1b0c170564780d616c427e50c997920adc15590c8ac8b1c7c9625643892218cc2a15565881e5592b20c63f094a08dab1fc0350d06139212cc03d0d120962b05c303055e582aa10c3b528414e7e0388045273d58f6233846107e958ee70b88b90fe220c27c1cf83054e0a6c7e2563980be0a8c04a52ff8d6a4bfa45dc53d007622ec46e48cb919637cab1bc041292958d635688acac674b5c27e563180820962605cc0b2845572e7ea85091fad4b0e319864925863712596c8452b592c7e5968b350bb62c7aad2d2370ae12ae63188ab8aa4b01cc148550d8c4e08929b5d36b04594f6e9ed8444aa030dc4a77541d886a51929ddc48111a1451624f955884d709a413580110cb60a4a261c43509850f7e03083de8faf00cc3eb48598862) (ReplayFast.packedGroup 6 0x22cc91888df04c211b4231890d904223da46fc26108da116c231834b11be1d4c1918ee511aa0cb446d8daa91bf003c1308ef3065a236c60485251b751c563d7871491131ebcaf645c78076395a1fec8df0b8e246c2e3898507fa13cc007826107be22244fe8c2d0a62011c48687a30d4e392c44d93df10ee1ccc96b8f850f764efc2c994431cdd27f62d085a31b66243472548899112171a4c2c3fd1bb23ccc27989fd0a62003c46f8f692a721e9c2d0879919d63c7c7b683b3130937664fe84f30f5a181c30687a30f3a237c6d98f8105564bac77649fd91be0ff47478047001e098423684630d4e595c3d18f3f1bd24efc73788891bb227f47764de9801e220c9418e1b1c9624343d48f26921b098427083b3121a1a6413395029bb301cca2183eb02b20ce476d4331879216a41984dd580c200c40f2809693fb0a9478649c38f5a1b1c1f6878c930b3ccc720868710ee4b5c4c286c726023b824c2c7ad0f161e342d483ed25fe3b8243cc8790d0d243602383b303e652340cb46d9917637822e3c3fd1d1d1386028949c87fb0ff42bf86d90f32171c36c877b0d263cac3d0937d11064a0c0078f3f1e4e1384a4f85a31c95138601a963f09c2366c29c84688db3171c34984f3001e09841228f2b130a00d436c890d1e1e44c47c089a10ea2380c6f78e3310fe052c77787eb2c7124363d7846d0f5a181c231860d0d721e343c592eb0cee1b9caf187510e961d541f78f75069624324c2c4f30f5a181c3068efb1e861ae497589851db11b6630686931e56171c279800f04c21ebc23687ad0c0e118c12286d90d721e343c592eb0cee1b9caf1874b0eaa0fbc1a5890d1dda3c344c2c2a30db924362d0890d130a270c3d3835f23311b6637d83fd0d263cac2e382611e1e3e042d08dd50d6e1b6439b89fc9bab1b9c3aa8f888db31b6435e8c3705463bba6cdcf750f3244c24fec00f04c23cec7b88f7d006a1a0c9be888325064d2470d8f79298e3922375ce45298e3dd21fec5c713fa098437682610d26008400787af08da1eb423182450eaa0ff44bf86771e261af41a586eb1de50ff63aa83fd0d7a3bcc1518f1293fb098434980211d291bae1968c088b8f1a4c2e384690ea215cc13086ec8b8f171c34984f304c21844303852f1bca00841338ec70ae1099e236845b04cd171e34982612cbe171c6d986e70d721e646db45c78d263caa234c7af0ea21c321fec2610dd5003e28394ad001e0ff4a0540218d6e5382007c3fd04c2011c0079585289a00846fb8f4a84cf056c191402184c2003ca2685091d0d003e1fe850704c211b422d8267018a056c745800f0a163a1c6f488c30645003e1fe800f00de008430387af0c221eb412284691d1d099e007806f0c0e00841fe87af0c221eb412282670b8e3d2c234c69308d219da133c50f04cd171e1fe8e1c84cf003c037860707fa18441338e8f08d31adc2b8426788c611b4007806f00e60d2404e802104c21ebc3d682450cee1a4c1338f0324b628ca007c04707fa141c130846d08b6003c26986610cd209b44c883231bee057c7a585091e65057e3a886e8801f141c1308047018211b4308800f1322056406a400f84c2011c28380c303b203041fe846d08b6118c234860d048a00ac0af899102b2384c1ca95eb02da07c40da952b06720c8ca5b88c30b8e3b746ee8e0f1e5e38f411f80650996003a2e3c5091bb2382c76c8efb1c723c5c01b80cb047e0cac150936e87fb141c6cd89fd1baa171c130804700ea030cac484d508da184423184690c1a091446a856302b20d3c06a88f70056384caf5822902da0ff40f885790b0a4a9c7104e1384c211b422d826904de1a6419145c78d3a171c79949fd8a361a746cd89fd1e651e7e3cf87971e2e277c79f4e078f2e3de26eacd9b13fa367a6cdc51511c9345626a826108da184422d824511aa030c06a8323005608a413448e58d3a3a3a36dc23f072a030c0ec84cb08da18440ac815b1c26378406a8065005657ac0af8e41001f168c007469d848a1a4c7bd426184c21b6c16482cd048a1f2434e8e8f11133a643d28e8284c3098474547c98f5e1eb426a900a84c71ebc9c5870d063614e46c2803b050d098613082630db60b346d382c91b361eb43e487a50ede36ca3e4c6db059a098c1308da70592366c34e8f2284c3098436d82cd1d1d13e69d2809684c31b6c13096670d8e13e43d2879f2c8e3e0227cc6db04c2599c36382c91cd63ca2130c5130d4e018436d82c9052e1f2427c8ef71e2e3c9c444826104b6239468a93b291cb00d445a88b725061fa414380950a72050c0a581491baa4c7c70344f9852e0f7c27c48df8f5a3d62444c7ad2c1913e63e48f3f09f207640f281e11c724a4c73044f98f923cfc77d85130d4e018414b84f9111622243f588b7012e38ec47280311bb23cdc71c83bb11bd1f2636d82c90f921e9478b47c9852e1b6c16485130d4e01843e486a727661e9468ac7331cb9336602894b293c71eb4a09491b8f463cfa458cf570f2e3d6a36dc6db0f5a246c74c87a31161277e3d6891b876a5832458c6db05ae3a3a0c0c73703011b763d6878b0f1a16a41e493ae8db7597474782630c0e118c234860d048a1a4c7bd88b10db61ae436e83f7123616fcb2c89df1a2a1dfc7c449df8f023e22494ccd91a0e1024670491b848a1a4c7bd94ad2cb2)) (q (ReplayFast.packedGroup 6 0x46fa702c4a324d138068759137066e418a609cc1321f137de07d831c9be311f47884def884e52426f4d39b053a0adc8c14dd1a282374415682b1053245ea6e8cdd10536533a6f3d02121a20c1c8904451840a127c2284de59efe4a7a6f0c131069937760f885c49bb3120c46848bb8d0622ea61ec46d187937468b6829f2321288621283aa89a7134c5104dcd885e4f9a6e0d521299936ee24c92c49b6719fc02082b124e1369e08a94ba89b304b426c4d9f892254023cbd13f225a1e5c89e4d8588722b8268ac0191a2a39f26b2c48f0969345639d8e8c987b000418f41b188fa06c25fdc00108da116c18f4ae1890612fa53cc49108ee4922539c61d08ee590a507d5fb1145280e000944e93fb4a5c10a49df8866031a4bfc49312fd263615190fc930b14347d9497f88e64e347aa491b8f8606b2486d151228e0a8c7e148e5886a031a46fc643275922c65378e36901f203c10a4891870e109c25083f4911306743bd85c490f7164c37248218dfa4092269c4d30af6280a40bc63b0b811fc625294d08cc31204a9144d788be12fa26ac4a325c5134e410850f102e1fc426a84d30cc225f479984d70bce1784507482189a6205c26a9110902f142428a84d50cc2447a3f8c4d509a64494284911c8f93189c32747c78d0a59423cfc30302211d6618196548e2b17ec11046eb8c66125c40b4669a7f6443226cc4ab2449135e26b84d90c96193430a46618a0e19a433084d50e2a1bac89247158a12141c334866109a64474375c7550dc91b6e215875c8db3090412187d08d83036c44845a788fe1312273c5a709cd1a76342960a87cf0f9c9eb45c780e623322b3c1450121078602e81e089cb1a0436b41e180660784159809688d3120ca8f43fd8d06171a1d9c3b3214a16bc89143b38b5a16ac853434f869e42142d0908c869f16942d19118847f1a1411f426784ce43d415a90ee84cf0ac4156910484c71bd49f4870c84c3098461e86cf1861098636886d51ac908fe18182ad25a5060602a80011312532a000c00100aa1a7c95641139ea616ac7be403b9dfe16ac787400f8c8e1eea003c05f05460602000c3fd001e098400386fb000200ec0898f4b1e66369c3418e7f11aa1b64131411384c21a4c34e8da30a5e3794010826702263d4a01dc001000e0ff4007826100763cbc7a584cb0d061a4c1a7949f13be38f47ab868710ee08fc7ae87550dcd08fe35086b70d721af47a98f5b1dba1bcc3ac823f11590d3e1fe8f1b069e1ae43d08f5a869f0ff478d869304c21ebc3d682450cee26341fe82b91dfd00ee4728001800200ea136c07114f100ee01d82638ac63a52000c0011cfd044e023871904c2184430395a48003001c37d82610076000402380750a4a56240ac82671a2a536c136400180761a8c00387350cf6003c130846d08c600046cf82bd0dae22cc9188113121a3b62089c32d11b5000601d80070cf6003c13088bb0226098c6c294211b66000494188b5277211bc3cb89c31b6d0006007826126921e5c0008db724964a046c94263801e19ec45d86fb04c20af49dc88b52506098ca108bfa84c7003c130846d08b60c8c7028deb0d0e37041d995028227001c007867b117600ec36582610ace4ee445988c50226098c194832d11ee3732131c6a3000e1cd46f84113801e1b2c2b393b91166231401d86a3000e1cd4379826102261c8c194832d11ee364a089c261001e001c39a93b9006a1c6401d88b70fd2098c1a781491166231435186f308da118c391856510420cb4089434f94e615f4534426388da118c0a181572c7202541a7805b022723dc700403b87fa3a2a003c3fd04c2098c7978f4f1342377477f803b08d23d2c0038da302260aec1528f1b1dba4f6426388b0822709844d08ddd007611a47a58eff02263d4c00793b9116a4a0c143853911121d4c7ae411384c2001c6d194f305f626846ee803b08d23d2c77f800f0e8e222429c828710f61fc445c8e0f02b23b1c2c387bb1eb9001e13089a11bba00ec2348f4b1dfe1a6400787ad057a052c00393b91ea61d1c44481130a723b7414392ed2c71044e4e5857312fd001e33f82611342377401d800f116a22dc94187ef0fd21e7c2728e3b012a0bec0ec800700ba0394732820f02ee044c71e44699dfe09844d08ddd0d32003c3d784690ea214e49c582fb0d82368c36d8edd0ae64aea36dc14b0546017cb1c87e30fc21fbc91888b9269e383c2b48f528d8309849fe4263801e09843d787ad048a135434e82631e663d844d086991bc21f2433b8f0300763b8435086c11eca0cb42718da7008e01d429295890db609ba271c2a30296017ca45963884c7158c130846d08c6098c4868e7f08df0a9473c426388de098c271800f04c21ebc3758f7113424e2ca7987151bce36bc2c4858f029629a2375c00f277222d494186eb0f3f003c13095990e2a00b43e3446f87fa091479b86990f3e596a131c4d5001e1ebc308846f0c0e1804122826309c6598c9dc86990f922b84b308f7d13be381a271c4d50f5e184423786070c020914783869915c21e747874263801e098445a928304c63c1c4d08dd100760a1c29c88890ea63c4a131c8b3246209141318f710d321f247748dfd0aca3862131c8b5250619fc00782610e72237c61985250dd61a6444482630a7200d427146eb84c2226c3d186ea91bf) (q (ReplayFast.packedGroup 6 0x28427acc247049618a49fb822303da114c1fa4f5581ae566c33186750eee091486b830121f53d1e7a38f549eaf128424192549e970dac7a54f5582860f247a9836b1e9e3d227a9c14307923d247a58f4f848e437412290cb048e4b5414b8017003e0a747d59443018202f4a1d94372142141c0f990f321e201a42d690810d1606ba7a5c24704920dd41af83791332263c4d484a32ab93d261238245219a437c14c90ee9e8f0a5c0a18247002e007c12293c9018214bc96a4f45848e091498a90dc9e8725bc06c89349e770e0caf34f37815e097416e4f338f421e648e84f2bac9a2a1a49bc0190df624da794d3a11c093c9e09c8abe8037006c008810a835306a42048783092e48ea47ec8fd045922661c388989e4744343ce91049e3f123c1ab840481a312441b18f5f01a13c6e19795a09e2f1c649624f15825e4faa789c4ab025a08ca788c61b2c853c2e2558ef09e0f1ef43274eff89ba447246cc35711b13bde241862729f23bdc1104efb8b3a071c2e14ef7ac823af46fa4e8f8c66034273ac47701b248fc5724c3d89fe58625fac2f10692494c5fa831c93fb11dc4fe47af800239fc61e8e750f5e0ac47474ef18c7e4d1c269823693774ed4788431980660a7402f89bb04f90c5618a831908e10f3e1e783cb22ed3b8685d83cd215d3b7e05880a500553b76151934e9dab0c140734ebd819a012c2694eb1a44a3ab622982229d170dbc78a95c8998f0bc46639268920b016c48245679bfa4bd4a78402f80b600bc2b3415f8d1a057a741c157263d39c63a285750f75134e26992269cdf134ca4043c189a60f02734c4d32a7d399e2698f449cbb134c7a44e5189a63daa71ac4d31de12bf62698afc864f134c1934e2989a651fa392c4d30e49388e26994469bf7134c76f4dc789a63e1a6dbc4d3229904ce269813285f3134c17c4a4789a6291a4e5c4d3139536662698d989b5f134cabe4dab89a6577a19ac4d30669368e269956c9b37134c7334d9789a64c2a33bc4d30ced00ae269802a9b271334b1a49e38d52017c159803313c609f46c98413012d364e340943f0fc5278e02f8681056600cc4178833254a1fa412b841f012d199e02e81db02c2199c4f14d8f8d5213926a9c7bb035933de0ac9236950701442b649ed93da537253fca7f1ce9278e019805d012d22be0b181ed008a22ba4e1c87305f9181e303860d13c639a201dc9c300761ea47414a7f9d060e7474c4a6999ee316c37e8d0493873a3c750803b26bd1ebe3d7868d0e191afe2069544873f000435f8ead1d8a0e7c71446bfa5c20e741d08e348c031a341a9c74f0e1d00ee541803b1d42000473f89c308de0d4c04282e10a3618043a687bb0b0629a40a485691bf51806237846d08c60d2c6048e79065a3a521a9c6bf1d4200ec73f89c30ac60d4c03a86011aa607c47358a7e9aa7000473c8e751d2a3944340806924950d4e2368463069611bc000845b1b260b846d78739065a303c3a9831f06a62fca300cea10ac6270c73f87ad0c0e183403a8d8f1aa618040f885c30a0a31d432d8d97086a1dc26cbcd8f25c918062b1856500ea39ac0008e791b8e39d46fd860101f1363e750845b13c631d44688ea1085a03142c186dd0f75354e39c873b1ee214544618f3a8d7f1afc2878e8a8dbb161406246bf9cfe270c35f8e8b1cf21e0473f89c308de39c235fc46f00021afc6c98d8f1b6e368c34086dd19023b5235fc46f00023a7473c86bf0d0219fc33d8eb111863af235fce8b0dba320435f8e949387270c3ce8e9c98eb56e43df4a8380763a3a53fc0011cea3a547478e231b8d27e615882991dc118464ac895d06aa256a300c6110c0e1804306832b13f11e5635384e486a700046c783031b5500ee750803b05a23ba201dcea100021ebc236845b08c600ec35d87950eaa159499987bd0dda1b941a9843305b61a3418f8e7f1506397428b80011db23ac479d8a7f1e6d2a0e0008d931b1e36bc6d58a7f865a1cdc1818c4e8f2b1aec2b7874914fd044e0008ed11d520a746cb403b9d421ebc236846300761d2435b8a82807700042368ea10f2a3a2c774845b0c0e1ebc737831f05b60a5c30685bf0f5a044c3aa87bb0f7a15d42199561257a502c6cd8e791aa650a401d4113800211b422d831f0c1a181c2df8f0b1b5e044c76e851118e93ba63aa86ec9dbb000476083031ee139be346874f0e1e1c342a9831c8f2b181c30687951cde0fbc2e04e87ac66208a737c7ad0d721e2a4c3c1490606261a735c15b281d03e60a380f89ccb011403881ed017d398632d878a9cbb1c4c74c8e5baa7233ba484c1671212114c1104e5788ee18747c58216842705dc1094e5586f6150a725c2f1153e129c2388dc3003201dc37d81a7063d1c9e2328457077903e615883010e4d03b626980ed01f1392626980f5272d39168518fad03b6420a5fac4d30d32272a0d3c4d3034e02aa001cbf500064ba24fdc9fb1c8a3ecc15190e29c8b0af41528fa89c83062cab94e3d885651d271dc42306ea11123e9c23d0d1601043e94e3986de53ba710c4772ac9285609695d889a728542694e1d86f61d0270cc86b2c0928562ee8a149c2711cc7094889a442487490688892845384e20b84b289b3190c26c4e0f88ee45ca3fac2b30fe9304e08a8c129c170d9c24e95349bdf12846f74e07893a5912383d06f0e0e) (ReplayFast.packedGroup 6 0x259c0c8879312a23d0c49a8975095e24724a8c5890906005c0128143021219c43318247048a0b7417089510ea21c3a3c9c029002e0644123824506d624843c980891f320a647cd4967848e092412280a113160de41b5835f1352263c1a5874b25a902861238245014116264a2858912cd2596338896492cf3d2c4c54965818e18044b245898906005c0128143021211fc2c489512aea259633a8245204a441c86a86372ac2264c1ce912e92a3120c23f80170052091421c9309204a422431b87928b1319c43318017003e1c3cb0d87510b1202fc21c9574928b43dc4a284bd21fd25162418017004a050c08489e3203a24ac7a149438492092c2408f7716a611c249ec2af05323f3a04cc481002e0924122802501323dda49cc489021917368648bc921c60a7486945558ce2198c90784890e1a3dda2a5c36f06f626a2258c5610aa90e7e05a95fc872f5004855422d8fa212c20e9c1430ce2198c1238017003e092c1228025045a0e5c49c893d0ece26041cf83f503a60efc1e083c308fe04240f69019203e02fc2a5870f204a25142ddc3032039152e37187a52045074e0e989da873f074c4c08085127a1d9c49c822d048a128425484a728f2274c4af897b1366264c1b78fa31729074e4c0893d12720e5c1168143002e00a41228025072a173405d8951021204340e9839f08a6065c4a1439f848a1d9c53f8207048e092c1fb83f524aa16dc2dd82070ece116c10d854b069e28420e9c143048a08b449c893d12a226041cb85cd0ece02ec00b83950052065c0128017021a14cc0848629040e091c00f80290cea092c1cf894308a60fd40e9864527e9254680c839d203d17360a1801f1272091c1258981002e02fc54a893d13de070c2e684a712a1173612281432bd226f44dc811b12ca25a42e68966937326e44e285cd138127be4c08143002e007c05f8245127224f4123824b152a050c82695e9137a1db44e0811b12cd26f682c839d20a526061cb89392bf9250e00b8025021250cc086493d927a198c33a876e927b24e41168143002e092400f824b048a00948138e9722163a6486b810912860f0487d893d08e2086c846839b13260dbc4e9493d848e43a425484a72bd224f4830497b92be046c4d94939872e198c33a8429085a24e43b8897b028643ec11c961d2c3d25ee1cb86630cea10a43b88939085a091c124897b094e0d2c39687bd227925ee12390e9028657a483090fb127b587419589b692730e5c2148f5a8f27264c490817512710e5e1168143072e25bc3c984011ea51e4e4b787931e92005c0128109021a25bc123801f048a4f2449e9453133250d420a8992872f0e5c4c54943840e3d5a49ec4a115c10e5e1cb836b12573d147a44793848e091480c901b0536407a257c17520190e5e4c5814307920dac7a7422d9e8e262c2578143072e089caf4879301b2037411680d7002e007c4a19059028a046c7d689bd127a24ac7ac80be928712bc0a18397044e57a43c980d7002e007c2188aef017e24ac1ac922c925703742b989bc872f1e4c116824512d6577432285f3072e10b4866830121dd0e5e3c980d901ba035c4958943072e27ba495c79301b2037406b836f12560e5c4aa44af8f26036406e822d1e8e035c253823912f62604257896a9303091421689e30c6d12be50484af1286092c9668431072d12be23a836f092212bc43584a71ea925ee06e80d7048e09247a1898112b249f424f897b1b6a4da4435492b9256281c6de89ee8f2708b47a3896f0f2610a42168993133211cc6c78dc30472256c70c8f55848e09249b44dc3845a3d1c4b78793085a2664214899308e6050c4c7961d091e12bc43592211b8657744bf89a49b87263c5ca895a9b1f050c25484a712b6263cb0e811b27b51e4e11681431b86263c3c984a912b657a408d90588f27370c4c78247045a437c12290cd1e8e25bc331824b07920fdc1fa879310464a9491888b526ca440c9d88d8f13520d9c8774d8f8a0e1ccc3718d8f22091e4e01c825125a60e5434487932215370e122822d219a091c86f8f4712de19c4331824b07920ca42538dc307ee3d7441792a504aa441c7aa870e9ebb4d9413c827722061aa494793b1220a149c7d64f55848e0924aba87430695278e33886632aea0d4c063495187ee19ac33a878a845b08b42008143048e092c4a88a9512b6278c1fb84a1094e26644c795e92c3a48b24f1c22d0802254433586750f161dec123824b152a256c0e1904d29ce263a4a8c22d124210043318675049609144a2841f132611fc7b74945924210944cc422d845a091431bc45121aa0c0487b4451860e0c148654397802e00a4228422d9e8e08b41cb44518c5248f21cbc39708a2052c31b8401048e09143a882dd21ba432c87a891d0116278a31bc6710cc61c3a228c2451f4e0c047d54397828619c43318017003e02fc05e870f08021b8caba422d81b21004123824b152a3d544998397045a41341fd893d0ef6539a116cf471e860364123824b152a24cc122819d0386254431b822d077a07b4afe422d81b211fc4a1849106de589c11643979e8e3d547a180d90802091c1258a9512823d7405d8945072e070c2ea8950872f11e449984010286091c1258245209a57a449e811b05d6414c1cb84509ebb3d1c7aa8f43080257f27aac0d72b363d547adc9db0eda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b4a43dc66b0cc6091c12280b510f60b824d9cc131365271682f832d20a925164a2895a9383188c1d54943928602824dec365245e568a199c781066526eeabb886a8fbf18cc3ef8e8e937318c4ae649b58946250a4d9d05520be0cb482b495f86ce257a4d6c37b06ce26da4d4c0230271269e23d894a93373f941ba836b13312606a96866b0cc6091c12281f308760b842bd86e492f71e04adb497581ba56ea4b4c14312d1259e2118dc892bf3a3c08d881c924b11dc3118214921b1c7c965433d88460cf23bbc44b143911be2408297048e38142518f7712865064237475d93b600a400b819912aa3d6c33186750eee57bc50845f5884a103c49241938cc6005c0148675048a064c7b3444b889624bc212849312aa2544508444b9422198c33a876f12be17d44aa844b08561d7421b840108ee1884259886d100208540b7897512ce26b473a858d12291d7624595d51219112e2008a1108ee276cab784071002112ca5e45f58bea1d744aa49738832103c4e8475d93b610642498477096621b440089728beb257c4aa8477048e3b0c229875d2baa24342fa897b12d517d62fa8ec308a612142cb89688beb25547618453090a091c4af875d2baa24344b58477095a17d44bdc4b510d6044ca6f49798492092c7498e9508e125d61258245275125ceab78a108beb091c12483bf0bea0f524b4c6012c39259e4d6898b1b9228224afc95512ce124c33a866b0f16091c1258969080210641fd83f7033a114c2548ec312be275caac921f02a125a6249896892cf2554249896712d3383c435921d2ab2285a4b3c40f13cd25964359221243a25124b0c72d198d257614c82b1230116ee31b902508a311442dd901892b30c0472c495188ee26ea4a2c14d2a4e568249ec921132e20b44ad492b934e0d5c4e349238c66187426484b2921b12442468960902b091c12484ab095d1ed6239847513251dce3358663048e005c00f8245017e1d0e37282e08c23424c8088307212d180612382492ab9152eafe95750a5e266a1eac3d50a9623ec1b8891087ab240c4fa837313310efe1df898f136e0dc44e443bf877e26641b289a8877f0d5c1ad89f4814319d405084a10cd61e341df8601094612942458247003e00a43a18433086a07441ea86110c721dcc4b9891d0f02067c859832b065a4a823b9c247048a1e043b98923033e42b414c90b28ee7091c1aa82751242067c85943d587aa1e041239177217609d44ae819f12450f564ac891d0f02067c85d43cf8ee60f3c77090b6879f0f541e7916c8ee7465c1e790ba8e87091405084531a5e18021dfc60101421284229824b048a265c1df8979086634021dfc4a1094626d41aa8453049609143b98743077e12ec87f4773894219d4335878d048a454c8aa84bb0f42452a3a1c4a10cea19ac3c684a3136a0d5414b84a5048e007c01482450e860a7c14d8773293646648e191b9086a1dfc99e81d113c2149c2e24773897624aa3a1c675094219ac3c6824722f245dc25d87a122d9180605084a512d6028425189cd040a0284250848b0c02279c4d6961113b5180612380a10c72239c2458819045e122c3da8719182512f638c8707065e0cb48344353902a545205ec2eb10cd028633186750142116c05e8771135a0d4c26287bb0e663d6c01d85070ce2091c1228ec51dda3c3418083031bd63dd4b0d86010a72155c7b48f3f0d5236ca1a9c0a108b613144d680bd0cc6028433887b90e1e0d4c2ba877286a7198c33a87711eb63dd205ed2190142116c25f84bd086a109c05e898a82271e044f340bd814219d4335878d0cc61b9c1238245017a044c77982991d99044e3388663048e0924122874906a60d2c0898ec11d4a3b2419687811369044e12382991dde3b943c08303132d02f633586630dce091c05e8112897b1d0c25e80a08e8710ccaba44bd931611be123824508de3c0c754829f1da111be123824508de27e475c41098ee626b205ec017003e030c2ca80bc814312f4486848308fe26b40508f5b0cc619d43b88017048a00943a1815b021124364d680a10492092c23882451ce60c0c73e47938cd6198c373477394461bf450447438e860c1c18291508e8740b4181903e897b028425e8245135a43fc18190da897b0284124824b097a11c41228e731cfa0c0c4d644bd897a11fc1238675048a1dcc6e89561048a091c7ad87428ee712f4afe898a8e87243449e9175053a3f7a257c12d0691028600c9255095e02821c0d163054a451a050c47f01420a5c3358663048e092412292d50dce0e044c9877321aa432c3a18355069626ca3b9c993048a091c96a8017049200a43b9829906020d54872901b13661d0c5234773848a091c96a867121ee180487f4381848a091c96a82970cd6198c12486e7135a093c86a90cb0e860d541a589cc814302841c0898a8b13426c84f839d21290e06241847f070219c41238017049219d412280252aea031c4b295610c0204240aa90f7220e4354872912f069241741ce832b13650e06241847f002e00a425e930913b6198c33a8771048a1de2050c48308fe198c1238017005219d4122898b05ba0b8405084bd26121dc41c082450ef225021c0c4ad125e276c3388663048e09143b98175210241fc844805f0e1e1d0c3998381211512be00c9255090611fc00b8029004a050c08489450b12) (ReplayFast.packedGroup 6 0x158c0ad91370d5e4d3c41792a50f8e044489882fb0aa60434064891e89b7019401c9123053221dca7b43318662446c01980392246136c46d4997a49619a2198c05f0072448c14c833122561aa44cb934f1bfa44dc2b79062932f00cc4179231254a265c4df87c70a0e40a41d89130933300e44c9c5652245236e2b2906289b70cac01c91230532264c3e3913111b6136c89548db80be0a64354851911b648c44cb44db8072136c891499380be21de4119231269e19a2198c039224615948318299294e40a419886698ac644da198c6af290500e601c83310a223eea198c0390662142488d43318072141c9f8899284f715a489b403993261ad40368299049a21dc7dd80390a5e0cc488d88c3294e44c4190902908a2095453e882324624d3c13d913706ce1d2c63c4331932621dc7dd852f007213cc14c86690662443416d81f1018921de01988772052052c79248778066264c14c94a722361a2c9ab882310ee1f1c9698e0d22620bec29c8eea932744ac4cc899328ae26fa4ccc50f2255264e89590291326141c28594312235264e35a806d0532264c7dd9357132f00cc34087e1104622cc04a92d306e61b5a4c9c6810d6a0a649ab882310ee22cc36b87330e7644c4461911b00820444440825705f61db49a6913a80731ad414c815b02b240a483183010072385cb1d9655105e14e488d92a51bbe229c89543318662518484743318d6a01b4457882f110609f419892fe8cd3448c14c866905b6263e2e283b3185d19a685382990cd125e62b2834c92e71ea4886496f885e1e3a4b4c235046617ec75643b5876a51da4b2c517270d075600a801103a925861058da318e1256e20c89c092831e64a55493d843632a237cc3570df10c56000831484271884109493780022a0a49ac2091d4d139e01f84e692670004a654923800252922b6c0010ad9248602f8edc923b035c49b426d808a09b248cc6431df5171e16785c6922307bc66c48ff8d1658c212cc3a104b123ce000946a8ebb000475443e1894e0f823a2ca7126511be624788f28ca709cc5fc4601890e39ba2fac4ab1dcd0c4606e83108a9700e473644bd8566194a237c68d14510ebe00083ae868b10dc5e74333892238e2125c619187105ee204817a81731d3c25d957481330ccc05c809904950be625e90790656462204cc4811eee0924122831d013203ec08386710cc61c344e6824705f21294af483450e8a304c4e24345a1da0cac8324099939a0d1404c891506ce288a1a2c4810b0a03fa125c333049209141258f77242a12243ae424b81720ccc4fb846f08a6122c2a58249048a0c7406b8709068a092412288fb141225544e08401139a0d744c5839f049511be2a58345139a092412288fb08de0be22a5c54b0bea27244d688fe8beb0d8c1b289108a97091412488fb01fe11be242875c868b27341b1891485f31bec00c9255048e39e4750832d0e8a25e205cc0b913ee0ca419986710cc6091c12482451c0a26d424084d517f600ec18e8507068a11bc17c870c88df26d45fd82471c0a02643a28468868b12042fa80fe85f314e42ab856f08de091c12282f90df23a941a28ed885f33ad41a28f2e81730ccc30080b88497109449740b98496083c05c80170492091401282f908a63ddc18e810b0e12256a17cc0b9048e09241a5872d12b5092e338866b0cc6091c1248675049609144aa820709123ddc18e81070e1a152c1a582f90beb1d14750454b894e12ac4b5892f105a279a05cc249048a23ec4aa824708ee02e43da881512d502e640a80b9123a152c210891881731004122824911f657f405c803b0eba100412584851c9617d248ec4251239180619989210c0220544998493124610041cf898a924711dc122824911f6248a499c245049223ec40a8247126a24cc1cf84370802250423987b492471ddc491896a8c0324f4300895b922a0dec5114601848e0914300870912c1180612282492a6e0c742298600927b2484244893d08e6262c4ed8945886e3b0a49ec249048a122418e81071eee19c4331870d091224f430084a7128a10047618972928b091c3da493d84924a544b5492186ea2454124824511f6248423b8954924320542a5896a91f712246fb454b86ee091c122854b0f6a114c253840108160a841568f771ba227943a79148866702844cc833312de266c1ae88fb131e02844cc896f102a48ac4ad824708461ed64b296048a97091c124834b06921c646d3417b870605ea199c9210cc6091c00b8249003e0ccc88795752bfa437c4e9854b0a0e02fc8ab9109065a263c40a834b094e24f2199c2490666265c0e988fb0f6a129cb0947b58666265c2148993014226643da8921131e123c259886b244248744bf89a52bba256c78d814c86670ccc05083c9087a251405089992c3a263c1e4866b048e19d449e878d0f0243ac195812f20c525161e480a1133219ac00b8249003e19d4012893d0f1a1e042558e9d227e399c22587be866702844cc8431086e265c3da89932aca21ac90e896901422664ab2886b243a48841c1848d12422514199898e928b091c40a894492d302844cc88fb2c3a0f544b484ab2ace256a4e9c66b0cea0e7c47d81d30f1a53fc4cb492181422664200840f13a6265c49081d3073e23ea4e9c4250142266207fc6710cc60924122831d01fe3dda4e3c0391c9a)) (q (ReplayFast.packedGroup 6 0xce7658e032275008602a9063006600847dd80818d7a4434001911b1d360a441369123010224dc86c851702be44c402d80032236261c87e426d8d7a057c89890fd0006446c2868035120a1f8c3f092a525ae1e7c9c190d929c644da02ac03300423eec88686bd0006446c74d8079100a24dc87e9137052243642b2815f224644c428680610d5a1e7c96c84fa806700cc29191228073232489f403380423eec0308507221a000c88d84f71106222c94187eb1c061f5c89d94c721b100861238073008a24ec1948021273e058c13685070a4e00ac0a18123224603248318067272613da010c07312761af49de84a728ea0fe42978045048e01cc35e93bd071a00ac232893b094e3a6c74e9143066a0492001c0331f7601548958003100e43aa001d0fd0042000c02a912b00663eec29682e7273e0ecc2e290a700724364a4f910d0542194a173c055225600cc7dd82cb85b20602010c0331f76518c2908021225500ce02a912b0066436429494ac85230ae487e403380060154895869100a600cca28912280670a64288806109e600cc14890a70766078c27c4291866243ac001805522564ae48868291227614a491a4299855e43f2148c68900661f5c1ce82b329a5060619890d882e3429c75e906281cb3af4814405580061ea43d1910d2a5e44ea010c003246a44ec3d28021221a01540019235227619f402980e502e20cc487582cf21fa3eec01992c72ad214e489887c70e760c0c41392a5117e22d438086550dad05c60728091059e146c7dd40e581ca3eec28d80551869039600185c701230cc4875405580060a5c02a910d0122436415b829f1f76171c87540918d3e138202ac2b5004352b486c4003a1fa008489580030122436407284c700a903e698090ea81cb25cc89540558f4644ea001c00320c6264c7dd80212256144c07290eb00be0af4847803101224364001906300aa44dc0b891310e7603e448541718d3e15343a393b680ab1aa402f8055065a492c271867b205244c42ab831b1d0503e645b87e927850396010912b0122436402a87a30f5244ec88682c9076902460019063004244ac847803d012203e489880e5116a4a944df811d205103967dd912b0562159489180e50e7209ea07ccfbb22560ac401e873b0f8e4a9445a899301cb144c3ca4091a2560ac43408091104e4a9445f88b5118644c439d830301ca05c489140e5a26201242b78521226e4e3c29c84ea81230ac44df88a70f8e40a417d91310aae4cfa001c091000614ac7dd40038122141c00190d9004244ac02d8e5f01f2136c81440918006436401c90eb004244ac158908f007a0244194832f226e0394898873b0f8e4a9445a818101f23eea0c0c02122564bcc886817122464f8c14c41718d4e143c27240f9804244ac00190d90562423c01e87c710521fa428d890481cb000c86c803921d60084895908f007a024419791370d860ca415886810d2e0ec48148147019626fc18089c7105214e43f484ed00220124148929b1f760b9c0b883eb214d02460488fbb00b605240729131076240a407c8e5f0e72144c89b856322450396158873b0f8e0c0c337409180920394048902881cb0ac43408147019603e418089c70e7614e49d191308123012401c90eb05620ec4898873b0f8e0c0c413884f06fe050c27796530d36475a001d08f0d3e000c01b803120523eec29584ee80071a7c02a802122563a6c0018fbb01220b2c03981811406448c3618067226e039428393c518fe221481488c7134237cc89840e5a54e15e4b27409180063eec34f8021225643ac6fe882f0fde14ac46192a709de44c429c9029028e032c76a40038d3e0154010912b211e052415e809103ca076c88690a7000643ac6fe88330fd22144b1c400387d60b24a58807d051a0a4c89183290d42144c0014091857a3a6c2b390eb0122448c49982c912e50246a568507057a53c43f092d700b64f12010d08f076e418c87e80212246024487580390a3e4362048d4631f760524018805b0bae147c02790d920520abc18080cb0122047c19488f705a244340f58e27104a53c2048c0cb00621fdc3fc87ef254a1f94072825102ea00ba010d0fd076e418c84794a70a5240a401b830521d600846ef92a71f76024486c4021860a43aca5390290196051c29486910a7215348988ed50fda1fcc46288291be644dc0108297059a095486c4305a94e40a406581470a521a4435a803921b2195c95391310a720c1476a963b0fda0a5c46280211be644da1dbd08f0de201dc037807b00f2429c7dd912321d643f401882a3076d1bc637890d90a3e448c37f90fc8a3f147ca5646ff8de2436437f8fbb1d36248c87582a3211e079c018805f0a224d8237fc52d29591bc6847833121d643f4a5385650a5240a489180911f760b4c0248cf681230c0401e82af0296079c03085111cc60244355913b0fc644c495287511c4e3b2c88644db823a44c2198c03921f90a663d2913a821b07b4847403986623eec01c9123021a446ca31912b0d02158c461913722621ce418186f31332418c6fe882f117a1bfa086c10d1332418a086c0410072448c14c832b00ca136c814810d0ac644dc357934f105e20c495288c70f8e044489882fb06e6154c378809b22551bc634687510de21c42086c04106623eec26d90290086019401c91230532) (q (ReplayFast.packedGroup 6 0x43f4001911b00ba3eec01a805b004244ac01988b3116e4b5c3f4890520c615a42b2913722461a8c4ce40698e2a08da019c05b004244ac001911b277244dc010800300ba00cc2b1853080bb00cc010912b00ba1a9c292912280bb43f4010912b00ba1ccc39c873b226e44c489f86f50f4644ec34a8e710e19017602d800322360084895867f0dae000c88d8021225619fc45a928311664b5c02d80330a4a448c3d18e1b277e44ec84790a703da22bc0b1882b21b1016e010912b21fa0af415882bb1f76436488684c7227600843d1912a8067017489180810006446c010912b0cfe01a40198fbb012644ec02d9283017e44c41fe902901861b5c45b87e9006a0242061c02122560a5c15f82b7221a508486c40bf812644ec010912b0006446c0198fbb006a016c94182870a7244fc04ac7530401024e0198fbb0006446c02d92831c0502462b290fd120a418a040c02122561a8c3344069804244ac02e91230ac644dc39c90fc80bb43f4010912b0006446c0198fbb057a0f7a02dd0fd116a1f8c001911b00663eec01a802122560af49dc8905226e418c2b783df224500ce010912b006643ac02d82cf12e5016e87e805b00d20084895805d131e51b44b94069804244ac03490d9056243f2034c29700ba00cc87580212256000c02390fd05764434263946d0b8e0ecc1a785c51aad017602e803321d60b3c88680210f5244aa02ed0fd00b600cc8758ddb0b524dfc03982470006446c010912b0cfe3a6c74e93a111ee0f2425380c30182070c71e8131214e170c83180630b3a06bc015908f066a3ce202dc0212256000c88d8043008a011c814908f21b2168c4ac4039871a56c2019c021225600cc15290fc806743f4019912300724eac8314039804244ac001911b0cfe43f40199123190209ea019d0fd007200cc83140398006446c010912b0cfe01944cb403380ea0cc486c90fd008e00848958003223619fc2b7913724964ee403488b5214e4a0c0ac8e1b021a02fa010c02121d6060402e86b7226e00cc7dd805b28e2448c02380390a5e33dc376906321fa1d449c188cb226101760198fbb00b651c48918039004243ac001911b00ba527c2638081211d017602e910c810321e489d405d80663eec02d947122461a4c01c802121d61b9c89f8749226e43f415094288073016c0198fbb0006446c283850922461aec01c90d90d2656242c286e880b700cc7dd8021059643aa019c0032236145c01090eb131a00cc8868003223600848758081211e024486c82d700b6017c4f6868300b9024602f868b053a27b2040c033221a0084875949f03010176a0c913080b70084875898d226e00cc886802121d6017c01c90d9293e423c9e187e12462016a02ac74b25b500ce01090eb0006446c01a8055109a00ca02ac0030a2e446a019c02121d6017c153805d0066448c2b1805480bb00cc891802121d615bc89b805b924243f2019c03921b2091401090eb054e017c001911b006a22a47049365214e0ca41e4805b11161fac0198097012a423c0ec814300a2058c02e8db72c110176831814921f9016e01080f880ab43ac89b8e01291d00e604880218006446c01082d31f76145c02a908f0006446c01082cd21b21a2c1698fbb05a2443487e8297048e00e489180610a9640a402e87e3254a016a02ec003223600d448281e102e1016e001911b00420b3486c868b21fa0b4c7dd8039224601842a59029006a0b448868297047e044489882fb0aa63baa01cc003223600841698fbb006a0b4488690fd059a436414b805b0fc64a9411f8111292a44c417d80392275016e001911b00420b4c7dd803521fa0a5c48288da80ab000c88d802105a63eec01a82d1221a43f416690d9052e079402d88290fd253c48318993006714346ea4021a1fa020486c805500ba00cc7dd800322360084847803f02920abc831856522461434030869d0fea1944898910d22761d44765408180aa00cc7dd8e9b21fa052c0a4902920c6013403c856c80b70acc28e405580ba00cc7dd800322360084847803f21fa0204831805b00aa21fc3f585170125015687e808100ba00cc7dd8021211e1af4001911b01ca44c40af80550a0e44340ff84bd0572289c86c877502b903960198fbb0042423c0018de32235020602e80331f76000c88d8021211e00fc74d8079100a159489b91230a1a018404987e325061a1c89d808122621a7445d90d9205201342b640818d1e267a02ec0331f76008484781e503b6443495c90a68067008484786bd1d3623cc86c803320520174831852f02be44c487e83070006446c29e803f11721fcc414933d04b244ea02ec0332052000c88d8e9b11e6436434586bd0042423c40290fd226e14bc0af91310a7a2374460887d267a139c89d403380e614bc4c8402180421af4001911b1d3600cc7dd803500ba141c29191230766018495c807d221a24dc14881eb21b2259404b913b0fc61a3c952826d0dcd01760198fbb0006446c01085a91bb6448c28686bd02be44c41238e9b07664ae403e910d126e020414881eb21b2418c35580e4806700842d4852f25ee4e7c1d940218042527c86c80331f7614bc2e340338006446c02092b9214e0174019887f0fd6145c0f18299012d09b6001911b0ea243f489882af0f3d00ce0198755227d00ce001803322350156001911b0ea2) (ReplayFast.packedGroup 6 0xd949098e5288c703c40b843d1893e0814910921d07a2202a225c38708524b32209c7b908d103963c780e487fb283c47c43bd8c46127c4e0897128b90e2e244825b1d460bc4954924d031610dc1e183bd08ba0e241c586950d4a272c52343f99032239c6e281510ef606746f743f183da0fc21efc69b09d10f4e24795be800b0f4c00243b5894a190c1da87f0820703c4081801e87ab140cb0c43d38bba284a1e0c0cd03ee4b3c021801e877f062c114959b03da070404e81f6853304d414c43b78a064f4a1dac259046d061e2ce81c7030e4fe20dfc1b5037e07b21d8c969066b049c090801e822712940894327895603fc1194247824e574a002ca1f000a28642bd85d51401001612380050af627ac2f089f0848f15ec1238a010bda24c2123c3270c4e120c103857b00760cd429c84cb099a35841238713222244642ad85b900650c9e2c183350a720edc1d88957122e0c9c2f6863907690ede2bd8a00864f132c26884cf0406036c19343b59262375c4b643b192ae188c5054005800a0cd62ba8a0a866300ec30a4247a58e5314a86400b891212e407782210202091a002c0050b022892002c00b0a72001439984ad0f7a091631e87c8842f060c0c0400b8016255c12282170c3e284a122c96d0016255c313863f111a224c90e8841048a26bc37e847506623ac411c812f139e25d448b4331935e035cabf8239139d09163138489097203bc1108101048e09144e784a9270a27a210bc4cb099e14fc2a086fd01ae12e44d740e786ca52d425a400b866a002c2c188f4801711dc19a857b0b06241c24986cf047224041b2871f1e7a12d2002c0050c7215ec00589470bc2253a006c37b2689002e31184770922081426884cf10ca225c4768871111a12d419895a0800b1244102800d0016001426884cf129211dc1d8863910ca225c43188ed10e2203440c8e5314f2367c10b822f11ae039a1d8c62114090e7e2fe961886ff1ee4a6643358996133c98186230d810cc626584cf0e6e14fa193c5f90a81047608e911c862711fc97e430586260eba173c13915a508b624982eb08ea08b2153d1cf20060a9c8c142df894e09fc1a587b508ca100496642cd86ca29ca165c29124fe269a15ece3f24863cea15dc73f11a6568215cc40f08261024581429b85364c1a158c06d0a124d6c9ac88808543012429693ee832718fc0c98236853f1d44933429d9ec6085a14cc6450a6618a4084829908c6116c11b81eb04410a6610389090c290a4630d9484850f3c9c67642818912088a13dc45d24b105e613d817915ae05f458c417982ea05e45c5427b96d22c140bb8cea84ef056c021806f261a0264735426d8656019413b4017802e258212cc0171d79092600b8ede848f005c7854245802e3bc211fc0171ded07b600b8e4881db005c07641eb802e134a0f2c0170c01078600b8e6883a7005c72e41af802e39420c9c0171c69060600b8afc82e3005c193415f802e38a20acc0170e4904ce00b8e228227005c6fd4111802e371a084c0171b6d03fe00b81328197005c6d740bf802e36aa050c0171b45026600b8d988057005c33b401f8056005e00f8017052e02643aa87928133005c123824525a902468a89175053e46d2014c21d043e114c013c5fb046d007e00f80a105f6026487f401fa1fe005c04c836913ed005e4c58017003e02440148027102a02644fb8357139900a64c580170052009c05c40919316005c014801f004e024405cc64725f10246013824701320bec1ea809112060d646a589b68123044448a4029803e262c00b8027012202e44f980290222243a014c249048a23ec40a80288173007c4c58017004e092412280b911f620542cb83be8173262c00b80270b0215541ea4091943a16044c58017003e18fc31380270cd6198c1238245017221ecb0080911302088405f84530d62161c3a140b99316005c01385550f7a198c338870f237a04242c685870ee500a649589f2803f262c00b80290122007c21480ca8053262c00b8027048e27dc4b589db08e610649a586390f6a21ac9ca89cd24421c64609814c804f02842aa80a105f602642408f771cfe43fc05c8942802f262c338866b0cc6091c33a8245002e028424082fb1eee026473f90ff128626d425284bb05be1d3c07f930f004e43e44e6401792aa056400b802902261efc12290ff21b602641808777125e187451041598052044c4f985eb124d00a60148113889627da014c9f7002e262c014839f122a044497c40298052254c2ee894c805300a421b8401022627641c184071419044e23b8029080226ec25940298862279a00bc0170052124c050849913b900a605081d30926240c24f849d12c620544db40179316124c00b849f093a258c5bd89b6802f0bec245866b0cc6091c00b80290cea250c90c8481097e10b4984877101321e347188f0d0eba3b4478783a107a62742088c36f013103f624380fc821b151c911920881f33e0c8be915b053a3fa2012cde9273645241559164803f198c00b801f0cea00943b783c1032503963c08002819719ac33a878d0226000a061c77f000502fe3138017004a088449c933a81270674a724091890e2512040d0ff1f7a0a8c8764063850254c202ed3a12539016e17885f4806b0b9402382de80671e64001402180c6032c3e74003804244ac001911b0a2a)))) (q (q (ReplayFast.packedGroup 6 0x443c3d087a7227e1d6c89e40618a0e076414b80bb1f7a018427b888b0fd6025c9e1802d033242421e3c1fd03f202c40cc41ab9f4200b40ec86410b521a24a608053004a1c9439c84f7110e222c1e387eb0356025c0b08f9c8e7342748af86671ff51c9686090b525ce3e922f4c6470b310ae62f4857300620ae4aee961716260edc56f45e98062065432387c1212205e42ed85e9165d0ae6323843d05724e22355c6ab01e6007a38ac57d15751c46191832100a2365a380c63312ed1a262e085990b3a1a2215cc2b90e011ac61bd83630d611c2e3d1912c8e0b0dd41bd85dd186d0ae615c842508322c02380c2b91616107c66b46ff90ea33a237cc5dd15511bd624988a1249e22aa378c40b14551ba62fe9472806300c455546e78bba17ac518402b8e161c1401546ab8d56007a36bc61915951b06ac2944d0a61155e2ab82a68d63177466546a981de1aa22b5c1090b3a15acb0c46ab9b2e14d2354c101017d1a5e2ff80d48d07166c3b2468197da586233ec0ef082d14be1ba8c4285fb11cc17e441783821a5a1dbc6410c8e52145a38cd111421c6408a8dd30c1636b201fc0ef0a5d00c6018920f007e0edc20b8bd928aa1a0a20bd20f082e186430d863319e22c8c239934b105a03444358d1b1076330a20bc4170c82374c33e43b7962600fe34085df091200c4319920f007e1aa430b86190c360a041108cf101de060c23984192696007c9ca886b03821c64910921d029a371408a877b076d1aa6018803f0bbe1a0e33e86410c66374c44485fd0b3a140c34146a18c825864305962e8cfb2284a42403fa41e439c01f84e7829a054408a819d093e24fc27f96191e2e2fb220bc4890bfa167414082210202065a0bfc07517c100fe91088a105223502018c03f00622b7a01fc03f006205fc27384168ceb17745974417abba191c21e87bf1d7e2c220bfc03f2bba00c43238395087a1efc887841708062c4201fc0312bba139c32387bf087a1c4c33a403d8bba2f32018c67d0bbe0764907820f0c8e16a43508bc5031608a4acd87bf212203bc00f8059038242a40b081ab1012200c0bf8031007a00fc7de90db223a029495346a1a41e2f4c9a5887110d217741488bde8d3f177452144958822125234ec1c12a951a6e28185c48d2f06dc00f4695836e060c0fc4689849214c2343cd9708e11a0e00f80ef05011a062ef92410452566c2fe80ef003e07041ea467f863a0c84346950889cf061ca2a815f0212073405f8d9709cd19f62ef8217abaa1174aeb81bd026a060410b95b08cf717746a346759a1e19d433bc5dd19c519d643a95f68ce31224720466f8f024c5ca8b466b89425332334c01d0022065a14ec4770539198e1c3842b126a57640dd84a9151e2a52297c101003d13462ee8c84899b124c30e8e7481ff1d7c0b5859e80c72b3c297806301fe198c646837306d635fc61d843909a20d6466784a306d630ec21c8ae10999198e29780ff0902234407244d1a6c635f207fc0630a5e2b3c6a4836f06c60dd46468ccf187603fc072952d094e09fc3528bea87174f5471040ff959e018c6a4836f191a0d8c66782f106ea30ec297838b1a5a21642188a9f04fe56d479b80ff17d50e2e6be8d4900c62b3c1ba8c3b06c6333c1b78c8d0a5e08e45f5838b17361874268438ba41e35bc1c5829119fe22ac23989c28cb310e49b1453f8f0234aa203c3830812101a268c4d11cad01a60d9818300d1018e03185810ca9018e32a8575159e19645cd8063191a35fc06c853f1add19666bf865500c632342978acf1ac233fc32c823f090635dc5f595a9199e56bc61d960f0e26093c3b691508cb335240318c8d0caa35fc56784932a0221b4437857b111e1ffc3ed8d630aea35bc37e80dd1c3a066c28c8152899b2e6c30e89b92ba1018e297865500c6120426687b921620392266c52f00c612046bf84cd2b2e4f9c6e695af2a8625bc6968c3b0f021b448db95911c56506435e8e0480c719542c08d490caa14bc5678d7f099a124c0318b9b001a15d46b740638926358400584b919fe2fac06b8473096a21ac437857b243a1ffc6b195a102a6023438c80631875133632a852f159e1334a9680e48caf18cc47c46559afa194e2ee8d768ca3186c703463f8c4a192c2c383308c0301c40eb45f9809207fa2a9c78f0aa6000a2fac48124b9018e03180988bbf1224b0345d7820649f22e3c2f10e9a1d4c796831f0cb609ba2cbc7bb251515b63c08c628acf129457044638c8a3034314829927d6118c7584557857e3f422aacb412bc1154e3c08e2c8a9b17ec78c454b83120404b2545418dfa1be2297c4cb0a5e2cca29fc10f0cba2082297c57b0bda358a296c449129514a63d692b28017189c005402186f61ef487f4005800a0082293c0050fa51496002876882e700140b94523800a196228fc0051159147608a819d27e513ee13a900e89f3041408843e38946120417883e327cd13be045815289db20740a644e981fe3b5a273c5372911138e1b7942e89c3008c3dd44dba42e03960728d2c89a7395c53984d1828e3342267c5df1991132e6be84cb16650e3e929831d17ea0e3c18a44cd97d6333c1ee8d7e8997177c6bb41938c4e53e4110804b0952064c0669346898f5154920959b031617f40778171004e11740b68180897b12842168ae086130c242a344658926) (ReplayFast.packedGroup 6 0x47624095af27ce565c17884a3023a19043dd872d1c0a4e8479a85be871b1204ad793e70aba565c17884a3023a4c6c26a83390d86532400885c7187a16620b4c28b0e85042e178848109ed041600480d309460bc4240864727ce08e40b483e324ee2fec082856f08e2042c1c6811107c1042e25183e317f60bc42b78481021515be1f19277020a0bc4251820b28be291a085c4711d9e042a1f1c7090f7505a632381690afa1eea0b4c00901a6157401d83e302d1157600c80ad07d31bec4d143e3a7ce0bc424083e907c60f841f385c50ade38120b4c0d300124f9c25184810c8e17a43968e0502d215744d4843e82d30b243a98ea282171904085811d0ec205a43c685010b811ac63b68be881a71ac406943af875e0c723b2c5eb0bba2b7c3ef8af88e0b1f7c60845518bd62b9a1f5c68d2ae1034e004870507d61d9424086470f7626a43a987550ed2034c2a8807913f51da62528dd72bba10fc25f474d808e10d46ee826f0a67197c93243eb8e0a0024240864107d603146eb88d1274e003c3a987550e9a15dc299857128562fb429b87690aa24b54023826f082e197c32d946e8ed310d4920950f289514ce46a958906410fae01d8705001212043f88aef0a661d542a889fb11ee4e9c25084bf07d64f442e2455184961da2299c0d70c82002424086470dda1664299810501e615442a783c7003e140c030877113f64e9c03e84a10b8a0fb425f4771986630244af8ba48ed330443ef8bac8ecb50246eb80c48ebf4d542e2475d8e261bba382c00909021c1425f845f001e1d7412d875324291d7600787050e262b323a1c78907f507262cd878c8073072401c473b8292416a39cc2e12c924a6a392d06121f605247dc470b85aa4c4a382c009087219d62f5867483a34ce400d81d08de3190411b81c702111ac62be800e845717ac11544f7a4ee13dc18f46abab1e0c8a2fbc471023a57fc2e141d18faa07422abd4ed001100ae3d6802b17f50a9e15385571fd20aac8be405b8bee016a34dc2f10902554493b4687a65e3e5c0f48fac8727196c8ae42338902129411981c707261a1a34cc60f023916862b78f288abb0bc4a5480c1008e4f82285c24b0356127c38044e784164a8a115c64704560d9c58f4441a51a4c742e243b781122f221ccc61b164d09462ae861484572be42ed8af683572e8c7038baa80ef4c8403b869a823f0c8c34c831c821704743209335021600ec238411d8c1a0e6423840d5803e00fc06a410b873216fc2e18503253103261c181752be500b6285912c801300b400480318afa24fa016c009019200b401882390012585ca4288a12442139c01e402d801200c401640c98ae624fa016d6151a9e381c65c4009876e2aec2b985a1001206ac44e8ea11d3e491c1788329076e12141ca80310b5217a428384ff224a08ac4418885254a1fe401680c90216096c4d084411e7208a412484172a9d042e17d90db063a23fc08e402da1fe0e5417d802d04ca525c86d8fbd055e0942064c485063e0c8c7848265021641940648067023d06ae0d583b70d3f15cc55d468983e23ef20d5c1ab0b430edc38a41ab8b4250b41db85e9001200c4323869f0356295c2ee8a93059a2b22220c441221e2b44378962c8b430edc37344d386f60d8c1ba8c0e876f16841db861d09a626aa331c64724f116862d093770b420edc33195dd0aee11dc24984b506c6187434489b912951a26ab28ca28cc70edc30e94ea8b4308e41db84772bba124c2d088ab10e612d4259837b06c6103c65545a58d7617122d0c3b70c3a52122b5c5dd17310ede01883b70ae655521dbc5a50afa00c42b585dd076d15ae2d2857d0c8e00c411c85a124f106ae27f8209090a06f446f81ab0bfa18341c38d890cc60d142b545a5806255522d0c37b06c62d921dbd617076e2cfa28cc3631ac9144e30e84d28a17142c89244f58c62302a004c0090aee13d227bc04d261913d644e80310e2644f437f9617290a228490e8940857301249d1422b89ee4c0427a806721da1ab483294e9227100260048aaa826f11dc522406180c204dc2858984826f447c28c8fb080c3444488985131f5d002615c8641006216a4a1681370e261a242e0859d224a44f437f800900c21c1487f4009801250b438980310b4a44f437f8689224a04dc32085c10b3a171415c85a1033208ac0fb80a30dda1c2a2d0c713227a166cb0a80970e4a447401585090b421e24a4292451a261bd45eb45a5801215cc15c92ab026e1a242e2877b0062179c2d24689801250b427f8503127e1ac4344822b8d560444115468989fe00ec2998641078e154434446b1820a1a222d2c5a50d6224fa2d2c5a524de23bc49f8873248a12d2392c105012e4ada344d02b0d1215948324689828e43fa2d2c63124de1eca0a2c453289104de0188009285a585415c81c3036e07040de8713227a1bfc0a284170d5604dc115c6b121fd0516389913d020a40ac2b9819d0bce24a488781f103de3ef484881450b4a08ac5eb43c7841653d204bc04900a607da004c2b903b200c42d496170bd2141c27f942d012e0f240e1912521521a84004806b25bd025ea1685e909fe0ae401885a9012e30f42ce912500c210ec1e341ab987a166c307860d0bfa13fc2e28507044e4db4930878d17da1ae42b58135016206aa04bc4ff0b5206dc89280610876)) (q (ReplayFast.packedGroup 6 0x2cd21decb2715c60ef424f8b39162e28d40068ada877b2b8c2cb8b1102862ce458b8adb125a18e423b83bd08ca035c07180e115fe2bd4178924d15da102c1bb82ab27b60694002459796222c5c56d8b090c46100c4fe817d165d15be55380d918bd0bde17b801e86ab0d54a6b428586ca0d8c56a400f801e2a620d7c10b14ed027e07d842904b6493439382f3035e027c142956a8abb04b47218f128aaf1e3c061444d93765592202c36d2bf1042e08e810a861f1bf41b8830e86230dc4202411d823a08e4188430f88ea1014226830e86230c4456f455186da093c8a743118bd6186c188843f0012155a188c5eb0622195c450811d09463dfc17886330c8e165c2a88af48aaf18cc3248b17115621cc51a833315e90c462c285eb00120474319861b093e2bd432492c515721c0445088a50e32045451a87ff069a1e04588809304fe13fc57683111641154630d8649114657ec56d450b8866504227eca3701c6292227bca3f01ba2d42091c1230252007a1c7c4a7040e122417880fb071e4a42260c2f1098113c607d82f8861f3844071830e8983120c07d88fb264a592a1eac49d2c2104760858141023a10fc26080090c3618c47038ad50fbe2fc43218c930c36192445287ff06b203741ea44c18afa0ec2258c0dd167510fe2bf83b08107020c05043f18e820fa637e8af487c71bf45dc43e18dfa319a049d21d2442190460d81511b8a182c04943d5829e0454a4943c5878a036c06e8b4e878b36e451d43b18bd6179cac943af88ea320a06acd9701a90e6624c866e84ef00541f8416984ee4cfa007c1690286003a064c47b01910e3621b867086271284189429f8d1a0a7a1a9c00900c50c161788a9e85f34f9c17884a318e212041d742f58c8212c2155c49111f90aa65fd8ece852b11dc5c8411d823a0502131c3771d6d04762f58399023a2b8c3ef826314690a460b08004823b04740a0c5eb15fd047608e829500120aa40a08a9705222a1a14ac11d025e36241558fc9092632b457f840d0c62192445588731c1e0a540c38b66855717ac5ec82639c0e161459c411d9972098caee811d0bd628b2131d0e7025e362424e8ab90bd6098a154d5dd0239097e175825e852b384c64f429186ae509a145c40f2a2e484414540bf817e08da145c47511b1063e4398ba0830f190c0c3818f01ea03a419a80bf0469063e3218187031e0ec405f833501a5097e23e820307060d4a0c7c487031e087208ec25f023a00c2131c781161504760048493023a098ca77887110d250bc14886190bd62c8a131c2630522228490e85eb2a2e2bc2131c5eb15e5097e004825f02d202e212fc009001e02e20b4c169196e0dcc623416986ce0d64637411d89260dbc1b18c4b188a1e0430d8ab8821717ac59340d3a44a117c34b8eb0801f0dec542836f189d002600480d3001e550a012c4a305e20f54b0c85a10671003e00785770012034c012800f09460bc4240822b023a10bc0e18dd90a5205a4065810b27810476004800f01a60094323822b0e5a047498d4025804a003c2be8a2e845700641f48c70820b4a34082961883571aec2df40d381a6009438a40d3804a098c12f8009090206ac00790b1274e00948768dd714ea2aec27f80d3225a295c15482ab0d421a2488740d3835613fc320825f0f6e034c61e85bf03864d72069c4ff001206ac6eb802517da0454069849f0455098eb11920f0281097e00780092a2206aa115c70101a506ae01286e6820b4a3414a40d394b6381c52540258012034caa1802480570bc4145802b07cd00960128573004a15dc11586ed020a002424080d3018a42c476d8025241e53b487f90ed225a0a940d54105804a15dc01285730456098c004848101a6041485895a7022a097c37689fb0a15098e0698b7084bf034c2ab41abac2a1c140d5423385f21c1a115c00901a654440128577020b00942b980d3045643fa012c00901a6031c0829511004a44e487f8481098a1284252848b273a43b41968233022a3f24a428701114255dc5dd4233a0ca051c0a4902b1f7a23540f88680820b00240698481098a129408241c9839217120e8c9bf0d460cb470f4159882e30f202ac4a50de100962b48024808f1ad427e402581a6002406380470012009421c874b0f6d011e004848101a60094858802501a60024023805502b2158c3a380c709021d346e04159808e002406993a70e3253344fd83e080ab0094069800926a6498402a85631bba031a02ad3270c8e158c2cc853109e2013c5774047804a034ca888008804b034c0048481071a031c0ac8aa1087e0094a0c83c500a900961c68159004a3c04062857d0ac6034c00480c703a2011ca21875e83a3034c004848107c5009606980090cd62bbc0ac80d300120e34063855d0e3210fc01283050916585c962402582b2034c9d380250aa10566119874b0012120406984c1071a13dc00d82330c8215f42b18e6b0e72097c0ac859b0fe207442e0423381a6002424080c704661adc16b873105ea3d42119c2630ac60e3427b801b0012034c24089df0982031c2ae8bfb0ade1ce4026935324c208cc0e885c48adf010c38544f78012034c0638aef09020b541f1d31906390f86245824b25890e3600480d3283604165ec876481a7034c2bb800e81a7034c1c680091b9a04121c6c00901a615740828647071a) (q (ReplayFast.packedGroup 6 0x7fa0dcc647146606e43df93a70bba45e46848275184d06e60de84a92bb210ac54786da835f18c430e95cf15721e0462e412fa9aa2e1c263818b1d6617ec2f986470f7e04bc0c0c55700c504beacd943518da062c75985fb0be6121c11385a9037a5754aeb821708ba4cfc7e68345009a28cc14691551fc64264a4d90bd234e199c61384dd1849048609080b9162611fc2f58a7702162b6c093c629280a0ed41114121835e15dc30e8e070bd62ce205cc121024e02e40978181017204bc09381210c3a21243978c9b192a1e1c27a418181a62d72093c121017204bc093884901a617445b74127817204bc0c081210af2049a0c0c585017104be09085e881a704bc3228b551e2a114c0d981b903da09dc0698180824f1cbc42484770c62119467a8cfd19ba3c7c2058c59067e3052092c6310e3e1bf49354121817204942bc8127024221242a941278216049c2e984ce824f2be42e58afa824b02e421f8127090a2d54092845f015203dc132857f2bca26541924127887e049c09081d31092091a0e9c47703a610fc090863108ca21243c785350005074e21f81210af2074c093884905c60e142e88b5885c711d41ab828b16f21dfc171853f168a02d401142478f1e12b432387bf2b3e091c5ac8b510efe0b8c20785231685091e1458b7c83a7074c3c780030f021dfc68e8f1f070a15b2090c4a9070e576421581bb0e06091c090453f8f1e470a29ac77f0a7d0bce1798534824f4904acd80f501d2049a0e9c1d3031a074c0de80a903ed02e605c855d153502e62ae859718a20dbc05c45e98bd62c222e3cc89099a2e5a2d0c043265516662e880628abb157455545978ba20d4a2aec363017312b405c440b86ba102c1c545478c3a11dc72a454588ea1192297d581056e19748a742b78906583a0d1c7bb034506d60da956282db11540b642b5802a00440eb42b38a5e0adc15982b51ff90ade7f382b7239114be8ac9161057e3f020f1d07d03c63e5a296cb4123b1149e121801e87ff03dc769431183b20ffa11ac229046a0274050423581d608a420b93a7062202820e9d5d704520cd2093c1710bfa17ec11b823508ba049c19a81d302d9148e21b91da8a3b537c40644ed83ea02d4a9544b98e5a3782224c7d110b612521f8c717288205721d4c0b5247105f63b6817d2ade49d41d443098a8e0c2440c879907e10ffe2ec84ca87e3215406443e99c8e0bcc0c243d7816e07f21d2c78f1a52000a090c121016a06140fa4385824a04bc07b80a902b905ce0b985230a4a0e141d2412d85e204b219fc0b5067d0ef607d8489043a060c2ef8d9b02ba090c095801e824b2d5478a845f036606e40b880a102490e2e24983d681c30814070433f9e2a04bc0d981b9053b02840ae42818c460a72070c4770926383c43686d901c108be23b828081c318e423b86230926383c1d582ab13fa21ac070816124420014117421988f608643b69552861b10dc905412d9e262854255812d036606e42ae80a106190cf604e801e862304aca5c430d816a05720c2c185031a007a121c2f302490906120824310150aee38f836705750b8e1ae833c858b103c9c288ef10e623ac42388e910ba1e045d08449088e0cfc28e83da831f568c2398419031d02fe32180be831f063c47742a98f7253b2006cb370b020032140d56f082a4f3a116c35708060e0c11641e5abb64d2a0d2cebb2845066e23d886683270d9487f415386e243fa0a7ce0b0be2151208cc7810715045e87a851521e1003659b800d164e2ce408b865d15ea0fa408c8a3506e643da08ccb3902322bfc1ad90f68233128ca898ae321ee0db457693e524322c44afa8b08822f2ce45938583146a045c571823f1bea2b6c08a811904722bfc1b395790ff61ff442188010a5a0cfa08bcb27146a12041ee8aff09460bc4352822b1efe203446793e7022e2c24aca89a715b653eca8d803f09ce2cbc389876d1d31045e9f382f10946519c08b82a88233035c06d84b915b5045e37d954d15d900360068b39164e2c5c59b8119146a045c1bd815315c6064c244814e82a728d41bd84930c720f7457f819b15ea0fa406e950124d613b4435886d10de1c6408a9221243a20f43ff87db02a23714186815307e206743bd82b707fe2bb20cdca3507ba2bfc253837b2b6a0bc45768e3b10d621bc910921d26d220e43ed81511b8a5684139819d0ef6066c39a877f0846018c1628e85011a2c820cdd54d1469046659395570cba0fa4073411796222c5c5938a3506f6045c5718119029f19741f490f6823328d40058aff0e3e5284313828101de035c1bd87fb10d6233c0a9814f0a5e0bf4222873f010a04545768b0908021b2c9f9825b03ca01f41714117946a0dec5938b11092618e41888af507d20374199926b09da21ac436871d0e36046408b9221243a20f444781511b8a0c340cd81a50f0a149a188c3dd15fe2c4424494a305e20dec3fd886b119e14bc17e844515da2c24200825b249a3a8c06b86fb02a6387404286cb1d5d039e3de9132801b039c59c8b27162e2b6c59b849308ee003451a831115ea165c57195132bba2bfc1de8b328b2f124c31c846515fe20ecada886b15da0ddc25a43bd8c6a1192148c15105220532073cb2701ce2ce458b8a3515b6124c00640e7877a165c58b8adb166e2c4424984772a26039c57f45978b06) (ReplayFast.packedGroup 6 0x3d40dd8c61194a3c7c68d41bb9b7e484417e41b9847202e40a6830b16ee06e44248b92837336fc477887305fa06e20a6c23901720894ab7847b101a200490e886d0af205342e580b9051a124c12f84b30376100420a85db05150a36aea848b037a575c25984010c62508c3bd891903fa02a419a428b875207f405b8c2e84bf0bf465384b718c50896129823910920c2c2e58b8316c62d641458b7881eb08e41858cb11a1203d4a0641b984a62e020c6c4030715053612980090b96053411c8b5510920c2c2458d3f18d632cc12f8d0a829b02e49558ce481eb31a41ea8d0881cb04c40ae407d88225092018c7bb2a2100261ca8031001100f62468bca806308e44d580310b0a00f2018c59904ee00c403e80e50c3219d40a68475089a349a072c277006212443198aab08ea0dbc2a1403180fa519c018803d807a19d407a859901ca040e21581b881cb174407240f581ea19d401e818b090e08a41df807d086e112c0c68475051a18a411281030382098a146c28d0c32186c2268d1a851b127c319844d1a66395437c4263814607ea0c6c2a70cf503d633a803d0316063407a83bf061a01f20e9c619191506362e884d0829b129c0a640d18dea10041a08c66807b00f455585dd0bce15fc6ae403d8556050c33a8647007a074c07a818d0176138406841d384c655542be8143007a098cb0a86470f7603440e94263855618ccae741d389c62e1a0a6c27f0db500160a880050299063613185130bba2d5a03ec675007a074cacb8ab6807b074c03e8675007a0a34acb86752a7a58a449f818d045202c412484ff0c82044429b85710e3236ea01ec07d007a0b8c33a86330b3208a415f95cf2aa90b8e33a85d100c60b8c07ac5dd01e90b8e11482bf84923ce42b9810e807b074c11c86752b2e00f2146c18b090e0e1c215952a83a708e40e98a57152e2ffc53686d706d2590a0e9c2ab0cea074c0c5848700fa17440318229051a185c30c8bd9044a040c2f380a51ab90a36146827708ea590a155c23913550a361ba836f1809074e555959f03a6144c1468f112aaa15cc5c841d38472074c256829308460afa146c37506de2d0a08ec4b1167a2ec203ec67500fa10ac21a8401047204740c5924103ee185c0ce89ab051a1bac0c6428d8c660aac23a8276823b0b8c33a807d086a100432382f7023a2adc14692f885ef585431984c92c410b8e33a807d086a100411c81d3057f18bc01e82271d16295a14ac5dd1831092e30c82478bce35720c6c5dd1a1104762ee8c2680fb191c12582470cea07fc0c681fd1f7a443c08e8295057e01f2153d5970ce9091e33a81ff031607f4123829583861662125d5290f7d091e1258631290a228490e85dd048e0a54ae78b4a852717745d341c9a74207241494295aa2e2fda03ec07d22590a361b5837504c717746344247aa2e299211ac0db0add072636385c480fb01f495a41bf8b52155a090c2f706710476153946901f1042e23e861d042903a60e485c081a311fc28540098ba20022011c86b04c5002606884db01a2002429c811d02be02e408589ab02422394a5f80230a72047421a94bf01d209dc175856b1c2211f440683d10bba349a090c15f0c3602e412389aa804708a401180a9013a02d4090410b81a2002429c811d086a191ca32400980121614004810b02be0a342bb82352c2e06fa11ad2410c2e06fe3ef8ac4801300242bc857f059904ce2ee85e71ab503d62f38c7281d308a40c5959b01d203d40f68417013a07d2004c10b051a03440af80b9001204ccb0b87df1c0e2b0a099c0d1051a042c05c815f001204cc30e86192c460f745cb41338fbe1a7a004c0090c8e4904a1a85ff2b363dcc6d69353264e1eec3b784c282170a34099815f046a042c0df83dd0dad042e3ef869f02150a360af80b9052a0a3214cc0a90679096612c81fc852b2f8c2bb8be3286a074c70385dd17cd0a3605c8ade846b15dc08540d181a2194a090c2350a4d0346146815f024203442c2861b048f1f7c55540d1851a19ec0af824702420a64319815f052a03442c28ac4859b17742f38d508533042c14c810b0c660ebc06883bf15890a663958352851b02e44d542778bba322a123c5770241089e2ee8bb283a7187430c8b3e837f18646bd41939dea5262090c15f032602e409081bf0cf6074c2ee85e70afe356a0e9c2cd0ad5064e05c815f17a62fc432387c5032506fe0df8633044e074c07e872b0bd62c945988b1511f20d944558873088a4abc2078ae9013e2c32113c2271a9229dcacd943501ae35fc64685411add089e1df8132837f198c0df836517e106fe0df872b0bd62b720e9c72b01fa042a0dfc1bf06ca0d5c5db41bf97a20d6c5d741218c8e018c004812083730e1c243818b2b3606fc276415f8bba33320a0c42b03861e241fd86c90b8904ce2bc810a8243003c93c40b9824202e40998141192e375c9e385528283535465c4133828204860998253024104ce0af8133024106be06d80d918a5048609080b90ced057e09085e8825f1914241889f0532524a090c0b9024204bc12988492a7904961ad8124825f048405c812f0267375c2cc412f8b2e04bc2cc8a7b05d6127411481bd2baa575caee815f08ba114c08a8aa5068a545c5198a672b0e23aa097c5970b3204bc24e8229037a06e421b81af0952576409981e1015e))))) (q (q (q (ReplayFast.packedGroup 6 0x3764320850301d21ca409041bf81ce15f40d141a98912365c01f831c834700140d1413d8196039c0058063097a10e4a88869d0eb61a5401f944b0f761d3c37740cb81ce152c005806309121c4c09e8183019606a401f8d9724f61ba40f79551289506a6005953300c5032e0058063027a060c6c284392a2211743dd86830d3a00fc93d944b0bfa17ec06585010b7d05ee3a786aa827b177c2448221043a19f43744139800a2b4a06ac18903060352090c09b2251039e034858101cd026e874911921f6026c89a40e780d2189c00580630c763c1a05cc285153501a6002871316821efc89e400b800a002c6b081390b9e091a005c28b0aea06fc14580690906546c0c1818929f656bc20981a90c4e002c78c81b318da19745348c170af6128c37680c1056610bc0904069835206fc0738069027a05ec5e2920f017105ee0d48aa2827b06a467440b98922316c05c914481cf0a2c2c081a90016197453480e6801709440d4828b037e002c13d85a9007604f40bd427b8b9e2f02128c57b051504f631e84a70c4e081c24482f1013214a4238801d051204f42cf825104f506a614a81bf0516120cad78413047e37640d48bf117d22eb45e586350eda1b4420e87aa83534514474885d0352173c693429592fe173c6a3428b800a0a2c2e78cf8852700146a9428b851616a4146c00507490a2e6ec828a834b124c0d2428b800a25fc6a6427786ca0b1212fc00505cd090e002824284b300146bc424b800a04e2123c005158d089e0028cf8837f089c0df8005044e090e2d493c7074906fea9681be846b001448d4227844e1604116c0050b9e35e2113c2270b9e3332113c2270b9e2fa2113c2250b9e0f746bd42258b9e2b2a10fc0050b02353210bc0051a99074e9e38aac825b00ec2b040058cea04b42cb80048377122401f9252807b124401e41b98d7a0fea0b6d5d7042e06f40b6418d86ce0dcc1bc8bf28217063408541b38e2e540c10f413388aa2962096c57f000a191c2c281332b86179c0028133025a06cc5ee81b91a32046449f41b9800a06cc0968bdd05e2129c0dc4133800a06ec9dd85e7036604cc0e98bdd0af2187411287812585089665086511a21074e12981ba8267161409941bb8bce16140d98d691a7618c423b8465198106e6318861d1bc905662ce8158836715ac1de8004831b050c11a416189e213020afc3b12a91040e3958102824f120c093414d82be3272079c0f305e503ae075824281a3116c3d740bd849248a400f40299e6644c2002c00504ed00260d99304800b002406885dd000a053467d8633040a00a46ec8479199a02f4693402988f2128c6ec8da11a4d00162ee802917d2001431995cf1731049632080e8800b0014555410b89ee2dd207cd503288207fa002c0050b2a1774123404d84b207fa002c0f9000a0024068804d0872177467d8c392b02063437e8d6c809b013407cc5dd1af50136068810b016e07f40ce800509064c1400495810c8e1eec31881252a2242c415b958b009a03e414a410b81a20014ac08009059a04cc37e85dd02c2042c21c818d03a5042e01480d1000a56040998483260a179c08541618bce33aa092c00914d23a040af410b8216127c66081251aa9042e5ea86511779001606881b902c206ec2ee856b048e042c21784390009042e05b83d70216070c24b8d26800b18cc0028d25186e2b6466584a31df9001631983fd000a089419d85731a3508962bc8cc2800b1874319814306520014324410b8c6607fc0fe816f033a4dac08541d38bce30b20d9c457036506ee0b081b901a200a42ee85e717ae02dc23c81bb07ae07dc200842f087205bc5e382930706545c12788e2837706740e1804d178d06e601480090bba179c5b68bc119d618cc1fe857319e106ce098951c831b093c1b6852e82f7337c9f68cfe81a319ec068827682e3070c91c40d181a200240a681710c3611d43198419099258120b8c5dd19f5034606885dd1ad905862e8865281a315dc06886470f86002437f881a81a3058401480d1044e18cc0e9864881a305c40b08029114248845dc8e8f115621cc450800926623144068960482e305842bc8bfe82c305340b0833310e221a42b9824b290905862bc8aaa829b00a44d540f5ab421c6416f40df8b5e018a002c8a12442054445188010c3a11f40858ae501be05849108205093e090400240d38332082c9e640b9a42238e2026c40907060e62014c0d3009a08e405c8029094a375c0318645278e08dc0ce817b1a4d00a6026823901ea034c56580090e2602e432387bf029a018c0de8028829b01340a68239199a02e400493c702e231a4630933106c606320b8cbd909c6351a026c0d301ea002432382390172172c0318dd7037a1c4c3df8029842e0624014804d0ef105b600a8189078200a2034cc0d00d206cc274817080d312ac1938237030601a4302816c829b118c07a40d381a603d62ee814d0372375c11c80b901ea18c416581bb2b9e31a20ddc631092613342a38c7d0aee171a07ac14d047206e46eb861d0bba03d45498a81156212741ab86312c4906e607a8598829b177407a8b57148605346eb8b812c2a138a0a6c5dd01ea290c5ab800916da2e4c11c8b6106b24f1c5bb8dbf11ce39ec1ea40f5861606e411c814d04a6212410180b90af203d46918c85199208b46a140f58406) (ReplayFast.packedGroup 6 0xc3417e87cb05ed01ee08080eb087210bc03d846b0946041c1a58f2d00f24e843ab86bd034e02ac4ff804f12fa37e41734107820203ac21c807b0e5a041637682611d1904060758439085e10d403d8459040e082425180ef0dda3454682810129d223c45a68bab1dfa307a080c45901d610e403d80ef0dda3454217846b09460d2c3ec810100061e0468b410181d610e403d845901de1bb4217820b041a01e49d0801f0156013c4be40ef8f72547a075c4a308b212fa03dc459094612fc0988439086a006437d820b041a09242358459040e015400f807900f603ac077831f265602b452f8f05123a373a077c439086a082c10682490d8103ae70a958511c236946c882a51b29015600c86fb002202ac2b989a2804f08fc02a813901d6009c2528643046e071ca2c87f12bba120c26c8187066a07b494580ef043a088c02885fd0eaa1da408282e0817f0d9c1ac832680ab009c3f880bf01de015205fc1010286159c05f84a5004e190c11b87f1024e2444825964a817f009c0758dd7047e041c05f86e302bd02fe0138483017e1da2083c1010906009c09381430fe23c642fe8dd7000a129432182372bba08fc0908483004e049c0a187f102023c642fe86432bba041a090c05d076e0bca083c2e104720412075c0eb2835040601384a50c8608dc0e39459047e120c354821d28361c443a987ba81df0114021964a81d708fc3dd40bf847e092a013c25300c6002c0778c2914e2009c0808483025e19143a280eb0439009e2528483097e120c25280ef004e094c11f80bf02710406077825300c6002c252848303aa227ca01854d046d03de2e78384804f088c01385fb28b103be25294390396094c031800b038a175c002823f0621009e10e82232562009a075c4a5292607ac11b40bf820e03bc2528101017e050c031800b06220012072c4812621020e041834081ab097c03440a98016062c65f80628107109420f83450106092c1d74083884a0a2a00ec01d045900e62c287c5007100760758641003a0a64114815a803b00740fe80eb003a105c05480f7038603542bc858501061f141f4809881ab007406380a18b0a1eea00ec01d0459015e178813109aa0d24253843a803b15e4075801d0382070c0f88417036e02842bf815d0b0a0a740988057254e09749d386ed00c227ec173405783e206dc0e081ef00ad020e24283ff04ca542c3f340398dda0984896401d807219042bc857f03ee0074281855b0aca0a7406a862b00760f1a00ec03903ee00742bf85850c8215e42e085c50b3a4b1c07281210642055c0414121872604ac2c58061024104ae14f82e081cb19042e0859d0b8a0fb409580a101ca4c72095c5c507da19042e085fd1bfe183c306860b03ee04ac4228351090a10dc92883432abd015e050801f0642265402b401d8072190420a801d07220c6c3e6815c882b00e414e81f72a9e586402881990bfa37fa14ec5030aca0a721c8c03901d60e4400f805103ed0e4600b8bfb0c8215e42ce8391030618acb0c855b0c290e4601c81f6816b3ffc1519180807302dc05a80eb0532027446680390b3a19042e195b107225864280878c82b7366c2bc862b01d60a642ce80a9082e58642ad83c708b611b40ad8bfa88174d4427243a98a2a226c44a83a8880714cc9cc400d82ee4242002c00500190a1e002828684c3001413041ad800a06b21fec00516810fee00295f087d3001468643d7800a4bea1eac00525090f460028a1a877f001462643bd800a334a1dac0051b010ec60028d70875f001455943a9800a17ba1d2c0051ae90e660028cda871b001468f438b800a34c21c4c0051ab10e1e0028d6a870b0014595436f800a357a1b6c00517b50da60028d3886bb001462b4357800a33ca1a9c005160d0d160028ce68683001459b433f800a2c7219ec00518c90cee0028c90866700145da4327800a323a192c005190d0c360028aea860b001460042fd800a2ea217bc00518390bce0028c3e85cf001461842e3800a331216fc00517dd0b360028d668597001455f42c5800a32f215fc00518ed0ade04b84ea819f14cc93340338066033a155c3050ad25462144c7bd2a361eea066c0cd02aa543a10fc0051a9a087c2bd8d3a843f087c1558b8705162adc1448d4101b61ef4283902b1a8e50c477f42b380362642155c0051a9a0a2c1538b170bc6351a153c6272482039a14ac7330f790a2e00285831a990a2600285751a990a161b0835d156909ee13d8b4301ba2d2213dc0d901b62ff2085c1430215098e12d8485249a0fa4a0f403f828600940058437071a062c03183892b36177c077803f082e098a0adc0b502b64b02116c583000a08b46be426f800a2e72128c0051a05091e3588bc484433ee48948e2f21d106fe0df8ded23961e848fe41bf8ece1e646f687a72399033e0679128827b00142aa4121800a173461840cf8f3a000a04cc0050e2614b202cc0cf0bed0096073854b0016018c244805905e2128cad78dd90d321a6c077841700490166073854b241e002c03180590c76189c04c864f0382552c3dc857b09d61bb4281953302424e9c9aa868100de01844fd8c348243376407340cb98721db460b4059800a039c2a5920f0016018c065813d037e13ac3898b41034637649d3853304de01640058063018206a40c181b703ed0166a0381c100b2)) (q (ReplayFast.packedGroup 6 0x2b60329231025d016e02d828c80af015c16f805b062102a619d80d701b60c8c1ea83b0811f372c0644057905a0e2a015c42b0151005e7198e04801b197c73040098eda35ea000c58300020bcc216827f00121dec25192ef26f2115c0ce8a9f095e045411882de8003485c12884a30002115c240833b001a1014ae083b4801b00042408297242e094400494fd2a0651044fd83f307da07d41a0841b1c89000614b800d04de485c12880090946234425f84c506820fb41f783e502ea3c4c16f8017000200ac4fd88f125925102015d4fd0d260bc40bd9374802f128c262829704a211ec3bd92d50d7238acac8833b0c6e1474108400da42e094400484a32b02120c57084bd02c2583c1f682f309720cec1da865d07f61542004d217001210b4006825105e616141da801704de560424181612c1e19741fd85510675005e0068585001210b4179921700560cec24082f1015a005a015c2f304a205f412c400d801210bc02b800d0056023c2f28d7a811f128cae280ee801b485c004842f00ae083c38981950242023c6828cfb0f720032047c175211a1db484887b91af5015e2c9808e80572b6cac08004802f005c02b82f1005603441f3408f801210b42179217024204ec08687330dda1c4c09f8c1716e633bc047958102c2546c32e8a690cd223347fe413f821a04fc3b69128827f2e6461c848302c2583c9368c8a8277083c004842d021a1ccc376842f242e0654843817502ee33ea019c7130065043636795aa80130024063858328ca4c142409217094e11541fb834704fe0fc43a482f304ce434c9ff90cc815b129caad4023842e02b432a83b5021a0b7c2488022821b0ed4095813a804706849108022815b016c16f821708420ed409f821700b60b7c1da8377084218e4222810d10d60e2c41d80ad0af204ea09fc9bd077904ee11a8138826b08bc12c412f8d5e4f2a08bcd550dfa31ea084c0dd148103ce02d857b00a215d404cc005012f17b42f28d5c80d715ec01d405b825e016c013823500a2020c08487bf07fa1c4c04c843d08860f240e790c702be0a5c39985a90a0e13fc37191f923fe01ac9d786a70816462c164916a80b709bc09a810900b60d5caee838d080e0e1a02dc05b021201441a0849b04a1016e09d80970902045c11d813f05e2016c0e381cd01e61d8c00f4117825e0ef41b38158812f0144aee82390212025c1a9814d07320d14247840d022d025e23d812f047201441a08259042e0ef40ba8096827704bc09d80d9067504ee19d812f028604ec1b9815b021e40720adc12f02760dcc028834104b236c440987ff09de15cc166413b827605662bb83b4827704d41d840dd81b603745ad413582120944aee812f00a214e4002826f08f6252c408885702120e2c1fe80c8825f04e409581278b0a0ed208bc951044d042612f812b076a161412f40e984b60c7c53794c31b2d025e310812e80a305640de8109012e049c057811700a2575c955952d0276110432185650b8a03a435c82e0824f575c0de864302b9045e08480972baa1174aeb81bd03ee56c40ad41098af6056204bc13502b205b4aeb85752a5a025c42492ab037a375c32185810f9a042409383c1022d049e0f08045024d045e3768dd72bae0454aea845f08a606f40ec85a903ee18b40428ec708020c745198117030e40f480890390b460ea20c3c7dd148104d695581bd02b254b4aeb813b088204d4aea845d02da15d404b88491bae061c0fb95b1019a042412480af034e06440e281b70396178461382751961072e81885090aca40ca0e2cc231a6e2abc65789b104ea168c81841918322308c5578caf136213ea0c8c191036f17845588d3d01b62e020c8d0130a12159480a4187837a0564a9695d702da025c4248dd70c8607840c3857b03fa10040d3819119c2178467141a79a0e17846844191870615ec2ba85650b8a03a435c80611a6e34d45578b7f01b608620c3d5d7037a190c022815d8f9a04220adc0af021105664248dd701a9025e0de80972bae04d408481592bba100c48c40998f7e02620abd2c709d601240fd412f901e1462095c23904a61ccc088927881c326f4070412983c6079c0ef8f9e824f10ec0fe41238b060ed2090c58d000903f66b080fd0009044610b83650779041e3dd85a6820b0d841ad83048203572c28b8511233503b696e85110a3646a2075c583059902b632e87c107f644ca055c49904ed029e20787811b1901ee0e18e8480f3000c3bf806280df405c0f4904880ab0f1406c8b5e809f0f8c5f140118946082c03d806f014e044400c86fb08d6082c104801113fe015405585690096013c4d185652b0615d4a6c80791b163aac19f40a780de01ec10584590412048c09480a701564bbc02580ed29b201e4002406f80de04a40ab80aa80f338946c581db1c9d01be22c84a3097e082c037822b09f231c2037c0190df601ec105820701d60404008807900de2f9413481911c2a02b451c8a5f144e298c0ba8f050c21040603d846b04161824307820d0412128c00f85650ad20d2c3ec8ee30b92000c7448e4f0b62018a075c0190df6082c106842701d6007c0558055134615d42bb810481d70824105807b29b211ac22c8207094601e40378be50696362c07580ef015a006437d86130c063cac2ac872111c229d2075c0eb1cfa0a8c73b40eb8412) (q (ReplayFast.packedGroup 6 0x2ca9d806282ab0feca4340db82aa00e60d38435007205ec67d403983221bb40d881b3030e07cc8438039034e06c40d98187080207c42179641086a05ec04280db048e0e8469387811b8a23a441b82c706f2160c97840db834e064437681b10366061c21a80da836706c40f88039034e10d4b20842f0802032c0ae8bad0c721eac61041b1834e10d40c886ed0e2600246208161225106be0ae8ad4835b1ba4a9d41a9971243ea08ec10f0239066e0cd911f02da444a0d3c19102aa1bb401c8575288a06840c887bc834344740be912c833705cc0be91108323160401c41558af600e208bc5ad0b56431205bd19d02da46a204ec17323350246048809d14ce0554546409d822e0d9c60340919856045c56a4039807210bc21580688073064409c80b7007205ec0bb83a48073064409c8039086a0394a20809d016e0bcc0f881c903361c4c1fe809112ba0e020cdc5850dd900e60c88139016e00e20c8c19101ca066c0758086833710d409e4191849610ea010c5170041061e369802082fb1454010408d811a00820bdc5e1004105e626f802082ef175401041758a2200820b9c50f004105be286802082db1424010416b8a3600820b0c6d500410576367802080ab050c02a4103886e098a015c103005505561af8284825f05542d0406580ca04ba0adc143054d05661458ab681ff16dc07f41018c4e4cec022923c81db008408092bd01d9008e1a0802305e5053e2f18020811f125c0cf808f0be20c22047c08f0f320af20a6cd05116231ba09fc30106f904ee0d68138826b16b42d590ba81bf47dc85f85c501bd04a685c85af2361049e1788481094611c2045c08b0041047632e811d204a013e0278bf080ab015406e8c4a82430484093411786ea0de41af8cb6821b07fc34380048213059c0b580fd83ee0422077c2d90dd900b6010802d223903ae1b983790609024e0ba817718a902263bf8ace80c30184010402789ba008609d8089059a03ac2528093004e00845c68b211aba37c41098c7b01ae0aa417c92191ad2330461a810d0dda0d8487a408981120b32075c09300422e34075956f1ab903ae677802716422f740498021171a20b468c84a1084e497c6ae8df118f5024e07780eb01262004677813f17b903be16680eb0b0603cc2ec806281d7009c5904093859a0e54044c027004204a40ca87131cb64232013c02711ca009c3898e5b2279009e01380890e661ee404340898112375c04985cf1ab9024e07580628113022416685751aa902260138d19059a2f746b487811b8a239c40080890b062b02044c021171a0f744d38cc12b2e33ba013c135059a1ee46aa8027277631ea013c2fb1ad2045c0108b8d01de06c40008cc0804303f42ba8021004e0db4049833f029e024c07e80212b020b2c0ac83b5004e0a1c1b6808907ba0b149f2814c8113024c010842d0111024e01080931bb23462049c02101fa18a4a028183181a49ec078801f02de5604013828707121db4165824b004a0afc23c800b06de0db42048383074e140c049885282b315dc07e414f905a3462044c0fd0042560416582e7067e0224062824b050e18a490781b31f4e093c15f414d867e0b2c17380c506f2022420d8fd2804300841b4857501fb0b342c08d6901fa0b3209fc82d07f2346207ec14d027e1ccc56095570cba35740a785e501f9053e3898e5b225d05360a694fb01ae546c0258027090604fc01d87330286053c2518bdd02b21c4c72d912f0cba0c5c18d93e7004a139c35295950351056609f814d004e53ec06b814f0286189c399924128ce001461a86ed021a03140448fb2829f053c5ea83dd1975053e0a78cc0829b0a54122413f8df6045caab813b2a36009c244803b040e2b045ee83dd1982128c17893e709ce1a940dd83ad004a565209dcd3b004300846b48581059904d62ba82cc804300840758ac0825305bca8d8178824f28f406e8b6a824306bc4ea411d823a13f452a411581ba2e3c06c8c7c821304a400240218e6612b401040ef821e1974084902481cf15d400240e5803a4eec06440db8e2644a200bc4812b2250643468016819304e40438733052502a639980d080130024682408781a2050c02b8341010e02a412f82508153050c1c5839501ce09bc2038258810f0e2c05482df092e021c02b8341087203443c086390f6623b440f80c9172a0ef2064c4a32a522b841288efd04dd02a604383b500ae0d0421c838b1bae009c25285f52a221954137925b06761e0c31a820304a2066c6df878f0932102417588e9232e0ef442e80c8810f03440a1825f076a034402b834101b60bcc1c58411028609441c180ef05f61204012826f010e0bc4054821904b1021e128814301de0094137847b0406036c1c5878109320e0c17983d1077a0f5c1af84950892216c42f82e905da0bbc40088551072021c12680e512960ec2043c47b07061044aa083a305860b043b586cd010e05ca077c38b04a21e0424c838301b60bcc19d8479049e04541de82eb01de112406c820504de009c16f411581b60e2c25181150caa375c16f82512bea0cea08ac2f304a20cec127836b07161e040a185a900161e3c137915301b21c5c82040ef892a0d5441f885e81b70bcc1c58143042e12341ba824b04a2039c09a826e81a3049c09c40c984060e0c0cd83d905d20bfc13995c72261) (ReplayFast.packedGroup 6 0x1a3432f8297023a3efc7e58ff3022e1e7a08ec6e102d9045e4119231118a03ec7fa85691f2609b470b83c90d6649847fc40fb8e6e1bcc19686af0e45011e0368046805f1a4c370802e815b0604978403d8b061b8436f811d086610a43468395022e05e416882db08021a4c3488679052e1f1401e916701be461c12b85650ac6208c83b80ad240100f609585390a7614f41fd83eb01f600f4137411d823a160c09141278c9a0cc2091c56505a2158c1a689b30779047608b8539023a160c091403d843e00f41d541238dbe04ac1fd825105be0fac07d801d04de0014047838b085a030c10f411d85b61a34370802102da3fca08bc6df0245044636f87bc81f3477c0ba8fec81d705bc89240dfa00a47cc0b791e881ab34cc1f08d20819f18e406740d381a63fcc0b68fea81a700840ba91dc81a3058c4c140cf881e25ea049c09316b500fe01f8fb28197044487f40c98196124c061826f08ee0cec16f863901920ef42328f1f076a15dc1d840c984be112c17989670af20ec2061c0c90185032e185825e81930c2c06a40c3818603242bc8138819315dc11a40c381860b7c249826f077a129c17882ab05e6032409c801d2b82008a064c477046a0dd4396929127ba12d2061c2df04de11dc1d883d30c72119406840b782560b7c0cf838a8167560407d867e813b469c8d9816f1fc5026e0738340811b039c1da407782ea05b47ea405f816e05f404e405da00605f47f8403f82fa3eba01ad00302e63fea00bd25b032651e2009c39d01bd002605f8013001210e4064805d006a005c00140358cb200d42bd80ce806b10e43c7869d263a14cc3bd86590286294c172803501764e640cd93b10d8a07e43c685750cda1d84386803f1ac2496c71b818508be047408792572b3900fe21c814304e200fc08b944a80bb017465a800280bb02fc00980090ef6071c02e84390021017621c86590d3a1c4c77a8193253602ec90583bb05b9004e00480130006017402f80770022551c00b40778192050c21a80db0e2606dc7dc8725029601dc813405f8026030c0e2405d8b0202fa009c0bf0b020024147853326aa4d7494380130dde10d425d81b72279004e0c684810192050c92d84bf036e036c87491291f721c9402f809b00264ab200bc7990f42442a008c0030f423c8a004c0bf094600449f380eb24b6050c38980170012482c02e81c9031202ca02ed36300ba0dcc06c817b172d01769f3808c801302fc251925b0e2612fc22d80c727ce4d8c0758143127a01740048373011a02ce3d3901e811b03742ba8c8280bb02fc81381470296193432590611f7202bc2af80d2802f02fc251925b0e26004425f845727ce4d8c075814301f206dc88590d7055a005c49e9027029609ec7dc85871659005e88580f921ae0ab40fc81ff1c8604bc846813f204d004607580bf0946496c194843901b6023424082f106fe005c059863b0d321c4c00881f700ba27ec06582212119004624082f109461a6421c81ef108a170c19c958d0c0e0044093408d8872036c07584a324b61c4c04680bf02863ee40a581c9a04e06262ba810e811b10e406d80bf24b6032c1bc80090f7216440468fbc81d702fc251925b0286120ca8d94fb0826062457080250e2656bc06d80eb036f032c1bc800881d7050c7dc8725263e161c2a78021223102fe0e481b701ca03241da80bf06e603ac251833327ca039421c8ae124b60d74072833d16b6101c19241c98e66021c0e481cb036e0ef49f281b701ca0cec1b582f28397032416f41c986b206dc072833a838f1dfc0e2c14300c5002e005806282c305847d941bb81960dd437f41b7828603520d9cd97063d06c621b80da8193050c0288063019254b42d480b28323050c2698090831b06340c88c4f06d6303a0c8c35906be300a064c1430486018caee80c8817f0ed405f8373077d0606004837b0dfd057e0cd80530bf102ce0a18180805f432c11e802f02be0a5c16d82d1036206cc0ba8021236206448b8919b0d1e1acca538721236640ec8d687552932199405991ab1bce1a1412a86f30632208c3be851e836705ec7e38fd71fc20ac43cc8fd51fc63f7c34894a70e421d54a4c8f8d1fba19940d980b31fb506ce35a806d047a1a1412a86f3104648c46c9877d04f906c60bb90cb053e06c47e38fd71fb601b435a816d1faa529c7c68e8704a906c635c81750042466c99987552365057e04b86ed02be036c062858f0009057e0af81751dd246ca0c8d1af0f3246c2017c02f0dda4dec0c8815f00423ba48d3419181b61b720afcee91fc500be35d90cb052e0b6c168802f1f8e057c7ea80410d1615947c881910dca1a343478fdb1fbe069c2b18fdc834f08f435780650de620bc41a85252879064616d87551fc5057e9b894a70aca1c843a88f8d1f223f747ed825524660192017c2d1052e00840c8802f034e45ba017c29705a2064401086bb012e432c11e81a70aca1d5483686e50d1a057c81c8563005d057e35d87552932468c3cc91a50dca1a348cf865f0aca3be4168817b012e05dc0d8800502be2ca42a485b30c7d06c68368297086e10c493091a1069a1abc03283370de620d42928c98834f1d549b841918042025c86591a722f24dc4a5385650e421d44821906f005f00bc3f187e1254a48c412a80652375045e587819881bf045c06f41878c4e)))) (q (q (ReplayFast.packedGroup 6 0x12c03481c3085e036c0fb8575258e019c2c08575258e1c4c3de806d027d01a62c1804b80d2097c034804b027101a603480a1157901a6034802b8056032410b40838dda10c40038082812705ac01091e6810701bc0dc86e480df1bb4003926680db06ec97840679f560084878405180a20152032d0c10b5e47ea02ac78f0112000a027cac5148a038c54340478b0a160409c80470496012e05f813c808f15dc002857d012d00966b0802480834f1caee831101ee132a01ec135025100be2398216802702441bb8ad4800f004c00380c7007a1b8400986930d221a343478297005e47a49019167008252544119231008e41dc2b2856901be47cc90082d3237a516c8c34047a3d20a5c8de804701be47cc16991870d6a385a023c2970ac64804032918705a60084802402f807a004c00386930d221a3434786df0dc20a5c0258093009e00bc865806f23660274411806705a648c496b91790536011c8e1402f81261b7c009803d0d1a1a3c37086910d26001c025802f01d63ef2017c04f01261b7c009803d0106160c346868f0dc21a44349800700960a5c16990ed21b61e7c3ac882323f248c413683cb21823994017404f81261b7c009803d010615d4370868f0d1a1a44349800700960a5c06a80ad1ae614f40888823246223140368569009e0b4c0b4903501f6413a027c6e100261b7c347868d0d221a4c003803d0096020c2ba809301aa02b46b9853d052e0444411923100da04341818569118a048c027839d00aa4492086d15f205e05bc0864111823a1e7c0b79067205e04360b48fc4815b1b8400986df0d1e1a343488693000e00f402580830aea024c06a82970e6e02b441792a50f3e419c2b4916881ab1a4c34890cb20de02740b483eb0296410a056c0930dbe004c01e80830aea1b84347868d0d221a4c003804b0e6e01b42b4804f22d205a41f5814b209d01b600986930dc20a5c83a906702de1e7c7ca882305a64b5c834806d0536011c83d4093802600f434786910125020e09d80830af200741fd40938f4e47b202ac0070d1a1a3c36f86f30e6e1ab41da8d05029a1c8c2c1846f1509012e2b2856300960b4c3d3813e80970a5c1a6823300aa012c8a49179231646241ce83030e6e313c4588d048097024c05686af00ca012c13c93b1079a41ea056d1bf240a41e43cd826d240e0f2c9d890c2812720bc41892a5118e01bc3cf80fb22d101be8659637238101568bf91a720e647ac07d886100c9011e32d865f26ca1e44023404fa3ea05bc803404b8d5e0194a3d9050807b1b8400980070d261a4434691c523a646648ad82970f3e208c462803d05a600847f4403da2fa03ec8ea85630ad2051a017c3c30159009e2b096028027013c088868f0d1a004c003802709064bbc025402782221a340098e910dc200ec00386930d1e009c02a804a804f044400980070d1a1a3c01384a10095009e0888007097e160c2ba81110d1e1a3400980070d261154240802f007a009c025c533005100f6003868d0d1e196c32f878b005100be08780050b760654087806f01261624090402782e2070c16983f48027013c2ba8583004e001c349868d0d1e1b7c3de801307860434144802f007a012c087801b161e12040d9404b8d261a4434783eb08a20d3c645403d815e107c00240138dbe013c2ba80270dc2001c349868d0d1e004c022804b029200bc2ba85830d261a4434783eb1e5600f41ce81811f4d004e36f87bd009e15d42c1863d004e1b8400386930d1a1a3c32d865f1e82052401780d502ce058c093855b102e018c3c58013072d035600386930cb606640cb94fb043612f40128c6d2b5e4a6c06a82dc80ab3d34189404f8dbe1eea013c6df0f76009c00386930d1a1b7c3de86610aea160c00386910dbe1b843658f2b025603540878099015e044c02782bb21de407c00493e500a9035616986df1e56001c370951b29f612f47328bc30a66035400483ce829714f41838c82805f1ef43308a68804f052c36f86e1000e1a4c348868f052e04ac16983b50aea35cc88080270a7a05e40c4802f21be41640b6832b2206158c1a68cca805f19e4865802f232a45b48358563034e464a0c4c56502d205b482241818042433a0a5c6df000e1a4c347814b0dc21b7c3478691076a160c56a81810f4e00f601e85650e4906063d3868f0d26435c16986df0dc21a3c348800722320e6c1da85750b0635cc3478027211a399420c84091a8a4de4692414b9a0a0526a3c92190f79051e8e3917d22b61d6483841238246402209fd009004247b2097d1af02da468a095cfad00424402091d1ed02de47e208bc11702ea00848f141179ff605b47f8403d807a3fbc0b68ff6807b05d401091e0805f46340b6918e800f1a3416d802f024604ac00381491f69001e0958123022e00bc168868d0ac6001c197832b2309001e08b856505a2158c1a680070dc204bc01e8027152504be09785750b062a42097c1390af20b8a095c0070dc2008408b8123000e00bc16882db0d260a5c7d38fa90f3e208c91880650ac63eda091c1170aca0b6c7c786e10042001e08b8565005e1a44091873b0246045c01782d10d261a443469115219e438418180070ac6445a091c2db0d223eba08bc1230d22045c88841238d22045c16d8faf0dc205d208ed15f0f3e47ca08bc6e1004200bc16882db0d26) (ReplayFast.packedGroup 6 0x7fc0fe81c1030a0834020802300d758ac00e80670ac101760558062809f013c02e80dd01b22e4202ec04f01ba320a02cc27b14d500fe0188062807700ec0b580211e6100ee6d2817d1b3900ce02b83de805f015c9d892c701f900ae0158ff902e64002015c17502d647ba001c02f022e000406987370005009e35b8072804b009c0ba8024804f3f5c0b98fd88033024c02e4003805605b407c4001808e01a404c8d87033600046c380188003361c02384f30002000c05183930a09006600c806b007d00660b5803e800300c43de80330dda00044ca80390cba1bec00c801d00ce00ec24088d1072654149d08009004e03f40fe84350976059453a83150b9900e602c919d00423f62019c00500021bb40198fb303ce01aca8390868067001400086ed006206bc0458995007d000601886ed000202940628039012a03fc0df4001814a0ae4376819b018a00e403084f30ab6000c000820908ce118458d8032814b031401c82b90dda07e4ad68075033501c61b28a6080d700848894069872601ca029d3ef0542014c0ff403380e20ad4060402b81f200847fa401186f60d94525400f8006004405d80af000f015c27540038006004405d804b014600c40038069016e00cc6d485bd03f2015c023855b03620b3c015875b00d606a4007822b014900ce03480b9036200ca05cc0bb015e07e420b820d0b6a01ac2ad80a4816f02ec21c80c71e8207e4033812c80d302dc2cd85b300d207cc05d804b0a0202e405f876f2b5e52ba05cc1f3037d01a603580b70bfa31d403440b783e6028c05b81850eb902de05d806b0ab60834052c0010341001e00180110176066a001c047002202ec00386e50d7601bc16d80030f42440a008c011017201c403a80a5009602dc0cd401181b6030c02281f9016203242de8011019f1aec0238072819302c406480cb808e1bb2064c0db0162057a061c0310046030205fc3b90e2502e605f80310172036c88140bf854200c405c87a9223d02e602480750a42030205bc5c50d720492059c06b00e601bc0d54037806e0a42056c1150eda0482055c07300de1692054c74f0726505405d8072814316f40df409f856a13aa000c127000102761538000811f04040004087aa760002042c15b0001020e0558000810305a40004077a9f60002035c63b000101a6327800080cf193400040618c96000202dc625000101660b5817d1fa9015e2ba8000808301ac00040318b060002015c56312f1008e2bd8000803b14c40304001803a000402c81a28003008c02c802b020e485c02b84bb000201641da806900b604e2015c19d00820074251802a8003007400080690272560400280590062062c14488e4806301a402c80010272560400280e50e260ff4033400180020d02015c059020d000602c801d283a0074072833b04a200741378001005601641da80690272101417980832b79000600e8069027201dc00080e5005600c4179826b288227ea018c01d00b200c203bc01d00b200c41de80e500b20ed4082802b26820bca02dc0b7215100ae02c802b0d7a016c039c6ed000e1b9202dc0690afe04e2017c02f00ee466a015c02b00e60b6c02d4073805601649fe406d8942486c468404180b20ed402082df121a0ef2015c05900d204e4015805b00da01cc042958109060bcc16b80b307f6197404090f6810b01cc015805b04de020e179804105be10b42198439071609440478340810301641da833b06b60ef2039c7bf00da016406583b480db016c0348139010201cc16b806d1b061cf2036c059076a01a409c833b00da0a2c1b892f880db010403482df00e6016c09c9467000210e4128838b0682023c137806d08d10206346805901023c7438786f72b660072040c0592b860072039c02b05e501b602c87ba80b7007402bc05928c900be03b80211fad00ae02c87bb01010076020806902720a2c16f849300460944017802b010e0e2c35f8341003a0cec1b880ce805701a409c858500d204e414583b50f82015c061802a80af1f0401183b500d20944017804105be18e409c828b08ca0ef4098838f0057054c19d402380d2010416f863902720a2c02b802b00b20ed401180c9013e112c19d85450779016603480a8805700ac02bc06902720a2c02082df0716015c08c826e80af021c39987c1010e1ccc034813900ae0d04395943502a90106020805a804b05ac8d4401f80d202140a1951b00e6039c0c3806d003e12ec0f7800b0c4e061c325951b0306358401294fb0906081c2ba857b1e4200ec02c401f80e6039c0a180850016189c03680091ac2120c10381fd003e15ec01d856101d901ce2bd808a80db002c217938080d3011c149401fa4fa505c44f80f102c64c8c00f81c10015019e32e83fb225d017e05c836306f63352025c04b0386017c2188171197e02bc03380c70c9a00ec4688dd9242e04cc0cc806d1095019e034805f009605c4057843103861604041803b00e601b43268067225901ce02581c30aea017c2188157033501b62ad85b9131258f2034c04b038656e40d64067809605f402f81c30aea10c40ab87a92201017e025857500d2070c033842b1ac205049b3962b03fa160402295ad056633dc041850300e6226434088910db64cb40a28a3300bd019e025857500d2070c03381fd197e2cb4ad68627054e0094241867280cf)) (q (ReplayFast.packedGroup 6 0x111cacf885d10e60f6c624802f033a09cc00e8015089d000600280110002008c018800d001631d4003400d98ea3ef2000c1d90002008c4168025097a008401480cb02c100160118057001a001410f400d895a31d4006922102a206740118006801b2034435802b005a0032000c01f000100ce023808c8063022c000402f9c760002016ca79000100ae9818000805300c4062402782360002012c0471a65006e0238d048033011c5c24013808e2d92008c047173d003e1bd8000801b011c6b9400b800200c400c800f25a100060118000800b000c04c400180622b2c02b80010006053c002400182b200c4565802b006200bc00040098046012a000c031095a0274522803114ba011c018800900022b5402b8ac502320384187842308322a1c013927314e9002602380310012000456a84ad00ae2b141878a87001a0d94008800b02320384545841902062a22006c031001211dc10184ad001a015c5628281096a21ac4368801124a004c0188047243a488456a82410049004e0238031095a0034004847715aa12d443787db10d64874525871f270a0a0c3d8873f149e018c3bd807b02b9002601884ad013a2912000c03100ae035c5628001092600244e0840f006500260238031095a027456a8a37278e28fc02a8083255628ea000c031095a027400080291485000602380310922015c256809d021e0024587801b01ae2b54562862305022704a2e837706ca1004207880d244248740168a6500261bec0a8957b033a018c0118000805b00c402b809d021e29d41558a9a8013011c018805701ae2b545628009005a124401a84770c460a044e0945d06ca103c20c880d153a2a2490e80f4806b011c018802d0012015c256809d021e2b5451e8035147e063cada8a3a806b00c4256809d005a079451e402d8062035c256809d00ae2b14249802d138228dc017d3c700a100b6018840f083229349e38a9c8013011c01884ad013a035c56a802d092600bc1bb8008806700c40e98a5c801300c4256809d00ae2b141408a37278e015421d8008805b011c01884ad013a2b5402b8ac5092200bc1bb8281005a290a017c03100ae2b1451c895b14c500b6011817a8053011c0188491095a00ac04e8057158a187c56a8029122629140168281096a21ac4369221243a20040128214805b011c0188057158a2b541878a8706ee017c53a82f105562ab4207840713824a24551402b80ae17940024029806204da013c031149a2a74ada8a62801306f40044025ab4600da010c047188100760238b4c8017011c00540198006021200bc03100060272009c48501d1003624f803109262942000c733000e02ac0ae8001224d002600481fc801706440188ad5001a01c40484007803a004c0188007002e42a40ec80c50032002c16781d9018a0a5c016856300ea39ac89690ed21fe436c89c81d1205500660ec80130062001c00b8019008a05fc0164019803242a200ec0170012026a00cd10f03ba4242005c00b05aa0312003c0170092001a00bc013002e006401a816b02ea47c200cc02f0031005e009801900661e5a00ac0470155004e0098047006242a42d6805c8027011c01880cf0156018c0378064801f0054021808e801b0a5c0c88012801707c4004c003008e1ef4011805700120adc0d0400980124bdc023803100c601bc1d94009801e021c279839e800700240018031044a018a004c057001a000c00b803100d6018c0058b0f021e0334240934311a21e3c0048601007a4bdc95f400d8006005c0188063001a02c40bb400d800600c40318177002e02ec001806b001a0074012878f00120082012c01700d6011c90b8713208e4dd4719806c803b000c00b803100d6031c0058047009e1204a2588d1015208043c781be801b005c05d8003006201ac031800b001a00740048021004a042c03e8058804b120426b811e804341043d09036803b000c00b806b001a196c05d84a1036a01b405e8f392a49005e00e8017085e485c6ec81ff01a207f200bc01700061e3a00bc017000600840118031004a00ac00480888043015c00e802103ee008c9634021804215949a14021803a015c0018023013d007600b8003003a009c030806700ae008c2ad85650076376c0108331268607f408493b100fe01b40eb40278046031c010c047002e00c42178039001206bc001896f011247940109000802f009c0018016804f011c011806e802f00c403c4003808e016c011804b0062009c05980ab0dda16d421c80530052005c077805701da000c0048ad48053016c02380230dda10e4059860f0bfa02ac03780270082015c17a802901020132014c05b008e008c05986ed0872014c02b8069015616d40398ef500de012c018944b00ee04bc0048f2b005101de02d804700461bb421c805700d2512c03b804b00624bc405680092039016e011805b0126003c279819a8127015c295944480d710e406d405b808e024c0188ad500b610d421c806b289a29d4368871325e2458c8da82af1ffd024e02d8435085e0024af0805b085e00245c4406b8126016c2178439086a011c035409380b610bc0048023007101ae3898031003a4e8456a92f114ea1b4405a91b480b70254035805b0126021a035c1ff03fa070404a8185041a0104011962b00d6006204ac1fd03fe015c3898023258e028400e409380ae) (q (ReplayFast.packedGroup 2 0x400280070136000c011804b02f62e045bb8639093e003c0534007804605dc01f4001800a00040198017000e00fc0048013004e2efa004c003000e00fc00b8019228a4fb44bf88ef004a006c439844b005e0072003c00700120092003c01700060064248840f0c721e040f280230f66069400d88e911de) (ReplayFast.packedGroup 0 0x380f3004600040bd8be88003008c0008017012e026a000c023012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34347 : (runProg 6 (evenMask 217) (s34347,get4 s34347 0) p34347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h60 h62 h63 h64 h80 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34347 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,Z6872,(R u1 Z3 1)⟩,⟨Z618,(R (R Z4583 u62 62) u126 126),(R Z7845 u64 64),Z618⟩,⟨Z1413,Z5322,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6120,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3642,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z130 65)⟩,⟨Z968,(R Z4806 u106 106),Z968,Z968⟩,⟨(R u93 Z1528 93),Z5477,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z290,Z3995,(R (R Z7434 u16 16) u80 80),Z290⟩,⟨Z1107,Z4979,Z1107,Z1107⟩,⟨(R u103 Z1808 103),Z5643,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2757,(R Z6470 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z483,Z4278,Z7620,Z483⟩,⟨Z1226,(R Z5141 u106 106),Z1226,Z1226⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5864 u62 62) u126 126),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6704,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3467,(R (R Z6937 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z720 u80 80),(R (R Z4704 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1430,(R (R Z5361 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u45 Z2336 45),Z6164,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z174,Z3758,(R (R (R Z7295 u16 16) u80 80) u88 88),Z174⟩,⟨Z994,Z4833,Z994,Z994⟩,⟨(R u93 Z1580 93),Z5522,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z328,Z4062,(R (R Z7456 u16 16) u80 80),Z328⟩,⟨(R Z1144 u88 88),(R (R Z5019 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1848,(R (R Z5678 u62 62) u126 126),Z1848,Z1848⟩,⟨(R u63 Z2805 63),Z6518,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z519,Z4334,(R Z7648 u88 88),Z519⟩,⟨Z1327,Z5193,Z1327,Z1327⟩,⟨(R u44 Z2150 44),Z5994,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6766,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3534,(R Z6980 u88 88),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4758,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1464 u124 124),(R (R Z5413 u62 62) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6212,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z190,Z3816,(R Z7369 u64 64),Z190⟩,⟨Z1010,(R (R Z4866 u62 62) u126 126),Z1010,Z1010⟩,⟨(R Z1654 u88 88),(R (R Z5549 u62 62) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2613 113),Z6388,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z347,Z4138,(R Z7489 u88 88),Z347⟩,⟨Z1173,Z5068,Z1173,Z1173⟩,⟨(R Z1946 u40 40),(R (R Z5723 u62 62) u126 126),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6562,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z547,(R Z4394 u106 106),(R (R Z7686 u64 64) u88 88),Z547⟩,⟨Z1356,(R Z5240 u106 106),Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z6036,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3314 u126 126) u127 127),Z6801,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R (R Z7079 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z923,Z4785,Z923,Z923⟩,⟨(R u93 Z1491 93),(R Z5447 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),Z6256,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z265,Z3875,(R (R Z7413 u16 16) u80 80),Z265⟩,⟨(R Z1038 u88 88),Z4932,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1734,Z5598,Z1734,Z1734⟩,⟨Z2670,Z6428,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z408 1),Z4206,Z7552,(R u1 Z408 1)⟩,⟨Z1208,(R Z5108 u106 106),Z1208,Z1208⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5775,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u113 Z2934 113),Z6656,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z573,Z4490,Z7738,Z573⟩,⟨Z1388,Z5280,Z1388,Z1388⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6080,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3351,(R Z6827 u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R Z6882 u64 64),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4614 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1417 60),Z5330,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2321 109),Z6130,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z158,Z3649,(R (R Z7197 u16 16) u80 80),Z158⟩,⟨Z979,Z4813,Z979,Z979⟩,⟨(R u93 Z1534 93),(R Z5490 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2531 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z294,Z4012,(R (R Z7440 u16 16) u80 80),Z294⟩,⟨Z1116,(R (R Z4989 u62 62) u126 126),Z1116,Z1116⟩,⟨(R u44 Z1820 44),(R Z5656 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2776,(R Z6478 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z496,Z4300,(R Z7629 u64 64),Z496⟩,⟨(R u93 Z1286 93),Z5148,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2068 104),Z5962,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3045,(R Z6712 u64 64),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R (R Z6944 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z745 u16 16),Z4737,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1441,Z5368,Z1441,Z1441⟩,⟨(R u109 Z2364 109),Z6180,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z178,Z3763,(R (R (R Z7306 u16 16) u64 64) u80 80),Z178⟩,⟨Z998,(R Z4842 u106 106),Z998,Z998⟩,⟨(R u93 Z1591 93),Z5527,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2579 49),(R Z6356 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z332,Z4084,(R (R Z7476 u16 16) u80 80),Z332⟩,⟨Z1148,(R Z5036 u106 106),Z1148,Z1148⟩,⟨(R u104 Z1856 104),Z5693,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u103 Z2819 103),Z6528,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z531,Z4354,(R Z7654 u88 88),Z531⟩,⟨Z1333,Z5203,Z1333,Z1333⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨(R u60 (R u44 Z3072 44) 60),(R (R Z6780 u16 16) u80 80),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3542,Z6987,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4769,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1470 29),Z5421,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6220,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z194,Z3823,(R (R Z7398 u16 16) u80 80),Z194⟩,⟨Z1017,(R Z4885 u106 106),Z1017,Z1017⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5566 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),Z6396,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z4155,(R Z7500 u64 64),Z359⟩,⟨(R Z1195 u88 88),Z5079,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 Z1954 104),(R (R Z5741 u62 62) u126 126),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2871,Z6578,Z2871,Z2871⟩⟩,⟨⟨Z554,Z4406,Z7718,Z554⟩,⟨Z1360,Z5253,Z1360,Z1360⟩,⟨Z2241,Z6046,Z2241,Z2241⟩,⟨Z3318,Z6807,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R Z7106 u64 64),(R u1 Z102 1)⟩,⟨Z930,Z4789,Z930,Z930⟩,⟨(R u93 Z1495 93),(R Z5457 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),Z6272,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z275,Z3883,(R (R Z7420 u16 16) u80 80),Z275⟩,⟨Z1042,Z4946,Z1042,Z1042⟩,⟨(R Z1759 u106 106),(R (R Z5606 u62 62) u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2677,Z6436,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z446 65),Z4230,(R Z7563 u64 64),(R u65 Z446 65)⟩,⟨Z1212,Z5117,Z1212,Z1212⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5784 u62 62) u126 126),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u60 Z2950 60),Z6664,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4507 u62 62) u126 126),(R Z7762 u64 64),(R u44 Z581 44)⟩,⟨Z1393,(R (R (R Z5296 u62 62) u106 106) u126 126),Z1393,Z1393⟩,⟨(R u44 Z2260 44),Z6090,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3357,(R Z6838 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R Z6905 u88 88),(R u65 Z19 65)⟩,⟨(R Z692 u16 16),(R (R (R Z4666 u62 62) u106 106) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1422 60),(R (R Z5338 u62 62) u126 126),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2325 109),Z6146,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z162,Z3675,(R (R (R Z7201 u16 16) u64 64) u80 80),Z162⟩,⟨Z985,Z4817,Z985,Z985⟩,⟨(R u29 Z1556 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z298,Z4034,(R (R Z7444 u16 16) u80 80),Z298⟩,⟨Z1121,(R (R Z5000 u62 62) u126 126),Z1121,Z1121⟩,⟨(R u44 Z1827 44),Z5663,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2783,(R (R Z6490 u64 64) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z506,Z4316,(R Z7637 u88 88),Z506⟩,⟨(R u93 Z1299 93),(R (R Z5163 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 Z2073 104),Z5978,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z3049 u124 124),(R Z6736 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,Z6961,(R u1 Z37 1)⟩,⟨Z750,(R Z4744 u106 106),Z750,Z750⟩,⟨Z1447,Z5377,Z1447,Z1447⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6188 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z182,Z3774,Z7323,Z182⟩,⟨Z1002,(R Z4852 u106 106),Z1002,Z1002⟩,⟨(R Z1628 u64 64),(R Z5535 u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2589 49),Z6364,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4115 u62 62) u126 126),(R (R Z7481 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1160,Z5043,Z1160,Z1160⟩,⟨(R Z1868 u108 108),(R (R Z5700 u62 62) u126 126),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2835 u127 127),Z6546,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z537,(R (R Z4364 u62 62) u126 126),(R Z7658 u88 88),Z537⟩,⟨Z1345,Z5213,Z1345,Z1345⟩,⟨Z2209,Z6018,Z2209,Z2209⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6784 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,(R Z7067 u64 64),(R u65 Z69 65)⟩,⟨Z904,Z4773,Z904,Z904⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5429 u62 62) u126 126),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2490 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,(R (R Z7402 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1024,Z4894,Z1024,Z1024⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5577,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2646 60),(R Z6404 u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4166,(R Z7509 u88 88),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1199 u88 88),Z5090,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z1965 104),(R Z5754 u106 106),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2878 104),Z6586,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z559,Z4422,Z7724,Z559⟩,⟨Z1376,Z5264,Z1376,Z1376⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z6056 u88 88),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3323,(R Z6817 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R Z7127 u64 64),(R u65 Z116 65)⟩,⟨Z934,Z4794,Z934,Z934⟩,⟨(R u93 Z1499 93),Z5464,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),Z6288,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z282,Z3976,(R (R (R Z7424 u16 16) u80 80) u88 88),Z282⟩,⟨(R u93 Z1070 93),Z4954,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1763 u106 106),(R Z5618 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2681,(R Z6446 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z460,Z4256,(R Z7569 u88 88),Z460⟩,⟨Z1216,Z5122,Z1216,Z1216⟩,⟨(R u103 Z2029 103),(R (R Z5809 u62 62) u126 126),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6676,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z599,(R Z4527 u106 106),(R Z7786 u64 64),Z599⟩,⟨Z1402,(R (R Z5308 u62 62) u126 126),Z1402,Z1402⟩,⟨(R u45 Z2297 45),(R Z6098 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3375,(R Z6847 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R (R Z6932 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z696,(R (R Z4687 u62 62) u126 126),Z696,Z696⟩,⟨(R u60 Z1426 60),(R Z5356 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2330 45),Z6156,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z166,Z3735,(R (R Z7237 u64 64) u88 88),Z166⟩,⟨Z990,Z4822,Z990,Z990⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5514 u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2555 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z305,Z4054,(R (R Z7450 u16 16) u80 80),Z305⟩,⟨Z1139,(R Z5014 u106 106),Z1139,Z1139⟩,⟨Z1834,(R (R Z5670 u62 62) u126 126),Z1834,Z1834⟩,⟨Z2787,Z6498,Z2787,Z2787⟩⟩,⟨⟨(R Z510 u106 106),Z4326,(R (R Z7642 u64 64) u88 88),(R Z510 u106 106)⟩,⟨Z1315,(R (R (R Z5176 u62 62) u106 106) u126 126),Z1315,Z1315⟩,⟨(R u104 Z2082 104),Z5986,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6750,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,(R Z6972 u88 88),(R u1 Z41 1)⟩,⟨(R Z774 u80 80),Z4752,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1456,(R (R (R Z5401 u62 62) u106 106) u126 126),Z1456,Z1456⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6196,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z186,Z3800,(R Z7334 u88 88),Z186⟩,⟨Z1006,Z4859,Z1006,Z1006⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5540 u62 62) u126 126),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),Z6380,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z343,Z4130,(R (R (R Z7485 u16 16) u64 64) u80 80),Z343⟩,⟨Z1169,(R (R Z5052 u62 62) u126 126),Z1169,Z1169⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨Z2847,Z6554,Z2847,Z2847⟩⟩,⟨⟨Z543,Z4382,(R (R Z7677 u64 64) u88 88),Z543⟩,⟨Z1352,(R (R Z5220 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2232,(R Z6026 u64 64),Z2232,Z2232⟩,⟨Z3310,(R (R Z6790 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R (R Z7071 u16 16) u80 80),Z88⟩,⟨Z908,Z4779,Z908,Z908⟩,⟨(R u93 Z1487 93),Z5439,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),(R Z6246 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,Z3860,(R (R Z7409 u16 16) u80 80),Z261⟩,⟨Z1031,Z4916,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5588,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2660,Z6412,Z2660,Z2660⟩⟩,⟨⟨(R u104 Z386 104),Z4190,Z7517,(R u104 Z386 104)⟩,⟨Z1204,Z5096,Z1204,Z1204⟩,⟨Z1975,(R Z5769 u106 106),Z1975,Z1975⟩,⟨(R u49 Z2895 49),Z6594,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z565,Z4450,(R Z7731 u64 64),Z565⟩,⟨Z1382,Z5271,Z1382,Z1382⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6064,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3333,(R Z6823 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z7169 u64 64),(R u65 Z126 65)⟩,⟨Z958,Z4800,Z958,Z958⟩,⟨(R u29 Z1505 29),Z5469,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,(R (R Z6300 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z286,Z3988,(R (R (R Z7430 u16 16) u80 80) u88 88),Z286⟩,⟨(R u93 Z1083 93),(R Z4972 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1788 u39 39),(R Z5633 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2731,(R Z6454 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z475,Z4266,(R (R Z7577 u64 64) u88 88),Z475⟩,⟨Z1220,Z5132,Z1220,Z1220⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R (R Z5845 u62 62) u106 106) u126 126),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6692,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4556,(R Z7795 u64 64),(R (R Z614 u80 80) u108 108)⟩,⟨Z1409,Z5316,Z1409,Z1409⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6110 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3385,Z6854,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,(R Z6873 u64 64),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4584 u62 62) u126 126),(R Z7847 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,Z5323,Z1414,Z1414⟩,⟨(R u109 Z2317 109),(R Z6122 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z139,Z3644,(R (R Z7191 u16 16) u80 80),Z139⟩,⟨Z969,Z4807,Z969,Z969⟩,⟨(R u93 Z1529 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2528 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z291,Z4006,(R (R Z7435 u16 16) u80 80),Z291⟩,⟨Z1108,Z4980,Z1108,Z1108⟩,⟨(R u103 Z1809 103),(R (R Z5645 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2764,(R Z6472 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z486,Z4280,(R Z7622 u64 64),Z486⟩,⟨(R u29 Z1255 29),Z5142,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5954,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u60 Z3009 60),(R Z6706 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R (R Z6940 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z721 u80 80),(R (R Z4714 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u60 Z1431 60),Z5363,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2338 45),Z6170,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z175,Z3759,(R (R Z7296 u16 16) u80 80),Z175⟩,⟨Z995,(R (R Z4836 u62 62) u126 126),Z995,Z995⟩,⟨(R u93 Z1581 93),Z5523,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),Z6350,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z329,Z4066,(R (R Z7459 u16 16) u80 80),Z329⟩,⟨(R Z1145 u88 88),(R Z5022 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1850 104),(R Z5687 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2810 u39 39),Z6520,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z522,Z4336,(R Z7649 u88 88),Z522⟩,⟨Z1328,Z5194,Z1328,Z1328⟩,⟨(R u44 Z2151 44),Z5996,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6770,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,(R (R Z6981 u64 64) u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4761 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1465 u124 124),Z5418,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2421 109),Z6214,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z191,Z3817,(R Z7394 u64 64),Z191⟩,⟨Z1011,Z4872,Z1011,Z1011⟩,⟨(R Z1655 u80 80),(R Z5552 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2614 113),Z6390,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,Z4146,Z7490,Z353⟩,⟨Z1187,Z5073,Z1187,Z1187⟩,⟨(R Z1947 u40 40),(R Z5732 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2867,Z6564,Z2867,Z2867⟩⟩,⟨⟨Z548,(R Z4396 u106 106),(R (R Z7687 u64 64) u88 88),Z548⟩,⟨Z1357,Z5242,Z1357,Z1357⟩,⟨(R Z2238 u108 108),Z6038,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6803,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,(R (R Z7080 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z924,Z4786,Z924,Z924⟩,⟨(R u93 Z1492 93),Z5448,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),Z6258,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z267,Z3880,(R (R Z7417 u16 16) u80 80),Z267⟩,⟨Z1039,(R (R Z4935 u62 62) u126 126),Z1039,Z1039⟩,⟨Z1735,(R Z5601 u106 106),Z1735,Z1735⟩,⟨Z2673,Z6430,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z434 65),Z4210,Z7554,(R u65 Z434 65)⟩,⟨Z1209,Z5109,Z1209,Z1209⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5777 u62 62) u126 126),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2939 113),Z6658,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u44 Z574 44),Z4492,(R Z7740 u64 64),(R u44 Z574 44)⟩,⟨Z1389,(R (R Z5283 u62 62) u126 126),Z1389,Z1389⟩,⟨(R u44 Z2257 44),Z6082,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3352,(R (R Z6828 u64 64) u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3427,(R (R Z6886 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4615 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1418,(R Z5333 u106 106),Z1418,Z1418⟩,⟨(R u109 Z2322 109),Z6132,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z159,Z3651,(R (R Z7198 u16 16) u80 80),Z159⟩,⟨Z980,Z4814,Z980,Z980⟩,⟨Z1553,(R (R (R Z5492 u62 62) u106 106) u126 126),Z1553,Z1553⟩,⟨(R u49 Z2532 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z295,Z4016,(R (R Z7441 u16 16) u80 80),Z295⟩,⟨Z1117,Z4991,Z1117,Z1117⟩,⟨Z1821,Z5657,Z1821,Z1821⟩,⟨Z2779,(R Z6480 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z497,(R (R Z4306 u62 62) u126 126),(R Z7631 u64 64),Z497⟩,⟨(R u93 Z1287 93),(R Z5150 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 Z2069 104),(R (R Z5970 u16 16) u80 80),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6716 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R Z746 u16 16),Z4739,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1442,Z5369,Z1442,Z1442⟩,⟨(R (R Z2381 u106 106) u126 126),Z6182,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z179,Z3764,Z7311,Z179⟩,⟨Z999,Z4844,Z999,Z999⟩,⟨(R u93 Z1593 93),Z5528,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),Z6358,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4086,(R (R Z7477 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1154,(R Z5037 u106 106),Z1154,Z1154⟩,⟨(R u104 Z1857 104),Z5694,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2820,(R Z6532 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z534,Z4356,(R Z7655 u88 88),Z534⟩,⟨Z1335,Z5204,Z1335,Z1335⟩,⟨(R u44 Z2197 44),Z6012,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,Z6989,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4770,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1473 29),Z5422,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u104 Z2469 104),Z6224,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3824,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z195 1)⟩,⟨Z1018,(R (R (R Z4887 u62 62) u106 106) u126 126),Z1018,Z1018⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5568 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R Z6398 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z365,Z4156,(R Z7501 u88 88),Z365⟩,⟨(R Z1196 u88 88),(R Z5081 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,Z5743,Z1957,Z1957⟩,⟨(R u104 Z2872 104),Z6580,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z555,Z4408,Z7720,Z555⟩,⟨Z1368,(R (R Z5256 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u44 Z2243 44),Z6050,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3319,Z6809,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R Z7107 u88 88),(R u1 Z103 1)⟩,⟨Z931,Z4790,Z931,Z931⟩,⟨(R u93 Z1496 93),Z5458,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),Z6280,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z276,Z3884,(R (R Z7421 u16 16) u80 80),Z276⟩,⟨(R u29 Z1044 29),Z4947,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1760 u106 106),(R Z5610 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2678 u124 124),Z6438,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4246 u62 62) u126 126),(R Z7565 u64 64),(R u65 Z447 65)⟩,⟨Z1213,Z5118,Z1213,Z1213⟩,⟨(R u103 Z2016 103),(R Z5797 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z2961 60),Z6666,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u44 Z585 44),Z4515,(R Z7765 u64 64),(R u44 Z585 44)⟩,⟨Z1394,(R (R Z5301 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6092,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3359,Z6843,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,Z6907,(R u65 Z20 65)⟩,⟨(R Z693 u16 16),(R (R (R Z4667 u62 62) u106 106) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 Z1423 60),Z5347,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2326 109),Z6148,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z163,Z3679,(R Z7203 u88 88),Z163⟩,⟨Z986,(R Z4819 u106 106),Z986,Z986⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5504 u62 62) u126 126),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2552 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z299,(R (R Z4041 u62 62) u126 126),(R (R Z7447 u16 16) u80 80),Z299⟩,⟨Z1127,(R Z5005 u106 106),Z1127,Z1127⟩,⟨Z1828,(R Z5665 u106 106),Z1828,Z1828⟩,⟨(R Z2784 u126 126),(R (R Z6492 u64 64) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z507 u106 106),Z4318,(R Z7639 u88 88),(R Z507 u106 106)⟩,⟨Z1304,(R Z5172 u106 106),Z1304,Z1304⟩,⟨(R u104 Z2074 104),Z5980,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6739,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z6962,(R u1 Z38 1)⟩,⟨(R Z771 u80 80),Z4746,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1450,Z5378,Z1450,Z1450⟩,⟨(R u45 Z2386 45),Z6190,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z183,Z3793,Z7330,Z183⟩,⟨Z1003,Z4854,Z1003,Z1003⟩,⟨(R (R Z1629 u16 16) u64 64),Z5536,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),Z6366,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z340,Z4122,(R (R (R Z7482 u16 16) u64 64) u80 80),Z340⟩,⟨Z1161,(R (R Z5045 u62 62) u126 126),Z1161,Z1161⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5703 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2840,Z6548,Z2840,Z2840⟩⟩,⟨⟨Z539,Z4370,(R (R Z7659 u64 64) u88 88),Z539⟩,⟨Z1347,(R Z5215 u106 106),Z1347,Z1347⟩,⟨Z2229,Z6020,Z2229,Z2229⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6787 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R (R Z7068 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z905,Z4774,Z905,Z905⟩,⟨(R u93 Z1484 93),Z5434,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2491 49),Z6238,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R (R Z7405 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1025,(R (R Z4896 u62 62) u126 126),Z1025,Z1025⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5579 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z6406,Z2647,Z2647⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4170,(R Z7510 u88 88),(R (R Z379 u16 16) u40 40)⟩,⟨Z1200,Z5092,Z1200,Z1200⟩,⟨(R u104 Z1966 104),Z5755,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2880 104),Z6588,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z560,Z4426,(R Z7726 u64 64),Z560⟩,⟨Z1378,(R (R Z5266 u62 62) u126 126),Z1378,Z1378⟩,⟨(R u44 Z2249 44),Z6058,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3325,(R Z6818 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R Z7136 u64 64),(R u65 Z117 65)⟩,⟨Z936,Z4795,Z936,Z936⟩,⟨(R u29 Z1501 29),(R Z5466 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2518 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z283,Z3980,(R (R (R Z7425 u16 16) u80 80) u88 88),Z283⟩,⟨(R u93 Z1076 93),Z4957,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨(R u49 Z2682 49),(R Z6448 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z465,Z4258,(R Z7572 u88 88),Z465⟩,⟨Z1217,(R (R Z5125 u62 62) u126 126),Z1217,Z1217⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5812 u62 62) u126 126),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6678,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z605,Z4534,(R Z7790 u64 64),Z605⟩,⟨Z1406,Z5313,Z1406,Z1406⟩,⟨(R u45 Z2299 45),Z6102,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3378,Z6851,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R (R Z6933 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z714,(R (R Z4701 u62 62) u126 126),Z714,Z714⟩,⟨Z1427,Z5357,Z1427,Z1427⟩,⟨(R u45 Z2331 45),Z6158,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z167,Z3738,Z7243,Z167⟩,⟨Z991,(R (R Z4824 u62 62) u126 126),Z991,Z991⟩,⟨(R u29 Z1567 29),Z5515,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z4056,(R (R Z7451 u16 16) u80 80),Z308⟩,⟨Z1140,Z5015,Z1140,Z1140⟩,⟨(R u44 Z1838 44),(R Z5673 u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u63 Z2789 63),Z6500,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z511 u106 106),Z4330,(R Z7643 u88 88),(R Z511 u106 106)⟩,⟨Z1321,(R (R Z5181 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z5988,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3056 60),Z6751,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,(R Z6973 u88 88),(R u1 Z42 1)⟩,⟨Z776,Z4754,Z776,Z776⟩,⟨(R Z1461 u124 124),(R (R Z5406 u62 62) u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2409 109),Z6198,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z187,Z3810,(R Z7341 u88 88),Z187⟩,⟨Z1007,(R Z4861 u106 106),Z1007,Z1007⟩,⟨Z1639,Z5542,Z1639,Z1639⟩,⟨(R u113 Z2604 113),Z6382,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4132,(R (R Z7486 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1170,Z5058,Z1170,Z1170⟩,⟨Z1941,(R (R Z5715 u62 62) u126 126),Z1941,Z1941⟩,⟨Z2853,Z6556,Z2853,Z2853⟩⟩,⟨⟨Z544,Z4384,(R Z7678 u88 88),Z544⟩,⟨Z1353,Z5223,Z1353,Z1353⟩,⟨Z2234,(R Z6028 u64 64),Z2234,Z2234⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z6791 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,(R (R Z7072 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z920,Z4780,Z920,Z920⟩,⟨(R u93 Z1488 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),(R Z6248 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z262,Z3861,(R (R (R Z7410 u16 16) u64 64) u80 80),Z262⟩,⟨Z1035,(R (R Z4919 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨Z2661,Z6414,Z2661,Z2661⟩⟩,⟨⟨(R u104 Z392 104),Z4194,(R Z7521 u64 64),(R u104 Z392 104)⟩,⟨Z1205,(R (R Z5100 u62 62) u126 126),Z1205,Z1205⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5770 u106 106),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u113 Z2921 113),Z6596,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,(R (R Z4462 u62 62) u126 126),(R Z7732 u64 64),Z567⟩,⟨Z1383,Z5272,Z1383,Z1383⟩,⟨(R u44 Z2253 44),Z6066,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3335,(R Z6824 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R Z7172 u64 64),(R u65 Z127 65)⟩,⟨Z959,Z4802,Z959,Z959⟩,⟨(R u29 Z1506 29),(R (R Z5471 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z287,Z3990,(R (R (R Z7431 u16 16) u80 80) u88 88),Z287⟩,⟨Z1095,Z4973,Z1095,Z1095⟩,⟨Z1789,(R (R (R Z5636 u62 62) u106 106) u126 126),Z1789,Z1789⟩,⟨Z2734,(R Z6456 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z476,Z4270,Z7582,Z476⟩,⟨Z1221,Z5133,Z1221,Z1221⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R (R Z5848 u62 62) u106 106) u126 126),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2999,Z6694,Z2999,Z2999⟩⟩,⟨⟨(R Z615 u108 108),(R Z4562 u106 106),(R Z7796 u64 64),(R Z615 u108 108)⟩,⟨Z1410,Z5317,Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3392,(R Z6855 u64 64),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R Z6877 u64 64),(R u1 Z7 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4595 u106 106),(R Z7850 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1415,(R (R Z5325 u62 62) u126 126),Z1415,Z1415⟩,⟨(R u109 Z2318 109),Z6126,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z141,Z3645,(R (R Z7192 u16 16) u80 80),Z141⟩,⟨Z970,Z4809,Z970,Z970⟩,⟨(R u93 Z1531 93),(R Z5488 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z4010,(R (R Z7438 u16 16) u80 80),Z292⟩,⟨Z1111,Z4981,Z1111,Z1111⟩,⟨Z1815,(R (R Z5648 u62 62) u126 126),Z1815,Z1815⟩,⟨Z2770,(R Z6474 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z488,(R Z4288 u106 106),Z7623,Z488⟩,⟨(R u29 Z1261 29),Z5144,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5956,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u63 Z3012 63),(R Z6708 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R (R Z6941 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z722,(R (R Z4715 u62 62) u126 126),Z722,Z722⟩,⟨(R u60 Z1432 60),Z5364,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2357 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z176,Z3761,(R (R Z7298 u16 16) u80 80),Z176⟩,⟨Z996,Z4838,Z996,Z996⟩,⟨(R u93 Z1582 93),(R Z5525 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2577 49),Z6352,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4074,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u103 Z330 103)⟩,⟨Z1146,Z5023,Z1146,Z1146⟩,⟨(R u104 Z1851 104),(R Z5689 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u103 Z2816 103),Z6522,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z524,Z4346,(R Z7650 u88 88),Z524⟩,⟨Z1329,Z5198,Z1329,Z1329⟩,⟨(R u44 Z2152 44),Z6006,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 Z3067 60),(R Z6778 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3538,Z6983,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4766 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1468 29),Z5419,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6216,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z192,Z3818,Z7395,Z192⟩,⟨Z1014,(R (R Z4874 u62 62) u126 126),Z1014,Z1014⟩,⟨(R (R Z1656 u80 80) u88 88),Z5554,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),Z6392,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z354,Z4150,Z7495,Z354⟩,⟨Z1192,Z5076,Z1192,Z1192⟩,⟨(R Z1948 u40 40),(R Z5734 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2868,(R Z6566 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z550,Z4398,(R Z7696 u64 64),Z550⟩,⟨Z1358,(R (R Z5245 u62 62) u126 126),Z1358,Z1358⟩,⟨(R Z2239 u108 108),(R (R Z6042 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z6805 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z926,Z4787,Z926,Z926⟩,⟨(R u93 Z1493 93),Z5449,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),Z6260,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z268,Z3881,(R (R Z7418 u16 16) u80 80),Z268⟩,⟨(R Z1040 u88 88),Z4942,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1736,Z5602,Z1736,Z1736⟩,⟨(R Z2675 u124 124),Z6432,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4214,(R Z7556 u64 64),(R u65 Z440 65)⟩,⟨Z1210,Z5111,Z1210,Z1210⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5779,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2942,Z6660,Z2942,Z2942⟩⟩,⟨⟨Z579,Z4498,Z7757,Z579⟩,⟨Z1390,(R Z5292 u106 106),Z1390,Z1390⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6086,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3353,Z6833,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3451,(R (R Z6902 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4654 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1419,Z5335,Z1419,Z1419⟩,⟨(R u109 Z2323 109),Z6134,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z160,Z3671,(R (R Z7199 u16 16) u80 80),Z160⟩,⟨Z983,Z4815,Z983,Z983⟩,⟨(R u29 Z1554 29),(R (R Z5497 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z296,(R Z4024 u106 106),(R (R Z7442 u16 16) u80 80),Z296⟩,⟨Z1118,Z4996,Z1118,Z1118⟩,⟨Z1822,Z5658,Z1822,Z1822⟩,⟨(R Z2781 u126 126),(R Z6484 u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z499,(R (R Z4308 u62 62) u126 126),(R Z7633 u88 88),Z499⟩,⟨(R u93 Z1292 93),(R (R Z5155 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 Z2071 104),Z5974,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6719 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z6956,Z35⟩,⟨(R Z747 u16 16),Z4740,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1444,(R Z5375 u106 106),Z1444,Z1444⟩,⟨Z2382,Z6184,Z2382,Z2382⟩⟩,⟨⟨Z180,Z3765,Z7318,Z180⟩,⟨Z1000,(R (R Z4847 u62 62) u126 126),Z1000,Z1000⟩,⟨Z1606,(R (R Z5530 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u49 Z2587 49),Z6360,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z334,(R (R Z4113 u62 62) u126 126),(R (R (R Z7478 u16 16) u64 64) u80 80),Z334⟩,⟨Z1155,(R Z5038 u106 106),Z1155,Z1155⟩,⟨Z1860,(R (R Z5696 u62 62) u126 126),Z1860,Z1860⟩,⟨(R u103 Z2823 103),Z6534,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z535,(R (R Z4362 u62 62) u126 126),(R Z7656 u88 88),Z535⟩,⟨Z1336,(R (R Z5206 u62 62) u126 126),Z1336,Z1336⟩,⟨(R u44 Z2198 44),Z6014,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6782 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,Z7024,(R u65 Z67 65)⟩,⟨Z883,Z4771,Z883,Z883⟩,⟨(R u29 Z1474 29),Z5426,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u104 Z2475 104),Z6226,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3825,(R (R Z7400 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1019,Z4889,Z1019,Z1019⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2637 60),(R Z6400 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4162 u106 106),(R Z7506 u88 88),(R Z374 u16 16)⟩,⟨(R Z1197 u88 88),Z5084,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z1962 104),(R (R Z5745 u62 62) u126 126),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u104 Z2874 104),Z6582,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z556,(R (R Z4414 u62 62) u126 126),Z7721,Z556⟩,⟨Z1369,(R Z5261 u106 106),Z1369,Z1369⟩,⟨(R u44 Z2244 44),Z6052,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3320,Z6812,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z7108 u88 88),(R u1 Z104 1)⟩,⟨Z932,(R Z4792 u106 106),Z932,Z932⟩,⟨(R u93 Z1497 93),Z5459,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),Z6282,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z277,Z3885,(R (R (R Z7422 u16 16) u64 64) u80 80),Z277⟩,⟨(R u29 Z1056 29),(R (R Z4950 u62 62) u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1761,Z5612,Z1761,Z1761⟩,⟨(R Z2679 u124 124),Z6440,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z455,(R (R Z4247 u62 62) u126 126),(R Z7567 u88 88),Z455⟩,⟨Z1214,(R Z5120 u106 106),Z1214,Z1214⟩,⟨(R u103 Z2021 103),(R (R (R Z5800 u62 62) u106 106) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u60 Z2962 60),Z6668,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z593,Z4516,(R Z7767 u64 64),Z593⟩,⟨Z1395,Z5303,Z1395,Z1395⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6094,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3372,Z6844,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,Z6908,(R u65 Z21 65)⟩,⟨(R Z694 u16 16),(R (R (R Z4668 u62 62) u106 106) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1424,Z5348,Z1424,Z1424⟩,⟨(R u109 Z2328 109),Z6150,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z164,Z3726,Z7210,Z164⟩,⟨Z988,Z4820,Z988,Z988⟩,⟨(R u29 Z1564 29),Z5509,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,(R (R Z4042 u62 62) u126 126),(R (R Z7448 u16 16) u80 80),Z300⟩,⟨Z1128,Z5006,Z1128,Z1128⟩,⟨(R u44 Z1832 44),Z5666,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2785 u126 126),Z6494,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z508 u106 106),Z4319,(R Z7640 u88 88),(R Z508 u106 106)⟩,⟨Z1307,(R Z5173 u106 106),Z1307,Z1307⟩,⟨(R u104 Z2075 104),(R Z5982 u88 88),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z3051 u127 127),(R Z6747 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R Z6970 u64 64),(R u1 Z39 1)⟩,⟨(R Z772 u80 80),(R (R Z4749 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1451,(R (R Z5380 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6192,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z184,Z3794,(R Z7331 u64 64),Z184⟩,⟨Z1004,Z4855,Z1004,Z1004⟩,⟨(R (R Z1630 u16 16) u64 64),Z5537,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),Z6368,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4126,(R (R Z7483 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1165,Z5047,Z1165,Z1165⟩,⟨(R u109 Z1906 109),Z5708,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2841,Z6550,Z2841,Z2841⟩⟩,⟨⟨Z541,Z4374,(R Z7675 u88 88),Z541⟩,⟨Z1348,Z5217,Z1348,Z1348⟩,⟨Z2230,Z6022,Z2230,Z2230⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6788 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R (R Z7069 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z906,Z4775,Z906,Z906⟩,⟨(R u93 Z1485 93),(R Z5436 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2495 49),Z6242,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z244,Z3830,(R (R Z7406 u16 16) u80 80),Z244⟩,⟨Z1029,(R (R Z4899 u62 62) u126 126),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5582 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2648 60),Z6408,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z380,(R (R Z4182 u62 62) u126 126),(R (R Z7511 u64 64) u88 88),Z380⟩,⟨Z1202,Z5093,Z1202,Z1202⟩,⟨Z1968,(R (R Z5759 u62 62) u126 126),Z1968,Z1968⟩,⟨(R u104 Z2883 104),Z6590,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z562,Z4432,(R Z7729 u64 64),Z562⟩,⟨Z1380,Z5268,Z1380,Z1380⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6060,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3327,(R Z6819 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R Z7144 u64 64),(R u65 Z118 65)⟩,⟨Z941,(R (R Z4797 u62 62) u126 126),Z941,Z941⟩,⟨(R u29 Z1502 29),Z5467,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2519 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z284,Z3983,(R (R (R Z7428 u16 16) u80 80) u88 88),Z284⟩,⟨(R u93 Z1077 93),(R (R Z4964 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1786 u39 39),Z5621,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2708 113),(R Z6450 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,Z4262,(R Z7575 u88 88),Z471⟩,⟨Z1218,Z5129,Z1218,Z1218⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5838 u106 106),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6680,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4538,(R Z7793 u64 64),(R Z612 u80 80)⟩,⟨Z1407,Z5314,Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z6106,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3382,Z6852,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z25 65)⟩,⟨(R Z718 u80 80),(R (R Z4702 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1428 60),Z5358,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2333 45),Z6160,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z172,Z3739,(R Z7264 u64 64),Z172⟩,⟨Z992,Z4826,Z992,Z992⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5516,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2557 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z321,Z4058,(R (R (R Z7452 u16 16) u64 64) u80 80),Z321⟩,⟨(R Z1142 u88 88),Z5016,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1845 104),Z5674,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2792 63),Z6510,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z512,Z4332,(R Z7646 u88 88),Z512⟩,⟨Z1322,(R (R Z5185 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z5990,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z6763 u64 64),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R Z6976 u88 88),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4755,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1462 u124 124),Z5408,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6200,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z188,Z3811,(R (R Z7342 u64 64) u88 88),Z188⟩,⟨Z1008,Z4862,Z1008,Z1008⟩,⟨Z1645,Z5546,Z1645,Z1645⟩,⟨(R u113 Z2605 113),Z6384,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4134,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u103 Z345 103)⟩,⟨Z1171,Z5064,Z1171,Z1171⟩,⟨Z1943,(R Z5718 u106 106),Z1943,Z1943⟩,⟨(R (R Z2864 u40 40) u64 64),Z6558,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z545,Z4386,(R (R Z7681 u64 64) u88 88),Z545⟩,⟨Z1354,Z5225,Z1354,Z1354⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R (R Z7077 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z921,(R (R Z4782 u62 62) u126 126),Z921,Z921⟩,⟨(R u93 Z1489 93),Z5443,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),Z6252,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z263,Z3866,(R (R (R Z7411 u16 16) u80 80) u88 88),Z263⟩,⟨(R Z1036 u88 88),Z4926,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1723,Z5594,Z1723,Z1723⟩,⟨Z2664,Z6416,Z2664,Z2664⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4198,Z7537,(R (R Z400 u80 80) u88 88)⟩,⟨Z1206,Z5102,Z1206,Z1206⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u113 Z2927 113),(R Z6600 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z568,Z4470,Z7736,Z568⟩,⟨Z1384,(R (R Z5275 u62 62) u126 126),Z1384,Z1384⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6068,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3337,(R Z6825 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R (R Z7173 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z960,Z4803,Z960,Z960⟩,⟨(R u29 Z1508 29),(R Z5474 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z288,Z3992,(R (R (R Z7432 u16 16) u80 80) u88 88),Z288⟩,⟨Z1096,Z4974,Z1096,Z1096⟩,⟨(R Z1791 u39 39),Z5639,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2750,(R Z6458 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z478,Z4272,(R Z7587 u64 64),Z478⟩,⟨Z1222,(R (R Z5136 u62 62) u126 126),Z1222,Z1222⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z5855 u62 62) u126 126),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u60 Z3003 60),Z6696,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4568,Z7840,(R (R Z616 u80 80) u108 108)⟩,⟨Z1411,Z5318,Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z6114,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3393,Z6869,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3422,(R Z6880 u64 64),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4598,(R Z7851 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1416,Z5329,Z1416,Z1416⟩,⟨(R u109 Z2320 109),Z6128,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z147,Z3647,(R (R Z7196 u16 16) u80 80),Z147⟩,⟨Z972,(R (R Z4811 u62 62) u126 126),Z972,Z972⟩,⟨(R u93 Z1532 93),(R Z5489 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2530 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z293,Z4011,(R (R Z7439 u16 16) u80 80),Z293⟩,⟨Z1114,Z4986,Z1114,Z1114⟩,⟨Z1818,Z5653,Z1818,Z1818⟩,⟨Z2773,(R Z6476 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z491,Z4296,(R Z7626 u64 64),Z491⟩,⟨(R u93 Z1281 93),(R (R Z5146 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2067 104),Z5958,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u63 Z3018 63),(R Z6710 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R (R Z6943 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z724,Z4735,Z724,Z724⟩,⟨Z1440,(R Z5366 u106 106),Z1440,Z1440⟩,⟨(R u109 Z2359 109),Z6178,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z177,Z3762,(R (R Z7305 u16 16) u80 80),Z177⟩,⟨Z997,Z4840,Z997,Z997⟩,⟨(R u93 Z1590 93),Z5526,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),(R Z6354 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z331,Z4078,(R (R Z7474 u16 16) u80 80),Z331⟩,⟨(R Z1147 u88 88),(R (R Z5027 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1854,(R (R (R Z5691 u62 62) u106 106) u126 126),Z1854,Z1854⟩,⟨Z2817,Z6524,Z2817,Z2817⟩⟩,⟨⟨Z525,Z4350,(R (R Z7651 u64 64) u88 88),Z525⟩,⟨Z1330,(R Z5201 u106 106),Z1330,Z1330⟩,⟨Z2156,Z6008,Z2156,Z2156⟩,⟨(R u60 (R u44 Z3068 44) 60),(R (R Z6779 u16 16) u80 80),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,Z6986,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4768,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1469 29),Z5420,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2435,Z6218,Z2435,Z2435⟩⟩,⟨⟨Z193,Z3821,(R Z7396 u64 64),Z193⟩,⟨Z1015,(R Z4884 u106 106),Z1015,Z1015⟩,⟨(R (R Z1657 u80 80) u88 88),Z5555,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),Z6394,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z356,Z4151,Z7498,Z356⟩,⟨Z1193,Z5078,Z1193,Z1193⟩,⟨(R Z1950 u40 40),(R (R (R Z5736 u62 62) u106 106) u126 126),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2869 104),(R Z6568 u64 64),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z551,Z4402,(R Z7704 u64 64),Z551⟩,⟨Z1359,(R Z5251 u106 106),Z1359,Z1359⟩,⟨(R Z2240 u108 108),(R (R Z6044 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3317,(R Z6806 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,(R Z7094 u64 64),(R u1 Z101 1)⟩,⟨Z927,Z4788,Z927,Z927⟩,⟨(R u93 Z1494 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),Z6270,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3882,(R (R Z7419 u16 16) u80 80),Z270⟩,⟨(R Z1041 u88 88),(R Z4945 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1737,Z5603,Z1737,Z1737⟩,⟨(R Z2676 u124 124),Z6434,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4226 u106 106),(R Z7560 u64 64),(R u65 Z441 65)⟩,⟨Z1211,(R (R Z5113 u62 62) u126 126),Z1211,Z1211⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z5781 u62 62) u126 126),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2946,Z6662,Z2946,Z2946⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4506 u62 62) u126 126),(R Z7758 u64 64),(R u44 Z580 44)⟩,⟨Z1391,(R Z5294 u106 106),Z1391,Z1391⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6088,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3355,Z6834,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z6904,(R u1 Z18 1)⟩,⟨Z671,(R Z4656 u106 106),Z671,Z671⟩,⟨(R u60 Z1420 60),Z5336,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2324 109),Z6136,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z161,Z3672,(R (R Z7200 u16 16) u80 80),Z161⟩,⟨Z984,Z4816,Z984,Z984⟩,⟨(R u29 Z1555 29),Z5499,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z297,Z4030,(R (R (R Z7443 u16 16) u64 64) u80 80),Z297⟩,⟨Z1119,Z4997,Z1119,Z1119⟩,⟨(R u44 Z1826 44),(R (R Z5661 u62 62) u126 126),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2782 u126 126),(R Z6488 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z502,Z4314,(R Z7634 u88 88),Z502⟩,⟨(R u93 Z1293 93),(R Z5158 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z2072 104),Z5976,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6733 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R Z6958 u64 64),(R u1 Z36 1)⟩,⟨(R Z748 u16 16),Z4741,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1445,Z5376,Z1445,Z1445⟩,⟨(R u45 Z2383 45),(R Z6186 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z181,Z3773,(R Z7320 u88 88),Z181⟩,⟨Z1001,Z4849,Z1001,Z1001⟩,⟨(R Z1627 u16 16),Z5532,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2588 49),Z6362,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4114 u62 62) u126 126),(R (R Z7480 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1158,(R (R (R Z5040 u62 62) u106 106) u126 126),Z1158,Z1158⟩,⟨(R u104 Z1863 104),Z5698,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u103 Z2832 103),Z6536,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z536,(R (R Z4363 u62 62) u126 126),(R Z7657 u88 88),Z536⟩,⟨Z1344,Z5211,Z1344,Z1344⟩,⟨(R u44 Z2199 44),Z6016,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6783 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R Z7033 u64 64),(R u65 Z68 65)⟩,⟨Z894,Z4772,Z894,Z894⟩,⟨(R u29 Z1477 29),Z5427,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6234 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R (R Z7401 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1023,(R (R Z4892 u62 62) u126 126),Z1023,Z1023⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5575 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2645 60),(R Z6402 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4163 u106 106),(R Z7507 u88 88),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1198 u88 88),Z5088,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z1963 104),(R (R Z5748 u62 62) u126 126),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2877,Z6584,Z2877,Z2877⟩⟩,⟨⟨Z557,(R (R Z4415 u62 62) u126 126),(R Z7722 u64 64),Z557⟩,⟨Z1370,Z5263,Z1370,Z1370⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z6054 u88 88),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3321,Z6815,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R (R Z7117 u64 64) u88 88),(R u65 Z115 65)⟩,⟨Z933,Z4793,Z933,Z933⟩,⟨(R u93 Z1498 93),Z5460,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2516 113),Z6284,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z281,Z3886,(R (R (R Z7423 u16 16) u80 80) u88 88),Z281⟩,⟨(R u29 Z1057 29),Z4952,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1762 u106 106),(R (R Z5615 u62 62) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2680 u124 124),Z6444,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z459,Z4254,(R Z7568 u88 88),Z459⟩,⟨Z1215,Z5121,Z1215,Z1215⟩,⟨(R u103 Z2022 103),(R (R Z5805 u62 62) u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6674,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z594,Z4518,Z7785,Z594⟩,⟨Z1396,(R (R Z5305 u62 62) u126 126),Z1396,Z1396⟩,⟨(R u44 Z2264 44),Z6096,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3373,Z6845,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z6912,(R u65 Z22 65)⟩,⟨(R Z695 u16 16),(R (R Z4686 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1425,(R (R Z5350 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2329,Z6154,Z2329,Z2329⟩⟩,⟨⟨Z165,Z3733,(R Z7233 u88 88),Z165⟩,⟨Z989,Z4821,Z989,Z989⟩,⟨(R u29 Z1565 29),Z5510,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z302,(R (R Z4043 u62 62) u126 126),(R (R Z7449 u16 16) u80 80),Z302⟩,⟨Z1131,(R (R Z5010 u62 62) u126 126),Z1131,Z1131⟩,⟨(R u44 Z1833 44),Z5668,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2786 u126 126),Z6496,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z509 u106 106),Z4322,(R Z7641 u88 88),(R Z509 u106 106)⟩,⟨Z1309,(R Z5174 u106 106),Z1309,Z1309⟩,⟨(R u104 Z2076 104),(R Z5984 u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u60 Z3054 60),(R (R Z6749 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3510,(R Z6971 u88 88),(R u1 Z40 1)⟩,⟨(R Z773 u80 80),Z4751,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1453,(R Z5399 u106 106),Z1453,Z1453⟩,⟨(R u45 Z2395 45),Z6194,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z185,Z3799,(R Z7332 u88 88),Z185⟩,⟨Z1005,(R (R Z4857 u62 62) u126 126),Z1005,Z1005⟩,⟨(R (R Z1631 u16 16) u64 64),Z5538,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),Z6378,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4128,(R (R Z7484 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1167,(R (R Z5049 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5710 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2844,Z6552,Z2844,Z2844⟩⟩,⟨⟨Z542,Z4378,(R Z7676 u88 88),Z542⟩,⟨Z1349,Z5218,Z1349,Z1349⟩,⟨Z2231,Z6024,Z2231,Z2231⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6789 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨Z87,Z3566,(R (R (R Z7070 u16 16) u80 80) u88 88),Z87⟩,⟨Z907,(R Z4777 u106 106),Z907,Z907⟩,⟨(R u93 Z1486 93),Z5438,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2498 49),Z6244,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z247,Z3854,(R (R Z7408 u16 16) u80 80),Z247⟩,⟨Z1030,Z4911,Z1030,Z1030⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5587,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2651,Z6410,Z2651,Z2651⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4183 u62 62) u126 126),Z7516,(R u104 Z383 104)⟩,⟨Z1203,(R Z5095 u106 106),Z1203,Z1203⟩,⟨Z1969,(R Z5768 u106 106),Z1969,Z1969⟩,⟨Z2893,Z6592,Z2893,Z2893⟩⟩,⟨⟨Z564,Z4446,Z7730,Z564⟩,⟨Z1381,(R Z5270 u106 106),Z1381,Z1381⟩,⟨(R u44 Z2251 44),Z6062,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3328,(R Z6820 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R Z7166 u64 64),(R u65 Z125 65)⟩,⟨Z957,Z4799,Z957,Z957⟩,⟨(R u29 Z1503 29),Z5468,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2521 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z3986,(R (R (R Z7429 u16 16) u80 80) u88 88),Z285⟩,⟨(R u93 Z1082 93),Z4969,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1787 u39 39),(R (R Z5623 u62 62) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2714 113),(R Z6452 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z472,Z4265,(R Z7576 u88 88),Z472⟩,⟨Z1219,(R Z5131 u106 106),Z1219,Z1219⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R (R Z5841 u62 62) u106 106) u126 126),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R (R Z2997 u106 106) u126 126),Z6690,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4546 u62 62) u126 126),Z7794,(R (R Z613 u80 80) u108 108)⟩,⟨Z1408,Z5315,Z1408,Z1408⟩,⟨(R u45 Z2305 45),Z6108,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3384,Z6853,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R (R Z6935 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z719 u80 80),(R (R Z4703 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u60 Z1429 60),Z5359,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2334 45),Z6162,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z173,Z3756,Z7284,Z173⟩,⟨Z993,Z4829,Z993,Z993⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5519 u62 62) u126 126),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2558 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4060,(R (R Z7455 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R Z1143 u88 88),Z5017,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1847,Z5675,Z1847,Z1847⟩,⟨(R u63 Z2796 63),Z6512,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z518,Z4333,(R Z7647 u88 88),Z518⟩,⟨Z1323,(R (R Z5188 u62 62) u126 126),Z1323,Z1323⟩,⟨(R Z2133 u106 106),Z5992,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3061 60),(R (R Z6764 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R Z6979 u88 88),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4756,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1463 u124 124),(R (R Z5410 u62 62) u126 126),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2412 109),Z6210,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z189,Z3813,Z7367,Z189⟩,⟨Z1009,Z4863,Z1009,Z1009⟩,⟨(R (R Z1653 u80 80) u88 88),Z5547,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),Z6386,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4136,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u103 Z346 103)⟩,⟨Z1172,(R Z5066 u106 106),Z1172,Z1172⟩,⟨(R Z1945 u40 40),Z5719,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6560,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z546,Z4388,(R (R Z7684 u64 64) u88 88),Z546⟩,⟨Z1355,Z5230,Z1355,Z1355⟩,⟨(R Z2236 u108 108),Z6034,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z6797,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3577,(R (R Z7078 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z922,Z4784,Z922,Z922⟩,⟨(R u93 Z1490 93),Z5445,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z6254,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z264,Z3868,(R (R Z7412 u16 16) u80 80),Z264⟩,⟨(R Z1037 u88 88),(R Z4930 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1725,(R (R Z5596 u62 62) u126 126),Z1725,Z1725⟩,⟨Z2667,Z6426,Z2667,Z2667⟩⟩,⟨⟨Z406,Z4202,(R Z7538 u64 64),Z406⟩,⟨Z1207,Z5106,Z1207,Z1207⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5774,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u113 Z2933 113),Z6654,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 Z569 44),Z4476,Z7737,(R u44 Z569 44)⟩,⟨Z1385,(R Z5278 u106 106),Z1385,Z1385⟩,⟨(R u44 Z2255 44),Z6078,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3339,(R Z6826 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R (R Z7189 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z967,Z4804,Z967,Z967⟩,⟨(R u93 Z1527 93),Z5475,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z289,Z3994,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z289⟩,⟨Z1099,(R (R Z4977 u62 62) u126 126),Z1099,Z1099⟩,⟨(R u103 Z1796 103),(R (R Z5641 u62 62) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2756 u62 62),(R Z6460 u88 88),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z480,Z4276,(R Z7596 u64 64),Z480⟩,⟨Z1224,Z5138,Z1224,Z1224⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z5858 u62 62) u126 126),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6698 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4576,(R Z7841 u64 64),(R (R Z617 u80 80) u108 108)⟩,⟨Z1412,(R Z5320 u106 106),Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z6118,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,Z6871,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34347 ok34347)
