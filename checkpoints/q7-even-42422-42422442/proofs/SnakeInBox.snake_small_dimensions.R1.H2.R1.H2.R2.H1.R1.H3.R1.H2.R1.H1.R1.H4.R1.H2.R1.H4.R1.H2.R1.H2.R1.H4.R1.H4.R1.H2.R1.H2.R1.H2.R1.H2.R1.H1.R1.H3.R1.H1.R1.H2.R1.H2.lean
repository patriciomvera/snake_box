import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s37388 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 134156258083004) (lf 1062927584633421838) (lf 57349)) (node (lf 101715094446217) (lf 819740898585133084) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 8855301930079440338968) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 1008918473160163404) (lf 1827027) (lf 1827027))) (node (node (lf 13355835527) (lf 3391773) (lf 9076626836764408348708) (lf 13355835527)) (node (lf 819750800901554310) (lf 1080963977066709046) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 141300197695665) (lf 918820090991411228) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990819) (lf 891797948303196180) (lf 1990819) (lf 1990819))) (node (node (lf 3154255887) (lf 3227975) (lf 1153056756349190192) (lf 3154255887)) (node (lf 105015240155279) (lf 7526974222785304559632) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663115) (lf 139651667968076) (lf 1663115) (lf 1663115)) (node (lf 59930564993069) (lf 1071965573368102982) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 83418980840614172431630340) (lf 3424633) (lf 1071986461069115472) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 8855446040869469945872) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 7896071253637961613364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587504) (lf 9076680864566774104072) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1204359) (lf 17249067249) (lf 882786896194338836) (lf 1204359)) (node (lf 121506572181645) (lf 1144000075715338268) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564827) (lf 9372026936926361485336) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 698134917183275016) (lf 15101304989) (lf 15101304989))) (node (node (lf 684626317392527492) (lf 3227943) (lf 1153056755543883812) (lf 684626317392527492)) (node (lf 59926672416805) (lf 1080969471201927232) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734412161093) (lf 9372026939125384740892) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 747687708499165220) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140973577) (lf 3391829) (lf 8707908139066776682552) (lf 1140973577)) (node (lf 35737416622125) (lf 139647641436176) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629957) (lf 810742495758942252) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574827) (lf 140753058881640) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1677910035) (lf 702640711203520528) (lf 1153056760375722092) (lf 1677910035)) (node (lf 9002857885867424759972) (lf 94568200896536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 1080962874132299828) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852433461) (lf 8560262102494514708488) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 1153018271696814102) (lf 4630618117)) (node (lf 532497) (lf 17046986878) (lf 532497) (lf 532497)) (node (lf 12685058205) (lf 7895981168451274506268) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 1107970729612066824) (lf 1843297) (lf 1843297))) (node (node (lf 24740957888523) (lf 3424565) (lf 7305739412282139934768) (lf 24740957888523)) (node (lf 130304007577765) (lf 123151745450051) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736550504384708614) (lf 105565196386356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 1062940781927301158) (lf 7986798631) (lf 7986798631))) (node (node (lf 79724190736521) (lf 3408225) (lf 8560262135479863541828) (lf 79724190736521)) (node (lf 97318524526737) (lf 8855220860888101011472) (lf 97318524526737) (lf 97318524526737)) (node (lf 130856783528134) (lf 963864884029325356) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114718443) (lf 666607517010395144) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782145159) (lf 918841536031588368) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669491) (lf 7527046284777389129752) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348821) (lf 8265060179407863906358) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323383) (lf 8560117989505461846028) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1006706695) (lf 3326221) (lf 8707908120375079010326) (lf 1006706695)) (node (lf 10773132750418740527108) (lf 95668451049518) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575607) (lf 8264952078723155656732) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 1098963530625744908) (lf 876647) (lf 876647))) (node (node (lf 86321394720901) (lf 3522875) (lf 1062946276331094064) (lf 86321394720901)) (node (lf 61026184060967) (lf 6420151563962208682000) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 112163071557696) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 1062950677531951160) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 3195245) (lf 140750776565830) (lf 12013723795)) (node (lf 3691421747) (lf 864770298930003984) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226405969936) (lf 864786791604420654) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129454063665) (lf 7231916385199915925512) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48929945346057) (lf 878307490654584856) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 810731500642664472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687640) (lf 1080969471202066496) (lf 123159866687640) (lf 123159866687640)) (node (lf 7852466233) (lf 6789194530728616263694) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 155655) (lf 14093884496544902398014) (lf 8707908115977032499214) (lf 155655)) (node (lf 828746454143238280) (lf 878307490923020316) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499763) (lf 1008889885857742872) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 8855446073854818779212) (lf 1728667) (lf 1728667))) (node (node (lf 7305658333200028598407) (lf 3440927) (lf 972867685371740196) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 918839882200670272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151792) (lf 1080949679992668188) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852597349) (lf 1062934734143586324) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731956875) (lf 3375433) (lf 8707746009480191049784) (lf 9731956875)) (node (lf 131403384971431) (lf 9371648630159615164432) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 17046683732) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177963) (lf 118757658394704) (lf 16175177963) (lf 16175177963))) (node (node (lf 99516339626131) (lf 3219847) (lf 140753998102608) (lf 99516339626131)) (node (lf 134702591025331) (lf 6346382606463792283672) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 918833285130944564) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 8560181037701221892104) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1335435) (lf 141304358904001) (lf 9076689878363098628116) (lf 1335435)) (node (lf 990895282651873420) (lf 11678277678) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 855787295240175770) (lf 100066027552796) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338135) (lf 738675560167014408) (lf 6510338135) (lf 6510338135))) (node (node (lf 83572548509830) (lf 3375405) (lf 7305739406784581795878) (lf 83572548509830)) (node (lf 90673421238059478307651620) (lf 112155286896675) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926681115941660810297348) (lf 105564659515436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 891802896575283236) (lf 16443547845) (lf 16443547845))) (node (node (lf 5435957263) (lf 3539285) (lf 7969885260326791331908) (lf 5435957263)) (node (lf 62126769446959) (lf 774698305577123856) (lf 62126769446959) (lf 62126769446959)) (node (lf 990904631520952460) (lf 7896026213243641315372) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110621361578709332567834670) (lf 1108015261108060268) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3691175955) (lf 9664225296) (lf 3691175955) (lf 3691175955)) (node (lf 9002857885867424645268) (lf 105563317338136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 9371954894725486215220) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8781695088973470040072) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 882787995705966614) (lf 9463472261)) (node (lf 6509797401) (lf 819749701120606252) (lf 6509797401) (lf 6509797401)) (node (lf 1548445) (lf 6715398554930970476572) (lf 1548445) (lf 1548445)) (node (lf 12986944728738600517712) (lf 698140415009931276) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143965709) (lf 3408183) (lf 8707691961886615994416) (lf 42333143965709)) (node (lf 103915460010125) (lf 1080981565829988419) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035945575395639430) (lf 117659824472116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 882802294390292528) (lf 15638257863) (lf 15638257863))) (node (node (lf 792713258540826760) (lf 3514795) (lf 8781695121958818873412) (lf 792713258540826760)) (node (lf 132503030849681) (lf 810727102596153360) (lf 132503030849681) (lf 132503030849681)) (node (lf 130856783495310) (lf 9371954890327439704108) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718383) (lf 7231799291609604079624) (lf 17114718383) (lf 17114718383))) (node (node (lf 7896026202252887867526) (lf 1008885487811190800) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 8855211858086892765208) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 8855401025763917086774) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280365750) (lf 8560172032700990390284) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1543626759) (lf 3260687) (lf 1153056754604359702) (lf 1543626759)) (node (lf 125906229436549) (lf 819754099167117364) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325175) (lf 819740898920677404) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 792718756098211854) (lf 1925349) (lf 1925349))) (node (node (lf 112710479126669) (lf 3440961) (lf 8560262124484747264048) (lf 112710479126669)) (node (lf 34637770711055) (lf 684626313029550096) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259970569) (lf 131954281152576) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638249700) (lf 107762542051396) (lf 15638249700) (lf 15638249700))) (node (node (lf 1220629) (lf 3211631) (lf 9003056051943247773766) (lf 1220629)) (node (lf 12282388627) (lf 918813493921644560) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 95663149350958) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488242360368) (lf 7231952413996934955016) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 31337759285257) (lf 1008889885857701912) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655861) (lf 7084369463003828371480) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 9371909865326282195008) (lf 778333) (lf 778333)) (node (lf 1693418338862694456) (lf 9002803819577788989454) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 286739) (lf 141304358953183) (lf 675621313334919188) (lf 286739)) (node (lf 972878684850651272) (lf 85767544659996) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 417835) (lf 7896125281440327368728) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 1144031961552699476) (lf 6510321749) (lf 6510321749))) (node (node (lf 9739988966106397196292) (lf 3178789) (lf 1098968476817162276) (lf 9739988966106397196292)) (node (lf 11745468587) (lf 107215269298240) (lf 11745468587) (lf 11745468587)) (node (lf 581699) (lf 8855355975473992138780) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 882790749182656534) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745222795) (lf 3391821) (lf 891813886658396216) (lf 11745222795)) (node (lf 131404458745999) (lf 100065222246416) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947140) (lf 131956428636256) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177933) (lf 135250333057104) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516339626117) (lf 3408255) (lf 1153056759033544792) (lf 99516339626117)) (node (lf 103916265447573) (lf 7084252369413516525592) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 1080962874132201524) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662547) (lf 1153030365385375752) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 7158066364012550996100) (lf 17248821441) (lf 8707908119275567382548) (lf 7158066364012550996100)) (node (lf 1288081174635397134) (lf 1335368) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4094074925) (lf 10469670940) (lf 4094074925) (lf 4094074925)) (node (lf 778327) (lf 882790748243132424) (lf 778327) (lf 778327))) (node (node (lf 9814001136676590682123) (lf 3359023) (lf 9076689888258703278118) (lf 9814001136676590682123)) (node (lf 90673421238059478307602444) (lf 112155823800387) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1026932878448541828) (lf 123156845821996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449944167) (lf 1071946881670430756) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361882121) (lf 3490135) (lf 9076689904751377694788) (lf 44531361882121)) (node (lf 62125695672337) (lf 8855211853688846254096) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062970472097415308) (lf 918828887084433452) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503584176538450182190) (lf 6789032397843495747592) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5838921751) (lf 783715955024183312) (lf 5838921751) (lf 5838921751)) (node (lf 65424767508519) (lf 117657945423896) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 864791189650931766) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 9076861008551869251592) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 10000375941) (lf 3227913) (lf 891795194960723990) (lf 10000375941)) (node (lf 303139) (lf 94568939421740) (lf 303139) (lf 303139)) (node (lf 532543) (lf 7895990175650529263644) (lf 532543) (lf 532543)) (node (lf 1153045214564942040) (lf 828747552983023628) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81000833945388945089052676) (lf 3178809) (lf 882802289357127728) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 1080987068958376032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 40136939708425) (lf 105565330604086) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 1044931880975925296) (lf 16040911015) (lf 16040911015))) (node (node (lf 96766755192968) (lf 3309923) (lf 9076861041537218084932) (lf 96766755192968)) (node (lf 132504104607889) (lf 8855247882485865283600) (lf 132504104607889) (lf 132504104607889)) (node (lf 44535388905489) (lf 7527082325669036064814) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946257) (lf 8707538817509052563464) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677910037) (lf 1143993478645571600) (lf 1677910037) (lf 1677910037)) (node (lf 135801968418983) (lf 7084333434206809341976) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385241) (lf 1144019866924679232) (lf 5973385241) (lf 5973385241)) (node (lf 7986913385) (lf 140746884251660) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4764917767) (lf 3424531) (lf 792723699739787300) (lf 4764917767)) (node (lf 1026919682161262724) (lf 1008905283517022260) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362543153) (lf 8264961085922410414108) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 972862741193359374) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3178821) (lf 9076843016143592292400) (lf 112711552966797)) (node (lf 91277957943850287122169870) (lf 8264825971336519286800) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57730333745161) (lf 14362001480) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261412394) (lf 1071964473856475204) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 46732801122323) (lf 3375473) (lf 1044953867785797712) (lf 46732801122323)) (node (lf 1482805) (lf 918813494458548240) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 1008901980485746734) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107185) (lf 8560117987306438590472) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5973155865) (lf 1143997876692082712) (lf 5973155865) (lf 5973155865)) (node (lf 3825639449) (lf 7896026202248525037592) (lf 3825639449) (lf 3825639449)) (node (lf 778315) (lf 1080976068271767624) (lf 778315) (lf 778315)) (node (lf 17248985325) (lf 882783597659455502) (lf 17248985325) (lf 17248985325))))) (node (node (node (node (lf 1204357) (lf 1153061708850118846) (lf 828743700665794580) (lf 1204357)) (node (lf 1286173) (lf 1008892084880957468) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 8855401009271242670104) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 8855446079352376918102) (lf 6241820701) (lf 6241820701))) (node (node (lf 9740205143287027277830) (lf 3309861) (lf 1153040262869221412) (lf 9740205143287027277830)) (node (lf 8633859947400709554314) (lf 1008911880586788928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630403) (lf 1144000075715477532) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1044920335768289302) (lf 6778560549) (lf 6778560549))) (node (node (lf 9346855575561) (lf 3178833) (lf 9076689898154307928120) (lf 9346855575561)) (node (lf 8781505959783715651726) (lf 9664364560) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939107644646129676) (lf 7527055302971760164908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676909) (lf 140751984877656) (lf 15906676909) (lf 15906676909))) (node (node (lf 810731505810817156) (lf 3539327) (lf 9076897090125446414440) (lf 810731505810817156)) (node (lf 134702591025301) (lf 7895909108658213191704) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 8265060178308352278580) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 1071931485487497224) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 738672807629848598) (lf 2483101701)) (node (lf 794653) (lf 15033720928) (lf 794653) (lf 794653)) (node (lf 12953559213) (lf 139648446742556) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 1044920334828765192) (lf 17114603743) (lf 17114603743))) (node (node (lf 11476787339) (lf 3244337) (lf 1153040263003439142) (lf 11476787339)) (node (lf 95119232770189) (lf 1080976068271767619) (lf 95119232770189) (lf 95119232770189)) (node (lf 56630687899719) (lf 112161863598126) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986864231) (lf 891803996086911014) (lf 7986864231) (lf 7986864231))) (node (node (lf 5435957257) (lf 3440987) (lf 1062957271447371844) (lf 5435957257)) (node (lf 91882494649641645491191824) (lf 7084333429808762830864) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16040845511) (lf 1144008871808401452) (lf 16040845511) (lf 16040845511)) (node (lf 16175194343) (lf 9076437670186895654920) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615582834823) (lf 864780748316999696) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855654) (lf 6420241640352802766872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 9371810780636921724982) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 7231916387398939181068) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221666949) (lf 3522827) (lf 1062931982679932950) (lf 13221666949)) (node (lf 1368227) (lf 810743601377476654) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 810733699665920028) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 972862741059141644) (lf 843877) (lf 843877))) (node (node (lf 95117487743115) (lf 3391803) (lf 891809488611885104) (lf 95117487743115)) (node (lf 1433647) (lf 1144046255204073539) (lf 1433647) (lf 1433647)) (node (lf 57730333745223) (lf 123157516910646) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 140749300785200) (lf 1908841) (lf 1908841))) (node (node (lf 10109185075051545919507) (lf 3228009) (lf 1044943972181082182) (lf 10109185075051545919507)) (node (lf 8855301943827497320592) (lf 819734302656217104) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192777) (lf 8855247898978539700270) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 738665111048454152) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677910025) (lf 13087473688) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651925158) (lf 8264925054926368129048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103971162662587912732344344) (lf 8855355995265201438784) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986815033) (lf 1153052355886694412) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11208302727) (lf 3293461) (lf 9002803831672416895012) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 1144013272338382900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197744817) (lf 7896071240443822080028) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990891) (lf 698140415546802196) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980976582794) (lf 3293509) (lf 1153051258790969392) (lf 7527046286980976582794)) (node (lf 131403519221931) (lf 6346382602065745772560) (lf 131403519221931) (lf 131403519221931)) (node (lf 5167996939) (lf 13690896460) (lf 5167996939) (lf 5167996939)) (node (lf 15772246187) (lf 108862053679174) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801187861) (lf 3506545) (lf 1071984262045827152) (lf 46732801187861)) (node (lf 33538930286629) (lf 1008885487811330064) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327403610181) (lf 7527091336166825705524) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419347177) (lf 7969876220142187741192) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119307280507029) (lf 783712101566103580) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107974297) (lf 7527136356769936703512) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 139646433132616) (lf 1827037) (lf 1827037)) (node (lf 140753864851676) (lf 891790796914212878) (lf 140753864851676) (lf 140753864851676)))))) (node (node (node (node (node (lf 90117) (lf 2089087) (lf 1071934784022380558) (lf 90117)) (node (lf 119307280490633) (lf 878301993364799516) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717040857240) (lf 9371810764144247308312) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827019) (lf 1080976068271833164) (lf 1827019) (lf 1827019))) (node (node (lf 11208417415) (lf 3440925) (lf 882795692287361060) (lf 11208417415)) (node (lf 1035927981531652258) (lf 1144014371850010678) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 869299194305118384) (lf 85767544700956) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 85222083919892) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154239499) (lf 3260743) (lf 7305793459875714990136) (lf 3154239499)) (node (lf 131404458762415) (lf 702640712344371216) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679437) (lf 14362001492) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1107994370387132486) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83418980840616371656237060) (lf 3449251) (lf 1108015258624950352) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337364) (lf 9371954874934276915216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 8265006135112823734324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011731837104) (lf 1153029265873731592) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 1335431) (lf 17249067233) (lf 8560172037099036901396) (lf 1335431)) (node (lf 846763051944411276) (lf 1144021518205829148) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 94568469331996) (lf 1466539) (lf 1466539)) (node (lf 1810637) (lf 698136016694919176) (lf 1810637) (lf 1810637))) (node (node (lf 684626317392527492) (lf 3260711) (lf 6789194543922755797030) (lf 684626317392527492)) (node (lf 59926672416781) (lf 1144019869408149568) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734143692805) (lf 95669054717996) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443613413) (lf 792723704772952100) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854089) (lf 3424597) (lf 9076861034940148318264) (lf 26939175854089)) (node (lf 26941189365777) (lf 6420241635954756255760) (lf 26941189365777) (lf 26941189365777)) (node (lf 121509793800333) (lf 7527082324569524437036) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574823) (lf 140753058619496) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3691192343) (lf 878287698908119056) (lf 1153056760509939822) (lf 3691192343)) (node (lf 9002857885867424759956) (lf 95667712540696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653084887) (lf 1144013269855010868) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443662517) (lf 8707836055084459556872) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 7305739397988488773654) (lf 2483200005)) (node (lf 794641) (lf 17047249022) (lf 794641) (lf 794641)) (node (lf 1548469) (lf 8264916049926136627228) (lf 1548469) (lf 1548469)) (node (lf 6510338129) (lf 140747891343368) (lf 6510338129) (lf 6510338129))) (node (node (lf 42333143932939) (lf 3506485) (lf 828759093828583472) (lf 42333143932939)) (node (lf 103915728511117) (lf 131948912214083) (lf 103915728511117) (lf 103915728511117)) (node (lf 15503909063) (lf 12080185396) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 1071947981182058534) (lf 6912794663) (lf 6912794663))) (node (node (lf 97316511015053) (lf 3440993) (lf 8707836088069808390212) (lf 97316511015053)) (node (lf 132503030849709) (lf 9371729694952907980816) (lf 132503030849709) (lf 132503030849709)) (node (lf 122059348295822) (lf 1008900880974118956) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040943791) (lf 7969660047360073564168) (lf 16040943791) (lf 16040943791))) (node (node (lf 819738705199775878) (lf 89619862028304) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091751) (lf 774702704428941336) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 1008906378532257846) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310192311) (lf 8707691942095406694412) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1543577607) (lf 3162383) (lf 9076843001849941131286) (lf 1543577607)) (node (lf 10773348923200854310916) (lf 1008901984982138926) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575599) (lf 8855247889082935050268) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 1107970729880502284) (lf 843843) (lf 843843))) (node (node (lf 95117487743109) (lf 3350935) (lf 1071953475720052784) (lf 95117487743109)) (node (lf 61027123601455) (lf 6641512492847125954576) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535120437257) (lf 12885590080) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957033582820) (lf 1071957876786708536) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14161207443) (lf 3244397) (lf 8560262136579375169606) (lf 14161207443)) (node (lf 12282405043) (lf 8265006115321614434320) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755344) (lf 8265006131814288850990) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 13577312605488510992464) (lf 7305703361494888349704) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677893641) (lf 918817891968114712) (lf 1677893641) (lf 1677893641)) (node (lf 1515577) (lf 7896017195049270280216) (lf 1515577) (lf 1515577)) (node (lf 14564376728) (lf 1144019866924777536) (lf 14564376728) (lf 14564376728)) (node (lf 7047159865) (lf 7231916388498450808846) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 286727) (lf 14093884496544365527102) (lf 9076861011850404134926) (lf 286727)) (node (lf 972861642219094152) (lf 85766739353628) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499755) (lf 1080947480969412632) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 9371954907919625748556) (lf 1663131) (lf 1663131))) (node (node (lf 1122313) (lf 3490079) (lf 1044925280483409956) (lf 1122313)) (node (lf 1400875) (lf 918841539252813888) (lf 1400875) (lf 1400875)) (node (lf 1153027620231119024) (lf 1144000075715379228) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258181) (lf 1071941933398343700) (lf 7047258181) (lf 7047258181))) (node (node (lf 96216999387271) (lf 3408201) (lf 9002893914660080746552) (lf 96216999387271)) (node (lf 105015105872015) (lf 94567664025616) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 123159664394326) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 127553751547984) (lf 15906726093) (lf 15906726093))) (node (node (lf 86321931657349) (lf 3416479) (lf 8707908156658962727000) (lf 86321931657349)) (node (lf 134702322573477) (lf 6420169582758764707864) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 98961684234292) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 8707754990291166740488) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597579) (lf 141304358772929) (lf 1044916484390387732) (lf 1597579)) (node (lf 8117414155484147122316) (lf 12215148598) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 105563585773596) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 747682759421771784) (lf 8523620447) (lf 8523620447))) (node (node (lf 83572548509828) (lf 3391789) (lf 9076680881059448520742) (lf 83572548509828)) (node (lf 90673421184014633310388236) (lf 112161125400648) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926681115943859833552900) (lf 11543314476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 90170356006948) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398543) (lf 3359063) (lf 8560181070686570725444) (lf 44533509398543)) (node (lf 62125695688721) (lf 7527046280379342618640) (lf 62125695688721) (lf 62125695688721)) (node (lf 1062962225558880396) (lf 8264961094718503436332) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503521126143666995246) (lf 1108015258960576620) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5838659603) (lf 13087408144) (lf 5838659603) (lf 5838659603)) (node (lf 1499191) (lf 10201137176) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 9372026952319524274228) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800691) (lf 9003056017858387312648) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 8560172038198548529174) (lf 10000343173)) (node (lf 4362313745) (lf 864785690951942188) (lf 4362313745) (lf 4362313745)) (node (lf 1564735) (lf 7084333436405832597532) (lf 1564735) (lf 1564735)) (node (lf 141302345490649) (lf 738675560435449868) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 42334217707533) (lf 3424567) (lf 8781478938181588418608) (lf 42334217707533)) (node (lf 130303739076749) (lf 1144031961552699459) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453701) (lf 123157382692916) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 891809493645049904) (lf 15638257831) (lf 15638257831))) (node (node (lf 79724123619464) (lf 3162467) (lf 9003056050843736145988) (lf 79724123619464)) (node (lf 106114751766673) (lf 7527082309176361648144) (lf 106114751766673) (lf 106114751766673)) (node (lf 1071978770662473870) (lf 6715425586424339398702) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9372026984762366017710) (lf 7305586267904576503816) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870386017198214) (lf 1080953530431176720) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802102669479) (lf 9371720692151699734552) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 9371954895824997842998) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280234678) (lf 9076680866765797359628) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 2617368583) (lf 3293455) (lf 747687703466000420) (lf 2617368583)) (node (lf 810742502000967812) (lf 864790095440904244) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325167) (lf 7527091322972686172188) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 882790748645785614) (lf 1990885) (lf 1990885))) (node (node (lf 112711552868493) (lf 3473729) (lf 9076770958549554233392) (lf 112711552868493)) (node (lf 61026049777679) (lf 7526956208386795044880) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333810761) (lf 139650862661696) (lf 57730333810761) (lf 57730333810761)) (node (lf 16108036326) (lf 972885282054144068) (lf 16108036326) (lf 16108036326))) (node (node (lf 15944596496403) (lf 3244399) (lf 9076843028238220197958) (lf 15944596496403)) (node (lf 16308953267) (lf 79170474934288) (lf 16308953267) (lf 16308953267)) (node (lf 7718215763) (lf 1008901980485648430) (lf 7718215763) (lf 7718215763)) (node (lf 13577312604388730732592) (lf 7305739390291907379208) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 48929945329673) (lf 1008913529116033048) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543159) (lf 819738699897421848) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 8855446067257749012544) (lf 761939) (lf 761939)) (node (lf 1693418338057388088) (lf 9076590795872761413646) (lf 1693418338057388088) (lf 1693418338057388088))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358887647) (lf 8707538824106122330132) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 963856087936163868) (lf 1286299) (lf 1286299)) (node (lf 11585104751533025017898) (lf 1080947480969510936) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321741) (lf 1080987063388209236) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760533807327459983364) (lf 3195173) (lf 1107975676206120996) (lf 79791760533807327459983364)) (node (lf 11611234443) (lf 963875884313002048) (lf 11611234443) (lf 11611234443)) (node (lf 614467) (lf 9371864809538799108124) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 882787998591647766) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745222791) (lf 3440973) (lf 8560181064089500958776) (lf 11745222791)) (node (lf 7010555477762724118670) (lf 105562780467216) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344237589254090412032012) (lf 139653010145376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177901) (lf 17181139024) (lf 16175177901) (lf 16175177901))) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 8781713156148537688168) (lf 6641530511650192507012)) (node (lf 134702859493557) (lf 702645109585575960) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 1144013269854912564) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 972852292208951304) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1089541) (lf 141303419248833) (lf 9076843000750429503508) (lf 1089541)) (node (lf 237593) (lf 1597512) (lf 237593) (lf 237593)) (node (lf 4094074909) (lf 117658213859356) (lf 4094074909) (lf 4094074909)) (node (lf 1040479) (lf 891797947497889800) (lf 1040479) (lf 1040479))) (node (node (lf 9597722763) (lf 3457327) (lf 1044926379995037734) (lf 9597722763)) (node (lf 97318390292645) (lf 112163272949836) (lf 97318390292645) (lf 97318390292645)) (node (lf 125357547602052) (lf 131952938975276) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986815079) (lf 140748495478820) (lf 7986815079) (lf 7986815079))) (node (node (lf 3288473613) (lf 3178841) (lf 1153030369411907652) (lf 3288473613)) (node (lf 62126769446929) (lf 9371720687753653223440) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040681671) (lf 94563637723180) (lf 16040681671) (lf 16040681671)) (node (lf 140203907735787) (lf 639585919246123016) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84023517546404981246148614) (lf 810737552788455440) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 123155503644696) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 7896071254737473241142) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 1153051256106614792) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11074117765) (lf 3260681) (lf 8560181045397803286550) (lf 11074117765)) (node (lf 319523) (lf 1008900885470511148) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 8264925057125391384604) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668572) (lf 882790748511567884) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 81000834017446539126980612) (lf 3211577) (lf 8560172052492199690288) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1144037461594194016) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852103) (lf 12214403126) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 1062946279485440048) (lf 16577781959) (lf 16577781959))) (node (node (lf 96766755176584) (lf 3342691) (lf 9076870048736472842308) (lf 96766755176584)) (node (lf 864788446912544912) (lf 9371756716550672252944) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62128917192781) (lf 810743596075876398) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 9076473698983914684424) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13745439023113) (lf 702645109250031640) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 7527055291976643887128) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 918839882737614912) (lf 6510288969) (lf 6510288969)) (node (lf 7986913369) (lf 8707908114877520871436) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4765048839) (lf 3178773) (lf 7969786163542802956324) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 1008905279020490804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 9371765730346996776988) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 1044920335231418382) (lf 1990887) (lf 1990887))) (node (node (lf 6346382602072256233604) (lf 3195205) (lf 1153049059767681072) (lf 6346382602072256233604)) (node (lf 91277957943850287122137102) (lf 8855121781696298680336) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 99135754527527676485877828) (lf 15033172040) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960235) (lf 1107993270875504708) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 3408241) (lf 1062968266563715152) (lf 29139004497941)) (node (lf 31339638579237) (lf 8265060158517142978576) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089988771729391762) (lf 1080959575597416494) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303419363561) (lf 8707691939896383438856) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 48932092846089) (lf 10940022812) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543129) (lf 8264961083723387158552) (lf 4362543129) (lf 4362543129)) (node (lf 680011) (lf 117653516222536) (lf 680011) (lf 680011)) (node (lf 17248985309) (lf 8560172033800502018062) (lf 17248985309) (lf 17248985309))))) (node (node (node (node (lf 1335429) (lf 1153061708849987774) (lf 7969822183543728963604) (lf 1335429)) (node (lf 1946329101) (lf 1008913529384468508) (lf 1946329101) (lf 1946329101)) (node (lf 1548443) (lf 9371909843336049639448) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 9372026971011221946454) (lf 6241755165) (lf 6241755165))) (node (node (lf 9740205143287027277828) (lf 3326245) (lf 8781695104366632828964) (lf 9740205143287027277828)) (node (lf 1417261) (lf 1008911876090257472) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 8855401011470265925660) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1062934734277804054) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140973581) (lf 3211601) (lf 1044936275599687736) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 117657408552976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114897932) (lf 8264925065921484406828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 1062977065811017832) (lf 15906480301) (lf 15906480301))) (node (node (lf 810733704834072708) (lf 734170311808974864) (lf 1153056760107286632) (lf 810733704834072708)) (node (lf 103915996881045) (lf 8264843990133075312664) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 8855355988668131672116) (lf 119311441748167) (lf 119311441748167)) (node (lf 1108019665060905138) (lf 1098953083654373384) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 9076545764274534137878) (lf 4630585349)) (node (lf 204817) (lf 15033172035) (lf 204817) (lf 204817)) (node (lf 12953559197) (lf 6641602571436743295004) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 1062934733338279944) (lf 1827031) (lf 1827031))) (node (node (lf 7453250302387237781643) (lf 3309873) (lf 8707908129171172032550) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 1080976073842098252) (lf 130303739125901) (lf 130303739125901)) (node (lf 12027664485213765386246) (lf 11677630510) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 91269867634726) (lf 7449927751) (lf 7449927751))) (node (node (lf 44533509398537) (lf 3490139) (lf 1098986069003206724) (lf 44533509398537)) (node (lf 11216124835161333678096) (lf 7527055287578597376016) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966907023) (lf 8265060173910305767468) (lf 14966907023) (lf 14966907023)) (node (lf 17114734831) (lf 6789068426640514777096) (lf 17114734831) (lf 17114734831))) (node (node (lf 118207768879239) (lf 864770297789153296) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 6641602569237720039448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 1008906378532159542) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421687) (lf 792710505600253964) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 8560262110191096102934) (lf 13221798021)) (node (lf 1400995) (lf 819750800632234030) (lf 1400995) (lf 1400995)) (node (lf 516143) (lf 7527082315773431414812) (lf 516143) (lf 516143)) (node (lf 876645) (lf 1044920335097200652) (lf 876645) (lf 876645))) (node (node (lf 112709673787531) (lf 3440955) (lf 8560181059691454447664) (lf 112709673787531)) (node (lf 26941189349415) (lf 5756068777307456864272) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933166964745) (lf 131953610063926) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274569) (lf 882806692436803640) (lf 7047274569) (lf 7047274569))) (node (node (lf 10134659219) (lf 3309929) (lf 1062958370958999622) (lf 10134659219)) (node (lf 1080969475564880016) (lf 8264961079325340647440) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53331750363153) (lf 9371756733043346669614) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 7305658325498614562824) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825410071) (lf 864774695634100248) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651925142) (lf 8855220865286147522584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509721) (lf 9371864829330008408128) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986683961) (lf 9076473702282449567758) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 13355786375) (lf 3162391) (lf 9076590807967389319204) (lf 13355786375)) (node (lf 10847144912192639614982) (lf 864791194952532022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115557171377) (lf 8265006121918684200988) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925315) (lf 738675560972320788) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980775231620) (lf 3342661) (lf 9003083061446384140336) (lf 7527046286980775231620)) (node (lf 105015240155303) (lf 6715317483540607893520) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679563) (lf 117661435084876) (lf 1679563) (lf 1679563)) (node (lf 1071986469458493610) (lf 972886381565771846) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46732801122309) (lf 3359091) (lf 1099005860212703312) (lf 46732801122309)) (node (lf 31339638464533) (lf 1080943082922999824) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 8264961099116549947444) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856689) (lf 8560172030501967134728) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101715094462601) (lf 810737553593761820) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 864774696976515096) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810643) (lf 1144037459110920264) (lf 1810643) (lf 1810643)) (node (lf 140753864851644) (lf 8560181040999756775438) (lf 140753864851644) (lf 140753864851644)))))) (node (node (node (node (node (lf 155653) (lf 14093884496544902529118) (lf 1107963581578215438) (lf 155653)) (node (lf 119309428007061) (lf 864780749122306076) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532897432) (lf 83568521445400) (lf 105565532897432) (lf 105565532897432)) (node (lf 1826971) (lf 1144026463994544204) (lf 1826971) (lf 1826971))) (node (node (lf 13355901063) (lf 3522845) (lf 8560172045895129923620) (lf 13355901063)) (node (lf 1035923583015338118) (lf 105557948653632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9445602264933595545776) (lf 963856087936204828) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 972862741596012564) (lf 1876069) (lf 1876069))) (node (node (lf 9961448974183116652550) (lf 3293511) (lf 882806687403638840) (lf 9961448974183116652550)) (node (lf 131403519221903) (lf 8264843985735028801552) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388921925) (lf 15033172052) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930162339885) (lf 140750777180230) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 86321931657363) (lf 3539321) (lf 140753326932048) (lf 86321931657363)) (node (lf 101716973740197) (lf 9372026932528314974224) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 8855301945472603127860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731804336) (lf 891787498379329544) (lf 1153054011731804336) (lf 1153054011731804336)))) (node (node (node (lf 1597575) (lf 17249067201) (lf 891794095449096212) (lf 1597575)) (node (lf 990878240020267148) (lf 11544059948) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466523) (lf 95667980976156) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 698139315229851656) (lf 14832738461) (lf 14832738461))) (node (node (lf 79174032212100) (lf 3309863) (lf 792724799251415078) (lf 79174032212100)) (node (lf 59926403915789) (lf 1144019866924638272) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926090784102505085681668) (lf 98967589650476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 828752501791981604) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898505) (lf 3473749) (lf 9076897063737167347768) (lf 44531361898505)) (node (lf 62125695688749) (lf 6641602564839673528336) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886822541) (lf 810742496564248620) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 1071986464089030764) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5838675991) (lf 9663963152) (lf 5838675991) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 98966247473176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 8855401024664405458996) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547829) (lf 1153040260990173192) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 828744800177422358) (lf 4630683653)) (node (lf 794689) (lf 783720904101576748) (lf 794689) (lf 794689)) (node (lf 12684992669) (lf 9371720694350722990108) (lf 12684992669) (lf 12684992669)) (node (lf 6510321753) (lf 698136016963354636) (lf 6510321753) (lf 6510321753))) (node (node (lf 42334217674763) (lf 3522869) (lf 7969822198936891752496) (lf 42334217674763)) (node (lf 130304812916909) (lf 139648916504660) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430036103) (lf 112162266251316) (lf 14430036103) (lf 14430036103)) (node (lf 16040927463) (lf 828759098861748272) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316511015049) (lf 3473761) (lf 1153040265016705092) (lf 97316511015049)) (node (lf 106114751783057) (lf 6715425569931664982032) (lf 106114751783057) (lf 106114751783057)) (node (lf 130855441318030) (lf 1080958476085788716) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114718439) (lf 8559955857719852957704) (lf 17114718439) (lf 17114718439))) (node (node (lf 963853893275631750) (lf 79170474893328) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015777091735) (lf 7895981166252251250712) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401685) (lf 1080963973643927606) (lf 5973401685) (lf 5973401685)) (node (lf 135805189939383) (lf 7305793435686459179020) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2617319431) (lf 3211535) (lf 9076861016248450646038) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 1080959579020197934) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114341567) (lf 9371756723147742019612) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 738675560569667598) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112709673787525) (lf 3375425) (lf 1107982273275887664) (lf 112709673787525)) (node (lf 61026184060943) (lf 6715299469142098378768) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745221) (lf 117660629778496) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033582820) (lf 891820488761327684) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14161436819) (lf 3309933) (lf 1153040265150922822) (lf 14161436819)) (node (lf 12148170899) (lf 8855301925681393827856) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078722576) (lf 8855301942174068244526) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992432) (lf 792708306576998408) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410069) (lf 918841536568459288) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558581) (lf 8264952076524132401176) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866687640) (lf 8265105220901695832128) (lf 123159866687640) (lf 123159866687640)) (node (lf 1693418338862825560) (lf 792711605111881742) (lf 1693418338862825560) (lf 1693418338862825560))))) (node (node (node (node (lf 548871) (lf 115457101795695841518534718) (lf 9003083042754686468110) (lf 548871)) (node (lf 972878684850667668) (lf 918820090991370268) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516147) (lf 1143997876692123672) (lf 516147) (lf 516147)) (node (lf 999920077649821850) (lf 9372026965513663807564) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 40133315338245) (lf 3211553) (lf 1062939679261327396) (lf 40133315338245)) (node (lf 3154485291) (lf 105564055699520) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620096901296) (lf 918820091528314908) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047258149) (lf 738675561106538518) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956871) (lf 3424585) (lf 9076680890955053170744) (lf 9731956871)) (node (lf 131404458746023) (lf 95667175669776) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162573) (lf 131955757547606) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726061) (lf 129752774836304) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339658901) (lf 3359103) (lf 1153049062452035672) (lf 99516339658901)) (node (lf 134702322573461) (lf 6641530511643681980440) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 963869282075738164) (lf 65426915254343) (lf 65426915254343)) (node (lf 111830139851395719213236274) (lf 9002902895471056437256) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1335443) (lf 17248952545) (lf 1098959680724140052) (lf 1335443)) (node (lf 188431) (lf 12886237248) (lf 188431) (lf 188431)) (node (lf 4362575917) (lf 10469572636) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 792718755695558664) (lf 794719) (lf 794719))) (node (node (lf 1006739467) (lf 3440941) (lf 891803991053746214) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 112163272884296) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125358017388738) (lf 112161729380396) (lf 125358017388738) (lf 125358017388738)) (node (lf 15369543845) (lf 1044925283906158628) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140957193) (lf 3408215) (lf 8707755023276515573828) (lf 1140957193)) (node (lf 35737416605713) (lf 774698306382430224) (lf 35737416605713) (lf 35737416605713)) (node (lf 1062970472097464460) (lf 8265006130714777223212) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503584177088541573166) (lf 140753327317100) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 3691175943) (lf 774708755769425936) (lf 3691175943) (lf 3691175943)) (node (lf 31339772796967) (lf 112160387203096) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 864791188845625398) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896951) (lf 9076842994153359736840) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 8707745990788493377558) (lf 11074084997)) (node (lf 4362280977) (lf 918828892922937388) (lf 4362280977) (lf 4362280977)) (node (lf 4362592311) (lf 783712101901647900) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474265) (lf 747682759690207244) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 42334217805837) (lf 3506487) (lf 9076626843361478115376) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 1080987066810892384) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166964805) (lf 131953475846196) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 96767425773616) (lf 16577847527) (lf 16577847527))) (node (node (lf 792713258540826760) (lf 3195235) (lf 9076843027138708570180) (lf 792713258540826760)) (node (lf 132504104607917) (lf 810727103401459728) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395977) (lf 7084360467899201519662) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 675614716265152520) (lf 1974385) (lf 1974385))) (node (node (lf 963870385950048390) (lf 1080943082922860560) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669463) (lf 6641611576436974796824) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288981) (lf 9372026953419035902006) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 8707754992490189996044) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764852231) (lf 3326223) (lf 7231916400593078714404) (lf 4764852231)) (node (lf 1026919682631049378) (lf 98966985834548) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1144019871287656622) (lf 819740899725983772) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876163) (lf 882783600545136654) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3522881) (lf 8707908134668730171440) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 684626313834856464) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933703852041) (lf 13690830920) (lf 48933703852041) (lf 48933703852041)) (node (lf 16108036324) (lf 1044942876092203076) (lf 16108036324) (lf 16108036324))) (node (node (lf 46730922074131) (lf 3285391) (lf 1153049061244076102) (lf 46730922074131)) (node (lf 16308920467) (lf 1080943082922901520) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 918829987132964910) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 828737103596027912) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825410057) (lf 1080947480969109528) (lf 3825410057) (lf 3825410057)) (node (lf 3825655833) (lf 7527091320773662916632) (lf 3825655833) (lf 3825655833)) (node (lf 761931) (lf 9371954901322555981888) (lf 761931) (lf 761931)) (node (lf 1693417238545760312) (lf 1153018271159943182) (lf 1693417238545760312) (lf 1693417238545760312))))) (node (node (node (node (lf 1106053) (lf 141304358887615) (lf 6493992585651732906004) (lf 1106053)) (node (lf 1269907) (lf 963877533110681628) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 1143997876692221976) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 1144037459110920276) (lf 6510321693) (lf 6510321693))) (node (node (lf 9740205138888510980100) (lf 3227941) (lf 140748494864420) (lf 9740205138888510980100)) (node (lf 11745452171) (lf 963875879145463872) (lf 11745452171) (lf 11745452171)) (node (lf 680003) (lf 963856087936303132) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 891797948437413910) (lf 7852564549) (lf 7852564549))) (node (node (lf 783705509597364358) (lf 3457357) (lf 8707755016679445807160) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 9664266256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827885064449117683724) (lf 139654083887216) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057627309) (lf 1044953871208480856) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 702645114753925252) (lf 3473791) (lf 9076861061328427384936) (lf 702645114753925252)) (node (lf 101716973625493) (lf 7526974227183351070744) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 918833285667848244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880275) (lf 1044909887320621064) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 872488965) (lf 1157564758318907584) (lf 9076861015148939018260) (lf 872488965)) (node (lf 237585) (lf 13690830915) (lf 237585) (lf 237585)) (node (lf 4094009373) (lf 123155772080156) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 85221278613512) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476770955) (lf 3178801) (lf 1071947978161913894) (lf 11476770955)) (node (lf 97318390292621) (lf 963882476215304259) (lf 97318390292621) (lf 97318390292621)) (node (lf 1026932878448541828) (lf 105564793733166) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 792724804284579878) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398541) (lf 3359067) (lf 972885277557784644) (lf 44533509398541)) (node (lf 11215908654132681342992) (lf 6641611572038928285712) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13624729743) (lf 1008900880974020652) (lf 13624729743) (lf 13624729743)) (node (lf 16175194347) (lf 8559928836122088685576) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615582834835) (lf 819744752043212816) (lf 100615582834835) (lf 100615582834835)) (node (lf 30239992635415) (lf 131951596797976) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 8265006136212335362102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 738667310071709708) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221601413) (lf 3293449) (lf 8707754997987748134934) (lf 13221601413)) (node (lf 352291) (lf 1080958479508570156) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 9371729701549977747484) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668568) (lf 891797947766325260) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 81000834017453136398098436) (lf 3277113) (lf 9076680886557006659632) (lf 81000834017453136398098436)) (node (lf 8707709974640019669132) (lf 1144037459110920259) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874311) (lf 112162400469046) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1098975076504469552) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3178857) (lf 1153056757691367492) (lf 1204243)) (node (lf 1080969475564880044) (lf 7084369458605781860368) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750395921) (lf 7896017207143898185774) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913489) (lf 6493992579054663139336) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759301653) (lf 878287699444989976) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 783709903683698712) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288921) (lf 7896125303430559924288) (lf 6510288921) (lf 6510288921)) (node (lf 7986913337) (lf 9076842996352382992396) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 9597689991) (lf 3195157) (lf 8560081973902582349860) (lf 9597689991)) (node (lf 1368103) (lf 1080962877555081268) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 7527136358968959959068) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892547) (lf 1062934733740933134) (lf 1892547) (lf 1892547))) (node (node (lf 7526974222789667537028) (lf 3227973) (lf 8781713125362212110384) (lf 7526974222789667537028)) (node (lf 97318524510375) (lf 9371630615761105649680) (lf 97318524510375) (lf 97318524510375)) (node (lf 99135754527527676485861384) (lf 16107044936) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 140750642962500) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190542357) (lf 3457393) (lf 140751984590928) (lf 46731190542357)) (node (lf 29140480991253) (lf 8855355968876922372112) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 9371954891426951331886) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192074417) (lf 7305793433487435923464) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84122774184073) (lf 13087506460) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511056563710617616408) (lf 8855256894083166552088) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1007699) (lf 123151745450056) (lf 1007699) (lf 1007699)) (node (lf 17248985277) (lf 8707745986390446866446) (lf 17248985277) (lf 17248985277))))) (node (node (node (node (lf 1597573) (lf 1153061708313116862) (lf 9002839851673342902292) (lf 1597573)) (node (lf 10478164998020038557708) (lf 1080953531236483100) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564851) (lf 8855446045267516456984) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 9372026976508780085344) (lf 15101305037) (lf 15101305037))) (node (node (lf 84122371432583) (lf 3162407) (lf 9076843009546522525732) (lf 84122371432583)) (node (lf 26941055131685) (lf 1008913531800387648) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728707) (lf 9371909845535072895004) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1071941933532561430) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175854093) (lf 3244369) (lf 1062950674377605176) (lf 26939175854093)) (node (lf 8781505959233624260750) (lf 123154966773776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 8855220876281263800364) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 1071984265065775208) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 810733705035423876) (lf 684626312694005776) (lf 9076870070726705397868) (lf 810733705035423876)) (node (lf 134702322458773) (lf 8855139800492854706200) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 9371864822732938641460) (lf 135804250415315) (lf 135804250415315)) (node (lf 2007157) (lf 1107960283043332104) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 7305703369191469744150) (lf 1409392645)) (node (lf 532505) (lf 15033983072) (lf 532505) (lf 532505)) (node (lf 1581245) (lf 7527046286976412385308) (lf 1581245) (lf 1581245)) (node (lf 17114587351) (lf 1071941932593037320) (lf 17114587351) (lf 17114587351))) (node (node (lf 1155085) (lf 3375413) (lf 9076861025044543668262) (lf 1155085)) (node (lf 103915728511141) (lf 1144026463994478659) (lf 103915728511141) (lf 103915728511141)) (node (lf 12027736542807803314182) (lf 123156980039726) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 972868789379727398) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436219409) (lf 3318163) (lf 1107993268392165444) (lf 5436219409)) (node (lf 11216124835161333661712) (lf 783705505637187600) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040648847) (lf 8855355984270085161004) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735727) (lf 7231790284410349322248) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782161559) (lf 878307490117713936) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957927) (lf 6715389545532692463640) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 918834385179476022) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 7231952416195958210572) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7231862348606289805445) (lf 3195149) (lf 9076770944255903072278) (lf 7231862348606289805445)) (node (lf 1466531) (lf 864786796906020910) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 810733700471226396) (lf 8523341871) (lf 8523341871)) (node (lf 827459) (lf 1062934733606715404) (lf 827459) (lf 827459))) (node (node (lf 95118293049483) (lf 3473723) (lf 8707755012281399296048) (lf 95118293049483)) (node (lf 61026184060971) (lf 83572547584016) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729259986953) (lf 139650191573046) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258185) (lf 891813891691561016) (lf 7047258185) (lf 7047258185))) (node (node (lf 12013707411) (lf 3342697) (lf 1098987168514834502) (lf 12013707411)) (node (lf 1080969475564863632) (lf 9371765723749927010320) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62127843385361) (lf 8264961095818015064110) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695729) (lf 8560036922513145774088) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5972893719) (lf 864780748853870616) (lf 5972893719) (lf 5972893719)) (node (lf 9076626847213796245654) (lf 9371729699350954491928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15034163414) (lf 963875879145603136) (lf 15034163414) (lf 15034163414)) (node (lf 7852597337) (lf 738668409583337486) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10134610055) (lf 3227927) (lf 1153018272636338212) (lf 10134610055)) (node (lf 88859811120685952352403462) (lf 100066497560630) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197728441) (lf 8855301932278463594524) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 792718756500865044) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980976582788) (lf 3162439) (lf 9076870037741356564528) (lf 7527046286980976582788)) (node (lf 97318524477583) (lf 7084252365015470014480) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980235) (lf 123158993305676) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1044943975603830854) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 1108013059601662032) (lf 83417800140907063963435012)) (node (lf 64325255864357) (lf 1143993478645710864) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 7527136372163099492404) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347121) (lf 8707745983091911983112) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 119307280507017) (lf 810733699330375708) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288703129) (lf 7896071238244798824472) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 1144046255204073544) (lf 1810635) (lf 1810635)) (node (lf 140753864720572) (lf 8707754993589701623822) (lf 140753864720572) (lf 140753864720572)))))) (node (node (node (node (node (lf 90119) (lf 14093884496544902529086) (lf 9076770939857856561166) (lf 90119)) (node (lf 119309428007049) (lf 864776894858919964) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532881048) (lf 963853888912949272) (lf 105565532881048) (lf 105565532881048)) (node (lf 1728715) (lf 9371909871923351961676) (lf 1728715) (lf 1728715))) (node (node (lf 13356032135) (lf 3408159) (lf 891802891542118436) (lf 13356032135)) (node (lf 1035927981061849222) (lf 107215269199936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620231151800) (lf 1008892084880998428) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 1044920335634071572) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387275) (lf 3342663) (lf 8560172056890246201400) (lf 96216999387275)) (node (lf 96218744414351) (lf 8855139796094808195088) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710789) (lf 16107044948) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 140750776918086) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516071190675) (lf 3187075) (lf 1108016358136594512) (lf 99516071190675)) (node (lf 101716973740181) (lf 85772107743256) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974708232082422267924) (lf 9371810779537410097204) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153054011597586608) (lf 7969885227341442498568) (lf 1153054011597586608) (lf 1153054011597586608)))) (node (node (node (lf 1204363) (lf 141304358904033) (lf 8560181044298291658772) (lf 1204363)) (node (lf 990895282651873428) (lf 13087637548) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1400987) (lf 98966515908636) (lf 1400987) (lf 1400987)) (node (lf 1810589) (lf 698140414741495816) (lf 1810589) (lf 1810589))) (node (node (lf 83572078723204) (lf 3326247) (lf 9076590809066900946982) (lf 83572078723204)) (node (lf 90671650296583557193433100) (lf 1144021520621748288) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681079912863791333380) (lf 100067101294636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 882795697320525860) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288473615) (lf 3490133) (lf 891820483728162884) (lf 3288473615)) (node (lf 35737416622097) (lf 7084324422609508073488) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062970472097464516) (lf 8264952087519248678956) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503584177088541573222) (lf 1099008061853302892) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 47832447000599) (lf 10939924496) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 100065759117336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 8855446060660679245876) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706416615604) (lf 8707908112678497615880) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 7305793441184017317910) (lf 4630814725)) (node (lf 4362313753) (lf 810742501865848876) (lf 4362313753) (lf 4362313753)) (node (lf 1548461) (lf 6641611578635998052380) (lf 1548461) (lf 1548461)) (node (lf 6510288977) (lf 698139315498287116) (lf 6510288977) (lf 6510288977))) (node (node (lf 24740957921293) (lf 3359031) (lf 8560118009296671146032) (lf 24740957921293)) (node (lf 130304007577741) (lf 139646433132611) (lf 130304007577741) (lf 130304007577741)) (node (lf 15503777927) (lf 12080283700) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 828759096714264624) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316510998665) (lf 3490145) (lf 8707908145663846449220) (lf 97316510998665)) (node (lf 132504104607919) (lf 7084360451406527102992) (lf 132504104607919) (lf 132504104607919)) (node (lf 130856783528078) (lf 8855446056262632734764) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040911023) (lf 8707529810309797806088) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386017198226) (lf 1008895936393117712) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802505339063) (lf 8264916047727113371672) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288983) (lf 8265105215404137693238) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365782) (lf 882782498147827724) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4764803079) (lf 3244303) (lf 1153052356557783062) (lf 4764803079)) (node (lf 99517413499013) (lf 1144009973803499566) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 7084369465202851627036) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 747682759824424974) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 3408193) (lf 140749300170800) (lf 95118293082253)) (node (lf 25841409253391) (lf 7084234350616960499728) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166948361) (lf 123158187999296) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033582820) (lf 891820486613844036) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7748434236364146507923) (lf 3162479) (lf 8707908146763358076998) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 9371810759746200797200) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 9371810776238875213870) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 8560081958509419560968) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893717) (lf 83568521404440) (lf 5972893717) (lf 5972893717)) (node (lf 31339772813337) (lf 8855247886883911794712) (lf 31339772813337) (lf 31339772813337)) (node (lf 15034163352) (lf 8855401031261475225664) (lf 15034163352) (lf 15034163352)) (node (lf 1693418338862825528) (lf 8781442890692871716878) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 286731) (lf 141304358953199) (lf 1153052356020912142) (lf 286731)) (node (lf 972878684850667656) (lf 918841536836894748) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516139) (lf 918817892505059352) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 1080981565829988436) (lf 1810525) (lf 1810525))) (node (node (lf 40133852274697) (lf 3244321) (lf 1071946878650286116) (lf 40133852274697)) (node (lf 3154468875) (lf 105558753960000) (lf 3154468875) (lf 3154468875)) (node (lf 565315) (lf 7896125283639350624284) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 792718756635082774) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745239183) (lf 3375437) (lf 1153029269094957112) (lf 11745239183)) (node (lf 131403384938639) (lf 98965710602256) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 139652339056726) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177957) (lf 130852286480464) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516071190661) (lf 3383707) (lf 9076861052532334362712) (lf 99516071190661)) (node (lf 103916265447589) (lf 6715317487938654404632) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1008905279020531764) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896691) (lf 9076689871766028861448) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597587) (lf 17248952513) (lf 1107966880113098772) (lf 1597587)) (node (lf 516111) (lf 13087801408) (lf 516111) (lf 516111)) (node (lf 4362575901) (lf 112160655638556) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 828747552714588168) (lf 8523604055) (lf 8523604055))) (node (node (lf 2885804043) (lf 3506477) (lf 8560181054193896308774) (lf 2885804043)) (node (lf 90673421238057828838834188) (lf 5637734467) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112163408068740) (lf 11543412780) (lf 112163408068740) (lf 112163408068740)) (node (lf 1892455) (lf 1062939682415673380) (lf 1892455) (lf 1892455))) (node (node (lf 26939175837705) (lf 3424599) (lf 9002902928456405270596) (lf 26939175837705)) (node (lf 62126769446957) (lf 8264916043329066860560) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854107422429315212) (lf 8855301941074556616748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584177088541540398) (lf 140753998405750) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 5838659591) (lf 774698305241579536) (lf 5838659591) (lf 5838659591)) (node (lf 31339772698647) (lf 10201235480) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 7527136373262611120182) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 1153049057083326472) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13221568645) (lf 3211529) (lf 9076680872263355498518) (lf 13221568645)) (node (lf 10625756967207180632080) (lf 918841537910636588) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 4362592303) (lf 783712102706954268) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095064) (lf 792718755963994124) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 80999653353768227677749252) (lf 3522871) (lf 7305793455477668479024) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 1080987063388209219) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259987013) (lf 139650057355316) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 972874286937866288) (lf 16040911047) (lf 16040911047))) (node (node (lf 96766755192972) (lf 3228003) (lf 1153049061109858372) (lf 96766755192972)) (node (lf 132503030833297) (lf 8264952072126085890064) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418185) (lf 810743595270570030) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 8559964864919107715080) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 1144003925214478352) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 6715398552731947221016) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 1080969471201968192) (lf 5973385289) (lf 5973385289)) (node (lf 1144050110474928310) (lf 1044912086343876620) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2617434119) (lf 3457297) (lf 7305703376888051138596) (lf 2617434119)) (node (lf 1026915284114751620) (lf 107214463893556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 7896026204447548293148) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 85221681266702) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093893) (lf 3547567) (lf 8781695110963702595632) (lf 112710479093893)) (node (lf 91277957880799342247591950) (lf 7895891089861657165840) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729796874249) (lf 688200) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 1062957274601717828) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190509587) (lf 3342703) (lf 9076861042636729712710) (lf 46731190509587)) (node (lf 8929043885775664726162) (lf 1143993478645612560) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 8265060175009817395246) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 7969822176946659196936) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5972893705) (lf 1080947480969371672) (lf 5972893705) (lf 5972893705)) (node (lf 4362543157) (lf 819738700702728216) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 9372026958916594040896) (lf 778323) (lf 778323)) (node (lf 1040507) (lf 7305793436785970806798) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1138821) (lf 1153061708850118878) (lf 738671708118220820) (lf 1138821)) (node (lf 1269899) (lf 1008895937198424092) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 8265105198911463276568) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 1144046255204073556) (lf 6241820749) (lf 6241820749))) (node (node (lf 9740205143286557491204) (lf 3260709) (lf 8560262117887677497380) (lf 9740205143286557491204)) (node (lf 15772016811) (lf 963877535526600768) (lf 15772016811) (lf 15772016811)) (node (lf 1614019) (lf 1080949679992766492) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 85222218137622) (lf 7852564517) (lf 7852564517))) (node (node (lf 1187857) (lf 3490125) (lf 9002902921859335503928) (lf 1187857)) (node (lf 8781442908838841073806) (lf 112159850332176) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947084) (lf 7084333445201925619756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 1062968269717995608) (lf 15906676941) (lf 15906676941))) (node (node (lf 810733705035423890) (lf 3506559) (lf 1153051262549065832) (lf 810733705035423890)) (node (lf 134702591025317) (lf 702645110390882328) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 7896125296833490157620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 1062924286098538504) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409359877) (lf 3162371) (lf 1153052356423565332) (lf 1409359877)) (node (lf 532509) (lf 13691805772) (lf 532509) (lf 532509)) (node (lf 12953559221) (lf 131951865233436) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 972862740790706184) (lf 1843423) (lf 1843423))) (node (node (lf 13624254603) (lf 3211569) (lf 9002983976757023670310) (lf 13624254603)) (node (lf 130304007577771) (lf 1008918473160097859) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630279) (lf 11677532206) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 882796796832153638) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288473609) (lf 3391835) (lf 1044942872669454404) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 6715398548333900709904) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040681615) (lf 1080958476085690412) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735783) (lf 8707502788712033533960) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118207768879251) (lf 819734301515366416) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 139648178307096) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 8855301946572114755638) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975031351) (lf 7231871351402665394188) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 1044917583902015510) (lf 11074183301)) (node (lf 1351843) (lf 1080958476085649452) (lf 1351843) (lf 1351843)) (node (lf 516151) (lf 6715425576528734748700) (lf 516151) (lf 516151)) (node (lf 140752589652184) (lf 85221547048972) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 86321394720907) (lf 3359035) (lf 1153029268558086192) (lf 86321394720907)) (node (lf 8707709976289488437388) (lf 1144046257687216240) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453641) (lf 117659958689846) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 1107982275759226928) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 3211625) (lf 972886377069412422) (lf 1543675923)) (node (lf 1080961229026328720) (lf 819734301850910736) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843418129) (lf 8264952088618760306734) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913457) (lf 7305649318299359805448) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48929945346069) (lf 10939990040) (lf 48929945346069) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 7895990173451506008088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 8265060184905422045248) (lf 5973286937) (lf 5973286937)) (node (lf 7986815065) (lf 9076861010750892507148) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 10134560903) (lf 3277077) (lf 8707655926492527198244) (lf 10134560903)) (node (lf 10846928735012479320070) (lf 1080962874132160564) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197744825) (lf 864776895999770652) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 1071941932995690510) (lf 1892515) (lf 1892515))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 9076861030542101807152) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 85771570872336) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 17046683720) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 140750642700356) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 3482023) (lf 1062977062656868432) (lf 46732801155093)) (node (lf 64324987412517) (lf 9371864802941729341456) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 819754093060210740) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419363505) (lf 882780299124572168) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101715094462613) (lf 783715955829489692) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 9371765728147973521432) (lf 106115288719541) (lf 106115288719541)) (node (lf 12765696389844770111562) (lf 131948912214088) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 17248919741) (lf 9076680867865308987406) (lf 17248919741) (lf 17248919741))))) (node (node (node (node (lf 1138823) (lf 1148553160883421374) (lf 7305793440084505690132) (lf 1138823)) (node (lf 103914386137229) (lf 1080949679992627228) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 9371954879332323426328) (lf 1564843) (lf 1564843)) (node (lf 1843421) (lf 129752774959212) (lf 1843421) (lf 1843421))) (node (node (lf 84122371432581) (lf 3211559) (lf 9076861023945032040484) (lf 84122371432581)) (node (lf 26941055082509) (lf 1080969474624847936) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613893) (lf 9371954881531346681884) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 140747555692566) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898509) (lf 3375445) (lf 140749837041720) (lf 44531361898509)) (node (lf 1450033) (lf 131951059927056) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 7084360466799689891884) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1108013062084804712) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 734172510832263184) (lf 9076897092324469669996) (lf 1237015)) (node (lf 6936804533563976614036) (lf 9371648634557661675544) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 1008905279020630068) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564565) (lf 140746615816200) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 2483134469) (lf 3227907) (lf 9076590800270807924758) (lf 2483134469)) (node (lf 794649) (lf 16107462768) (lf 794649) (lf 794649)) (node (lf 12685058221) (lf 774704903452196892) (lf 12685058221) (lf 12685058221)) (node (lf 2089183) (lf 1098963530357309448) (lf 2089183) (lf 2089183))) (node (node (lf 24740152582155) (lf 3391797) (lf 1153056755678101542) (lf 24740152582155)) (node (lf 97318390243469) (lf 117653516222531) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821732469624815622) (lf 100067638165556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 1044926383417786406) (lf 7986798663) (lf 7986798663))) (node (node (lf 82209907429028706310520840) (lf 3375457) (lf 140750642348100) (lf 82209907429028706310520840)) (node (lf 106114751783085) (lf 8264925050528321617936) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845455) (lf 9371864818334892130348) (lf 16040845455) (lf 16040845455)) (node (lf 16175194287) (lf 7305577260705321746440) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782145171) (lf 918823943845543952) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 7084324427007554584600) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 7896125297933001785398) (lf 1777753) (lf 1777753)) (node (lf 140204310323415) (lf 828739302619283468) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1105927) (lf 3244301) (lf 1153040261929697302) (lf 1105927)) (node (lf 1351717) (lf 918829992434565166) (lf 1351717) (lf 1351717)) (node (lf 1040447) (lf 7896017197248293535772) (lf 1040447) (lf 1040447)) (node (lf 827427) (lf 1071941932861472780) (lf 827427) (lf 827427))) (node (node (lf 112710479093899) (lf 3506491) (lf 1044931877553176624) (lf 112710479093899)) (node (lf 26941189316623) (lf 6346364587667236257808) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933703852101) (lf 12885491776) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161865) (lf 1044936279022436408) (lf 7584161865) (lf 7584161865))) (node (node (lf 14161191059) (lf 3359083) (lf 1107994367903793222) (lf 14161191059)) (node (lf 1466419) (lf 7527136352371890192400) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 7527136368864564609070) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722499121) (lf 6789194527430081380360) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 31337759301641) (lf 864774695835664408) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 7084360455804573614104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687640) (lf 1008911876090396736) (lf 123159866687640) (lf 123159866687640)) (node (lf 7852597305) (lf 747675608838094862) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11208351879) (lf 3277079) (lf 828752496758816804) (lf 11208351879)) (node (lf 100617059360903) (lf 1008906383028650038) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197728433) (lf 9371810766343270563868) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990851) (lf 882790749048438804) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3211591) (lf 1153052358302613552) (lf 1171471)) (node (lf 131403519221927) (lf 702640711539064848) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925323) (lf 131955086458956) (lf 1925323) (lf 1925323)) (node (lf 62129722712141) (lf 1062958374113345606) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 83418980732527781374738436) (lf 3375481) (lf 140753058463824) (lf 83418980732527781374738436)) (node (lf 64325255864341) (lf 8265105194513416765456) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 864790090139303988) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314353) (lf 9002893888271801679880) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 119309428007063) (lf 819744752848519196) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565532897460) (lf 8265006119719660945432) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 963882476215369804) (lf 1810587) (lf 1810587)) (node (lf 140753327849660) (lf 1044913185855504398) (lf 140753327849660) (lf 140753327849660)))))))
set_option maxRecDepth 524288 in
private def p37388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7420e83dea66301240a092eca65f1a74374532d80d202b4009525b84a2496a995c07b0d9e1684264532984a64c6a993c8a1264b25f443353238cfe19cc990c5a909914c7e00c801503854c7600a81c4a6371adc037827aa633094c0ab81d5075e09ec0d9931791460ea64b6887e874b0ea420b83a4a3ff021c8ff53158c6e194a989c63f0e76205a908c46b24214c462fc84691035072e02480a1003e03da0e3c1cb0042071a987c25700a609aa986c4fb0a85064e0ad8192a617187c4168652a6131ab413953078de61d2a982c0b301e54c0e11d824118014c0611d824113b94bfe23383d6a5fb056c0e252fb8cce19a43a54bd98476090c5ec51b985e21fbc8dc52f991c6257297bc38d03254bd641c8954a15b1ad435b90ac84c7094401f82a504c54bce0ad8198a5e302cc08a52ef8c761832976c0b301ed1f3e3c787a68f971f2c33987cea1c34384871874f21bd12d629284b4983b08ec1218c1ca5d70964974c6d505114b9e30e925ca5b717e42fe85408caf090c96d46558cae17e432a52e58c424972470c999082623bc47052e38776264c465c98311954b863da87b117ed4b7e366880f0f914b7624b86a909694b6e11d823517354b66121823b04822ffa96bc21304514b5640a84630e954b4e120823b046a2e42968c0b301e943ae10b821301e9431686290eaa59f096c1498030a59b2b6c11c8af0a5234af49488098a527019c94952cb876209ea964c46309054b1e0868150a58b019c01c9292907320e4961c8fd25794b060118682a57f1b0c95ec49109794aee24b84aca57318142a152b786c610a279ac1291e694ad60fe924ca56701640ca52b184b21b4434150afa15e3e240398f5ca15f019403390ae90872294421890509814abe12981d9076e0244956c27b255746fc42652a982c6167c2b952a78c6e150a952c6d100f20a12951c0a7015601d40a752a1909a20e447e84bca53f0254449c893253b262442748b992fa22e294dc6e104f24a668df8954a52f261c45a528fa5024a3c04a5295a4ee2462949c491097a0254948c8fd251f261c426498d931a263c48f528d84722bda945c29106254a2603a85429247260c49152878e9204542a15285892e4a0e02784b2a5031244129889d11fa09ec3da84bea4ff08dc58940d58436035293ec059096549ee4c388369303113c2394847908e260293cc48f094d49de4c388fca4eb08cc62952738bfe182c2944845908a23ea938c25104c549be03b80a2a4db086c57b526b846e2b9a934c07500f6150a933ce99045a39ca73cce791c4e07447124e7983c6076473c52658d8a1b8a931c0870a8509861288260a4c3123c34584e1094d497e5d985d11a09497631b864e8f231e44306525b86f61a34021826481fb056c0ca40f981f2005c07e52598fde1ec4402525788ca18e4415881b0d9a10f430f87ff0de6067228dc63924ad145628a85ed0a35495e415925588ca2072929d1fd1111494631187fea49f13fc31f8741103a107c37d419d8ffa1ffc3c786a30d05065e0cb80190339123612b804d0d560e5c138448b891a105424540ab81560054054524d80ee02a2925c059095d20f6009883d107549268d9893ea3c70cfc8f150eba1d2431c3ed90f0a18b492486287d921d549263f187d72199491e235881ea48b1a7c25652438d421b9a920c68d04c548fe12c83c9050d20662348818a47b22640be8879908621e291dc5a7099148e612c86cb050948de369878f079a1f3291ac36b085148ce1b183d8a46301640cc522f82b6072246ac96d11a948b624b825700b600c2915c6a50a4212d2914c98910e9259e4c389669cef39dc30652278d5a016c2585225927a23e2911c989112548863c787cc980b15ec602521f82ba10a244dc057073a066217dc845113502ee10b80ba85eb0bec17a8428a43b187490dc4fb0a51486601381cca42f1b54143521584b20a22909c15b038546a631091a8a3f7084c8fd52118c7e1d2440e520f84b21b5c144520d88761222905c97d10bd482621e8488a3f3084c8fc520791ee48164b6887692c725f44b148c58c3a14a2425c84b1189480e30f84430ffd48064c488f2a3ff1b5c143400d801a00043488707094e258c4be88f49257263c49548ab931622aa498c949126147f6423892e919b24c44a488cca3e3084c8f851fb8c4a47e621d8228a3ef23e449e8898a3eb188c29751f3887247628d5c6252355220e4608983110547c631391eca3df23cc4c48956a3db112411451eb92ea1d9a8f4c98d131e22f28f3c29106291bb636386e28dd71bac33386eca3cb25cc3b54975931a263c4b84849909225d28f1c439090547861fe91aea3bf0f848eec4230639476e12d825d0851476614882d2a3af111c38d88009103262c44048bf931622fa8eac49b093a18328e9c5c50ad216128e8c5690b31473e1b191cd852210fc21445678ace18328e5c5730c194726220818d044d471e1148225088206628e2c3610775470e35484b2a38322448dfc987113946f64cc847311db212c476494b9072252c33251b9a372202a8ddc2f123732654459c977116522c64c788b0a36f056c01851b5932e222e4a4888aa367263c4c651b1882e0f628d7c437090546b621f82cea357084c07891a9888a08a28d3c6790cd211243138227100206343d342278426089a8d2c4ff0a81) (ReplayFast.packedGroup 6 0x2e414c54058c3e49729f3d3a921194edea0190828df31a54848468f8d1e4f9c37c53958f2610a29c2c77b0dc94a3e1e883d308512bfe32c92928df3421c32c93b68d1f423434890832806196484380670d1e1b2c363906b21264e84947468f80ce423434890830d1e4244342865d0cb22bfc844939510ae238c483938521261e3c37c539583de026237cc65d0cb2215c42a88e3127a241c45284bf272a162c2c786f920d52bfe033849701163aac9d086e327be02542599245202e215c02a88e31f6a241c25f858b0bba18742968603044a194c10d877f02a62bfaa00c1e100c65002a01c6c927a5500601d9359253a024a9ffd3f320e14ff608293528007000c08253fb839e4dca9fcd01727ef0e643d353f58dca4fce3bf9094a6e74dcc20253f191e626249f553ef87324fb60f19016a7d723fc95f53e9879a076481c53d9a71e024a25dd08b09764f649f3c6c927a14f96847853d1fb94f4634d93d0a5971b04965409b8fb6424a04cc0990002026a9f1c3cb050d4f862c5858f207248be0fb922ea7b3422c9ec84baa7bf125c93e53d9a10e4f6483593a127b54f763bc86e4a7b71b0c94953d98d361b2c9e8d3a90dc94f262d5922ea7531de484a46f98f9a0f5481c44bba116423425d93a921121be48358065279241fc9eb93d0a7974f2c170908ea7af213c4c488f30d924f5c9e1d3c321254f5e9e693d5a1064f4e34f86e8a79b123c9e653d1893202549cec03300764e7484153cf84f609dc35e93cb211d4f3601d84a926b215ec3f990910732405a9e5c53d1fba0b7c83887750dd54f269d4908900ca07cc04c93c790aa24f445280650fb61f8484a909321221a749e283af277e16cc81c53c584a61b2413d86bd211e1dcc37146f9a11a4ea484486c904b21be483f82870796424c36493c38fa64eee99790908df3096484686f92776483a9e0c29708514efe36493bd893213229ddd08d2752422436484990fb61f8484a909321221a743c792df0d060a5c27f86faa77314f40a8529da53a23ca408c21f03351fce01d935921221a743e746f987564ea484481f304b21b2424c87db0fc24254849909107aa0f441e9869d0f1e40e43418063013221344c3887b0df24ee40d946f99d5605543f988110b5a16c430686f90fea10a2408c78f09321f1c40884ff23954ee636484990b1613229d4c6c9093213242d485a72072424c03193a310ae2154471893d12de22949d4906b04a61b041db827aa7670eac8ff53a98d92126426485a72126096414286eb05b21d3439f908f0dde1ae439544bba10e422c03393a1012a215449e88a527520eac9d7906b0d96215c471890709224ecc81c933b21264ee435d908f212a203c3b986e50cd612ec2c587c6a773422c9dbd3a125254ed623883f4a767019c9d0809510aa24f445293a907564ebc83593a521261afc94953918cca1dcc9c853af84a61b0c13d53a980ce4e8404a885711c6241c9d493aea7631b2c91f53afa57e41aa9d6d08f2757203c84a53a98d964e9e12c8286a74b1b2c12c83d5050d4e8e04a93a1806600ec841939f892e4e7634f84b2a55b094c0ef83af255a02629cdc77321294e6616f8278a72f12443e692df0b16423c35d84bea72b124412986c304f612fc1d5858b0f994e4e482937104f14e46377908ea71f215c9c5c8e3120e4afa9c2c4910d7e163425f533985fe48e2856c117267242b49c28f5900f6421c26c938ea70b048426e8fdd0102421a856d33900be4e2c7ac807b00ee01e403a9087207241ac8568fdd022e4e149c7d089268e42443ef907f271b081c055538ba11a017c0908fdd00fe020403e906b215a421c81c92c3130e2554370874d0e9e423c84a936da6ae4db29c4c3ab08094e1612984910b1e12fc482893d114a256c13c86e105d61d349c25387802a00948e15385a11e4db484a5339a11a017c84193811eb200ec27481211fba01fc040807d20d642b484390390f12076499c42c38d6e078404b909510ae2154471893d12ba2294370874d0e9e4db484742b585860ad42145383a44242429c0c07700ea4dfe81c937d845a3f729bdc27d26af4d5c4535379802a00849bbc39903314dd60ab9016a6e7120484a5371927a22929b7c6030a4d20e6253883911e11e2612984cf091e1b843a6874f211e42549b6889f114e2624471894d11e6241c25384bf26761bfc2c590930cca1b3440787890f8d4db6129827b268209e41d5909305b24dae366880f25be4da633c874aa6cf0b1c07b85030a4a420c01d84a6a6cb005400f8687211a1a2c16390830a4a03da2d2c08320d6021484386c300ee3d6426d807d1fba017c0f781212521167e2d2859f0c194d8e93b8954a6c3045c01b901702b600ec8418497267a00cc7558137024241c47ee80b30062097412d935f08520c04978535f85864d7610f9304a6b70b8413c5359891e1a542bc84a8a6af238c48392bca6ab0dfc0c052838fc242422ddc499250516e62dc86010b754d4e0878fdca6a31e3c3548682a69f15ec254534d80c23f729a5c48f00e2133c2c99349a6760ea40d953478d524a129a2c4972385001603181b3000a025a9a1c1d9012d4d061db9328a67f1f8c3ee907f0732424299ec039006a3ed21d4c3a912054cee35f8593097d4ce64ad8097266f24f442a533583fa4cce03b80a687bf1b4c03d84c887bb)) (q (ReplayFast.packedGroup 6 0x2fe101938a81530ce408b84bb1eb202a425d8f590672045c05284bb1eb2422c19c80bf03f6081c0e78117009e05fc84140bf822e02a4843907f022e02fc81c81fd211202940248fb5026650d22bcc07317c24eba05fc117014a012c80b815700923ed40279083006601c424886eb0e9a04cc08d90711fba1dec3ba9239211a423c835850f0d221bbc12984a711f223c449e898712ca20dc38380bf00250ce625d8f59211615e419c487784b247fa2bcc6c9093213242bc941b0b664f0c844485f83ea029a2bcc6c92072511499794030dd61ba484890830e9a1a1434d848f211a15e405380330096012480b8fb50afe143c25488f911ea24f44be896510be21dc1518b6ba70a41c243bc70701a61bbc05693e48af3420c2479091039e081c1009089202e15e40228b6b095223dc4b68877045a50f47ee81411f69511683f86c90dd21a7484894450fc31f848445445a12241fc91d9436a88700cc027935921054e2e02580a097c34e2c453493388720b322bed01720fe42441d2837f17c10ce684384bb1eb2422c19c857d126640e40e780a70096405ca2181e72111510e9d8906b014e1b0c0398491277612fc482893d114a30141d5931e980b01cc9d74933839e029c02585d983a2405a2bed08b09763d6419c857d210d05fe84484bb1eb2421c248903900e2163c60282530d8612fc47f898911e620ec43a85d9014200cc0258049202e3ed40ab857b002605fc06184a48bb3163c2488071097e23f44c3893311fe262443a8201202e055c022857b0bb205fa602d087211240e42c78071211612ec7ac849120d6301412c86cb050e08041d583cb202e424c0ab9348a8831dcc932543d8082055c2bd821b02fd301684390892072163c845906b04b21b2c14383cb0b722ec22ecc2390bb115f62be80a50152013c02582072106405c844857b16d515f62be903903f6029c027804b0092301235fc2a3211915f635f906b0d8601cca168fb50afa029c027804b180b420c80b943d180a4222a1ed0171f6a3aac10d8b93044a18842f3457d8922081c100809f2112405c2c78157007a086c25f88ff131221d40bf857d0af64244841869d2723125c25946bf8dd6124412c86cb247e0a1c374932f20720eac1e586850d3642440389093211a1e2c35f8593267623fc481898912da253443f81b300224e4484a4339a0fe50f419c543f8eda4232a1ec1cf014e012ca1dc1e5202d4eee2c585e286730ce434293baa7e701cc0a381451f6a3f7405682eb264b4af4082932512014eee83f86e90d961b1c835909307624eec9f94339a0fe0ce49dd9038a86b41c43edc7e10fb6425484890930efe1a7437653bba7762c5404f8baaa85f1f548484339a0fe067c19c906b281b0ebc9f9409b8d8e026a9f9c6eb27e641fc838847119a650d466f4339a10e01c4a178fb520fe50ac84180410d96096414282d909221bac374874d0d36423428784a711f223c449e8987117623f4a069071054611c419c53eb91e6262403993eaa8734bc47ee54378faa424aa17c04920fe50bc9dd9038a86709e419d9297a52e22729ddd3352866422484987e10d8e4eeaa1ac46107ae105c2415433a66a1f6c8445431a736423aa17cb15285b05049be542b8d964f4a3f9c0450af6055c25481b311e21a3e4c3887a8977422c25d868f0fe64f46364940321061a449e8908c8df30ebc13d44b5892e12d2347c68f039e1fcc34281ed20fe04b40ec81e31f6a40e480b815b00a24f7c0cc908307321be21c8c391080d50a62d583cd038d509617b84288d1f421c34793a12849509e1c88387085150960338097284a215c83588e3120e5032a12c06728474e3c04b542189f6151a965c2532595507e3778706a83b473c1ae53d787820f1c15a47f38fe60194030906b1fba48e434753c780a246da9c2d3f30dd51fce9e39087273a1fcc849938520d61b04129941d2072506c84481ef012e215449e88a504f60ec49eb907ea83b1b0412983b704f622744c3884d2685506e364849926414e7624c939ca833126434f941780aa12ca91cc2fd24714fee2b785b6a79319d433b8030a78f019c3f99093270a41ac9b8903926c2019c9c2906b026e41c49c7809703da41fc95f8905127a22949d783ab27f54dc624883b726764ebc9b88904a70b1a3c91c82fd02423f723f9c6c70fe61a6c9c2868e896b015425a47f38fe641ac03293c9210e48ec8449417278e41fc0f793d7012d505e24c86c71d5600cc01d933d21061a7c26484b10b5a16c4a0ac5230a3e18329e3d23b211201940f993c7012d504e34f86e2a7931fcc83580650d8e045c9e49089026e41c49c78121025a07bc7ee8fb5012e00ec841869f0dca0904121877f25e219541a38ce6a7d3025c01b9016a7931fcc835806527424e3c04b81cf03da078c0ec907f202e40e49f493c8a8231b0c24883ab079a4ebc81c88a70b1e238c48384bea81f15fc84847f38d8e3aac12c940f210e48ec8448285050e500c1e583d107aa420c83f9039007607cc0318097109e262447987f3026e41c422182f4a4771264363923aa81f096484686c700ce0a1414383cb07aa41fc81c81df281e4e8404b540f85b2019c42b88e3120e25bca06907102463f74187908f0dde1d4c35d872aa81b4ce4a05d08f28131aec95e468f826e41c225dd08b0d1e12eaa03c2f7056e) (q (ReplayFast.packedGroup 6 0x4e6e24b941691a3422c05484d127a921d634f90830d0a503402284aa817f422c468869d212202fc144939b1eb241fc43a943691a30a249cd8f59017e07f4835907f20e21b0c03982530922422c4688fdd05be09e4453889d11c6261c48388b5274a4ea437186c70982162c0e381c502c20f64230846708e22f4497e943aa74b045c08e80a300923ed2965c64d0bcd2346144939b1eb202fc0fe906b20fe41c4039908b10ea424c96588a7113a238c4c38907116a234408b93a50dc611c4362908f0faa0b8484a909106761fc43a9908c91a3028c00c86c300e612440e2858b098121d60fe85ab0bc50dfe41382f78c72194a05fc28927363d64835907f20e201cc248908b20720ebc19c889f113a26244c388f310ea23441bf86850d3e1a7434d90832122423417b9017017e4f0c9be53c58546143c06953c382823ed40ed84710082143c1fa87a109550bde34e90910d3e420c0ea940d008a0bda1bfc28920d601cc83f90390672229c47189070d8612441bf93b5a126164c260437f851241ac039907f20e240e419c889d130e22d484586c70dc60dfc7ee82df024e4ea63a6931988e20cea1bfd08b0d8e1b8c144906b00e641fc8389039067222744c388d1116a0ebc9cd8f59274a02fc80b81d52632420c9a3909106fe4ed298cd03920fe0a249cd8f59211641ac8388073067222744c388b50d8e1b8c9d280bf26314e963a6811702823ed4238833b067a0b84151943f211d4c6684586c7051241ac039907f20720ce444f898910ea1b0c80b81d5263201140ab858b278651129cdd06b20fe41c403980a92116134484186eb092e1a7c3a686e90d8a1b1c847909305c24b2c44e8987116a12cc2388055067604bc7da4289a11609643658b6b21120a24033807100da3d6481c8fdd03fa4e66142938f821e02aa5b5c0a921161334a1590828513422c9c2907f21162dac9bf908b20fe0a245b5cb6b21264e3c34e942ea71f422c9aac6cb0dd1235e4c788d708252dae9d2908a8d7f424c997942e897721fc4b68852851341c484586cb04b241fc14486e9050a4cbc34d83072122423435f804b009212ea35fd08b0d364234848907120fe02940538141040612ee7da82d1202e0e94151940d06fe3492144d03921161b2c12c907f01523d6426893a103be420c24b869f0dc61d3409b809110aa213449e8987117621ec25993df00aa3ed425d83ab05120b649d486bf066d12ee81c901702ae41fc7ac81df0366162c10485e285ef055c9aa40a9a11602a417b938f01023f7403d8f59010a40e4043906b0d92017c5b59089273241c49fa812109754e665b5908903c2048c9c08099076e213c42a9093131224f447988a50b46196435e93cd211e420c9cd93d896d74e645b553a38b4e1f343e3863f078e20729ccc2530d92048c16f93a310aa24f445285a304ee1b0435e83ab2126423c2d387cb0f9a1cec33586e2a71f021403d80871eb2017c0408fdd20d641fc81c81df075e4e04838938f0d821af4849908f0eea4e6484493d9210600ec04b884f10aa262449e88f3114a4d6484890950d3a4f129ecc6c928254e6636485a70dc619ac9d587c6a71f0484956538184a6048c16f8099255609da17bc0a927020bda9bdc465105212229b9c57b008a06025f0d28521050bde84580a917c23d64a00906b210e1b0ca2582f7273241c49c7807d00be005401081e3202e4dec9b953d78ce21b929bdc3ab078a0efc9bd83f703314dee361825326f63f7475582d905d6423c3ba835b06aa0ad40a5539980fa3f7402f81230b4622744c3884d27454e3e17b807d1fba50048358f5900be421c9d0938f0242024a927d08f0dde42322d1c25327310bde7ac903903b2500481c908720d61b0c248805f05ee42242c784bf11fa261c4268b6b1eb211d609b809885ef500481c908720d61b0c1298f5917c2124402f93d9022e04dc83882f721264cec1db8905127a2294a2642f79eb24f6409b9071025a3ed408b93a12802022481c944b210e41ac3618be10922017c00a80211d560bdc2c585a30b3a12fc482893d114a493c80b8195033208841c3860d27ae101423a82b509f64bb29ebc25307564f5c1fb827d05b20d4a927c491097e240c4b6887f11fe262443a8157036608d41d5817d06e2100a17bc6c728962f840118015003e3aaca29935f05ee0f1c1e093d70852044c1a98357053212043bd8679249e1f1a17bc023003e100c20287cd070e11d433c82b508520bdc14c54539d5651249eb930525da1894113847b0882101a9eccf5927425004843906b00be4f62a28c78f0f8d513e84793ab0f95512e843940120d63d6402f944aa89b09f484a82d909021dfc1ad544b839e4e84a1154498d8e503e3e6866b0dd1503634f869d281e420a5f0cbe100f201dc835907f281a40e25f0d08717c23d62a00c08328012f8683f805f17c2020c83593a103da508a5f0d3a120fe017c81c8be1280241aa5f0c1df17c15006a009038a88f1a6c379876d0e395116848944386fe15fc0c054358cb24af29a4c59307664d22a00c07f26f94f0e34e878f0f4e1f341b18443073d4e2e2bf8cc697c3025c955833889771a7c34e90832802424219cc3af275d02a684584bb1eb20ce408b80a90d92511499780ab014a42440e781fb040e080402780492072422480b90831f6a510c0bfd2072879) (ReplayFast.packedGroup 6 0x424c3e990888017422c375800b00de4ffc35c908b01361b2435f80031eb21ba403d80a9202e5034375874d0016094c65d873f212a423c5b586bd279902a610093de8007422c04d80a9000640e4042941b12c1003e95580908007422c04d80a90006002c1db9093001e258235cc00b01364f2c845400f80060eac845809b0d92169ca07400380160194845809b0d9202a499794030dd61ba484890830d0a19ac34d848f09ce4234844800f20e2000c35c400f8016094c35f908b01361b243ba877f211e4e8c35e86ef212609ec3c588a70cca238c4a940038136000c0408fdd0152422ca01908309ce422401d86eb0e9a002c032800f0246424c36092ae8007422c375800327fd1ae681c8011810a506a001c0a92116000c34f908309ce4224005806504a6026c91d90930d821ae413d400380160194129908b01361b2424c80a91d56000c84986c104f622744c3884d0fc242242739083002240e404284c9273a18ec2d7927d202e07ac0488123025e3f747da853500aa183429184b0802302a427390830016094c03286c104f6228c4b6887f013612642c881e1002114ee29d860c8fc3002c12980650006424c360827b113a261c426889f13122534845809b0d921b8c35f93a10fc2021404090391fba048c04881cf03a6405c9bc93a52122420c3c58695091e493a3f0c00b04a6019400190930d8209ec845809b283640e435cc1d921164e8444e8987109a002c0328842800702a4845809b0d921b8c3a6800b00ca094c4369039001e422427381e121061ae40408fdd05be09dc44e88a11146261c4be896d109a219c43f80028d73026c84586c910da40e400582530d7221fc4b688a3279d003e005806504a6026c845923b001e02043f0827690db126404285b30991000e05484e72106002c032809b03c21ae40408fdd02460b7c00180908d73422c04d86c9093213242c58011836649f49ba400f913a261c45a884d00160194845809b24764e840408fdd02460b7c19d823d0121002e83589a51eb21afc845809b0d924cbc848808704b20a1c1e590930f160eac14282d9093213242c5923f207250ac37586e927a2420c3a6873f0d36123c847908d0d721bbc395896912d625bc4c4897d11c6253443e886d0cca002c00780110366073c055811727f9269604d808721161b2435f923f2072018c054932f2122096414383cb21261e2c1d5828505b21264264858b28061bac37493d121061d3439f869b091e423c84686b90dde1cac4b4896b12de26244be88e3129a21f44368665001e00440d9808f020a4d4c4d246bf8d7e422483f938525051cc617093e48d7f422c04d873100f61afa3f0c2df1fb91cc63f0906b1eb2019404d908b2712021404090391fba4edc34f908300761cc484986c102424aba398c0a921161a7c84184e721121a6c846866b20fe40e43f0906b075e3f74032809b0d92169c3e38803275a094c35e82eb0dde09ec9d48730a76f026c84593b58d921ba29c4d07f1eb2422c04d80a9270a42443ea9093247625864b09088a70b026c84586c9265d1f8604d908b0d92021c83f86e90d3a42443f0908b0d7e026a4b0c4e7276d1afe83f86c924761afa2a4c7750dcd026e04d805f210e124484589611eb201dc03c8075207241ac7ee82530d864e1436286c7211e424c1758593076e15229c2c0a9211625847ac93b50dd6421c9e99083099a422410380ab270a41c49f3835127114e164b08f592116421c374869b211a1bac04d80751fba01e483580772072017ca1882df0d86094c248938512d625f448088a1098206c413e53b5a10e026c4b08f5900f241ac36180772072017c248908b20fe0ce445388e3120e4f5436393b4a7ab026c02f908712c23d6403b903900f241ac83f83af27ce41c419c88a711c625bc03a8fdd05be1b0c9ea53e7a10e026c4b08f5900f241ac361825300ea3f7402f908b0dd61d343ba877b211e423417586ef278609f29ead08b0dd61ba434d908d28624e1637787530e55493e332909516d71dcc3bc924e92c3026c054908709a2420c845869f004a005425948d193122582421c13701211526421827c8a8b13ec30642898a8a180c2a4409ba10e1244054908b01360a2484484db099a2dac7ac908320d6013c9e980730d86029c36381cf03f608048499039202e16340ab83b7036621fc4b6890309810a26468828891f30414431c98710c523469c2908a90eb25f44b542898922422c8388289040e1bac9fa80a70e9a405c00c804f0092420c7da88750d5e1b2c36286c720d6423c849825305c22344039903911f209f444f898912c24f9c4b2c2a30d22143ca0f48f98756070a468c25300e2055c1db859304fa228c4b6887f03a206ca43ad08b0dd61d3437486850d364234151850f10ea23e449e89650e0e1bbca184289a0e202a48458f5900ce13449d09083274a405c14486af0d961b14835908f04a60b8413c889d130e213409b87db83c60242144c8d11eb102fe0ff94288137421c845907f017e42243ed907f2112422c04d80a92116422426690830d3e1b8c3a6828920d641c43618073282e04cc7da84b5211a50c4361807304a60b849ea5417a0fe41c4238874d28020b84a18540184a650ca05fd08721164e1405f53f584064f7e02580a6a7ab1bbc9e6c27927871cac9d4c8a711c625ba9d2c69f27bd)))) (q (q (ReplayFast.packedGroup 6 0x9e40ec9352a7131bd4a03535385b2000c35a84911eb2019c25f88fd130e213447f898911e6026404b811700664cf49a9810128714e160e7820527d1169623a85a520e1493e22184288d7f421c19c86bf249d4dd61e484048d7f1afc849908706723d6403384912676164c47e8987109a076404b8bb1006e081480b46bfa10e1afc05f8338a6cf1204202535fa45e4fb2518c25328120bac9c946bfa10e40e47ac81d914620ce47ac806700061ad4248847520e2026404b8117006600ec01b933d2106405c1028b6b0bc2424434490950c9a04847ee92c326be02cc4c388f126ce20022d2c25907961b54143828300fe0bfc14443399eb2019c35f907f1eb207b483f937520d60ce481c8f5900ce4fc425ecf5900ce12442d28099012e00549a9933c86733d6403380030d6a124419c88a711c612f29bad07f0006491c00186b509223d6403393750b1612fc481896d10fe23f44c3884d11fe2624479825920fe16ac36a903903be001404c8097075600cc99e9353050d4dd683f8f5900ce4e149ba9038a70b41fc7ac800303be491c83f8f5900ce11d483886b911c6215c04c8097022e4cf436a80031d561f7c91d9091212a0f4c1e8878f056a1f1c412882106b94e0e00187df212242543c79379901e1f1a9bac0830d72238c42b81ed0b494d8608c80948b4b019c2d2535b90061f2a25ec90709794ba6041825907aa4ba29a9c11708ea41c47ac8003003e4d949b390aca477000c3ef938294633d6403386bf90ae238c35cc9070006163635a92bc88eb3d6435f858d146211d481c80030b161ae484385b3247511d6001858b0d72421c9a6906b12d613c40f0847490f748ec001473190f6000a25dc063250612ec00546b9800613c424886b500ce12fc0f786b88b1b000c7ac86bf09e21634518896b26a640e404292f920d61cc444e8987109a4a0c80b922f079a48ea97cc25925f14d4e4b5800309e207849a6906b08eb1cc423a889c8e63000c35b825304f249f4398534d800609648ff83cb24754a0e01b81eb012d48ee3eb909290fb044401845a581324d8404b458d80063d6435f84f1210e124435a8067146221f400184f119e21634849858f20720f342d293e090fb405c0f5887ca397163c25f4a3180061afc43dc7e320fd219e129935a90871874264802109f618dc8e546bf908642247ac800310ce13a48418a310d7e162c2d385a9212640e40ec896b093248ec80b803702ae000c3598137255e0244835884d04b247fc4c383ab10f606ca91dc00300b212cc35487d28d7f28c47ac90890d7e405c0f18f59211228c435f9017006e210c4b5923b249f40e40ff85e2a477126409b809110aa24f4452923b09921abc36986d721264abc835523b8006021c040906b24fa3f72518c0031086422483f924f1eb2000c43384e92106210c83f8499000628c426486d3248d28c6001938712c31f7c8484867908642247ac80032476405c01b896120fe25ac433858b0b4e16a4849903903a6055c04b8855109a24f44c38a31114a21ec9a081b3276641aa433cf59108648ec80b896120fe078c433496b80ca4d4c12c906a90cf2eac42190891eb2000c18f81ff207204dc031809910aa24f4452886721264d0458a906b02a21b5c4b548678da6219c8358259079647fa4b0d0890006493c0f48961207204dc04c937521261b4c941896b26994dd63ec8002a5071b4c433906b04b20f548ff49618006491c0f4803700c6025c84486d310ce2584835492f8b2a17dc4978983127148ee42190891eb248ec83f93750b5240e40ec9282a6eb422491d86bf20fd219e00186b710aa24f4452896b10cd4d4e032806320d640e497cc3c923fd4a0e1028baaa4fb1adc2d1523b90864224001924f2476210c93e808525f949f642180030fb2424c369896b26fd48ee42190891eb2000c0fc9039026e4dfc91d896b249f169c923c7d9212548ee03186af0dae4ab4835496b81024ef24b4c68b0d621d5c370484390864222433c5a31fb9210e7ac908700ce000c26e86b5092225a4433906b12d641fc91d858b097e241447e86b9127a261c452884d275e0eac20181d9207216ac84987d121220e6480b8037108548ee84389690bc5422e3e8909296d71e3c35493f692d73d648438969000613740f68baa90cf421c4b48f5900ce000c26e86b5092209644b5907f10ce162c25f8905127a22ec5b5903901060f24143840505021b4423782d9026e423c3ab833a96d7000c84386b509223d6426e806710ce162c25f81d90d71269636a93e290cf25ac83f90871eb226944339038934b3d640ec908712d23d6400184dd175525ae8438f5912d640e40f680670006137435c87df0fb2424484990950f1e1b541ea939692d7019c00184dd0d6a12440ef887c92d33d64033800309ba1ad424881cf10f9258600187df0fb2424484990950f1e1b543e3880f211e1d5c67a88270bb9254e80b8037116b078c04b4867916a0f240ff808310cd22d6033800309ba1ad4248887d8d7212f2433c1c902b64fb2421c13701291f8642b92f90dc112b60018eab0fa24254848864d0d52183427d84ac8fa71f44848478b8e92491a35fc2050bc51ae600184dd11fa11d64c3884d08e9075e3ae86e08137302c41685e68017055c0eb81b28007422c04d86c900063d6403d932f2122002c81c886d2836) (ReplayFast.packedGroup 6 0x94c13c82e1211e4b7c33592849eb313ec29645e5a6522fd4451896d10fe06cc2c587cb104e1792518c00507a642241038baa9087001475585030a1e210c7da49a58d9a4de24b5c1451fb9258612982e10eae4a6a4a9c04f2669248637991a489670f4c001800500f2078484984b3000a0f4c103807903c2424c12c90170006421c75587d121224d1c84189212072055c9a583ab0502100c20284370712118c214830726f92486001800500f2078484987d12122081c12c8eab07920a041438403080a1b4421b838908c61bfe214830705110f4e1e986fe8dbb1f8c844457d80061ad496143d3a0fe000c843800507a6133c841934712c10f4e83f8003210e1ad400283d3207207f42be90830d161b7483582530fb2424c97a86e126ae09ec1d580030fbe42443c7909525be423c3a793828dbb00141e99039000601dc83f86dd248d210e0a382b503951b7612c83d5242d15f600293470af90f4e83f9017210e00140ab892121261b74835807907a61b54421492189224d22421c259050a0bf49be43d3a02e41fc00186dd20d61f641e990928feb1d7467443d3a0fe41c42388cdf04b21b5414383d30f5b10f42414789a6c61b8236ec0030d6a00142d287df114e4244471934712ba420c34580450f121b6e84687f12129177e30385bc89770f240e344b38fae4222256c4fb0a810ce612c8287050a0ef417a41e184b22692002cf590006001427484dd09e2420c8439089092e078402f806500c641ac81c86d7264107867ac8003000a13a4841849709e2422426e90871d56078419c820500b2492c259866b0cce1aa484884ad0b4e422a256c8430bbd0ce60f08f5900060014278908909ba421c19c81ff08eb16a42f143399eb2405c01b81e1000600142749083092e13c484484dd210e11d48388eab2072055c0e984ad0b1616842d3859b21260ce40d9887f12da228c4299329012241ac12c80870dae47fc14283bd05fa0bfc0b38fdd0a8e04642808fb500aa00c2256cf59000a000c2749083092e13c484484dd210e1b7436d84bb21261f4484886a9270e177425984c90c6e00643398573095912ee24b80030da6132404080871fba41ac25d889d130e213404890ad02321a9425a8fb48977094c13d827907560baca2741e1800a3d6400184e92106137484384f12112078483f42c3931624820f0c49700061f7c3ec909121264e1c2d386d3099100167ac895320d601944a9906b0fea1eb40f0800521123d642c580030fae1f748499091212a16cc81c84bb202e2dac841868b00760b0c9c149538fea1eb4002934d211112ee3c78003250612ec42b83ab11c64b7c4ae908f0d621fc48468687129b1d3c3704855891e1a2c9a747f58f5a07842c5800521123d64001908709221ad403384bf11fe23f44c4898711e621343ee90912506405c00187d721262dac841868b0076025c2e884a883c31eb400290891eb2000c3eb87dd2126424484a878f0fea41ac35b806503c240e41e6922125be1b4c8479087146212447ee807d245e405c950928283c3000c3eb90930fba42443fa906b00ca078442a9283012e405c01d8b6b2105215600187f520d61adc42b885511c624f448388a526520eac91086d3210e12448e547f58daa0f2c91047ad800a1bfe39890888df3057c30644bda6d21f1a19cc3ab076e21dc835400580063d6425e858b0672169c84985a920721f6483f847520e23aac3e8909521221be48359341076e2274451898712da213443f81d900091be612c80870dae47fc14283bd0fea0bd225ec3391eb212f44b586ff26a640e425e8f5900063aac37c90930fa24254848895303fe056c1cc85e10332065c326805123d91be637f833926a640e404284bd1eb21b4c1e6935f0df11bfe19c93532072021425e81ff1eb2000c427885710aa4ba44c488e3127a41ac4a688f312ba229412986b704f60eac91781c9202e006401b886d2126126400187ad0fa2425484886ff2386420a37fc003091e1a2c25386650dc21bfc9c1c7f1211921b6369886ca6eb15fc9b2c48f09514d4e9b290931eb212f49a980030fa242440ec80970df200dc339866727f14d967ac935306721b4c0ec86f8a6a70ce424c800310aa24f445292e920d6094c35b934104f24ca484983ab0da61f2c9d5908f05d63f7404084c8a5d30ce4481c499010e1b5c26444bd800641fc923847520e23d6425e806500c6018483590391fba0bf497444bd86721b4c25e8f5903da1be619c849908ea41c47ac80030132025c08b803b006e4cf48419017249613242929365215912f623a90711eb2000c25e806500c6018483590391fba0bf49749246897b0ce40018855127a229425e92470da6000c91d938307560f54847906b0d621afe129827a897b0ce425e90388b4b094c35b86f8897b215449e88a50932000c3ec90930da648ec1d5932920d6021c26443399eb2421c033833900061ad424886bf0b1612fc47e8987109a4e14482893d114a23fc4c488f308ea41c42d285ab097a424c3e89091212a12049ba906b04a609ec1d593ef080116967ac908700ce0ce400186b509221afc2c584bf11fa261c4269385120625b443f847520e240e42d290930fa2424484a8481080e10141cc83ab202e074c00245a5a0723d6484380670672000c35a84910d7e162c25f8905127a22942d2906b04a6)) (q (ReplayFast.packedGroup 6 0x229c471896f0e56196c3778961211a13949159082801701bc129800b262e4c6a1c8c27b211200140b68201202e05fc03780a100f608b44b580a482ff001402780490722420c0bf8fb4872300140018033009e420c180c4e510a905b613d9089000a01bc050807b0932000c35b82531d560c041db909307be16c42d6816d20e208b47ee85350a7a1834847875705c209e445388e312ba25bc395865b0dde1b8484684e52106013c915416d800a000c05380ab009e05148418fdd09ca05b2180c06f04f6422405081a7000a01ec00180a9014e405c0279083091e1a2c27287f284f7001403780a100f609ec143c0050152176213dc00500de028405c9093076e081c001822d1fba09ec8389329114e228c471896d12de21fc14381b302aa055c80b804b26ee1f4a143c003000a02e4849807b09321adc2c584c90d9e423c3ab82e10f621cba13dc1452719075e001907f03ae1b720d3c499034e00120ebd03920d641fc001806f014200140e4c0b9248d069e2c5859107be424a0b6c48f000a000c019804b0092405c7da815710aa4cb493d88f0819f011442a40bf80f61264367932b0992166c29992cb0c1902e624c85a707bd02860028003210e069c05084d9099e42244a990828143069c05c81cf210e0014001827b20fe028484487d70fba424c84890950afa0f343c7908b20d5028613d907f034e02e40e78003210e1ad424880051d560c042d2901703ae41c44a99083008a02fc84987d1050e4254848906b0902101420383c5077e0e4c21480a1022e051c0a293f31f6a3f74847821b015a1ddc17c83550fe20a6c84680cf1086218442284a6814309ec83f80030172073c0d381d720e202fc84987d12122001484a8481080e0e4c20283bf078a0a1c83582530b4a405c4a99083008a0c0403b908709223aac050859d039201243bb8fdd1f6a423ca0480ad11fe26240b641d78602000c84386b50722424c3e8909521220a1c8359281130e25540eb9382850f069c13d907f000a000c3e89091212a01dc05c81cf1d5609641e4840508060a04143847708fa0e2436886fe87230c0413d907f034e000c84386b5000a15f42d583cd20d61f2c4b093ac84f7069c05c8003210e1ad41f6822920d64d5c9d7422980061f8c13d9088834f02e481c81a70bb1072605c81cf0006421c35a84911d5610a48ed9389211a210c41c41a78172073c843800500063aac02581a720e20f1c84481c9099e420c24b9347212212bc2f387df0c3a41fc84a938d01520e440a38021045206521e3c0030fc64cfc83f85e5212907260d39071000a012c81c80b9039e000c84386b51d560f4c83581c920fe4dc4849909509020e44202840706c60f1c21484b3022e4fcc84786cd0eee203c37b82f90e9512ce0028eab0142167403a877705110f4e0d39071000a012c81c80b9039e01e447e80a0834f001402580b9039e421c0018eab034e136426790892106125c9a390910a8a12ba0d3d03907a641ac1809087000602e435a84910d72238c45393af034e12fc482893d12b6227484a43d3800a012c81c80b9039e000c755807907a641fc2be80a121261f4484a909107220e640cb8627285a08a21e9c003210e1ad41e993630602000c3ef81d70db642421e9d08707a612cc83f44b58bf217f42a144a98d4a12d20b6c04511e620ec254816d002516761ad91cd06b912ee23391ce86a701e412c92a50da20c241868352872311f41c844b3800a15f484980b9039e000c84386b5092212fc99d858b097640e205cd087000a000c05c84b3211213643f187d70fba41fc8499091212a08042be878f20d6504484544b38172421c00280031d56080c25984cf2106125c9a3924b212215162f185e70c3a1f4431a90930b3a15122bec07903c112ce05c8301000a080c00190870d6a12cc83581c920fe169481c9371212642542be898712aa22748388481080a101c1e380031d561b843a6894d283a0d6a4a6d039000a23f60a2937c913b000c35a89610dc2423c3a6936c8e53238c45345e58902101a2d2c0050406012c001807702b64ddc84887d121260f342d5922e83930c0400186b509221f7c3ec9091212642543c787f1211a072481c85a5114e238c483895d097e1b842c5874f134a423a0e4c301000a080c00186b500ee056c2d581c9134a261c8478955129912ce00280b900f24fd21e9c0030fb2424c3ef90910f1e425435a8491097e162c4d2940a84f71f6484986d50b560f5491d41c984a6124444e88fd04f612fc1d5858b03910ea627e852c86a70a1c1de84288603001400186850d162f8205cc003210e0014755901707a612cc83585e509b21f5c3ee9093212242543c783a925be422c84781fb0e5240e4838822d09023f741ff8075028a0e4c1c480b90602509205cc11506a64bc41ad80b90efa0b521d4c00309b21ad424883ab079a40e42c7800b075212fa845c00325be423c394936720e11ca612986b509221d5c170896104f2196c45388e3120e25bc25f90ad0e5128c610d80d08bcb12cc83583d3210e001400190891462133c84186df0bca41c49c6814512a64dfa2f2c003000a4d1c84890950fa2424c1039017017e40e40ab85e507564ca4451896d10fe4eec0d945e5a02e055c002820700061ad42f2908b114e238c48380030d6a12440d884c0a15b162c9ad508b800a) (q (ReplayFast.packedGroup 6 0x86c0ab923d04c900f60a28075231e495c81a803d232a069c85e80cf22a201142bd9241009a012484f8fd70d3202ac0e7807122460dec1328897240a086c0c140718d3215ec022848f04a601c4832815700de21ec4398879240a151444c88f724e20314255403da31e051403a9247224600f4143d151019f013c052403da4ae40d49218fd7007a0a1c0a284e50af61a2c067924112a223ec026874d05f6468484f927124b3120414d835ca4af051403a924d80960292925c7e323290a1e35786b7050e42f2923c7e3231d49163ef919ea4870124920c145247f01d4052523b85fa045291cc18d0882189411352378fc6448a918c22d20c9257635b895ca45f13bc9df9194a45723241dd453180ca4a0a295c52b0bfa14c246fc6c300e60b8446f50ad808a42b2187c30f0da24852460c30f1181257e4af8914a44f0dc40cb521787f6120a907c761163d47fe21482bb85761bd48e5496d8082142c48dc56112362464900927712d947be0ad9230a3db0d8c1cf51e38daa0a128efc6010c0e151a845d2772115475e302860b0a85473e172872a919f01e446751cd8dee472e05a8298a38f2454285898a90cb0b7c095806b015a0104285810510ca480493c86591f69470e362896aa353142493051a5a4c2262e4c58560a15b15ec252509b85b20d5a84ac045025202b42858a30a12711a421450918a460b42847c61f0ff142363ca89a495df17542e38aeea117255449c495d927a1d844ae5089a57a1d543c4508792aa420e93b847ca0ff1874293491580822452838c69526c941ae20a83e0a073013c80bc69f05a13f7630186529f6b0b7c4714eab8d8e1ba2603c73f05092ffe21d82268af30ebc2bc4be18d8e51425cdc36902cd263e301864e93171b7447a49898d4a3d6249ac04f00f624d24c3c77f0dd5260e03d93be92fb013c9cf497b9d5218324bbc46723bd25be285927892db50d493c496b8d3625963b686e692c333cc676855319e9257e8f7893892bb4a6449c495192721a2c0228957129f48049b2494d8b8e175460349498a02151a4a3c91d08f924f6035927c92771adc13c49398d161b8249bc6cf277924d69de86672721249e35a8761257a247694a8564922f1d843ac909a922b142c93048df91be11f2488c6a505a1243630086070a85241647986ea91ff33cc4778c2c91fb035c01848f39066122a477c6210449238e082932704f1237e483872904f123763b986ea91b71d3437548d9a4ba18dc0eb48cf8512231e17f88c18da20a12453c6372619228e5ff82371735227636b93bc8207040c41e488f80c64aba442c213238d21fe35b8960897b1b3425e487b83ce50f2438c20526ed21be030927c8a931b142a4486b8ea62592434c0650b45218624b935090bb01cc9b8485982ba4bda42bc2512481215692b851a908b18bc92c426584a20992252c48f094912ae24784aa84fb094c13e427784a609da25fc491097d09e61298278900f1fbc403480d8fde2032404c7ef101120163f7880489831244260480b8fde202a067c4e5019d02c647780b0908723bc467484191de22122d2c9490b4920fe4a489469077252449348399292245a41bc8e310ad132649e84c88fe724f448247d7927a21aa3e9c97712291e364bb886e82b3260c0ac478b93062432398c983118116764c5859c8ae7262c2b946ff93162442332c98f0cc917de4c785f68b57263c2d546f1931e231a36ec97d12391b6e4be888e8d73262442e4545930e1512332c97b0f1917de4af86f08bb3254433245b3929e19922d8c9390bed16ae49a85f68b4b24ec2fb459d926e17da209c8df0825164646d84128afb2374209457391b2104a0acc87102b102c642c80b0802720fc0094545906e004a264c841002512ce03694088963021499143df89320f7a257c2572611098e3498262894f1274954447d80e64afa1e9c49724950f3623191e2878f125c92243c5810648fa1dfc6cb24850e4e10991a882cf08540b3429984b60a62142c25905090a0e12c82828447084c111422584260892115c213045509ce12b827284e3095c138426d84ae09b2137c25704dd0a0612c82808723125c257436f84ba0dba16bc49d0ae509ae12b826a85a3125c25842298c7e1e2a0e4c0832761069e03f92388143021c907400b892e489a002c62323ad000e0d38003210e0284039906b000a002c03b822920fe0f2498f80a6834f000c84380a100e641ac005800503f608a483f4003800a002c001908903fa11d2038c1fb2499000e00580030fc61f5c3ee907f212642442d992368017002c83f80052072000c0e48071034e421a143c07904b20bf4142427b85a2106416b41d78bfa151a0e4c0a1000a002c83f8003034f069c0e49088834f002c398417f8e7e1e02005c005001601e481c81a7050e05fa0d3c005034e4224103800b00f2096481c807100d2421c7ee86d7273105fe00281a72112081c005807904b240e405084990dae47fc14283ab0152029c05584c905b24e3c80b8049022e162c7ee81571f6a06cc056887f02fe04120d3c005001615f443d417f92da21a2005d03920d6075c13d908903ba40e4835800b03ad05b60a28114801709ec844800500de028424c80030d6e094c75581a702da080480b817f072241c41168fdd00160edc84983df0b6216b429a853d0c1a423c3ab82e104f2) (ReplayFast.packedGroup 6 0x484e01e8fb1025e1d642858560a10700f47d881d303d64194652c011231d23e647c884c978300f47d881c90022448c0f9918e92ab4dd48cf48d3813645ba432d15109c6460a42dc1d920c90ce636b8284859300f47d8809b89ae460a038c03d03b23ec2034c041057e09bc98786670cd20e1419c82f5003e0a0c14c83c3085101061c782c8807b00f402480710136448c9c68141266a48fa01ed183007a01c404d9123040e010402792a2808300f487b8fd7026a25548329151091e010428588d3201602b4034885b00f601e48b790bd0996219242dc95520ca3f5c038809b2246081c01e90f70152029c81a804d02ae427c128829f0a8a216c06948d380e2026c891820712aa419401e80750152029c81a804d03a2234c84f49559fae01c44a99151007a43dc99a804d213e09ec14f9183113f142c2958cac90f307f4937409b913e01c404d900b007a053c0248878913f01c4923809b80ea026c02481410149026e7eb807500e200f487b93f5206a026c10d909f04f60a7c1bd8c23194a1104111409b9fae40d410d809b07c601c4794804d17821a8494c827104de42f483283dd087e0ebc1118c288137465404d91828f131e2495e40bfa10642f204dc03d21ee1f7c8cf934722a202fc270876112be3f5c024893912b222e404d909f0d56227c85e8079014a09bc08b829b08e20cf244fc03d21ee01c43ef919f268e454405f84e10ec2257c7eb8049127225548df895d2506402c8328075028207f4051409b817e00f487b80710fbe467c9a3915109c21d8449c895724464684909925b008e099481a83f10406026a05fc0711e52227c8ca86b10d6a46848ce916f017e14f40fe923e913f01c401e90f7113e4abc85e86c30d7a45bc8ce80110a7a4194805806f075e0b7c13b52af80e21abc1f18f2900f250ac5e0915127ea4cbc84f9035074a467c1bd938a913f01c432c8f29113e488c95790bd00f250ac5e0915127ea427c94d9034a55f01c436186bd22de4674008853d247d4a9601f829f24e14a6e022837b04c94a660269334a50701bc1d786bea4271a2c3449151268e467a594c9230b612236355827082ff0d8c23383da80e300f487b888d00f601c48ca9299242633d43c086cf21ee1e040bf853d050a402c59490bc80e32234038909f25031a849da524b81d614aa909c071213e01348c79213232a1a848c184df246f4e448a85213a31e13ac8c14947836e059a446c94711192ca616f8cb6928f45bc8c7894709a6460a4a3d1831e5201c484f8bc1217a1a848b78b29022e463c01e90f70c8e251c3a687590dce1b148ce4bc1809a01e492149278d4209ba446d19500e2427c8c787dd233e1f8c2469122819f488c4ab86e080e3463c59480cf230601c40a0803d04be09ec87b8fd7053e22348b784d319552236027803d0a7a4e7c87b9183233a1d648ca878109d634da067d183019e41948058071231e191c8c7888d00d601b485e916f25f2448ca15924a911b22344be9194911b2ca408b918f007a43dc2758761124e15948b78919237e24f491b45bba5f2448a0eec69f0b7501c68a8918f00e222340ee8201242522368a8918f250240d20eec88d20ca463c8c181dd1781484e8c1918f2246454401e90f709be11c43238cdf19e624149254bc1911a4194594803d11a6050406748d3a2a2097c87b8fd704f614ac14f850b178122368a88b29022e463c01e90f700ee4a6c8c184df0c8e4a94891847103e24a0c44688d325420864954903503ea484a954c0470d324a541bd88fb05f60992909c19324260dc41d583f4a507011c34c920124464a54132903506e24a0c97952a583f64cca950c47103e2093a94dc25f1652463c01e90f70096012404f90351fae09ec14f81e717414a562bd9364a50707d40fd912306f640d2843c761210e1b82478c0470d1a4a549b288f1240246fc4ab8279064a1b82594d18f007a43dc5948033009e0134025804922a2427c81a8fd70af60a7c0389282a52b13949414b29a52a2ca291bd0bd25f248da94cc76123054a5603b80a485930b241354b29965248fe067906496532ca47eb8049247d163e2c784d3097d2ca68c792311652402a941c69924e247dc9b24b2980ea02f401e90f7014a013c0269151213e09ec14f807102662ca2921c6cb0d424e9c1428271097609ba0d0c1a10a8923fe21c8483112f107c169487391c2201a009d20b002500f644b803d2306051c7eb9243231e21cc81a821b0c8e23fa0c1c04f072100f60c18077112e00f480580a500923f5c08d8b148307060c83252818af633ba936cfd7206a088c08d926ca4fb1ddc8d0527b89024682930c265213d15e6891857920c9495e14d82bf10ae427a921c89710e640d492b814723063f5c9219123040e2eac0e8906512a64544295850b19d9490e439903503ca225c01e900b24862eaa92bc03d248f402c055924383fa48c244bd183007a225c8c784eb09a6137c8ca916f22a201ec9df869f20721524920c63b2841225e44b9195247b261c8d0489789aa13848b7915100f6013c9a380a7233e081c3ef912290f74e948a84879845a4cd483248738096060c83281f526650a1e03d80a4830700f4067c22d201503169f5936480e3137c8c1403d828a01d4143803d028a4904019804d0096012484f90351fae1a64055938d039e07f4891906506f6))))) (q (q (q (ReplayFast.packedGroup 6 0x88442793372446256c13286e106e21d5c1f890f72342179489142dd839245bc01e8fb100c6019483290bd03da16ea110c6bb007a3ec43c4809481631aec01e8fb10162402c0308221012a04948c142218162402c8ce8001232a1ac442693370d1e259c4ad90f70eae1b8432d91ce82fb00f40f18fb0816302c402981c922de126412b8081016600c40aa8221206a1aec01e8fb11e5214d416e90f7057e4bb498282190c4a149c1df84af02c60dc4832806303a6025c0be920510a50b768ce8001232a460c3aa803d1f620c7c09d887a8163014c0e4916f0932095c04080b3006203fc11090350d7602f48ce8001232a1ac401e8fb11e52045c0a1918321ee1d540f18099266e256c49c86e122a21a14058806320ca058c43140b1a33a00048ca87550d6200f47d8903503c6026499b895b0dc2197c32e865b10a21b744268967109e055441e872b0ac2159439382e305ba13e4321880901622662110c05304ae1aec0e4916f0932467400091950d6200f47d88bc1201602cc040803102b641940318789012a4cdc4ad822123061d5449c86e122a21a2429d919e844300f47d88053039245bc24c82571782402c04080b30062056c83280630d761e2404a88510dba057c0e4916f000246548ce8f29077e460c11087550ac2140c96847898f12460a5e0c0530d76405c5e090f6a02f00f47d88061233a00048ca86b10eae0b94091809510a24cdc45c895b066e24e4370829b22a21a24257839d233d2f0601e8fb100c21aec347890182420252347c03d1f6201840298001232a467442691bf0d1e42f4175893a8d7700f47d880390076427c8a886ad23061aec3c48901057e4b0a480d19d000246548c1875510f71e0458f4863a1220efa3c4c03d02723ec2391c2b908511aee8c18001232a00cc01e8fb10072427c01d9151006e40d429d919f0d12045c8ce86b10eaa1b844ac86dd0ac2140c005453b8d5a0e7416880eb04e507268ce8001232a1ac401e8fb100ce14ec08b92bd25262404019803900761b7484f91510d5a460c3aa81c88a7700f47d88067233a00048ca86b10a7600cc02a805300a2454484f90350d161e2401e8fb100ce1aec99b88b48d7700048ca919d23421d5c87b874d0d16226494d885724b2448a347c001232a3ca415f826f00d21aac92291228a77460c01e8fb100ce467400091950d621d540d98139257a1a14345890122a21b740e4c5610a060b420d9c6b12111000601e8fb1247a43dc09b800122de0b248ce800122de48f487b81b311be42f20d9c1b322a24674000916f0d7600f47d881c91e5201fc29d92c5213d14ee02d9242843f01649a241b3a33a00048b786bb007a3ec401d92928003072491e90f7233a00f47d88f290102460c3ac81b30002018c0329065217a00445e0918f09da026442788510a76480491186dd22a2087c84f924300a6484c7eb421fa30600f47d88011231e13b412c808109324c843918fd7206a02cc9e341b3a47a43dc8ce81c923061d6404086c9007a3ec410f9035006e420c048884d10a246fc34788b9061642f4431922f09da138c2c5918f22a2004434f906502ae06cc1d59391242a015402d82d91fae427c433c29f066d218e8ce923d21ee00f47d8821f206a00dc8418091109a46fc18590bd10a21b7442792230392460c3ac80811e5214ec8a892131fae1c8c84f805324851c8e01e8fb1006e1b2434c82650702491a29dc8510dba460c2b084b38a060f1a10fd183007a3ec429d84b3043d14ee01e8fb109c621ea10fd23d21ee46740e491830eb2020424c803d1f620254427884d10a248048df88b90dba0c2c85e82590a763f5c0598051043e00c40ad90648a7714ec02b8059213e4c848a8453b8ac2140c285901722a1087e0cf919d247a43dc18590bd03920204364821f05090efe29a853a86171af4433421f80a248f487b919d0392460c3ac8f2905b20cdc19d829b08de0efc2389123043e0c2c97a421f843e014405980810932476c018815d030a0624214830707c210021dfc10f2609072691e90f7233a00f47d8900b077e448c39191bf10c642f40e49230a633158442dc6dd10a11c8e1df91230e4600f47d8923d21ee048c030884d012a0244164916f210640d443d82c922de00f47d884e7231e004442d4723807a3ec40198039006e427c81a86618d420e5413843bf807a3ec41df84b3807600dc8a893a520690efe01e8fb1247a43dc091919d05ca0184995884f109a488c8df927712ce218c85e86cb096645bc39186610e9a0efc84f88f98e5a1cbc8cf44b3859212ca431c6bd10d11cbe1be93268e5b1a743714723a47a43dc8ce8f2b05ca00f47d8812311f20184995884f109a214445c8863020a02bc98c874d237e488c7eb863308be1c8c40485a3132242f41df909f2832454434c826506f20dcc2b946618e5a198439748f9807a3ec491e90f7024646741728061006a02b447c932b807a3ec404a809103e6077c0f4918f20ca40d400893a522de13448a853278d2e0992991c37b19854c8634c896ea63700d494953178d7600d40989292a6130d8c1ed40c58d2a15fc06252f78022084297ad0bd0d7a09e2974c1ef231d4b2e01e81ed1f614b0e01e8fb1006600e4137909ea57f1a7c8a852af839248fa951c6bd00ca04941759299812a4aac13c526f86e20ffa923d32f233d) (ReplayFast.packedGroup 6 0x494048884f0d720a6c15f8fd7015a034c281850b00164542130c37b04c10b8e8c19035007a3ec404d912303d2010485e80372016018400081250122213499b91bf12b60b8c3a6830121ee1dd48ca86b709de1b82180c041217a402c000893d06110b8e01e8fb1206a00dc02090bd0136448c805806103d20494048884d237e213c90080010602465436283b521ee0b7c2d182770d860ebc8b790650022463c27682e2876b0c048ca803d1f6240d401b8041217a026c891900b00c207a40928091109a46fc1ad82d904f209dc1d79065076a1b0c2768ca522dd0ed604d9123008242f401e8fb1206a00dc805806103d20494048884d237e213c180919506b60b6413b83af20ca00043629277240211f48b78011231e0b8e94a82e2860300f47d89035006e010485e809b2246402c03081e9024a024442691bf0fc224ec87b82d906b5026e01e8fb1206a00dc02090bd2016018404d91950d6e1f8487b83b5231e13c4298884f109a4cdc90091bf12b60c0449d915105b2196c370874d234212041ad9035013646543f090f7008242f41da918f007a3ec42788531266e256c35b8037109e480418091510cb61b848d084810e9a010485e803d1f62402c0309035013646541da918f09e214c442691bf12760b6442792230fc243dc01b814b24ae0d521e7c78920150ed601e8fb1201604842df809b232a1f8487b8041217a1adc01e8fb107c600dc129900b00c2000438f8f2b079e0254427884d2402488c8df893b0d7e0b9c1d591830d1e0ed42bb91510cca196e342868d0d12427c32d919e8ccb4684240926f007a3ec401b82650bef13e484f4577891e1a2c9b292790afe15dc28287e912fe17dc332894a8d1f026c8ca803d1f62010485e83cf0d6e1a3c8b7800120ca02142d48936902323342cc47e1808242f401e8fb1006e402c0308123127a229499b81c98392025204dc03d1f6200dc02090bd201601843f0908322de1b0c91e90f70246168c4529337013602523f0c03d1f621c9c84f80010d8a00dc8058061247a43dc0918697248d1e2601e81211f611c9e35080010d8a1ba2373d29522a11a5e34b83810122224c132406980ae1982020c6e7232a01049579122808300f47d881ed0dce465403490f70e4e427c805804100021b443c447278dce46540208727000102c634f80b08f271e4c1b74789807a3ec401c812300c20244427922311f11c9e35092648e470144408439b87364a6c84f46e7a01601a4020803d1f6243dc091918302a2483a1cdc6850d5a1aac4aa91508327015c1cd826b088a064a291c5230dbb01541c8468f806e4a4a1e1c68d25490c3623091e08083402c03490f700020104184d1950ee64682020c03d1f62048c00086d10082301c01e8fb100c2021c041916f20ca137435a81df2521010601e8fb10e9a048c00086d100c23ca489183c3050621dc9d3830d061245bc01080150b42427c0208429070a0dbc33582708787448c01e8fb10e9a048c000873f0785197e45c8336808300f47d880610b42427c020865f1fad168635a84dd0d1d0f0e1de83c300021b4401e8fb100c20a1400f8015010e45bc26e86b50b42427c347c0390a771a3429d45a19e52168432f8fd700821c8a32fc6b5007a3ec426e931a8b4309ac137838f0cd20a6421443078dee0a62058d265000101a600082ff0da2402c058919526721dd4043828322de0c1c034884f244649941bec0010eea00f47d886850cd21a8434e874b213e467c31f8469007249c4132837d10360a6c891848106a90c1e01e8fb109a20b8e95f86e68163402c01e8fb101620724034c03d1f6201842578fd700d2427c01c890080d3000417f86d1007a3ec479482bf00a60a14137806901061ab4891906522a2077c01d8096816300f47d8900b00c202c216ec6790cd21e9a058c03d1f62213493b800105fe1b44142808722de13742c64001a33a00048ca830705ba427c058868d0d620b8a058c5a120ca0c1c0588fd7007a3ec44ad9337095e402c03e86dd007a3ec40588fd7060e256c99b865e819f1a343588757019e4a92257c03500c24d8216ed19d0002465416e868f266e256c183919d000246543588939095e1b82347c5a120ca0c1c0588fd7007a3ec4347805f0dbb01940968067217a02648b792e90d7716a444e468f860e00f47d880b11fae197e01a865d825a02522d0c307007a3ec40588fd7006a018c9a185a1213e00f47d88063060e02c47eb919d0002465442792012306159448a84af8d0a12bc8a8465b80b616ea321c057073a22322ddc39704e1168601e8fb100c60c1c0588fd7233a00048ca868d2306159601a86b102621d5429dc7e1012913e635684af80b64e421e7c03d03923ec2183c03d1f6200040e49194844316842cd860c816300048ca803d1f6202c40e4c4ef230502c601e8fb1039245bc257806300ca419485e92f9039245bc01e8fb1095e019485e86d700c2402c031906500be088400091950162427c34686bb233a1ac4794912309f243dc3ab8877050a1b8423383cf060e255c4ad842924464cdc42b925b01320a6c81a811700a24d7227cc03d1f6212bc030900b0166019485e805f028648ea257c22100024654058909f0d1a1aec8ce86b1007a3ec404b933712b60b8e37082dd8eaa460a110c001232a02c484f868d0d76467435881cf05ba)) (q (ReplayFast.packedGroup 6 0x34401e8fb120160184058915100760f3c04a884d237e213c9119201091e026c0b48041217a094c0008f291e56448c07e830303920eac1ee83d906d21afc60282770a72067c1af83630cb21adc8b782d905be0b9c1749365232a126404290f700221dd41ad8199231e0c2402b85751fae427c056826506f205620e4d23f0736026c91f9123039e07e48c78539079e034401e8fb12016018405891510076025442886db109e48049ac919f0a624d9404d815b03920fd42e683eb049d14e604d80d1007a3ec480580610162454401d83cf012a213c90081f9231e4d648cf81c9039e056c18180fd224621348df8041217a00047948c0504ee4e043f1916f05b243dc8ca8499010a1dd41ad814b06130144391819b23b623f2181d00b24620c0c1cd803d1f62448c0f680d120160184058915100760f3c04a884d237e010485e80010756119c23486bf27021abc35b90f7232a1dd43a586690dc50c0e805923101fa448c068803d1f62402c03080b122a200ec1e7809510a21b6c42691bf109e480404d8041217a00040ad81f9231e4d648cf8531039214e41fa92a121ee46841818777061220541d586bf0fc61abc8ca874b0d3a17de33c87a687eb026c10c85f703350c2600092a121ee468418183088737026c0ad80d1007a3ec480580610162454401d83cf012a213493b8041217a070c0e380850b1645bc36184be839314c4068803d1f62402c03080b122a200ec1e78095109e488c1cd809a81fb00f47d8912303da11bc068900b00c202c48a8803b079e025442886db109e488c900809b07ea48fc0e4815b0c82093c10c80fd03f2463c9ac919f0a6217dc0cd839b86e20e6a2fbc03d1f6202c48a8803b01a2402c03083cf012a213c90092792446026c02b8051213e3f5c066927087eb448c23783f501fa402c91880d1007a3ec480580610162454401d83cf012a213c91192010136056c0fc918f26b2467c2988643213e09941b8819b0b5f01440a543f5807a3ec489181ed08de034480580610162454401d83cf012a214436d809b0432093c116906507ea07e429c918e87eb03445d541c9807a3ec489181ed01a20f3c574809b079e48fc01e8fb12246034480580610162454401d8095109e48040fc918f26b2467c298936507ea072229cc647230514c6058915101361a64321909e82b316440ac883c87eb00f47d880b122a200ec068900b00c20f3c04a884f24024d648cf9223013617341f48b4f073709941ce909e839317342e28b5b037a2dfa07ec0d1007a3ec480580610162454401d83cf012a213c911809b01fa015c84f8699244e099207ec0d1007a3ec480580610162454401d83cf012a214c46a809b008242f40e48371073603f4832439b83be0ebc1fa41c9832e026a068c03d1f622194058c09b008242f401e8fb12016018479580b1274a4654068909f00720c043c481c886031a3401c86b700c2213c4269223237e215c132886f12761afc1b0843105ce0ba408cc8d711520ab2068c09b00b214c2058c09b00b202c48ca9345233e03443ee918e81a302c48ca809b00b24d148cf8689007a3ec48058119015a00d4030939107221ab4281909f01a2213c0e440d1807a3ec401a86b92446034439782650432448c130c371020708140cb40b1a74a026e02090bd007a3ec4805806100023ca481a80370136448c0f48261022e024442781032402419405886590d861adc8b79195010a00448c7830122a21a7c49b85390a6616bc306839b029a15de3ba93d8873701548484301806e139c94a40b1a01600f47d88061008242f481a80370136448c0f48261022e02440819065109a49dc8df884f2402168c87b839b232a02c48a8918309c611f48b78011231e4aa494a90ad213e1a14285830105c63f5a058d035008242f401e8fb1006e402c04d912304c201840f48117012221348df85a321ee0e6c8ca80010eea02c21cdc09b224600f47d8900b00c240d401b81e904c2045c048884f2446496c84f839b09f24542298c6ad27210e6e8c1809b224600f47d89035006e010485e900b00c207a413081170122213c900884d237e488c92d909f0b4643dc48a830107363f5a184c81508d9098681a803d1f62026c89181e9008242f401b900b00c209848c18125012221348df85310b4609e487b82d906120d5a298d00b007a3ec40308041217a40d401b809b224607a48c181250122040c832884f2402196436186b722de4654008918f09da14c43734103909a46fc427825325060ebc0ab8663020609da298c531232a00f47d89035006e010485e809b2246402c03081e923060494048884d24ee11f48b78ae925ee448c85e906507ba0ebc5ab4531807a3ec481a80370136448c805806103d2460c0928091109e488c92d85f6876b1ab402d826e8737213c9119201007a3ec401b82e30d0a1a841cd84e923290b8e029826e84c3460c14d82e308de40d401e8fb10136448c0f48041217a00dc8058061024a024442888b904c243dc16f833484c340d401e8fb1006e026c891829b201601840f481250122213c9118261213e0b8c21c82bf24d90b8e81a803d1f62026c89181e9008242f401b900b00c20b8c32c9183024a0244427884d244646fc2d1827921ee0b64184835905360c04130909e861349f40004301807a3ec481a80370136448c805806103d2) (q (ReplayFast.packedGroup 6 0xd1c24452158706235c45e438f8c560e3a909c34523c147ae2e68584a39f0a3419282aca36f11243ff51af89f6149a398c7a1085a46544738473081e103415683830e6222b28cac8ab117e46528d1c10b02a146862638288a33f15a42e28598a33b18d43295195855a10441c1518f905a4c528c1c639103d212e4258984a0e31404838516f84fe4bfa8a8c09f02a5448e22990f78c5e2f0285ec461242d42b60878312897b0f5c1ec81bd0979259e2f385b68cc31b6c3b385f10cc225ca1cdc62b07350c3e22280e7044606140c5830f0bfa027401892cf12ce051405d509f8ad242462e287b10b0a26344044dbb8c3e111c31c882308d21ffc40d881d0e1a36ea391c4470e45420e0719082a1131c94405508381b200c2838c109017541961b183a2a06b180c29650178d4a4e42494c84b1251402e319839a9f6318847d84fd78c72208c3284fb18726089c02880dd030a00c2444c4570c6206c43da82310776232c4444f2b8336082a391c61f0e453ca63688282994b1ecc40485750fcd1b863708cdf194a090458a4b7f888a2dfa6ddc6cd033932963708dbb19be11146524dbb8dc22d5c6dd8cde908321044944dbb96fe329611b8c2c990723b44c24723905a1c8a603c82d0ca92f063d8880896ff18841874b5799e6091466f497f88ca2094244496781ce088c16982cd031625524adc2cd12ab1a9c138494f8a36119431c881b0d9a48824a5cc2d046a2c52498c465087220942448901a3e2189c16387fe916b22d458a440188720cfc20046e190f610e445a8cf304722c543708c2c91f3039c8f848d58f421fa2469cdbb047231a2466c4c30d0523066fa8239190522d61218cf290f720c4437c61f2629219631a85db0ca1218e2fd925c90a7176c92e481580fe00c23f1c7250db51f8624582050e4d1e2641887fe8e4f18dc328465b8c42196a391c7130ffd1bde41f86488dcf20c424546e18c4e0c3a36dd1eb10151a3e31b868e8d5b20c4244468f8c42199641886528cc31bfc28b465b90664c52321c43d0a61168e3c887a68afb1ecc8d145798fd215d642389928a7320e44cb4531868a1006231848887eb18845ff43cf8f6e20221cdc459071f1ecc40443858862185c066837d82f208721bcc931132d0c46355826c861f039c96b430980b22442183c46107ee46ba181c6a104d90ba631091f88593188496b426b88c20fec243424f8d324a920e4c1f525f9064e0308123012105f603e91b682b31b0c13c40fd8f4e0d8c92740d1a54a04bc94f40c582ba0dba058c3070851025e03f830e807b1a3401c884f109a488c8df885704ca24ec218828d007901c601c812f253e0f0a020c12d013100f635b8065127601c435f40018082000429e803c80e30d8422a82f1116615f201ed16f230601c484f8001008201a485e86c3012e00f47d88039013704e494940978082000429e82c922dd01c60208001007a3ec4038853d11a501c6000804100e214f48b74071816200040208069217a00f47d88071232a1a8404d9035006e034404b80fd072e0e3c8cf80c504de056405f9151092e48b496780b30a920b4a0acc03d1f6200dc03288fb106e22d2062c03d1f6200dc02d80c522a103f603891950d4209c402d80531fae454400086c5007a3ec43728775230614ac098850b02a62c5a04bc0d1007a3ec404d9035006e01c48ca86a100021b140208069217a1b0c058825700ca3ca400c8271070a0e5c1c7919f01fa41940e98097109e480405f923681fb00bc01381630f361a0c37b84290622056408a40d1807a3ec404d9035006e00040208069217a019489181e9284502fe2bf9070813701c48ca8001016200f47d8804100d242f403280570cc2448c04d815b017e2134965817d012d02fe000804100d202fa038c03d1f6200040208069217a019403880fd01a240d402b8643072a467c13886890d5a454401d8097109e1f74900918f26ca08143d08ba481a301c4000804100d242f401e8fb100ca034207ec0710002010403490bd007a3ec4032912301fa190c922417d807600d48a88fd7016648b2038c03d1f6201c40f6912280e300f47d88071072a078c81a4159822e4a4a038c1cf00e241940ac817d2069056605882570082015c0ad819304e209ac3368031259e02cc169927b080d02c601e8fb1008201f483281d9008201f4040916f007a3ec4393919509ba026c0008069217a02c401e8fb109ba01941ca80fda06a034601b9422816300f47d88041010245bc393919509ba00540008069217a019413886850d5a1aac8a8919f0076330c04b884f0f42253a04dc001008201a42bc90bc80d301fc46040418136402c07e804103ee48c2020c0fd01a200f47d8900b00c202c48a8803b079e025442691bf008242f40ac85a30d7e43dc1d58069232a1a2c0e4927b0801072607e80d1007a3ec480580610162454401d83cf012a213c911809b06e20e549304069808242f401e8fb12016018406880b122a200ec1e78095109a46fc0ac86bf075603f44279223013601a484f84030d320dc4132415981fa034401e8fb120160184058915100760f3c04a884f2446026c02090bd0cb21adc8ca8069213e09941b88403007a3ec40589151007603448058061079e02544279223008242f435b91950d5e21348df8001075609dc16c82df21ee1dd41be86e481fb) (ReplayFast.packedGroup 6 0x1a449508e4d050a1b5c3658e551cb6134403381b31cad1a1e1518687260b143c65652f78d961e02343c2a31c624b0c75b82850dae1b2c7728eed00ce137434385651dd14b0e1708ca2a52f0b8435e8065066e4a5c13c52a185c21af403293c304f139de73b92c31cb939de14f82a31d5d399e73382e505be3b0a733c60b0c0a17fc3048e6705c239da526c41b084e0b4c30582150bfe085c9508ed31c9e4c1475182a5149a4bdc2974a4d9d460a9410a8217149a143c97b8ec8a60b106c21382d3149d4bd675b82df1cd5293e10a8217149d4a86950841b084e0b4c30585ff0a5a085410b92f505464c12987c66f05a14bd610a821725ea392c1509305949a4b4497bc497144a00c297ac215042e095c916803125a228da974d2ab0129293e13782570cda00c2526c215042e29345278030a5a34b4428685091ca54b4672b850f1dd14a8620d842705a6085410b8e5d254200c412b8eaf053e2892950c41b084e0b4c72e860b0bfe125c2978eef25423abc14f8a4f0a163c32965c6b525254b0e1508e4aa54319b41375291a3e201444695247852a0c628dbc4970936149a8c7c70f0e121a0a8aac7a30f4a1a0a205c6730cce1e9a158c6a9043e4e44077822a85570ac420582aa8bbf18ec2ef854aa17f08e457e50a1a26e3e542689158a123138c2708faea0d344fc7c184ef229d1b8608684c505110e3e1c7823d0dc22eaa6fcc7610fd937ce110854296af11243fe438f871e337a370c38f0dc22d5a6c6c627236d234e31388d28e630fbc3984cd3885a0c846694d8b8c4e472267ac5f30a0a160a18dc63b098a152a18bc31b083e0c5a626c44125411b861c78c4d0dc1334e14682ac969308b42cc4a6f8e22149a370c38f0dc2337a536c63108be15a430b87a121211cf6413873d19a51b8661686e1129633da46ac19f01fe08c2370d2e50dc21144120863314da16fc44487b125212226404857511a91b863708451048218cc536842b07de200c31092e50b7e176c69988891be6264c4cc87b1108e23b43f484730f3a0cbc2248df7105a1ff2536cbc11692362c310925d178229bc53687ef0c4216fc2ed8d8d0ad21ec44048991132647f42ca84b723e2234c07480d701c206146c480310c2e167427b8637021a150a46ac3ef11a933be3d8919e99a711ac40e4c4d846e337a5e0c62123912e4e07491f092ff081492e494b8c3e18e4411865291a7112411348b58c3e463a444cdf9178237ca23dc0e904490e3e3708b93071e234c45a843b086e33d4419897f07f611ec444894a92ff1b845c9838f116a10ec67a88d311e60d444a548b58dc22e4c1c788d3116a0ff4626823519ea25fc4794cc386a223ca626cc4d185922d63708b93071e234c45a8cf506a220cc85e88f3111319541f182070bb6054407f8cc319a633c41b08888991720cc43747898c3e1e22626cb930dc20e3c92388d391a633cc121897f99ea0d4458a48f18daa0a0a469c43d12fe32ac67a843d217a20bc245921709120ff422588f119de322c62688d3086218cc96148f1905e122c1fe843d242e42f431391f1044e1ff4917930f040a07dc38784a90f4e19cc3c7932f050633cc67b8cd30f66428483491012336455485f9191035a1adc2e688f0a58b15bc0b352c3851a49ea1c7c38f116b21ec45a52bf898a4c324a7c82b087a187c3fe8fd724ae176c4a752918bb633c292bc43d106209aa917c43d0ffd47ae319845f0f6e495a1c7cb930dc20e3a804c43707fa121a6bbc07f05010e3e1c78d7710dd37ee192828d0e06363e06682ac9aef20c41c74d6990ee0a2244ec86d113a0f62643d061045a40224b0c7251183117c319880a871f0e3c21d8960871f32ac1c7870311810e3e1c788c191822586616823919e523069108cec871f0e3c4608c8719de30b430b8503070a22044a08960990f0ff49098c4d064a0a346b48c87086a033415688a92366116c6a792bf1bf535a622d862d0aa649946458d4f88ca20942434cef98b208e46c7438f8a0633bc31391f1044e02f40b4818d1b16363c30b85531ad224fc4a091b30dfe0b0c28b85f323d61e743fe88251b264a4422f838f1a9e35dc6fac3fb255135a63168553245d33be8f880bd19de05a4313822699df10c46778d6908b60c948e788af115620fc4b992c31bea18b42a986130c9249943b385c71bf21c7c6f988250c7a4952961c5030c2e258295fc633211125863a6896099df140c3a68345255242f41f18cf319de184c3d08961257e25024b0ccf312c218b491752bf886222fc1c1836119a535a66b58d690c5a154c30985cd0f4219244a086ff0586145c2f991eaa55f140405d52a988c60d142414c4d9ad608e462652a1831a088a94dc5530db54a56353826e9917322c11c8dfaa523116c6c78d931b1218b42a99264a427118c909528390621ff4936c7ff0bef1a8c2fb871c97272e4c5d5823f24d949f63399368a4f71fbc3d9836111c22022937c27f080549b63478cf285ef188417b5265864a1f8a930c79701892e4e43d8b92a4b31fa42ba8808a4af06c4927c80d236a08c2923c65b19e90bde41582f698131a9c1364b93a48e2e4c11c8c08a48f08cc11f8c868b23232c2c852458c424c5291fc61d06fd48f628b85f10c9148ee3928806a46f10ec24352318c2248be2e68648a44f1aac3538800a44303a48fd521788c6)))) (q (q (ReplayFast.packedGroup 6 0x397473b889f1e190026006841b084e0b4c526811d1dde3974019812f09663abc02b80091e3613a409181f31dfe14f479287570d62257c78641f389d24b2a091c00d0836109c1698a4d023a3bbc0198e5d09663abc02b80091e3613a473a84af109e480448a8f0c80133bbc0f98eef09663abc3508e89025e048c427884d245249dc00492811dfe11f476086cb0dca1d344b68f0c80131a84004806700ca018c77f8ec11d361b241e2801104da3b8478b837103d24dca091c12f024604ec04a8f171d36019c0088efe8967093c44c922503e64c8478641f389c63c3208ece5d0066016c02780591cee3abc71d8e89025e04740918f1702763a6c0f98f1b10ae22448df84b30082024426e80651dfe1aec76044b3842a073c0f4931f038a3b841d585a907923bfc6028ec083e700cc09d8e9b00223bfc03387da8277018c0e98090824707ac02084ed1e190476427922324e21a1430585ff0a5a4aea061c0ad023a034a006c41b084e0b4c526800d0186048c151860b0bfe04ec2968e350a1a04d42d0413b82460a8c109804f009604ec73f81b38436308a09dc5ff0c16013c2978e8a824700cc710804f009a012c7298e771c96048c72d86c5265e391c7258e53083610940d9412390ae226491291a91cad030e0618a4d0066085410b8e570ebe04ec091922d1ca64b4434884e3131649e2091c0c31cae04ec3af81231caa022c0068a4d0066106c21382d3042639dc72586930966225444c88b9266e0cf429e8e45029a064c1238af88247030c0068a4d0e0e391409184d71cad048e019812300ce02544279201244607cc7258693096507ce0198215042e48b40f94707806605ac72b84d725261b0c0348e4c896739dc9388e4a82d704ec72b40c382d604bc151808b001a2934019841b084e0b4c30585ff0a5a12cc383850d25a23c2c77c805b000609441e1889111324cdc29e814d1cde018406181928e0f182c2ff852d025e0a8c045841b084e0b4c2d046ef89de14f477e44b38c1617fc296816b025e0a8c0458a4d0836109c16984b30b43054c59544b380ce04bc28692d11e16016c3ae85a1000505ae0068a4d0dde12cc38340c38066084c5958af9135e143496880c300b215140b58e828e0f17fc20d880089671a4c9528895241604bc15180330966034c00380d10d3a04bc151808b0836109c169860b0bfe14b4595814d0a7a510478984d71e0912ce25992d08ddf0a8c006841b084e0b4c3778eb30ee632cc3af80028ddf003420d842705a6182c10a85ff042e48b4350852f054632b4a20850f1de906ce73083a70afe0e04692400d884e06cc16c8a4d0066106c169800d10d622ec61e82a10d2649c444a89630dde38f40278ef08ddf30f434982a10dde1d4c3838e85009e4b4245dc41b084e0b4c16c886b0c1617fc24f852f11762344742ce21026a38d2468c04d0266392a45dc69100660a84938889512c622ec9828e5e91771a4424f86ef0ea64caa435c03311761d4c4358e21009e01347298e771c961a4419b9271116f488c45b486b8ea60a8c19b88b711a2488c4358263187b30f402d804f1c5130f6718804d1d4d22ee30585ff1cbe38f415192a0801b109c21081b3062a0b645268033001a39dc61e869324e2225445c8851066e1d4c3af8f0e801b109c21081b3062a293420d82d30c1608542ff8217245a14bc0068851827604bc72b400d80ae085c10a922d05b200cc0068e8d0ea6214475282a3066e22dc45d88d1266e21ac0488e7f039e074c0f48e911db60f2498f48518ea6085c10a922d012a213c428920111723a12746ce5f1de23a2e1519304801b085c10a922d000e3a340068099109e214490086b911723a2c72f93c51de13a2e3a98e85866e0a8c0f9ce530d224b4493c400d80c6019c10b8215245a073c745800d038a070c0f983c91d0207a476e41f380c6003497c8e9d0b5207a40f98e84801b1d4c3778e49001a3a4274ec7530dde394476d800d8546143c0064e8b80c6019c7458f011d3a07a497c8ee29d1b001c7528e8d1de2138c7874ea59ca6138c72b4e8d8ea60a8c19b88b70d724b440694c3d806639dc7258eb1025e1d4c19b88b71176234435c933710d63a9c02c8e7b187a024400380d30a1a000a61ec215039e07a40e98ea51d1a0f240e141b3949a106c21382d3036639dc61e875326364cb499c8e29025e4bdc94b8ea0a5ef06cc20d842705a6293461e87531cee4bdc65953398d264cb498d841b084e0b4c52681b3187a1d4c3778e7704c622544b187070a1a38d4996841b084e0b4c52681b3187a1bbc73b87530d26098c44a89630e0e143445c812f066e0b8475d860b0c0a0ce42a0532d8836109c1698a4d036630f43a98e770836109c16992c31966393497bd2f705094c6e20d842705a629340d98c3d1cee4c6c7258693009e1d4c3778033265a49c298dc5ff0c162934027852f0836109c16981b3187a1d4c3778e7726361a4c131932d912a258c995d2d10e0d4c9e172811d066d4c6e02793051d4d30f673b8c3ca543013c9504c3d9cbe182c10985ff184630f47458059254314bc9828ef0987b086c72f468784261a1a0d9ca4d0836109c169860b042a084c2ff8217245a015c29781b31de2397c745850f05461a1e10d8c3c836717fc3058217042a48b42978a4d009a106c21382d30dde1d4c3438e531c42) (q (ReplayFast.packedGroup 6 0xc2020c213009606cc741403f896e0f22009c009007e004c02080d1000d024e77880931cd50346305860523861502049c0691d6d01063058215042617fc10b8e5b1c723c2c77e803510a2135c248806701a2010414f8ead04ae48b42948eed19022aa455680c10062015c7438093109e0252049d201107a05bc25240419cb638e47858efd10a2034403384d7006a182c10a82130bfe085c0208ead04ae48b42948eed190234c4556803100ae099c7438d8902e605e4049929d0949010603384d7006a0102068c06709ae00d410a82170a163bb49168ead00832bfc0684013807e0024003812f0cb238e478580131e3a1d6429786a50342396c10b8215245a3ab414f849904b200c402c8e8710a23c2c019804109da3c5435d8e9901aa04ea020ce5b042e08549168ead053e126412c803100b23a1c4288f0b0066093c74c86bb1e2a07ac02080d5909e1ae406a452f801200fc32c8f0b00263c743ac8e3910a2396c10b8215093204bc12c803100663bb4271850b01863ab402b8e870a5e093c74c452f842e085424c8259006200cc72d8f0b01863ab402b8e870a16138c42892f91dbe07a4297424f80c6074c2b04013801200fc32c8e3910a23c2c72d8217042a12640978259006200cc30582130bfe004c2948eed0a16030c75680571d0e01a40a6821b1601030e271824e8027001c379803f0cb2396c10b8215093204bc12c80310012109c20d86a5245a0b347568251053e004c38e876f1e41004e02c8e871c72214472d80330426140c29e814d1ce62cb457c89af00c202b4061816f002515862b0885b01251966003869b025e1b5c9ee9403071e390c77a84e31e2514be98c804086170254955830a825f04bc364860b084e181421082170cb20c5429785468e5f3ba4753875910cd003e032800f061519664b58006849f093c8fb932082d71db49ec412f807e002421382150836085c72d8e391e163afc097887f1e3a1964776922d059a3ab414f816b1615196643f8f1d00ca04bc01a850b09c60254427884d240246fc93c865910d21cba43fc065025e00d410a82170eb20b8418588a1114a22e499b8337012a0a7c2718ead245a3bb2435c1491619215e01a803b1ca51f7e3ef87f3164e0c945b247f386420ca459847df96462d041978b388fbb1a6c9eb871c8f9f470413c472f8a7a39ca260c0ad2649064e71984cf1c6100fe00384c1071e002410a82170cba1a9491681931c4238a471a829f007e0f0c26a88951c66482c29e8e230186068628192ba8327106c2138217042a0e3c32e922d059a130400484f109de13744288f091cae4cf40018ef904a20a7c1e1853d126e224444c814d1cde16a499b89af015a018474b81a1032513061c78215042e1304916865d8cba13a42778ee88cbb38d42708e3089830e3c00482170982388471e8e291c6a1d5c14f83c3026a225445c9327066e388c16c852f82a60452260c215042e13c427484ef09ba21447748f091cae4cf478780031df2125c3ab829f0786225444c88b9266e0cdc1708ebb04b21aec0188e9700b204ec74143c98c1618142a043c580e621fa0b5c53d0299010604c804102d5098637992b0817f08541098194801302fc0048ed1000e1f741e440bf80123b4426080bf04c238b42778ecc84c3013c76484e11d99040e10a85a9038902fe0048ed1098209840198ecf1c9e182c10985ff017e013c026804b1d923a8c73e8ecd0a52245428588fb05f6099492d8ec5040e2eb40b98c2e817f002476884c104c2040c0198ecf1c9e001c71683c50cba14bc05f8ec484c31a2c3468ec900b63a8a05fc84f24464804019872f1dae1f3c764826100ae39f405f8ed50f1e0e5c3d342618066084c751805d04c209923e7c03300b601647518e7d04ca0dc41c087cf1da91cbe3e883c88a5f1f7c1e4ced50fe23b621e2c21500ce01940318ecb1d6a3a3c2d481cd07aa0f2476b87d91d89040e26080331d9e002472780070d0a1a9435386a31d923b54297805d1da238b42748ea304260f1444c82650e5e0dc40818ec4878b48941e2452f9daa3a8c764841b084a012c73e83a70afe0e0466344c180123b440038427042a106c10b84c10062095c12c866f0cfa0b3475a86b7202e14ba3edc66f27211c1e36f838e8a5f3b34727860b0bfe3b2429484e112be1d3438e44c19d9a393c30585ff092e3b24294850b146d12ce11b8a98878b4c847664303842a085c9e44009800e09b434d80090dc909b630586050d8a1b242a0426989960e3a131c69b0dd107ce3f984c0823b08542108425038a07340ff83d881a713b41c740098ef23b62003ca4d00123b4c727811d1d92016c75182a5009e38b40198263112a2264905933703e63b44766850d026213bc0698007012907ce30585ff024714b41e340919126024208ec0091c9e3b4c526841b084e0b4c30585ff093e1a44287852f023a0a9475180571cfa013471680330426048c134927911ea23ec905883704da1aac76a857f1b2a3234063817303e509a627483031da1048e0268e2d04d2048c27484d11da24ed4765412380ae39f40268e2d006649e447a88fb241620dc091812d03e7024c0038a308247015c73e804d03c638b208ec5ff0c16127c29780091c9e3b4c20d842705a64c12006c1350a162caa004c00d149a002471d804d0836109c169811d1dde) (ReplayFast.packedGroup 6 0x85c03a816d000d04be26b86ee825b135c1c7411b89de0e3a082c60b0c0a01ac2a040d199ce08dc61a40c183b2003a049c23313b901ae04383388083002471680411c4601fc035841b084e024c1698e3b1c420a8c06080d11c4238ec151860b0bfe38d4296875f0a1a34f2068c7731c8503067158e2d084e108471e83152585024e03580090082388c04080d080d700240208e23010238cc03f8e2b0d8601f47138e211c5a00fc0118e3900d60b8471e8e350ec2135442e895f1c8238c436680930de6218471f8689210d024e71a8e2d1c4200fc3058427083617fc1698e3b0a5a0a8c28685a080d7388c7168e3900fe38ac02f80811c661b0c13c88a11172030471d8015042601ac19a80930216035611b8af68127084c11b8c24808300240208e33010a024a060c2a30eba0cda020c0090082020c049c22d1c4d01ae14d806a80830104715406b853e4a547144041801238b43618e21015a00fc02f8fb4807f002401f8e4f025a046c71680751cd100fe09b8133024e388403a8e44802708cc4cd400d8cda19bc0184009800e0034004801323863c2a009c01300d6096436b80091dd2085410b803f009a00c424c8ef9099e28ca01fc0410013004c03582590dae00fc06a8009006713542708ee48013035401f806b001a1b4414282d9001200cc09a871f0026096436b827501823b9404986b500da1302060c217042a01ac12c80c1006200240068069006604d430585ff00261b5c294850b029e2702060c009007e1d84035801304b21b5c0198135084e106c02682cd238e030206ac009007e01ac00982590dae0034368828500d200cc21382150836085c24c8031009a012c16680d50182245447a88fb24160bec1e18e65212a39ea060c04d018232aa06ac76109c21cfc0608cb2807f001c035860b0bfe004c12c86d70a5200348e18069001200cc21382150836085c776850b23ae1264018804d00960b347568e87053e1a1a019c00d000e06cc004806b001a01a4368828505b2004c12c860b042a181410b8033009a00fa019c2590dae394c27087611c8a04ac30582150c0a085c019803f806212642a140339c96096436b8e53008e1a2c0258e470066078473186b3127225444ab89590af6488c45c8e5904ca0cec103837108de101a019c04b1c8e392c20d84251ca20e7c991400d820a182c2ff801300d6096436b85290012109c10a841b0426085c01f800d1cae3c3c78587570792126419c803105b2013416680030786308c65688950192197a006c01300d6096430582150c0a085c006804d01a90036004801300d6041401f860b0bfe096436b8529084e106c21082cd02de00cc02583c906720b6418c812f026a093c087800c849f3bb47538ef10e5e22dc1e1412f9cb6394c270812e82df182c10a8605042e035601880cf8932150201fc29b01aa00fc06740d5809a293a01fc2590dae030401f84e11cb60a7c756403f84b21b5c0608215042e00fc06a8499006200cc025812f026a0a7c2858ead122e4692097c2131c96396c72f8e470d321d84358895112d2255c911826502f230b2082c06b000e1a6c9aa40cf9cae0a7c00140c1849e394a035c013084e108410b806b019e030418a83c9022a126410a8217020a28a401841058426027c61282331745030603580070012004c097816f0836109c16684a5072a030206ac60b0c0a17fc3048e55053e25ea067c06b000e0024009812f02de106c21382cd094a033c1368262819f030408280cf1d420b8475840cf853e035432c8ebf1d6e3b0c27080ce8cb30b847788f1d09c21d8435b895e820b39341708e5e8183182c30285ff0c1214f472a897b1dfa0a7c1e187611132489448a8ee51e0a1b5c3b78a5480d7106c213816f059a04bc0098009000e19640358e670182041414f816b0786226491280d5122a4bd206ac04f01a905ae73982df1d7d041675082df1cc903063058605288e1db493993d90a8501ae09780090cb204d421084270626129420d816f059a001c30582130c0a1ae452289f7053e03340608ea91d42399452f806b24e6151c08287d7114a05ac750893d1d591ae609780090cb210842138313083605bc1668013000e182c2ff86d70a521aec35c8ca3053e3a9c2708eac8d73182c30286b88daf085410b8497009e00c235dc421084e0c4c65b46b9a88e151a32cc427094a106c0b782cd025e004c00480070c16085430285ff042e39547268e450932151c35c8031009e14a47298659288e257472d46b9825e1084213831300123934722812b05be053c4d846598c1617fc2948e53288e138472d44a5896e04bc009800707920e54252838f09aa15862658eec8a5f2bdc58b80cd161512960279016872b001c34d826d12c9093e14f8ea68343182c25b92b882df04bc10b8215245a182c2ff852904ae004c026803102de002400381a104d2394a0f5c9eb0466286a0d9d1c31cb5068610b821504ae0134018922d0d4e06840268213036609c41ca8e7f043627d20d9c41b0842120c76d8471145d068628584cb155905be24c80130836084c2108e551dca142c507821b046608dc74089e515160804241413b84ae0134018412f8026001c10a82130842085c02082570d4e0134018827113ea08cc11b89d923c228ba020ce5700260024213841b059a000c14f804101ab085410b8a25144e))) (q (ReplayFast.packedGroup 6 0x6a417092931d9506a635b803f25263c02097c00900be00fc7688e5b1d7e3c7401a830a817f00240f0807f029a00fc09780bf1dfa396c75f803527b502fe0a681e1025e002402f8015007e06a44529337012a026401a8037039e02fc72341a9829a0784128812f0352001c379800900fa01fc0118025007e106c2ff82770d6a4a4c01a826d0d9a094c0ce4277829a0784128812f0352001c004807d00fe3ae474a93411e061b341298f048353002403e807f00be0b6408582771dfa3ae40d4893a84ef002402f803f04ee396c75f80350d864a6213bc00900be00fc13b81a91276483c75a41a98012017c01f88a5266e025404c8035035109de72b8ebb006a4ba449d412f825e3c2c26e8ef884db396c7248e4d1cc6137442e4251800e1dbc0a68f0504a200d472d826389ba0e3a128c03f001205340f0807f000e1dbc782826304a24f6c75f42658c0a108421286090f361fc440d42638d6a137401f929284a71bcc407876f0e95093e12784dd04a3135c785424f9dfa13bc77c41e1829a475a0b5c7c30b790536004803f011605ac7688ecd09de05320b5c0090102021c01f808b03c205ac127814d8102053458a424f89de08be75d82df1cdd078621080090102109c0438313007e022c435416f80a605ba098c69b0ef64f5c09841b3821e16ba0d4c1d91c91069e35292ba826704cc7854171837a08320b7c6a7059609ba0b6c16d046e091450d416d941208e454e413b846a285a09ac141028a0022099c5611df9030602680c082474b4c09141318ef61a6c38e41258d364ed2091d26b15b5047e10986572599003610a82170019041603a91d68187182c302926881830b0494a40ad8d5616ea04dc6c1111d01c6274838e80c347049384007800e3c3201ec4d1071d001e305860500e2150c01e80071cba026c02a8497042a085c03d87db006100f60038e5d0136015424b80711cea00f47578e1f1c7600e40928061015a03040578ec10186025495183011e4a15dc78d40c38136001c72e80551c7613bc9cf8f1a818301c48eb40ad80e200f40038e5d084e106c1678151015902be10a821704b2021c018409b807a3abc7778699008e123c2ff860b0a4e01c473a8251000e397470f8213042e030408b80c31c76138c03080950136213c14d9201244603ec9b2826500a210c4744837502e220f40578151063e08bc08c40c3884e106c10982170092051c16780fa818317fc30585271dde01c473a803d1d5e001c72e80ad21d60a6c0248e3b024a138c030809b8d32011c94f927080e300f475780071cba182c2ff821700e23b4c0a180ad0536026c04080c1022a3bbc29382d9060a0bf4023869921d63c9476080490d7a38ec03287cf24e1026e0038e5d00e23b4c0a180c300fe3b0477f80711da6001c72e8143018601d471d84d7007a3abc01c86c30135030e3058605042e045418285408183001c72e8055092e01c47698143015a085410b8081022a00c4181830506863c94a098f1b0eaa28fa038c03d1d5e001c72e8427042a106c10b831f059e01c40568117028238ec01c80c30102041401882591d820e3c0d4853d1d3603047924105807a001c72e842708360c7c16780ad028238ec02a8eef018f138c1c740c3807a001c72e842708360c7c16780ad028238ec0968efe815b182c10985ff042e03e407980550a4d01c610985ff042e00748db80fa807b0e3c01e8e3b09ae13bc77f92811e3500f601e80071cba014c20d842500f63bfc26a84cb09a63c6c7778f170d42249c81c93a5270e09c4075938d074500f60038e5d00a6095c10a8217245a00c424c8eef09963bfa003c0bd015a39d401e8071000e3b0201ec03d018e38ec30585ff017a14b4271800b1ddd01c601e8257018e38ec09880ad1cea182c2ff80bd0a5a0854109821700e248b4777850b146e30bc0188057023d01c601a8065012a213493b91bf010201f477f8e9b0d8630140d884be807b031c71d8035026202b470f8eaf01863c6c277868d020a3b040328565012a01c401e4105815a39d405e800780fe001c17e807f118e0412061ceaf01863bbc30585ff017a048a061c0c71c7600d409880ad1cea138c06193211da623ec0d388371d82019404a40c7815a39d430585ff017a14b4213841b0426181403a8133000e0c140a28541093204d4777850b02760b54063852e8277085410b813a815b182c2ff80bd0a5a02b471d860501fe150c09a8eef0a1601ec00384990a8e085420d8425042e05b4018804b009a3a24757816f1e36152434e8f27074e0e042bf8d9482df142c2708cec82db19bc555854909c23c6a09ac07b009e4c3c36b411f84363a22056c0ff0c1602f430280ad023e498c004411f815a03fc30586050a8e03fc305860505fe01ac2a140ad9d82018408f80ad017a05bc792816d095e4aac09a416d8c1617fc29684d709de138c77f8f1b1dde1a7c16880150aee001a09ac0ad023e0184760816f1e4a06cc74d8035095e213c426920124ee05b423e82df1dfe3b4c09a932903c23c6a09ac2d9006a182c2ff80bd0a5a0eac1db800103c23c6c48a8eef00163abc09a874d26d63cb20f0c6cf0eea504c3728eef0d0a25ba0d9c38f0353135c27784ed1dfe3c6c0088f1682df0bac35e88e282db094c8df827904ee198c0d48544826b13bc35b853a818f32b40638c2e8267) (q (ReplayFast.packedGroup 6 0x4b8c13b42f38d4e0bca207c369085109c602986a104e10bce026827085df0bcc20782ee9107220c1c148df85a60b3c446c053111903d6014801b01e923460298051073d233622187db090d231e2318347034122ee21682ac9173068c8204195802a0652450c44310b6200244fc01f002a03da44cc02b003a03ca44ac441112909be137804d073d22560c682e31899224e350869d074922466b483168f9b19e433887cc9087210c4c2488f8daa1f32439c295255d0c5612d825906291d962bd88728d5721243b2426f873e1aac137487f8e861d1c341487d8e3e230240ac815062d21ce18b924704fe00c239ac735063121ae31187111eb11f6e3ed82b090d30de42ca48678ade1832430c27507ad21762a3828909fe2332171c6ab05c60e7a355c39f0d560e8a42dc3a10d4e14ea42bc04b0329214631187111001213e392845d23760c9a426c45d05e31c94178483d8dbe1daa41bc45508ba372a2ccc7b50ad217140d88598902b1b543e447f38dae478c1ed43ad8d8a0eb23edc39911a519862ab832b08ba1c9433047d78c4e234c1cc88008f9f189c8f882c710011e2603a807906251cd63a393a706251cbe0dc916e8717108c1c582ce8cc711543314729905e122a385c7b11b8d1bbe2678f848daf0d8c1eb46c380ee070a1d6c6c7103d0b9e1d682e68d8318ec2a046bb8aba1ae636f87688d6f0b5c30646b588ba43da173c45507620b9c43946b38d9a49f43e446b188ca121a34cc079274d1a5e0d183ba8d1b1cec3c245df8106177a345c6251eb11a2647880a10502020c2dc4687a0163362331c7b324750f2621f83c9073d197e38a827a8cb31d1c018857b2341191e8ea819c8b1f1cec2c745ed8e2249422ddc4a10a2916be12e84c08b5b143c88245a18bf240d22c7c63f103915ee089887c8aef099c0c783a48acb06240c880308ac306c460b4549830e00c22a2cbf3034a371a29dc3a1074614be02b826e8a432b34568868289830d9401843cf8f820f3a25fd2d7044e014497644af8cd6199c3e644a587920e9a067c49b019d11f6133827a879f1eec34143c988460b521e2c7350e721a0a1e1c441044d0e5631d854686eb1174932434388b23292187c22f061d010e0218696867717b467a426d8d5209b2193c45d2111094627d825082b318a40ac4133864e1fca019c03302650ce62238900866f174c4a642798c6609e213bc45904ed0cd631b9420861718747ac4103810a040a181c43d1a9d072603b81c88603187c7eb40bf8d4e02fa052c38d01490266354809885f710f43c442b18c4e2d5a151c2130892200438b870b0c1a15b4341429b801612a41664285a5ae4a4407b427988be202213bc62f079d09b695d86250561094e36985ad277909464c48528849f11147d8422f81ce31320f0c329130106a61a58488834320bc90441598b8247420a6c4530e4a0ca436d4135862a0c640598814820b04142a3412f8c4a4b5a095c4f90a55047638d9250820b4bc40408540817f014c1658272815f1474290860c814b05743c9409980b20b42020c08510da010204ac085008316a408e4035800e182c3028035014a02fc0208099012a38ca04cc0bf0341010605280351c6a02fc71180991c6e38b402080071c721d8427580af1c6601b435a84a9257a422c71840af813200d40528e371c6a38e42758e2d0ec202fc711812b0082001c1098217093204140578e2b05be257449e8e311142149445c80fb05360cda082ce371c6a38e42758e2d0ec2010400a805500a238c4712895d020a15ec7158df712a21acc3588e411c7a1cfc1e592ea817f00d405280bf010238cc04c8e3700fa389c03f8e2b0d86017c71680071c6a134c46f858f10ba38f44838e410e521b340ac82d904a6390a05fc099006a029471b80410c0a17fc71a864f0c8e02fc718812589be0e3a05fc215042e125c02a8a390061029605280bf018701d409a40bf800e02641c780bf00f6475a05fc12f0c16109c10a8605084217fc10b80090952193c0618499015e00c41898547017e04947648eeb1cd63adc32382df14c5049621084270626138426f8f151d9e39c475e876d05be298c2ac8a64817f10842138313042602fc531823913ed030e0618efb1df2137c77240c381863bac2698ee8818713342658f08814b04bc06180a481330264092812f00f60294092809900f604bc004800709520c0c9de85a9029a182c30281410a8e470c933414d801204bc0528141029a39ac1168e90829b05340c9c4e1071d053674b822d1cdd04961c780350082001c2548099024a197471c41059c5e010420d842500a2014c712839f264638a204cc035000e026408280410952064c1c741058132001c082800909520e3c019c0331df2133c7744099813200d471c80070c1618149448009095204cc1c7412f802a012400440bf845e3b3204cc6eb000e1db41e440958a8e1b244b54037804a4b0201ac037006a0f22045c239172100d600391c3006900fe47d8837013100de01a8125000d00d60458007006a0e3c254865d071e00d400384a91dda138c7854035801205340f0807f017e093c01a8e4d1d723b0c98b8eba806b00240f0807f017e0534127812f00fa017c01f86b7012a215c01a80371c9e3954724826d1cbe391c1e292ad0d1239445b58e60812b1adc004805f007e025442691bf1276) (ReplayFast.packedGroup 6 0x10e41a68488931725bc4c58b1c911b0e5c446485f80ee012c42f455b8ab62db42a68b748ab7156c2aa8df09107220c9264b698ab2157c5b4419580420652729c0eb069609ea728c8310ff91ab621e86ac9c9f21244a24e4d887a20bc2f64e4b87ca11ca724c3ef0781391e22f90f69c8b1fbc14688e1064d390e22f82308f9f111c3e745998c62166241ec457107921ce08888728ae30db42b84427884e00d437e841b05a50a8e31382a29c83187c9414135862a04d26f9c63b1be538fe317909e9c7b116493d491b8996246a44ec0851139222622988889c7719b43744e37847208fc4ea4e358b523842718cf7909c23e82717d2211c5b08e411f8b869c570e8410f839e9c53151c28080fa9c4f19040b64b23882a0f6a133c24516450176133805c803f007c00a80fa928f061c4a34e259b16305a094c13902523ce2711cf9d02424012041c08325f9388623684289c3f18ec2da454b8c02152a708c085277937de44f92d69b8f184c3088cf8894b12941c84ca599463de46528fa09adb199c9de4d69888620026a7c41d082a0e82698c027003203da655c257195533d6313880099db10dc9644cb7a056086c7e74cb389d244d215fc4f9057e14aa35ec2e10d7930266048906887f10fc133857707160e7a651cca3228213448b14cab84b60b3a652c4cf1f0d328e26e84e92251318630986111ba530f630986111ad92fae2748bea985b1bf401a49478ade251a60bc24325192dc6309861116e130266c58a448daf06f436b424984860922602c00b25760f4c35483a497e7189c25f424995ee092456e46bd8d7a5002595cb2b07212f9612189aa8faf110c3eb4bab8f6a4172252c05b09492e463d98c6e96d708fc57a438b887e0e2a559c6130c222aca5abc5c70b9a38425a0c44322aa2002598c243047e2b72595c4410322015411146b78c2a184458145278c46149a1b3c36506ce1ada593c0e50061251e1b28946802f005c00a8114964708e45024ad1848a2b4247ac1b511e916b62d6911c962b029c582c049029d2bfe8ab917109ba3e4a045c24501152b4611c8c2a811708fc0454acd82be0efa2a4c04b0a92029a556c365074d01760c7805c95570d8c8494aa9974e0fac5d44a9d8baa174c5d544a5887e015402c84a494cb4ef433982d694bf0d940c3816694ab1a847554a4f80fa01fc36b4a458486091485f4a33848a08fc5d444c1a3b61304214412f81d204ba518c5d3071d25be1228243162525562ea895492c7039c0a949078c824b6411f890692ab17345fd4907848a2b9a2a5c6070a9523ee31485949107008400a819a907b18c40d882308c8f153c41e43c188a646f487b42db8cfe19b43d341a9920e473a058cccb05b618fc92a87410e8a119440d80b1042610ec8ed864681630b6c2328a31035202c416d863f24aa1d043a28465103628f451c8c3519b232c4219836107d210f40ce86231a0a33f40bc87a111060e12058c2db242218fc92a87411462119440d88fb042610ec906826b090e0d2c1e080b10852473414c8223002e066247dc2db186a28cc355c3fb060506a621c81a885b70b6c665468791821c0c2b0c6ab13290b6e68982db087624ec2b08687163915862b08d1105b610ec518853111f5158616d84610ac228c41a5920c8ac3118468882db087628c4910826b241a14c418f85610fde32c467e8cbd08be18cc2188703051a0c9c4c882a912dd1a1e073834b0446483420f82cd05a6015c4aa42db9996344c61a84331a22293c5228cd912c618cc1b08a55091610041f18cbd0d0e1c943d982da94ab28c43198a4512c633642198cb124f60a3421e85311979293e6898a31148a0d2c1a28d1111f723ec3f78cb1197a33641b086971322198a526c233178d291651b843d04d528de5198c34920f241c4544a3384662eca518c93b16390aae38180cd055528be582823315e1289e5f2823318c1253660f8233193d0b6e93d899311960ee416d894c927724ec4c54a1b837209fc1ee498b8482339a1dec429077a0c4a1e8c3d105e924ee49d863f131610ec232821323b6206c92a87410e8a191e10986468ac3332c1f88bb28a8b15842a246478c4e191a358c43b0d6115860d185608163009c1b480b093ef1d6c87349eb81da062c11149e5804e008408a49dd882a1ff24c4c79706dd24ee68982411276339a1bec4330c320df249dc43d131209ac688898b0562362c205893b071e15748c487b319b127661ab848892db18940c5896c9383090411a8c7a935f46f413b498b846a30d2471c1b111c5262611d8bb2930b06144694311862230243fd497b88560e0a4b7d1f111a602f40b4919492db03bc112496b858e0d624b4c4c501112596495859692c7115c22f8dca8d2f0a34218857287cf0d841f3869692bf234c9488198855322ac2b9837705510476223811c92bb111c21449598052008c08a47e98f6a17143f4481f8c7e1a0c1e78745103d1e663cc856f06dd1e6e38988df0ff5075e2fc81d68ae315c43cd48f58ae2059a385c7b30e151046208835f11e9255e0bc888292a30da41ed494da1fe1acc88047f98e221fe23e1c7c3045124f64c890f692771e3c3e449398f423412493c179122f1e841c149158ad2160a483d1b3064d24063c7840b0f9123ee41b8d5d08b235d247ac3d904ea0bb2153c41106e60a9a471c4590f6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae26a84ef1ee900760678009803a00240178a3d0426399c73d401d805e28f49228009805e28f400e861d001239bc3b79314803b00240178a3d1916002439d801d005e28f473d86750cfe125c55389d50bb62a5c3e383530f623bcc31b861f23a9007673e801d001227541c7802b00661dd40a28eb4806700bc51e816b1cf6030c1038e67006500ae0178a3d0932126c953401d9cfa0dbc0178a3d0932126c9538009071e125c034801d0eee1dd4200401d805e28f4004801d005601a40a9872301f501a633a867f005e28f473d89d50bb61f1c07f871f040e07f403483dd046e280a1b7c73b0011088e2858fd28067447c23890e6805f00bc5598223006618ac38f88c1132e20fc32484cd071d0d4e5488a86860b0fec1e6422384460b6e2a6838e844700bc0048a8b04723aa450741eb87fa39fa0b6c41d23c105ae0048499092e3ad43b9913f22c213447cf403380123994521402f93c20022012c82524110026004894b005e002433d866d0066009474d8222806728f424d84970a4e14fc1c7402f801200bc019816b03d636340b641eb8c3e0c1420d87fe82d700bc0048e7b102605ac3268ebd02d905ae8ea8213104605b2019c0330cf619b40f5871d005e126c24b816b147a0b6c29480e91c4d0b6e017816b137a28f20b5c94b001100be017816b0447226451e41eb8cf619b4311871c82d721bc004882b147a00bc71b80091056204c4078e7b0cea19b424c849d0dc617742de81fd1d6a0e3a017c0091cf63a140178eb10c7a204c15885e124720b6a017c0091d0a10ec23280331cf6126400e849d0056179c2ee863d005e03dc11181f9040a16f44078486805f00240b5863d0876084c232867b093200bc00e849b0cfe00ac1a982990a8610a40f5836f1cae31321a9c0090c7a39ec24c849d0a624aa44078e8c83d700bc33f90bd23c20dba019c009006618fc743403386a600240198e7b0cea19b40b6843908ca1b8c1c781eb0906081c75a435380660d4c1a5816c913308e44fa40339cf619d43368499092e1b8c1c7803313450d4e0128008860b187c7314009801219d433d874b0932126c1a986370c3a39bc2a186fd060a00d48ea435386a6090c51e4353801219d433d874b1cf622644d584990936125c08784b50a8614a431b80e9147a389c231834506a61eb244cc4990936125c44c810f096a150c294863701d207aa44cc49b092e149c38d88991d0e18dc5f28a3c9347399c24c8497227e4584267917e8a7f15642a68aba880342448344353840e0542004c67b0cea002431b863b0bf21d2c73d840113460d4c321816c86a719ec33a80090c6e10043a5853f0c0a3ab41a0844702a220d471d835307993ab633d8675001218dc73d85f90c7610044d1874b0a7e007401580fb029e0d1441a49a38cf619b422488f90e3a200475685e0880319d433d874b001217e431b8a3d0a7e1814017867f0056268c22488d3050a0a44200883508c60cfc1e683bd0852509c1b74401880226f2004c6750cf61d2c24c849b0a863a1c182810f0012475430f8eb89d7b204c74349bd848a26f275dc33f1c753ae64d18a3c9133126c24b88991d6f188c29449a38472090c4d14b698876120a4dec24313792a2e1228a8a804b18fc24c8025093600ac94385408ab7156c2a98b689d6b126424b8eb52142133c26ec4dd1eed3ad624c8497224e1bbc8ac4e778bba39da0b5c63d093212740de816a9d671c446c64eb1842618948ea4e658932126c31f8e649d5f04047f64eada3920b6a754c82f056236343898e4d0c4e1124336867f0056234c142835127ee122a747c12f11f23a3a753c6191d4b1e848e94e9d8c4e11246c685ed1d393a8622387130ff5278631189e09d3b1c4c1424e9b91f22e4c38e4e99904a02c274bc82f1d2b1c4c9174e9186a24dea747c71d1b1929be21b8a6e9d1b07fc2de447b8c4a11ea745c3b722313a2622183a29d0f084c31391d494df0d8c1fb83a294470d8c1fb846107ad0e9e1d38205074128564a086489413492432449e18936125c53749d593aa27841198a0893ab08f411b89d49407288c50a91eb14050026012801d21d60022742c2130c42398a741c33f23e539ee73b838e99db0ff46764e3b88c64a2a266c4991c7639ec26684e509be456273fc351091539de73b8e7f1c7639ea740c471219d39fe73b84df09ca133433a866d09321ba48ac4e7d846e09044d14e7b8932125c73d912b09d6449a73dc4d909a644da548ca8b09422a420f5ce3703d539de33a866d093239dc73d86e922c539ee24c8e77092e44a427091569cef19d433686e9092e39dc89a84cf22e139de26a84cb228138ee33a8e3a9947328c26d84f109ce44aa73ac63d0c1939ce26684d91ef539c62728f889cdf18748db40cf8c6e033a735c6370c191bbe27486ee8daf0fe436b4e69868a0c1a733c64d0c964752732c73b0a81398e31c91d4895715fc2554e61847e08e45ce4e5f8cce19c438e4e5d8d361bb20b9c17702e630c2663ccc7184e05d45d248b78d2622da72dd053045a3fea068cad101a1396668886df19e5394630f8e50945f0b846b9458d88e23382036c06d0b19195e32b8249145d2bc648392d915e208f45b14e5782864bb2451c08b114608f41198c7a9ca310f472848b7854249c219ed271116e0cf272ac43b044537c630e931496db) (ReplayFast.packedGroup 6 0x19dc340801b105a20c44118aa301ea2f0440688d314d62a343d082e908ce096453d87c907d225fc89242e9822e19f433b8a5d12b21d2c3668101201903d600d88312601006e35e82b1101a006c98086bd0892207430f81170cfa19dc01482e908c6119419c80f512b21d2c19a828480371af4158861f003600b446483f5091621c439348c98d7a2324158480d8cde1a0440648c98cde1a04980880d97821e9a39ec4a70c19096612c825d0f521ecc3d88a7b152606f423383e08d9b2a7c52e872515451af611a89f281eb20b407a44b38966091412189b889672a6412089c6882711e447c840193e608dc51643758ac22302178c54f071d0b9611b89f2855330b4655429d8c721cf2133c2eb05ca4292112c8230561068e3138224822b099c2328a410d02099c23284610cee1f2414e811508c6112c12c8023005a0aa41fe81c305e218cc51489d70f66068c81d82df05c2493a178c9d70f66068c81f42a98d02099c23284610cee1f2414e8115082a097412b839f055219dc33782590f66433436683ed207e275c0fc90c5091620bc37242a984ce118c5148a25064a1ca451f429d84ce118451541ad8fde235a08ac26708ca290415482f104ce118c0118029022a0a74230866f0d0206b452489b5064604043d38fe8835b1a04133846508c219dc3e4863305520bc42318023005204543f7844b08de09641ba89b3135a1ecc1f483610d2e26444648663101a0eec1dc871f035a1af420043758d02099c23284610cee1f2415482f108c6008c014811502020dd41918a2486eb1ecc7f542f184ce118c51442a984ce118c51482a910f6099c20a866f0d020dd4538823905e227ea1bac26708c2112c51587ef06c21a5c51242a984ce11844c882a914d20e6c3318a71191629d2154c26708c219bc34082a90f4e3942154c9910c6619bc34082a904720e6c1938a8113fe20bc3d382b085e3189c3d382f110010aa65298e4914fd0a7614e8a470f42294214ec79d1ca2099c231846108ca105414e88010c4e0aa450b429d8d02099c23284610cee1f2437e829c85e319f433782b1244220bc38e429d8f3a3944231846108ca285c14e82b105530aa431582f1047227ea178c4310f4229842598a7c855329e43d08ac4853b119423084630f3a394450b844b0cfa19dc12c882f08ee4b5414e8a7915062b5c533843106c20fa4192862d051a433485190cb1d8e104c17583b7111608c214ec7ef0c560a745408a6914b60c941938431051a0aa44c8429d8c56095c3d9839b132a22cc14e825914b229d4146832506ea0bc214ec7b308620fa471e90cd053a420250bcad314fe298c50b8a709c930a34722c4311c79285e218863309670a3471e426784b6097421e881d085200d437e82fb03e327cc0f7c239147107b613384b3142d079e0f681e703de07c479d41ed83da3dbc0f28f4283db07b40f1901a89a318cc3f1411d823a134481284e3203d134626884d72041047679f8f3d09963d0207ac01b00521c8c2f680f681e7006c01480f3023a03d240ec2130892476a40cc21308c210ec8ed46fb8e12206440e85f90c061ffc20c86fa9033105420f87ff0bfa1bea130c3cf103107a623382910632084c222842906d20dac13080dd01da00c20efcb830f662d6a0eac1d51e9a41140f4901083ab07547a081df203107560ea81d31ed9125e43b84969c7739cc7ba4e3783620fa43da84572389389e1b183f90745388e28985f30b0536ee2e784a10c2e1622663c42b1c912606190898097cb185c250851896831e8471f47bf833a206a3dcc7a10b091d163df87b90d05098614882608cdb0a44336834104c30c4c8ec82610599044614880dd02224aba3a0c6391056119440d46bf8c72187c40d819d103901963a287410d05018601c806500c21afa366c3b3075e429a348c93b138d00fe34884e3007e49e2004c0b300a200220cec6cd0ffe1bcc0ce4b278de61b3c34141298252388a55dc61d0ca52ace0da81b911f92a9e31f84ff0e82151a54bc05509520b440bec6a910010026004817c952300245a045af801216ba260c0090981152600485488acb00242b2481f8012207a3b2c0090ec921fe004887e90bb002442e43c580120f122bdc0090af519660048658879f00241e74135801204d2127c009049d0a8e00482a2951700248c74a8780124552526c0092105290e0048dba861f0024187491d80124b3a42ac00910a90676004819c8d0700243414031801200c2036c4d5123a01b251ec0572485283e0fc91ee8d3333641218b1087b7478c1ed82808d271b2c34c433d8d260cf233fc67f149a310a501c4f1071d27d602480a693c313541c749d580364e424deccbf07d633024d5c6670f8d268e2118419073d23f600480db164d226600480e111f9204e4078ba907de2e92407c3f107e633020b9c173198d1dd65d48773846e2e1a130c0090d4e09823b7c019263919fe11c823f171105fe1fc817e8cf71ec444446759246244a336c29106820c6229fc55914120c9a266c639102d1276195845d0fc505ae230816a89370fdc91944998c560c9a24bc463067e479a200cfeb06eb429c17590fc86df28241cd435387ee0c0a0b6c82524a905ae1fb9308819f4924918406988ba3912019c43702da0e9a00ec43b2179002600e849b001212642a0863b1cee0e3a017c70306e9)) (q (ReplayFast.packedGroup 6 0x270c11e89ee938718d498549c18b7e14444dc88b51591242e1c892bb002a35b23a7cb290b05144648585110c2e187c11e925d13ce16fc2ed89b9157d144648586330fde140c24784950922124c2d5894f1212243c4c888c105e2144c28880bd0e9e0e3c8f884f30b7e2702051c07b0145242e1c782f11386123c24a84910926271c56386df0c2e173c279890b0dfe0b0c28885810dfa1e743ba49c78892123c112882304da44fa4e1c2370a0627042df848f092a12442498a0b1442153c11e89d30bb6284450986170c621b7c2798823121216ac79183c71ded27064e089c30c6608dc1808a2093870c0424784950922124c11b8a0b142228842a786170fde16942d589971212243c46085110e9e173c27949c1846e28324dfc46b03dd26e622989b5892a12444da48698f6221a487b49b58f6243dc3178868927b167449e49b3929e24b42cb49b18c42194a009c341002526b6310864e933f267c49949a78476266a4cfd1fd1326391a4cdca8913762e4c503497f88d207ba4bdc495092206942cb4975886e4ada2c3c5870bd6162215cc2b901ed25ae1b18e8892b31c4c4108d8c929f124c24a859c926717ac2f487b10b2923f63b489751181232604093be9173187c4004899830a1a2a43fc62106fd21762248bf290ab1cec1a787130f050b96232843d0c460b92426d0b9076e417a40ec2950175203622292d6895b10748ee440f8c6e12b2009c013081d1bee00986fa85cb004c17244b3802612ca290c0130a410026009800884c3004c13047f980262aca3bdc013164d019600980648e8b004c3a2419d802606720f7c01303dd07a600981e88d17004c44c4683802623f2340c0131521152600985488acb004c2b2465f8026197a33ec01310fd19de0098680878b004c1e2457b802615ea1e7c013079d0a8e00982a28cdf004c545440180262a1a187c0131499096e0098a4284af004c187424f8026093a0f8c01310a904ee00986828063004c0184115a72a1ff2073cb5f046e2c02049c6230ff1006e22e91b88027024c00d8a2d080208f44eb881d0026203441682b08037006c09d81148127006c51c809303e2090c08a825701ce269a12bc01b04b6095c499811483db1dfc3bd8d8c81eb110409740298e3a1dd2011c28d1099006e011801b00524914049ca2d048a28e2014c401004722e4014401b917200a407a801b0cde03a40a181ed0046024a337c0f50c46486c33789d4882703a434540f5917200a445c841308021dd407a8a2c8827006c33e866f0e3a0d2c209885d0801008e31b867700464b9c98685db277922e600d88b911921ddc14481d706a228b433b8023048a08f451c89d710a64ef2464c01b06a228b42008245248a28e245cc01b02860d4445a91f103d92176109844523b5006e00d89a6903f188c4004819a16e1fc485c47c98cf21c723dfc40b0e591dd62248cf48ecb0fec3e546fb842a293421346ef8eea19b6119823d1855103e2338291062609fc223866d149a0854207466d888e119c1488427246a19b218ac46706291b360bc8ea68957011425546bf89b639ca35ec4e10ddd09661a782588937208437d441188c2126a175c6331c850b9e17582e6877b119c1de440d881a1042348c43d1c810c5618a87648d0318ec42e443f831e10fa252c1a709490d9e2128366857f0b0415f465f88d2207a153c409054d196633b86588bdb090c4e043e788ae0f9a2bec4610341148631e84b3887a1194172c8250f7e05b2154c8210bd909761b481b525fd07be41186be827704ec22382a903dd04ee223813a84b303ac32f41ef84b609744ae80138052004c51641c386c2238a009c41500521004009867d0cde189c47c812f0e3a200407ac245047a28e440689d681e724dc986409385ca024c5024029805220c400980f308f2045447c81f081e720740f84029887a004c33e866f04b6097401480f3085212242ff8605069648bc38e89f3157607ba079c0f30026190c33e867708ca1d2c2308681148228a45158725038503ce21e8029143a19f433b866f0d0208e443785208053004c33e866f1d1d004e00d8013137200a411b899e8027006c014899f002608e44e34013805220c4079801b087a267c33b825b0d02097400989cf0466266c92b89b50f921ecc797842908c6256407a89b08027006c4a7801281eb0b644e5867d0cee200c392874b1fb2403c10d8233045a40dc32a899b03f2419a014c01b139619f433b8681103a00a440c846508c626d44e789b10e961c9407a89c71062070e3e4857c81eb006c07a823f133503d600d881d08c626c423289cf0932265c41f89910c661fbc40c89b50896362c4e189b306c21a5c4d691ab137e00b62a99230805312cc00d89b923e220744e58023005a00a4411822508d611a412c880d136225ac4da81c313360ca445c4029803626e44698169103a112c4e78633047a266c5e0880d1366270c3d080291362119c4da87b305d247a440440298036273c4dc89cb0cfa19dc16c83290e4a1d2c07a90fa803700a400d811709650ba61f2836112f504ee3898caa8053006c08b802905d204ec4178e4d087a189c74a828485d3006c35e881d0486045c23189590cfa19dc232874b0cde1a0453186910a422b4c080847906561c947f3413b848604ea12ccd8d01e503d63e783588037090435e881d0c3e) (q (ReplayFast.packedGroup 6 0x173412685d3155d123e146801a849b093428c81750922160c31587ef091e125424991f1017a08fc121899d2442278c309859d0b5620bc48789ef0aa6144a2ced1f1017a123c24a84931b1a1bf44b2458382ea09141268175047e277a126c5830a3205d431587ef092209342ce88d302d21d3c55f459d91a605a431587ef092a124c22f82430e9e2714547922123e226d444c859d1322169640585978e3e1b822c1c24502e9146628c817582ea28ea28cc5190b06183c30889450a422b1a2c1c5190922160c31385210b2e08fc4f8459791a605a48f886270a42123c563862d04861d3c4e892210b2e22622c1c2450a3208fc24888d302d247c424784950926277c54781850b06247c31682430b5626ec5c9868b0b2f269c0dd876b1d2514661268acb0a32091454a451989221446313867489671194414892c892305d450c851911f6281c21e81751432124431587ef092a124c259882f143e16944cb823f048612641cd89d3134227e46fa8a00896710f40ba8a19092218ac3f78495092616944cb8279047e274c13587b3140112461268a1302ea286424784950922124c510863d0c5a23ec50384650966209440d8a11047e274c28885b11246160480487a113f9144678385a71e3112ce30784b2849b09342cb8511125e2882288c24d1352281c484851103621aac5004511849a26a4503859702ea286431489090a2220941818f1903fe3a7a4d4c24d11f705d41228a188ceb18fc2594597849a05d450c85198c222842126c175049a165c4d489c911f605d455b851904822a6a28cc62702ea123c2498bff23f22b040b489b9017a249433a87d30aae146456786fd136d26e60ba848f092a05a42c18ac09353165c12189a892cb16ac4878518926706d40dc868a91f705d44da8ac10c2e2ada2cbc909049a2594499824d121223ec4da848f09262ac48f888d3134e02f444c8597121e144c28c85530dfa2b0c4dbc82f1b19165e31884950922124c49585ab0ed6165a4b2c8fb136a18c42478495092247c446989a702d222642c1874f0ed6259448f4933849a242447d8933136b18443098ab09267242412688fb1266247c247849511a605a42c18945848a2a3a499c631092a1244249892b0b56165c8f888d31132269c3b5c48f09221daa47dc63102ea123c24a849109262b0455b91f111a6269c30b889902d2160c48f892b0b56165c3b5cee7045a0204736424d97262424126876a8e9f123c24a84930c221d3a126ce4d0c4a47244698169049a123c24a8491128a24cc3088583123e24ac47d87b50486274435589b69267090c4e2424d82ea123c24889c912762b04539882515aa1e84499824c8ed705d43b58a9b02ea09044e4476b848a26ec3b58a8e928b12444cf892e8ed718443b5824d15491dae30886290892123c24a849105522a842af8649127e25044a2892b0586212447d85810f3a1dd400286fd14960cc43e8876a921324244e9817513d226d430889e6936b24bc4f8817513d2189c31f84b3048a277a484c23f121126ce31f82e4921324240ba8ac0934f11243138a970346016404c82d10d4a1dd24bdc07b126d24b61a8920c921308f4318897b125a0b0c4848175091e08fc56a8a191536234c412816905621e742c34909834a05d4484823f0476185c50c89c917262ada33ac48f092a124c33a49338b0e247c495893282eb21ec0ba424d8b8a24ba0bac24d12962a9422f81749337208c908417582ea2a544da8a84929f1b7c3f2492f8fde125424884930c5e1ec449749098fde18bc288417582ea235631a861f0ca505d641881748ceb185c2dbc5130cea160a0bac6350c3e194c46a85b70bb609344ef8a8f150a16fc24784950926208c4168aa515421fbc2a7855d133618640ba8583123e18cc2d548d58b6e176c12689df151e2a142df848f092a124424988d5104622d45528aa10fde18cc36f84f3121216ac30b8619134d235612685b70bb6277c1199245140d16de31a89ad049a16dc3ca830115491e5631a86508b6f18d497387950b6d194630f88310ca116de3f78633129e2644443845f0c6618d492e85fb101223043d4871f0b6e235446c47958c1e19441268831140e186c5444511892a12444d9424d849a252c1c785110c3e1e5455e8453136a2ad44e1925c8f2b252c3ca92e70b7e093411b8a211372284a3cac23d25ce176c126823713a509362888a35049a0e3c36f874d0c42084c24791ab0c6e4b9c27d860d172647c4469929102be037c01889cb0bc60b5c102866b0ce61e443ca93910dc6441c8a587d52299272e3a6846f1be60884089835913960ccc3ef49cb891e124486d93a5219d09364e589cf139a093456149cd87e60fbc4f78bc114ed09361c785cf139646ac4e78a571726273419688d302d210b44a58ad908a6123c126847313de239c5e082c314ee1e842c349cf905a3aca4e5c511157220b492249c38a22176c4f182471419270602a93448a2314444e08300936b17244da45119386271c28889cb1585271e2e7838e9387270c3f7851113962b0c31989c7091e185c24a84930b56247c2c1816911a5272e4e08c06938727042888c0715b127064e08511138622d456c49c39386187c1bf49c38a22270c4e3c237143d270e31089c30a22140c2f18bc1048221fc4e68449044a208c5bf926c938327044e1c5db0a22) (ReplayFast.packedGroup 6 0x47c11f8bdc823f00bc51f811f005e17542a9823f04722e2c8f888f917721c0c50c8239171602f422f862b0c2619041b78839179e265c2b745d5847e2f6a017c11f047e00bc6108553147228d48f888f9017a2f2c38185d512f2277c41c45d5864a168e3818646805f18ac11f811f0b4600b4446802f0c8230744eb45a38c5628d430988f91482154c24c8725132a265c424883f0b4617543244a41847e047c5da46478c8e0e3a41cc613107e20e491e45df91a610ec109846110aa177c4af4a35823e08fc51a8239173a154c4b08997107e28d43159231172d00be2a9802e947f08fc1218ae0911b090c56f411f946620bc320823f111a0924016811f10ba3a743138d8d056247c405b870f0e12152e31d84930f2218344c083c50986152a446ca33105e19045158e2c859f0d44417843d1d421c4c169888d059d28ee2e6836e9473090c5b54a3584722e7a402c62b14122012516c43d1d21270e4e180a894570ac4313863b125a0d445ff846109164a442f3839903324bcc48093fa9453107c0d04a258c4e14822eac5d50b9a2f0a16fc5d51431099e16f82671fca0b847ef4a21970e2ebc0bc8ba4943f15342a98dfc943b30342508c1485bf438c85a82df200515562a9855515e528662e68bd491e332442ac8c80843f016410f470d86621c32139c045288504ce139811702650a6e93e829a85471d7c4784023864a008a0dbc1b7054525d6237881290ab11844ba469590422152255c695095506b622e81ac85cf1fbc1734173839e05ca4f7c4470e2620024f5c63b13dd260622184010ff923b65fc855318011bd61908bc881fb20d46c682b10d461c7433c86f501f91fee22187a50ff5168e38185a2901710b44c0477b91da07822b7c63b1016202438f87a90dc21a2c0df856f12cd168e1928766892f125c5f4436f8c560dba24bc62b0736265c41f89550c910cb63d98be884e709cc6b283311a2d09ce19583231a5d04ce1998133065a3472051c4970145015e139805700a6068a24bc04913d5124e31d85a2875b0eb428c429ba5f61dea031c463067e0a442498e1f092e1cd2021c06303a6010a005c00b05360b3a50bcb850aa62dda3b6cd8d0c4e1db2509c75d23091db608a813a8de71bcc362876d0e95121623083fb090928461fd83dc83d30cfc75d827f03d117e62fc936e923b108c0b3891c941b0a4c05d421f9222087c400495b867e0a4421c895b1d051e663048798892f14f424b4757a1c223c48bb8757230123c63a9875d22f1177e10a921e850302846bb8f29050223c42ef4a0ba02e486a503c9e5002e06623ccc7990851139627884e51eed28166d88daf094236b2500c8670af5129695d86a9094927fe311868093fb18543088c768a6714cc1104867842a219a105c04f00b2082a16ac4f9202e0b52115c445006226a40c5822a93f7156c8ba49ef921a16f20ddc1bb036e27ba4fcc2dd0ee927ce0e081bf0061157e2af85551bb127c61f68cd093df26a48f8480d935220323e2c5cd0baa2bb23dec36307c100de3e287bd006d137685086bd09ba449a33bc56f0ae2279c30685bd0a6619da4f5c04b034527a609d877493cf0efc2de417f837a05fa4eec1bb13b926a606e89a893bf17342ea8c14928b18444a249cd86d225724a2c6131c091ca61a68728805b00b460b46b38d66432a182d26f0af63aea016cb31005a0c1412189df235609143168b6516c22d7c2a992311282234c6c582c302d22d1c3d089cc860b0c1447d83cd08c62514148821311a647c44ae818503ee081493080dd0062278e26285b893bf1b944b749dd836e00c2016c02d1661275e11f8af293ab08fc575402d9b1625bc12191ab0c5a234c37281690ab600b459e8b3b166a1e84918894105862732016c243163225bc469816912621b94121862d23562dc44ea8b7716a600b42e687a112820b0c2c449d5a35625bc372855b048618b44ea80cf16a127564b788d302d21b94121862d23561e84918893f128246cc1618961139a2dd2016cb77005a2e124e9c7a113a30e6c3d983e90af1033e0678498939b173430985898b12272e250838e938b2c6c313892f262a27124e4c339091618dc10286508f930a1405a8429018b029406287750cd61f22497c9bb106224ba4e2c2431a15270e0108015033126ee58d824119c926e64168e9c936f173c3d087ec936b00849de48a591560a9a264c4c9114926a60768030934317346a045b18ba216c2386c0cb0e060ab209dc7190e1a04ea4cecde90f6636ca4b5ce1b0f663722447ccd70f66343a3cbd28f0f2e223a4b2c28d0e4a040400d4945888a27aa497c74f1a15242607791fa91f70cfc67648759722327215ec2b3057a10a2395c18b01da39520bac72b10ea05d22d9c167006103ce079833482eb05d42d945d982ea1762264c17509911fae36f87ea90530c2c80b921c90371b741e988ee8ed7127c2c0474f84862c6a399d1cb0851020e0b580830821009623280248dcb189c74b46ab8fb6122a2d8c1770f71167635492ba849b1e744b54175849a08e40ba458f904227742c7449b8e66126a126c24d02e9160e41286428a33125437242a3837603bc8f8426d8426189c27d860d0ade15b422484c3098a0a8c13680ef034647d40c686a30f4d03be06f80ef0061125634e869b0ee9124e2628e1e8923015496e424d849a)))) (q (q (ReplayFast.packedGroup 6 0x30d218cc3191a210ba617488bf13450c6625d814d046e0c6464f8d490c4e47c446991c90e0602f40b48da91c2a0cbc398431988d618fc18c8c430c4e234c8e489a71a4e350c1f78d35075a1b7c25085cf220e08148a04319986a1c0c19782290e92043c23583191156175218cc2130c4e47c446991c9089202f40c288bb05160c64214831d07a2262225dc237097513d62a785ba83c30fbc0f044bb829a12ec61a44f3830e063c01844bba3e2234c44c809d021a0d540a844958c4e47246c685f705610a4e149907087930e943f883c889230cac00d43eb8e4a0cac47e438583622e3a196c6cd10820e1214bc61f0cc906a60668633035106668da883c82eb18842f1925c829b2ecc43d80ed81da22d45d940ed976605d4076894b180616141f58bf915ce155c091838f17f6117c4ed8621088a089c0b48393017a084c30b85cf094207cc0a686fd11721e742c3891f2366258413c8bd10f520cb425d8198844b49f416b40ed8b0a03b411241f3a1ee26342dc40ed8b0a09044a58451024611141c9862101da1bf43ff88b9092207ca10fce470f6217244c98847129d07ce3ce863715ea048c3108445044e05a41c980bd07d649742df8aed0c2e38fc4dd838f0f761b7c25091370b0e12543719441124a130c3e9854109ee144a0a6c6df0942173c28a890f122646cc3c5892304f2230427984f50b0e1ebc3d5872100ce1e7c0f985d881db09042c283eb12962bd431981230c421114113925d071e1eec10f86df029a0a5c2f186210c6e194c2228227072603b406e821315da128489b9139092a1b8c72e87f10cb2056c33b458596fe1bba24ec54f0dbe1d8a182c557093908961208aea82eb2eb45d9822502ea0c141f5d30315e50c162c2812323e218842248285016e21741828bbf15ce0cc4381845f0c66155c36d871f0c6e151a182c585052e048c109862123e21124142824115be02d41f583048b0b048c2248585180626fc5e84585852e26fc1208af4852f09045704175976624f4112829702e915ae30b866082eb26044698169042618cc5ed8bc913da187c3f7925d021e16fc1c785850dfa1c1438087750f3a304c2f18617094237cc2c384f7123e46cc2d588c104f215ac3d781748b0b187c6008633021e49742df91f1017a16145f38c1311121ea43d9819917e9161610988151826178c6f986e109ee1c7c5f2853911810a5e5d982971751159e30b8b40852f2e8411b8b87127a08945d1861f23e2035c46992910892084c18283e312ea062432c83eb08460a5c4ea43058e060cbc216845308e623ac4248646844b2eb4182812310ba47c411280bd05b20d642c4856718022b9c2ab81011fc9159e319824115e62b7c381842d0351089609191f10c42112414280b710ba0b641ac85890b0a1884109824115e62bd456f86390ace0a3438182248b0b300c57388231d5d0896469816923e202f412088bb15ea22b4112830112461e7457685bf0c2e1612182c305127916262c486f5180116261948325177d0c1630f925d0b7e0c145da86fd12c21c0c4c88bbf058608dc3bd8b891ad2234c5e1879d02d2185c2c44305860a26645da49a391ce202a4ccc9611322265445588b3109226645df83290c8d266601180ff029e02f46698ba88ef72f245df8bbb12c210ac1f7877a9303300411b8b9c927b252c5db430585b20d520f7c44303dd0666469929108ce101c0cc415d879a0a44231895d23e24a44469815d070e0c144d4477b8ef6266248ac7b117ad0a5620c8295050923b633787fe902b11041e181890d164b5a330c7ef0ad224f22dcc5c51229127624e85e90cc10fae4ba83eb11d916d62da85b90ada4b7c40a438b8716237a48bc4470e321a7440048ed820e2e9a3fdd13722e2139c7ca46e3888e1b8c396871911711eee2a7855715d11e3e148846713991cde6528ca31c750986410849b1302199c130440d8f5210321e7c7bb079e19bc3fd42618e6e0982298c43b0a611cee20f879a8b1f112431388210e76163c3ff93130f1e19bc36386d30f0a0a243efc14323e104ce09987de8f8b0fdc8f642b38566268a3e1c295020d1cfe211841907450a9e153869683334bcc4a88198877b11841de87ac8e73336c24c8b368aab0a6415d89f8892f1ce43c243ed847e004c5d6402f87da10c41b08177122d004e122823f005e19040098ba9144a10f441285310cad004e39f8245047e184c2aa89070116300c476802f0c82004c24b45558e7e090c11f8613005e10f43e1802d0aaa092451c8627050a0a543e285df06de2b923e1c73f0c5a08fc3098e2d11f247c405e87c3179630842a9870313be1bfc50e851493bf25044ef86488f871cfc11f87c323e202f439f823f0c2628d451d8a190e062a7441c8a41132e0e6c5f74a418c5a184c32489410dfe272c28a4a3b847e1cfc51a802f23e202f49488627068a2ed43818a310c7618b43098649107225044cb86ff1182145c38f84f710ce0c5251ac8f9174128665fa8a3b18251cfe39f8b3093ab100445047c38a9a154c605410788ce4ada07ec107021600c2009c4670426043c3e1801301f91cfe0178349021e1cfc0a8814f0dc227d24bcc10f002522be0a78151009203ea446ce4f0c9100be0178a330a42189c716456f8e0615ba2eac9730c8d15be2a98839115e473a08fc24313a900be11f8bad005e) (q (ReplayFast.packedGroup 6 0xd44417843d1cfe39340d09217004a42f41f1844b199630d4689830d1ade35746b880cd06c216e2186c28d0fde10c466c836111ae22f42dd8d0481a3062406842e790ce1a0a0d6c4bb1bd9062601780c50892234c0b4818906a220bc73f84b3242e42f41f18ccb197a10c466c83610db622f40d68d12831300bc0e78b93079e339a017c02f0cfe03141738e4d029a00bc6a185d1061a20bc259862717fe0ac44af8d491202056c1bb402f877a0314173830d005e393421e882f145a253451384590fde053421892170f6649d41468188805f39340a6882f06a212cc496862717fe14c4158890109164a4422581690f3a4bcc1f1802f062a0ee46cf431588620d841c188bd0de21ecc1f341ad851a06b2017cda91aea3854705843106c20a34017861706290ef606282e71c9a05341868487105e393415888d306a200946e59291029a24046e192f3077317441bbca2b0bc21c2c2a2905c861b031417383510af90b9e67388a3089204bc076c23d01d903160628d1083130d842c883e6818b32c433280c5087a4aa41f18345004a062485e84632426336468987b304f2264c4658cd91a2611643d981a9077209d41bb828b215903166588cbd0cca062406283fd06060b9c186843d0906112c6c583251a261c941468cd9186a1ecc33184350c661552173ccb1197a1994062818907fa0c0c3c5828d077a19940c480c507fa0c0c41b831f1b1633646898c350fde1ecc33184351322264c4ca88ab0ae6211c459872106be008c1768cfd05ce188c450879d1cb21f9a1deccbd0312031433283fd06060c7c230845b1962344c682828d0e4a18cc4b0801b1326265411691fd116633bc1768d0b04ea1b5a062ccb1197a19942068025031203141fd83bc881b199438280c58312199421e8303018a42f46588cbd077b0a346898377999633643198e44818b32c465e8665016211e420683bd060603149108c35086a18cc03481a999960d8466c40c5851a0624332843d018a30d421a83770e0606a21bbc3771b31031610988d3018a47c2206c40d1961131e3118f58881b32f4332843d0312022423083bd063e1034311831f081a1c9461a8435098e051c72c8f590dfa0dd2263c28d0e4a1174319896100d2006c4ca835f01fe22cc0a582ed0ff22182206c28d0e4a117461a8435081a22a43908cfc877b19941818d12870f355c1f48d5c855b16e46b84189946e19940c48345055a0c1c012843d255248848f887d7017a1bf46898cd919fa341422f86330f6620244c886ff09ea0e3a0c4ca37055a199421e821311a647c40c487db0fae11dc1c391fe83130ef433282ad11a60624313843d0916120c20e88a10bb2226c72c86eb0bce497c8c5909721d20a8465843bd99621f7c18f82ad0cca488431388150a220ef4263871f1a2633f472c8686898f0a2437085e7098e02142a285191cb2497c82d45558036265445982ed05ce1acc8664487846631c21dec665055a2ecc157843d07ee0d8c23084870bb20c0c183862723e220543ef85df0eea47348e587a305121b8433887c7010a05aa156c665055a488451b42ad996219942aa843d25520ab420143779c1637043198e3c862b230c90a883b0bea16c2156cbb3055a0abe1198c34855b19942aa8345004a2ecc156871f1a26332c332843d068a4aa446981692522043c18a831702b6057c1e582af19fa34145368d0a855f18ec4b342ad8cca47c405e8213087a4aa41f18345004a043c1de828b1a2633f466584310e061fbc460845f132222ac1618573055a0abc1bb8d050c2e17442d885f30e1d15563a28bb30cca1dec33f91f101ae15543b1477b976608cc3a28c350ef632f43c5c7251a251dee3a291f1017a344c4608991197a332c4558431239e1c0c67e47639a4e346c6a48d2b0cc61ecc4c988cb07cd1d1674c86648e630c645c980d08e4310d46fd46658cca339a14cc26f0411031606280d708520a6415d91a68113084c46991f10fbe24cc44c81470e42131437089eb011247349474721a3e224cc0a386798bba083a206c7ef236622c446b840d100d00a633c80288e1f26444c986ff108e37e428b4555a3e215542ef4705890202c2380c10d0d05099627d82648deb1b3449485ba8cef17243f5426590ce18ec920930d0536131433b40658c7a188c27d9421261a219c55384c50d0614b412880650e8a15b41328e748ccb1994371c46f01a11b6e49c83828cef1a0c7ac4665847a1124237812f0631196638b89fe80af1124313922700ad163e2cc925310790c7618e83ce8af31ec42bc86b4889f102ca2843cf829a0c641e780d10692189c224822723e2226404e91a2879f32f411b814d06320f3c227814d0b1e30d22d2c10909e5163e6c58cca889f32c461a86270892089c8f888990b1e0fbc227880b11ca46cc68986330b49163e190842b07de196468943cf8b1e0342130c49b1042098498887c1079d18e638787a68a270fe42894319863233f22fbc10d006117561a0829123b20b34179814886330c642ea814c8813238c20485f68bab18e42ea46598782342a31cc8f901a117de22989ae8bb31fc442d45d5900620d424a80d08b9f0d841f288e286330c6467345bb8866249a2dcc43306fa1e844ab45ab86fa21043664589813a00c2289c36311290c6618e8318897708dc64f43ad821a25a218ec23711f2) (ReplayFast.packedGroup 6 0x6c45d5411f91a605a48f886270486116c31489d716d62bb43928e470f62184433081f3100a264c282849f23fa047c8d785990576177c572414986a220bc18385e10789033e36a94508117022c4698169120e162c19b864107ce18a422d8245180631845fc8bfb1c8e07cc33089970a0a1bda041c083047208fc232858b0c8220941a988cd0bc20cdc0e3838520bd020e122823f0c82241c04583e718c22fe4041858b0c8217842e3858b104209840e38be90362417a041cbfb0882084c3148c010aa648c449f894123e2234c49582c302d216648e98be90f3a2aac15d877480b70fdc1b1821311f2189c42a91f111a622848e5805b010502862c581c7086e1904726882f0c4e269c2f083370ffa48bc82f9191228a1e8c2c9866f22ca1b2405180a1231a3e944268bea80b719c4a2840138976004c02d80cf01da1d3a06bc23f04722e62067c24316360d4441786ab1c59016e00984bb05b608fc11c82431636016c067822f1865033e47c8b9880b708fc11c82431636016c6c58c3280b7116c5cc9221182230645e2851104b2306a009c4bb05b6016c2818013019e03b42818e250025033e0c6850300260ff421b8149047206340c3850300260ff406b8c37047218b42a981eb188a033c61f41eb8472116c12c8c38831b090c11c845b0a06004c01681871b162c1c57c82591611061e281818d002505260d6834b030e052424141878a8a00b20a4c41d083e05240f5818705a5016e25d82db0a4e016c7268d8b0a6308e4617405b847218b40c6805b1b1632446498961132e20fc64688f12461016e02d8530831b0ff418140e18ba634ca06bc947031a313406b80e10d16277404e82088a4f12ec2938b308a8b0d2c245405b886e0ff402d4531a472305a032c09f0b11016e27d89470c46019408681090d0600c42798529013e016c1048211073e10942cf45279c5e0fb228cc23f17f9104e312841301d2282a272c0f5120e48e452244df8e4a0dd225dcc09048a12ec11f823917fa362c63c44d9821a169225dc2df15a11276392848e890f04242a142658c2a184464b40658c76188c032826488b318ec95f42df9b1603d41f642db85be0f3c1228239048635346238b351aa60b6c6aa84591ab212cc1a88d5b003a391c6a5847d932647f42cc4459879e09146a68243166a08e462392211aa2154c16d8d551aa618b4918893f0a2246cc22c42db879e09146a68243166a08e462392211aa20b7c61e8d5308fa12cc1a88d5b003a17346a582db06dd11f61e782451a9a090c59a8239188e48846a88d590aa60b7c6a9843b0c5a1904918893f144a23e48d98d5b0736352c1fd8089217911667238d5a887f063410983fd086e11841b1801d057a47b21e7c2df0472362c61242b987f20d8c2218213031a068c555839f11a202d415c42df85be08fc5e642df879e10fc11f82df04722e2a16fca3f06a2190491084b3060e0b7c1f68bdd179e2f5c48a85e1038e1f2c0d8905c887f0f3c51f823f17b618b411c8b8b2442144416f83ed187a2f4c5ee8bd70aa610365048e46879f09141e743e781ea228a1e7c23f17a10f163e59190877b08fc5f343b98f62267212cc32504b10eb63da8b5c81631e7471f4005800a1c6c1a580b11ca5096631587250e064a6a095c0eb0e2a04ac12c4397911a1d9a1c3c7b704ee0de40ac437da46a0b5a1bbc36108aa1a5c915431d9c6e210c3f44319813e08042d94315836a2542187d0710bee052a154c2af05510c3620b906a859f006400a81cc855f0abc27287fa855f137c27584ed1ef50ab67ca8aff09b23e12154ce311f25071604281c48503056c95941eb81c611f2054c3db07ad00be01788f9055e02a20c4c10f0cfa0c5a054c02f01521c4c0c4802f01520d3c223814d03d620bc076873b091108362ee820c83d70c7467340c58c7627742de40b1872e1eb2054c02f025e00bc398834b029a02a424583fd016102a6398814d018a02a41fe802f0696478420e88fb088e06b40a488ff087e061c3858cd904f20de40f54187928e061c04e830e83d734142cc8d0a830f03644a389dd05020eb41874149888e1fc42bb83a107460b2c0c3829300620274086814881a345ac8a6826922f902a601784470e6205340d6834b01520a44231810f1d761cd403c8150815302a405e8d110e6200bc223814d035a23e406280d112c226444408c3519960df468240d198a635746ab838706c20ab2054c02f088e0aa4398814d01a200bc1a588ff04f6111c1698153088e027c04e848d03f602a440085fb1239034637e8d11029a1cc4062802f11f2111c0d680d118a635741c38d571ad60d8436f81eb1ae103463928961132a212467e849d19e5031606280d1005e0c341a783151bda20bc73f8a29059d0c5634a802e861b0c64017834b004a344a154c10f0ba907ae2dd884b136d06b61a590bc831303ac26340d1805e0344097c0eb0e36131a068c46f06390316311802f01d61c6c7ac402f805e110c068812f018a21443d187a50f3a1c441548e4d114606b40f58c7b0312377a0f5c237005e110c068812f18690626319845f0c3206246f2894710d60f143708682831317142b490f70cc2264427b82c30ed6149a076c82f03d5034606280d1005e0d4441786ab03d60abc0a640d199ce03b40e783ce819b02948ff402f996200bc062818901a2))) (q (ReplayFast.packedGroup 6 0x14c411c8c370e06154c1cb410b8c5a0ddc21e80890026042c91088d323e205a444c80bd02d605ec124825907ee341a12cc613086218b438185530ade20e432489971282230437f82c30e3e145c27b85f30f7232ec087831a8493488467f922119f2371c3d080cf13a2488465c824919a905ee4a28d01143e05ec70b83cf1bf905ee32489410dfe1c0c28a8d09094233da0b5d2210c5a05ac22f817b1b42366c1e78d9082f705ec309855304b20dbc16d8345217a32fa0bdd2211b2a362430885590a7e0dbc16d82491af105ae6d18d9d079e364a085c10b047230da085c505074208e4618823906ee10f4308810b07f64aa40678c2482171e844e882391851033e315853f071d0226067850306ee045c009843d01120d44463882f26f642f473f83110f960f8c08588d3134e36341588205040207dc3ce840b228a42648c88fa520be0a0c023809b1031042e009810b047205ac64a8c9d13a631ba0b5c16b0f420c7463985791891042e11c84ba81130ddc21e80cf002619040bd851111a647c43168169017a042c28c852f1c1e386c3d089d101123722297c37711a605a4288843d0c2619042938e171c8e264c4658e3701123712293cea5123e46cc7238d148a33184c38185530c9220e44a089970dfe0b0c28b85f30a321ee468145199d4a391c684410b8c2614646d28da1021636aa28cc7030aa620e44cb8cc91c8e333a0bdc377019e004c11c84e5186608e461b82390c5a184c2a98649127e46cc3788e471c6e0e8418183fb1851033e1bb817b11a605a4288843b2442190406785191bfe381c3d089d1011236fa28cd22119f248843088ea5123e46cc7238d0084930d1400e40cf80260ddc288843b244219040678089803a0fec1a2808882f70ddc009843d02f639341a8937b217a033c11c8c6b191a0c7464740cf9af236546cb80cf1b3905ee11c850506ee10f412483fb06064aa46188117187230cc22f87a10c2218b42b48e470f6238fc4c88993132a265c0bd82c323fa22cc41f858119de1654918822d035e246c0118c24849314646368c9507d20d8412488e3189e160c64c45198a32149c18e8c328a4f26cc63545198f42146464e89d118dd14663d0831d19b631cc10f8c688a0b004c272c239184d12ee6328c5d18be033c62b449d8b9a104a226c24316bd0dde1bb824515a2234c8f88169017a11341c74377848a0ddc670431d8f420fa418e444d879e338a209c24316c110460098d25079e34821fbc38f079f184c2a684a10b960f144a086490be217bc2db43c58dfe0b0c71143bb9132234a1cdc24116f50e1e2268e4a86ef25bc568835392da104a19bc45f08b6359a176d177226e143c7e742498362092214dd1df0536243216fc1b50061066e0cd82150df10996198849c849311541b0862907d2171c3da8377077617d4408420d88ba2d020acc2c31d49016e3d0805a81db1ec43da8c7280b70fa43f4401b86c20fa437a401380b618443098013003603b407a823f04862bb2076c05b0026184430a823f172d006e11f8c0e8027016c30791c90026090c35b401380b6183c8e48013048a05644fe4013841a09141b88013079e016c30791c90c8a184430a85eb0bd227f461f8c9901da0a3435a82650f62264c192872523fa2d2400d420d80b6484c30791c9048a27f20c3c2cf003e486407d416b847230c202dc245047e016c0ac816b1b162ea20b5c05b15a205661b88465060620941fe88cd000a190c12440cf83620e1a02dc05b048a08fc31680cf09ca234c6c591f102d22fe460183ed17f6255405e85190217117c3308e4703e6265c28285071071033e568805b847e0dc4320805b000a38b431380cf1cd20b7c40a81c70f960cdc2f0810b17624b8482e822d200d033e598805b9b1608e461883710736484c1e780ed06a6162c1fe8d8b030e110c316820d045e0f1435a8993132a47f4459805b19de16640cf8cdb06c6288c0b580cf0a75016e146845b047218b41928725003608b4176815904ea1ea43db841100b50f166c583a1847230e2106c2390b8e0dc490983cf08b6162c31686410742328464886611c8e26444c98997058647f441f8cef0c92067c19d816904190e8614682390c5a0c9461c86b50e4a264c00d91fd045a33ba1cdc35307fa362c22182390c5a090c5848e47132647f45818b090b1633bc2cc819f15f605ac51183630daa51443e383a114de19ac29743539b160dc40099213182d061e11f823904860dc4320839b000a2b7c5c48e6905be071c3e58bbd178a0d4c2f08186873708e46c58c22841b0ff41064385813a16bc13743538b8e2682070c5cd01c10c1e1b1872f09e6085e10b87c284e712ac903827285772c841cd8b1084c3119c13f87bc845f199c334865883d71ec466e418d8c7613ec50041498f4619f208fc6150c262e52050cca50e6e328c35f8e708117135c8b140838b161f2c97086410bc20cdc8c8405b98da33bc639400580260b6c11f80830116162c320823900b6195c5cf85c70f62052432086570472022c5cb8239173a2e7c7238997107e2654459899323fa18a42cc8cef24622e3c116855308c2008c5ca80051711016e11f80830116162c02d882f119a1f6c230848b0f960d44050405b8b160cdc32085e108b608fc041808b023e488447c805b038e1f2c0c38bf717da2ef412c8bf4830f) (q (ReplayFast.packedGroup 6 0xa4c6ed8def0362040430b8557094208c41e288868163001418e8db48113020c12d8cea810700146734047800a011c4988b83063a495c5ae4047800a2d8c5b3825b063a2d52002c245000900b61948cc6800b08e40024025905e020a009c01d07f60f7422787ce800b090c0ac8025002600b4726882f047e001456d80470107042c1fe8728805b056401280e100271fbc3208083005a1b9472688c7105e004c0238057047e0e541588ae115c62b7c4e2879d0bc22bbc22e8431051a15e484c86b506e62382016c8d302d2189c0418413120e117c3088047005a27bc05889c4804b0564044802515ed03c6087863b050613ec173814e81c3190457e812b1145022607080831662011c8f888d3030a26a41d089a71b164a4410980f104ee118c148833f079a257409a8789040a1e4c3ba91c30af63aec43b808884ef020c023802d138a171c5b8862b04ee265c41f855b0c9109de13b873881e3011c041802d23e2234c0c289a91b16084c078864108c200741fd81b90f9e0ad4205836b0f8e0f7403c867881c3020c483808316ca18ac02391ab005a2d845b88b5f138a17042a98649127e46cc24c8277167203845aa415984860564199800501e2020c7268c7e866705640788b0916ce1b940238b6a82b305641de833282b30ef40788b0907722dac46981690b1603c46c58b5716fa05645a9433381e22c2458d833307290ef609580f1010608fc5cf43b981e2285c199c3a116d5096627d92ee84570ccc1978b3283d32c841998d1482230cfc00e40e1808e0444313829101e219042338259077208ac333811301c207a441a43b98222189c14884450426119c12c923512ba08ac33e827f022612b2188cb9315e903c607883110c820ee409583e700090ee60788311181103c612283b9025603c4188823f17bd0ee60788311048a090c5a343a1a356011a078c311074204ac32080f111450e860788311148903c604182450892189c113816923e20c44483849d0826011c016895901e226ec22681590abe154c5b2439786660cbc596439587da00b402343118c820e54095851106210e562888c16819f033c25643878d960f72085cb6d069a107c08540ed81da21d21b7c3fb0d61033623680cc86c3105c59142e98f621ed46dc41198fde04620d6cb9311f2125208fc3e511a605a417440d7836a2e6a050c71b2495020e5c9800586de00142888025825638b2002c12b07da08fc5d8812b047e2edc0958005004a23e4469823f175a184c0508169002604ac11f83bd0a4e304a012c239047e398408f8b9f01422e52002c36f06a204ac1f6823f0472231c002802517c606b45c6402586de0d44417848b07c60684230844b0256231c01283ed047e020c5eb80d718362fc447c82b111a61fbc1b08bc50f3a05a4218828d2429020e095836f06a206842308025105e08fc041436f825628ca0d6c4b3025606844178461010504ae11c8047070e0d3c095825712c504ae02383870d2a0e3c0238387025630bc61c8245008e0dbc61481ad18550dbe2a686130ba60dba1c5c1b70bed0e1e02388f9186e011c1c388f90716184c2a98395008e06b46148a3106dd0e56023838711f20d2c0128c388717011c09788f9185d0e1e02388f915a10dde2e2867a866f0fe4183431b90060ee2188ce2d146d0b96211838a81c31114070403f8a1200fa16dc42b070d0aee3178cee855f16fc15741e188560782149c451066d047e11f811e8507043422c41ad887206b212cc2150f1d092616d8d56800b0dc400241b781b20a4a0bdc63b13cd042e223879a81c3084c3b640cf88461e5a01fc03b007d02862a9817a811302841c74047808e32bc067804701c20ddc21e8013011220bc73f8351090a009446380470472308c46982b1040a07dc2058901050646444268ca681130224067c04704862c2a044c10b06ee488402388d323e205a405e80891a7a0f3c69b4089808e0384124845f02160ddc8f880bd11a605a40db92210c22011c3d089d11c7e022430880cf071e0f3c68c408991a647c444c818524421254288929108760d14954801d03ee08140448d288493042c1bb91f1017a234c0b485112442011c69f83cf1a7106de08583772442011c0098d2311a647c40b480bd0821042e11c8c23008f090c023810b163105ee31685c7081905b6280839482d720944ec410b8486042a0acc6110c52056450a410b82160e3a062c4c50189042e1bb816d008e004c46991f102d202f41e7810b1c9a2c5a085c8d302d247c405e83cf0b9a18440b5810b02f6156458f417b8b9a05ac31686110c9224fc4a191b3108e2c7c3d088d302d247c405e83cf0c221b7c4db87e507c61ea458b88d3030a47c4077817b1642033c586417b94360aea085cb5116961564085416b8c8228942ee816a821718b4324893f2366234c0c291f101de2d4c08580cf04f20dbc58d82db0f522d140db827f142105b60238c1682d720944d989fa8217391c5a940fd859e0822023ca31008d022607e863b098a16d2023c08906ee045c009843d021639341a888c7105e4dec85e8e7f062205ac46989a71b1a0ac4102820103ee1e74480905f0d1220648a290991f4a4644023809a82d71394218862d047205ac1468c391c7a30a20b5cc551892274c627410b86ee0224316810b0a2218f4012852105ca05b418f860f0e3e) (ReplayFast.packedGroup 6 0x33c066835f12b9033e1208b18819b114431883ef08561e841bb8383117e239c0f48472805b338c06680b10f4217148f8808311a6061494884490026119c310858b06ba033c077802d0e5e286c06f8423033a04d2016c6310059037e233872f1436108c1b589a50269033e04188d3030a112400984670c42162c1098295050a48d405b82d71cd5033605880830026093c67187a10b8a09fc2338291019a044c18940cd8c62162c1098467088a0a4491a87cf08161f1c50d802d87c600b467540b19296020e0028ccb01060014682831d0d31023606688d28107262c469818507f610ec13580130b16084c04189090e5e286c1b589a50226033a041c98b07f60c0c469816901c2117c0028d050ace33f202fc005196100b63d8845f24b1008e12080828027004c5e0802d0046017c17b8d5b1aa60fd459a88311ca2495c4808d4b0f62163c07f808880bf00b40098bc1004635341208b348047017c01140898caa080c094405f80262f04418865b1be20222011c023002600b405882411782361c318810100be347c191828d116a213c6c2405fa3e202f45e0824f0e46017c0468d848163004c5e0802d168e2d4c318845b169a391c4c88993058647f415d80b1164a0a34190822d116a213c5a840b18b8a234c0b491ab0e462d2c5a8856b0c2e0cec19481f30a0e1f8a011c94b002700b40098d8b0491004e00280b108b6004c0118e1516f2370c87b81010331008e00980b100460014080858f19b1008e0028b5b170611f48054013816200b406f8013087e144a009c00501be10ec135801d063e116c2c58b4f1b52367c3d890f70c6204044178993132a369c8fe88b30e4a467c01182ef033e349c13a801281bf047c0ac40b1800a341401680df1b1600145a780b11af5037e06f802d021600741b7882106ad042e0ac8513021505660028d8b1b0504fe0028cca81bf24c401680df023e00145b180b11b69037e01680df023f362c085c00504822d3a06fc0051b0646ac15c40cda3e2112431382130f9102d63d883ac808f001466c402d816a001406f802d008e2cfc43f80cc81bf037c45a802c81bf011c1208005005a011c31880df170600141bb8b7881bf256424d8821000a0ac46c686a30f3a2cbc224862706e2084c8f8811f0f4e472c5ad8469022902d61208046805b011c0168241016a252c066c0cd0c5e0ddc59e40cd84822d0a05ac00504822cfa016c047016a0904066802d0c620ddc1cd40cd91a61124164846f0426042c06f82b11b1a252c06640df9046037a085c44912fe037e5c28b7d07de07843d085c511d2211c3f686df16dd02d6023824101ed011e02380b501be042c32d8133800a32f2085c65b11a6061421d882f04d6162c8f88e4d0dca227c0e6882f1c9a1b94313843b097e09ac07b8101000a200c2c5870b0f963f6c0d88cd881ef001458e40df816a011c06f810b0c4a2ffc0c291fb1006162c10980f6821702d406f8047000a32f43128bff02d247ec05e91ab0c5e042c080813308ba1ec42e287a11682391c4cf899113260b0c42385870fca04ae267838e821700143178b7917022cbc1938431064a17143d0899100d222942bc40df816a037c1b888310111037e023800511a605a40c280df021635bc5368d708217234c0b48101021600143178133025638241328d3a8267001470982651a85042e00291f1017a26a402f810b011a3822085c45d11a605a42b38105800a341206fc00516f22cfc0958b72816b011c317858b016a037c4e780050b16011c31780b501be46ac3f78b631ac634b422f844923e221441918ddf017a391c3ce85c50af2264445582a681bf46ac4b686251006084c06f8829130a03da06fc00502662d8c6b18d2d12ca37aa05ac047016a22d400288d302d2375c5368dde816b011c8f888d302d202f431780b508be037c082810112c2265c4458231035e042a095c6170419042e05a845f01be0234082cd5f0ace3582046c1010e4a47ac04640df9bb2159c6f0408d8202117c31789610e4a0cac4ca899709220e3c3c688b31092222c12a828f0aba04fc17787690462023499481ab099102d65b08a6d16bd011e02380b501be47ec3128bff030a46ac2c582131c9a03dc0028e1502160d5c00e40dfa35610ec2328e4d02d502d600280470c4a162c1098449016a37b416488d301be06144dc80051bda03de27d86370c1a089408240b5800a252c67340b18202163a044c8d3030a4a4415886270e4e21c434883390915011e02380b1011210ec10991f111a64a4441780f7056209ac05a80a50852119432d80e1800a344a044c0b123e24a4469880f7016a02dc0028089116a37b2044c87f000a02246ef40b18dca001439189591bd9011e1b88047016204ac00280e10d223852095c37111a605a40708691000a2e0c70e8e0b1aea352430b8431051a1c3445689231d49038641284948163011c07080051bbe02c46f140e1808e0d6409991f12522269c42e8d3101ee02d405b80e116ce359c6ed81011ba212847f140e1811202c6411849481131124313858b042618fc058860d08d20df2023c0470112001446986271262385441883390fc102260028ddf1296378a023c047011203844698931021620c44e4410b800a0c746e540e1800a24c492b8d1281130224469816923e202f431880b1071e170c4a58db91ace))))) (q (q (q (ReplayFast.packedGroup 6 0x27c04e85af03f6081c2fd86010c9e00ba0f0c5db0315069611a8c36831731f406f8c9a82d308cc61b81690316069492281e8834b05a40d28621033106968ce819882d3062c11d8b1f047a08cc67f81a518fa07846f384410c4202c41648de1102a05a405e8617104637bc2e88dcf094209344c886ff05860f146dd833b0f3a2f94143c6fd117109362cb88c0834b20c40cc418b847a09340cc8831034a37840f08823031637ba126c233186e49140cc41ad847a053206fc0df035a086611b823d173906b60e78237035907ce2e2856910d1037e0e18219047a037a0e1d2e5005d06b6017861f24ba037e2df802f0c6211444a580df199a09fc2218b9d192e32842b487b121ee32244c88993058647f42cc82bb0b2a336c0cf84b707f20d8c31b81ad192204bc98684d9053106b62b48617094207cc2c081690499037e2c5837101be002c5ce40df87de00bc4a5863116fe4a445c991f111a605344d38899030a080c10281ad050e037c1bb828f1bf9037e1f7842b0b16351470b83c103860c7c1908cdb01be35ca147c3710f42128488591051ed2102c39684ef220d0a1e70183771c1909fe5e080f5029909de31a85db0ca1099687c89f721e5097605d806484b70c6c1748de88463187c327422ba1fa1d7c8c342158dbe33c20d5c30720c9062e7238379057505ae11d81ae820b04cc1a3825b0456209413b80e1035e05ac02380a51b1604fc082863307d21e84118834282d702941a3822b104a038418f834504ca118c23f82150332084c4698013031606ac2bd81bd04ba1ea41e8827907ae265425688490e3e1aec0b5425d802627140de8a1b07ba00c417f816c842b085412e83d1062909de11d825b84b604ca13ac33723d909961a283470902068212dc34501ed09562b0884483db18748d741cb82e628820d0c22b01ed033607b80a5846a033204cc0a505ba1cca044c8d31c9a10ec313882f0ffa02640448255252247c469881cb080621c423081a103da01aa044c43b0c4e20bc3ff87090ffa1a8c12a8e4d0426004c8f88089138909564178627005e24b45ff8c0708c2081420141bb86560c8c0dd424fa356195a124c69f0d4a1e1a02ec0e300b90916486893723bd090e7be8f9709963e2a11fd17d1faa142c8a6423985461d5c3ac8761232507ee0fd831883530e2c0a54005800a06a2017c005005d0536002814c80db00140364231800a3962115c0051275089e0028bc6844b001468d420d800a38020f4c0051c3107860028dea83bf001460f41bb800a351a0d7c005176506ae0028d0a833b001467e4199800a34420b5c00519e505660028562826b08f463e4129882a225a08fc07b277904560028dcb07d236a2088c903021714d411040b18c420f0a005c0c50dc6252c00580b1021608dc1978cc71871042e11b8c268163252c0858237116a02c4650410b846e22d463140cd800a30d2062c237186502c631783770199002e06780b1018a002c06e823718c9002e062800b046e317a005c10b1006111c3d8812f02220a441a08979021e002c3e5815111221bac04e89370e0e0342088c45321ee26544248237188e316c62c83290e4a153c35c410b846e318a062c0c501ba08dc61c40dd800a252c01740c581ba044406e810b0dbe045408789790682224438f80c4822b1b7c0628725046e3142088c237190903161f788c1132608dc42380c4821708dc64d40dd87de114c3d8862f21ee0ddc4c98847019a19dc1c740cd846e325a062c9b7192902c60588237187502c60588005005e252c06640b18c66031411b80b0819f001445a802e81271c4404985f913821682066c2371889031611b8c3e81630ddc620406b80d60e3a044ce9d10ba02dc2a5406b85520abc03587fb09c64502035c4ef1965018e016872b00262714222806b0522118c088879912b603744ee8063005a01ac1e6820511a501ae00989c500d6176c3ca802c80d700b43728005005a1cac8d5806b011224e4665406b800a00b48d58013138a01ac72c8a251202007418f8b1d1a2233f46898cbd0e4a155c47e406b802627140dd88d323e206144d489e3000a004c4e2802d23e2234c0c289a90dca02c410281bb00d61bac72c91ab01ba02f44d386270e56084c31d84c5018a034430381df0a824bec24987750dfa344467e8d13060a32f2035c013138a0f74035807f13d502c60168013144a2712044c00507223964375917b22960e3c26584e322d20a1c7d540838dbe33a2016c98b0c42004c42989c48027362c0098083011202c4120802d161d02c6660802d805a004c041808987ea06140c584631062394491b88710ca900b60678013010600b414e80b105d2162c3e58013053a033431084490e46234c4e7882d097e0222067c02d0c62042c1bb80ce8217004c041829d04822c82058c013010600b423386210426112439189cf105a0a5408a82b10c723632016c10b005a02c41f78129063a070c08f41298c6209045ae837716b1042e058802d02160fa418e81c31bc5042e6dc8db119b61e8410f8dac819b2d9c5aa83e90385016e02d8c8305b500b601680b10c6203341cd837704822e12066c02d019a02c40858397198e047e1208b7c821700b406684510c620fbc21580b10f4217141bb822b08e623a442387ed0dbe33da066c0b10026119c041862104261114148822702d2) (ReplayFast.packedGroup 6 0x111c10e88b916fe017492e8151040601e40e4819710b20e641ce91ad083e0a441ed417b832a0adc0178853043a0a3431b8b7f00ba04341c5800902821bec0af8867077e05ec27f819700561b1c3404195805e06dc5bf805d056e00bc4298151032e06542a4421f8dd600aa10ec02f017a0b2c15e821d043d0956017821f90f6161210ec05d0dfa00d4146802f10f606dc0978b7f0e460adc2238853059221bc4a582dd071e1fc40188aad001608746c08d7f1afa361c723853909e908761c7821d18ee31e412a8c7e843b0e3c21982d51bba378c6e98e47043e153c30d8991000622041c0821c85ab16ac0bc87a11baa153c81642bd859602f4017887b036e2dfc39182b700ba111c16a82bd10a6497443781e10fe20b740188aad001633346f385ab1bc10b7604e92c6857b04bc017872310f62dfc15e428f871e0a3c9df811c85b721bc01742d580ba1bf401a82d085930174164925c85a30a34017887b025e2dfc39182b700ba497409a814d0593080c0a886eb07162b3401542bd826a0532146c12f051a1c64168428d888e00bc09792dd117101a6017806884a70adc30f80688487078c12140b5816a2c6a060c0c1155109267b18f6509963d82045c08b071d05ae1249390827f07ec7de85091f7d01a607b806902d50386195823b0202089c0ef828d0c66213a034c2d501ed017e8fc802c808f01a4023805f01120af2034c23b014a362c0d74047827e01a41f4804680d304fc1b98069105e0662034c069104a0382034c13f086218cc0348105014a11841f18b68822713ec31b87490452103c2a3811304a50ac617a8976854f21ec0174093905a024c985428f851e0a9c81084ef20450a9e27484e320550466287850d204103363b09196819711ac8c14089811200bc0664089805e362c0314025886e1f12002c199054e0b14002814d1c9a4b62002c2c503320b24002802503320b14164800505aa045c03185ec800b001416a82b1014a20bc044848a800b0b5408b831f027e017c0028047033a10c406582b1105e04141468455014a004c3138d8d138a148437e811901c10b566c580a485930b1408b81991c9a00b40cc82c51c9a17b2162c02f01ed0a9e0178295847603da149d09b0209022e149829501160a9c7c3422b800208ac3a9875121c90b060ec8f46857f19ac4d542bd827e0fc40d742bb805e118c1a286ac857343b43a890ee856f187c01742b58ede029a159c61d09f639aa158c117005a17b20bed2bb034e05f2157c2af056245f4265914c85631354267913c855f457c89884e122d50ab696d9314819303240658c228553448488d850d1f810a9e14a84d51f410a56149808b09d6134c7c4408b89de13b40454293855a2bfc27884db22b103061f989f080570e3c06084dd0d7a00aa081c1031cf1017602e802e851f3cf47a084e11e8907ae44787b503d50a1e0a284b512f6075a118c38f0a9e04d6119813483f7442488e850b1f8507ce1108a6481bb08f406e41a9847a338206ec23318e901765bf805d06961bba06ccdff1b7a1edc70240a181be383a02ec02f280a037401782310c3e0d3c37585db16fe02841a5838f050e06a46b4879d025e129402e828f0dbe07ec06c81f307120e342d7808504110a3e36f80c083e706a41c7828703e60d041a5846d069e1bac05081cf022e129414782b5000e19747768f0b007e38e2147c38f050e00bc30f81a91ad21e7411885db16fe0d3c1a586df03f506a61c78287005e028438d82c70582069c02e81a90fe221ba0d4c447074e0d940d441fb8dd612940fd8257855e0a9a0fdc54f05d907ce1c782310dbe00bc223897f04ae114414383f906c607ec1a786eb0bb62dfc05080c1046e12dc6188c39186618cc0f94257888e00bc4bf82310bb60d041a5831f19d632d412b8ce4850f00bc11885db16fe0d2c0058ce319d6339412a8cc084af1c9410f83750f3a0a1a12ac7a1043d08c60178b7f069e0d2c0f4c1e919d107ee27c8e2a83d308dc0f04161a26e45243a8914681a31c9412a40c189ba030427184cb1f1103067bd84d722550286017861f10a6095c060800b01410306017861f03f6214c4a58257013e03440b0820303fa03020b0c0d1005e111c4a58145028e027c04e8341069608c414e86010c0a283403285af0a92297c0da839f08da0af2068c02f028a051c10381e9053a2832050c09f088e09341a7802f0dd6187c429894b028a051c04e834b071e02840fe8161052a0a744008a0d0816020c0329451036a096c06840a1813e111c126802f0c3e214c05081fa849b405c1c89345103d02861a5838f088e252c0a28147069e0d0418f80a1049a1e7445c86fd051e374c3d08d7c851f0a4c6748ceb196a153c268424d8dd60aa43f88cdf054e09342a78ce8849b020c8bd40c1869e1bac2238145028e0d2c15983c905aa030415f8d690f3a0aa41c782af046e093414742af99fe08dc647821f19250aa6375838f054e020c14742a799fe376c10f8dd4854717f47ee429d8bfa263a14ac93711b1058616282b7028a051c1a0834b052a17f42ff8160852b0b1415b802f028a051c1a0834b0c9e180c3028161941a01940da81611c410a3e64382ed0a1a14247e4424d8dbe062a0fdc02f0caa07f41018145028e187c22386530ffe1ff430086030e320adc05d806502ce297c1b687a683d3)) (q (ReplayFast.packedGroup 6 0x3e341348f9a83af111c3f888de82f7272c89e40e781ce075c0bd4211817208420ddc19903760cc411242198f6a1ec46e641ef849630da0eec1ef20e6077410c8f5483bb07bc83981dd20de095400141dd800607bc8398125048a41b40ee90748433034c001421192060f720f7c1ef20ea08447aa811b000508460f790750006064c4f0906d20de4d1c05c90790fa241ea0f7c2111eaa07bc837800304d225f48364211800607bc096906e841b46fc13e41ef83de3a8c106807b0422057c326907c842308344c1807b0bb62c54055420d8d92000c0f781dd00f641b4108932f0dd24fd483c869b202a41dc2bf8509041908460f789830b363a8c311825883df000c7aa80c7280641b20ebc46f03ae00b40d641d784822c020d5c6cf0a7a4ef400fc01f029506760eb931481930d44064887b01ed05be1da907f02de231207cc23b03bd0326726834d0356067406480a510660d4407c827b1fa106ae21d874d0cb608ec0a68005105e09aa0bfc62102fd067645a819c82ff004c43289c482d3041c1a48cff005e01740b48219088618741b183f903560cdc12182e3076a14a429587f1054505a60178107069233fc1a2805d18fa05a41198c0082d3119c0f78def08be110c30e836307f20cdc12188531bc20b8c1da8de70c3214a427b8210820f0d8c233834900ba140c083844302d205341fc833704860a6413783b5037a227410f4107848e041c1a2805d1951041e23381ef068a33ac0178637021e097c4b891b3020e182c43e8546820f043c221825f12e622ac4b891b30e06140c1b1834506920c7c083828b05f20a2415582791c8e1ea463c817f056216a40a682750dd60bd2155c4351b1d097e18f85a2848f119c1a2834900ba0c7c0f7844305ee091c61c831f00ba0d241a282470e06097c32389712366448c619425f863e0d14381864712e246cc13c87a902fe1bba123c7030a060d8c123814d07f20cdc121829904be06f415582bd05e222ac8f242f780ba0bda17fc6cf1c210bde11b8c2285eb0bc4383917085df31f428182f10e0e31dc4e582ed078e069c8bb42eda26e1f7489c42e98e06087463e42e58bb6002a10ac2151a190b563838b1e836f08d40db40e781ce092c0bd42d3a046086c7e442d198ee090458142cd859a2bdc1208c2a859b08d493f42b98e0e0ae461b42018402081ca0242cb8c6e121a164c61f10a50af6383818b057308dc15ac70719d10abe11a8c2a85370afc7554201805e03dc052820111a50a36273838e8503128c1c7427b8aa20e3a13ac5d7071d09b62ae838e84af17241c7425589a60e3a124c4b9071d0916275838e84870fe413a423f84a622820d5c3f9035508e60fc82808457045c016421da61600ba0f7c1ef00d10576109815c842318bc33041e98c7609b20f3c8270999012e31088ef009622120f2c203040e0e120e4d0c321921d6c863413986aa01741ad412182723ffc0908f94827304e479a41b7960608dc5b04197961208dc5b34195846a31f20bdc23518e9023e047838e82f308e43ab82b90eae1d543ad90f482c300ac29e878482bf1b2409dc10b277904be969823d025308cc57e411d99c630ac0bc8cc080ef01dc15a41198422079c0a641118032008405340e38dce00ba004c02f00ba0024071887b22a2161203cc3bf02162992004c05d001201e40a740a1853619f48ef40838142378203cc02f10de01e43f8800900ba054c4a582b724ba0e2c213828d10f604bc5bf8723088e046412a885303fa081c1c786eb023a02e41df811102ca0f741d1800b0106096c11f8ce0823b00bc4378723056e0954004805d02a61bac1c7925d040e07f4429811900f21fc44a5838b021e0434213828d10f606dc5bf8447023a11b43e582af04b6002c39f84c0823b00bc31b872300ba111c713836917360bcc47a8607059a04ec2a0841f0da212f208cc02f001201740a982b724ba080c12a4079805e002402e815312960adc92e828d10f604bc5bf8723088e22e413d82d3084601e4101839d032d01e65bf838f0f3a01e406e814d10a6095a03cc05d02a609ec5bf925d091a1bac1c781290716043c0868079266a4b141ed83d70f96000412d823701d901e692e807905da04742d681190a1e079410d90d1029a1d740f0411d9f8e3eec7df84a10eba11c46f040798a9e14342848fb91f7a11c4674403f8a1a16b2004c02f056e01e492e805d021a1bec0a08009043a0a34097803f029a047408585e2823b0e3c01782b7088e1ffc43d812f16fe1c8c02e802b023a245ca2081350486078c06e82490a9e1d4c7cc403f80f2050410e828d056e00bc0e7838f24ba017443d8b7f0e46045c375802b0a7a07a436f82390eae0584876803f1ecd01e6004802f088e087445c81b7056e017492e815104aa214c16e806503fa0b941228166801300bc15b887b00122dfc02e925d02a2080c3774009805e0adc223821d11720a340db872300ba04341c581410df6057c1df802b001213cc3df400982f600bc15b8447043a1ffc41188b9051a050402e810d0df60e2c0af83bf00562f8431b860d0a6e002403c812f16fe05340cb839907ba0b4401782b7088e1ffc411887b00ba08ac11e825a80f300bc223821d11720a3431b8b7f0e460adc02e8079021a0e2c0a086fb02be18341df84ff00561b2c1648401032d01e60bd802f056e) (q (ReplayFast.packedGroup 6 0x2c6153828309f600bc30e8635003e0c7c38388670d063d6437e84df1296075a049c9cb05d902163108814806f007c153880f039e0304042813907e60f8c1b182a700ba01ac672802f0c3e110c11f82170f4a0d8c233801f039e0a9c01786ef042602c40c88815278227cc01b8260810b01ac00f81cf054e203c0428ce501261ddc37080bb8dde094c40a4093805e01ac1538ce50c6a007c0e789b10ddd02161f9801e80d700bc2c5801f039e05d4013c01f054e19b2010c23d003f00bc4a5802700d6008401780bb003e187442982a7010a08dc0c540278176007c1a98021005e02ec00f861d10a60a9c01380851bde379c6f08e47132647f42cc8db702d204e2013c2a719d6008401780bb003e187442982a7004e016c6f34027854e30ac723899105860084017801f054e009c0498de0804f0084017801f0d9a024c66640218176007c1a98143005e009c08c864b054e1d3409c802f004e02ec00f861d10a6017427d810f02de151c986874705f21d0c49b8021002a027418780bd029206166718ce5185616ac660414988860d9c20083a682870a9c00f802f0e9a02ec01381190c961874429805d05ca08bc221813909f6043c1b3816f0a8e05241d34119805e37c400f40bb854e2ea40358772810b016c00f406b9726007a02dc4fb005e18dc6f8877d0eee0c2c0a18546804f00bc973801f829a016c05d801f0232070c02e8085028e01ac02a80fb004e06140de8f2a830b070c0c740858232070c042814500d606140c7c00b054e017406b4185837a082c1c84085829608640424119805e261c32a40d7985633046728ca919c20cb4671401f829a016c05d801f05b600bc2ed81ab001607fc0fc81b901ae0a9c08c80d725761b740d386a9029600bc326864b0bb60a9c4a58801043a0afc20b841502720bf41ec401f829a016c05d80d7005e007c16d864b0c9a261c01592bb0dba069c354814b005e176c153894b1002087415f813905fa0c32045c08b04d204b47c1408b9f22031c8994029811645747cd803d2275007e00f802f0bb6240c02e894b11a608141ee86d328a20afc3e388b50051007e01785db1216240c06b82a700ba002c00f93bd0da60f741028119823a0a3a06bc02f054e05140a38201013a07f410180d702720464054841f105a087415186011736097208cc14708460da4838806481af051c06b836910e6019206bc02f0bb605140fe8201039a233c97f40bb80b6053402e836307f2046405d81fd0406110c14c40bb813a051c0a2802f00ba218c14e80bb00ca13cc06b40bb87f20d8c05d881d083e106413781f50fe504660a6805b005e09fc0c283f9005e083c0dc811909e60a7416583f9041e04640c781bd033506160a6805b07f200bc2ed8185180a0d8c15386eb027200ac0e6c4671206227497f419b920600bc02e801f277a18dc0cd86d302120b7c1ee401f8102007a0d9d001045a09d20d5c1f9126623ba0bed177018e3e9a098c19300e23e5a062c7b121ee15d43f2405b829a016c0d581b3018a00bc30f82070bb60a9c02e83ff0262110c0e6817d042a096c10d81850579086e8a68fad0363031c8be40c5840e00bc2ed81ff001603142218215039a00bc02e81310c3e05f413c83e3063e0f040d8823718e506c60d887b520c6413c0388f52842b00bc30f82a7137e0dfc09c41cd805e187c02e87cb0f9a12bc411837f0e3a480a098c9870262480a0d9c05b005e0a9c13f83fe8357501401740fd81fa44720c3c0c701a6450a07ecf73018e4422042c02f050e497202dc02f029a09f402d88b5005e187c92e8203028e47c437582a70272027c02e82bd010a110c43981e4810b00bc4a587cb028e47c4153800b04b630ac7ea821b2065016e067814d04fa016c37580fd0055016e15380cf0272053413e818703660a9c0678139005e09f402e805b0c6e043c922819a80b709f404280cf054e04e4017805d0c96043c0cd894b00b5066e0a581ab1c51016e13e87cb005e033c153831f04fe07ac0cd81cd00b63344671831d1981016e02d8cbf199e26f420441cd8dd6085467d82f122f9016e6638cdd00b634220cdccdb199a33a468685cf1a29061e02e8209021e052c4698186830b20b416d415b8102042429a84f3006206140cd40fd87220f4c07e408b811644bc0968f7e8117031c112408584fa00bc0a6820f0232056c0e68085051219543bf808a85130534107827d0232056c0e680850dd6022a06fc0df1a1909f60a68219859200ba0fdc21912d500fe0fd803f027d078e13e81e303a23d4213ec2c1202509e6217842d184509d68b9915b1c6a4162094d2d3025107de119823d18ed075e1198c7e835f1b740c181528267446c882812b222103de09980f7020a1dd46c681d7052a06ba0ebc463104a01a400e801316d2234c480808d040a07dc0c289e3121103de03480f700c62bc207bc06900c603dc5ec8d8d0eea0a44034810503ad09ae064829282bf02040af425f90f606ba12ac255163e4c0c43d819884ab066431b8199052e09540a68b931739095611b8c00819b1d7c06641df83be300c0a6823704820c445cf424ba4360944942815283bf21ec0ef4247847609045d4822b055d07be63b89cb18e904f6093813d1e6500163a680048027004c4e24161895205820d2c707034906560f7819484873e041348f8e844b) (ReplayFast.packedGroup 6 0x120d5c1ab0009091e172800482ff05fc002423f99860012089c113000908be43d80048097012c00241e783ce0012113d2a700090896159800484470ab4002421ba33a001210cc2770009085e151800483c307840024215852e0012107c99b0009082e414800483f322e400241f7881e00120fac8a7000907c645a800483d31d0400241dd9be200120ebc3f5000907564298004839b495c00241c3929600120dec2fb000906ee91f800483731c9c00241b7860200120d8c905000906a692e8004834307c4002419d8a3600120cdd21d0009066631a8004831b192c002418b8bb600120bac637000905be416800482db209c0024161904600120aec833000905164188004825320ac00241158caa0012087c64f0009041e3268004820b188400241018c3e001207cc61d000903de0048e5e819b09940668a1322fd032e065800481a7034c8c540c981e601ec06440e1800a13ec0ce80e081e70014052921d0192050407b40f1800a18dc30e801f021e03c407940f7926e0cd2070c0050c3a2314296801d202d034697380048193001430e921b0282229a052c0050c3a007c49a88a70282092a050c14d000a18740ce921a80e302840388f9d03263eb2038c071036102868a68f81023644f204cc9e104c63e72048c1290245023600e802a8113091c56e407fa0924144095905680d302440cd8b1680c70e4c002405f88c246c485e405780fe28f2027c01f0f0e05440b08152808f14242868fca800b00141624023a73e007600f804f02dd00160528023003a045c00280c90d1e0682002c6270876007408b848908c24c5400281a0803b045c00e8047106201a4031815c808f045c00e805f0c4e10ec94884bf03720634009401d814220c44178199022e03443f880f7065601a4046805703ba017c07f88250c4e10ec109823b0112234c8f884bf0352004c00e81e925e213ec3c880990f4e01d423b869d008e041a046c831022e023402f40d19062045c02f843b0c4e2004046882f106206ec37e811700be06644128627087647c425f92f109f61494040807500561b6437986c1125e004c07c80d117b10286418817500be20c408b810505b20236469806900c6281a02fc83100d2017c11d81b680bf017c08b8831105e023407b8199104a0382044c32b01f208ec3198725091e089a02fc831105e066408b808d01ee0cac16c877500d22094313843b0426022402f91a70816234c080874b0142026423c84771fce3f843928114814320c4044882f028902364188069104a20bc3138117042606e400980890142062c04640a18e2e09642b680a0811b10ec72f8285011a05b423193068317022408b814588c2062c0a241b98476097a0dbc11700c60534031824e835318ec009825e833b187427d863705060b9a0cdc2f101222c7a0c7c707032a2c7a0b8c9cb01cf039c58b4147a09608b47f9402f805e051c1298852828f00bc2ed92e7031e06f40cd820f02e2220c9268621005a051c21d8df68337063c1fd8191805a0b320c7c02f056e214a017c02f07f6118421e8483005e02240ba418b87f600be017898a82ef1ba4755838682eb007c135414b905a052a0b7c05502a5052e30f88ec828f2f04031414585261eb20a1c081005504f600f868c826b443c23890d6807b03244794027804e00f208cc4070289041e8608f5f04c6431a01fc61d0751000603d801f028214f4295878102f233fc0838119227209148a180b90002029c10087d9007d04660a0852b19fe272c6834107a28e088c8bb40fd803e054a058c0b101fa459c134917681fb064c095915a8163451c89689e122710246136827b19fd023e4e3805c810b08d462540398072024445b403d807a44e2035c5330bc501760db82d080b7023c09e8f64807b456c01e8f96806f41640ec8f96804f009c134812d1ef9009e89680c71f15008646991f1003e0b7444c401f80d6007c153802119c9007e00f802f0c6a26b4013401f806e2e4c02d80b1003e0a9c09a405b80b600de01b80b1003e073c15380fd023233fc0ba805d0286179420281070271017602e816f02321f740a5802b028e00bc15380b1003e021409a417591aa00ba08cc16f01fa00bc00f81cf054e1df408c416f81fa05bc0134147828e03f20b7c01f039e0a9c3eb8406829700bc40d802682933d144f08f3e828f007c0e782a7080d03f600f80fd078e060c60283d32576069c36e86a9028e0aa40a58f6d03aa098c0a4414b82363cc42868f72828f007c67c8cc502ee1e8480e4145828a05bc06381931ee105168828f6d00e2446a07ec0b1005e18d400f82a701fa44140a581451396050c0fb4145803e0a9c0a340fd803e0a9c07e8145028f050c06e4145828e051400f82a7005e00fc0b4877d0ee206720b4d1f1026903f60b480fd054e007c11e8ce881fb007c0e782a7005e1bbc31086530efe1df407e850902df3da408d910682d3007c15381a882973db488281d9007a41140a4c5a92221021626280848287007c0e7802f028e044402540b1804202c208cc40704a64672058c707054e1d3467180b102320bc45c98ce082331bac01b801f039e0a9c88d840701ea2cac67080c1939644da058c0b1003e08cc01786350e9a0a9c02e8c2318ea0ba417740b1805e18d400f82a70c3a13ec14180b110ce1a0c128921d250a052c08782331895)))) (q (q (ReplayFast.packedGroup 6 0x1a4c25780f08247007c37586e90d8a05bc3c140f181e20ecc1d790b081e33a2c85440bf803e004486e8207222a06c42c6406f8316011403482690a12142c0088fcd03fa050482a822d1ff901a60c9849f003e04bc48182dd03da24dc9de878102f219cc3338cff0312048c28489cb217628bc8c940458326031c24f818b003e045c37e803501e2140c07c812501fa0544022812f1206020449b93bd077e3d9c7ae86831f521abc36982e102c61d64038806902b20edc037820d1231011609280fd01e2140c0638269093e073c098802902be3cfc02284ab0afe23dc902815503fe3d2c0ab818106e20e0405f8f5682ab3cfc00f815101fa140c0e782091ed601f413981550d05057e092849f026200a407880c704d208147b5849f00561a6c0ee82530faa0462098c0f10fe20772092c0f1093e03260c580c8821b007c4c189370f0903c60468193018e127c0c580f11f5e04bc04540f1811a062c00f80f1021a047c24b80f6821b064c134916c81e302340c5812f2386088a070c0e104d2031c7b540e19ed204b488140d382de1baa066c0cd04d2031c7b140cd9ec204b4867403780221d6c3af801f02f23d9c09693b921b5001e003801f11b605e40a8853d0056007c46d8179000e1d3401b818b01fa05440d7801d017a148c0749391048e061433a92fb021a03c201bc01f0bc603840d74007814a00dc003801f11b602c40bc807b126e03340838532806f00dc052c18301c20292049c0e10bc500de0de809303161d3400f86eb006d024e0de874d003e178c04e8203049e1bac0058179126e024c069875f01ae09a486d40d3823a40aa01bc407102607243ae875f2235009e61b8d070b563432008c037002207640134037802200dc7c58f9713c23e9a01bc037023604b48b34037a2ee098c8ad4011802200dc098817c802300dc00880d31f2e04947d181071f65034e01b8011051a031c8b98107230900460d48011000e057c0698f51045a3cda069c0070352057c01b80c70b7e1b2425b81b2806f001c01b81e3030e131c0f6805503a64e7c06941d383da13ec07c82210425061e0e981e32272061c01b9147002207540f19139006e451c4648ff5030e0044116904c83ab062c0ea814c83a7242c0f18037098608c471a83d303ca0f1c81881d320c108c61e380d381a645da0f1c0371efa3e9c0ecc69f25761a7c9cd84c6806f00dc7be81d91f4609147cb41d9846216a40ec83d303c607920ecc2310b36001c112403783b208cc01b82319216001c10940378462046c2d480368467046c50191728463280c08d9173000e0794118859b044908c6003821303c9087e0c58213898e089402a93910cd6199c4da82d683cb05340c5890a83b3046c89c41d5a09a07647be418f80f603ca0b4c16913c2064c80f4169a04e09a4811414982923d0209dc9e1226104ae81489e1205d026604c8f8f0236457a08cc243018e04b489840a7803e029c86f410b84c627847a0410389f21a8401540fb9ec63e2c1508f5680a3204c08c404181fa007c0a880b30386002408081af0056020402888d301f60064081818b277a240c53286d3077e01c4212842100820f840f541038bc6040c0854051810202cc004805101f6084c44c810b0bc5048e284819321d9042e080810a821300741c8410382060532046c05b02de042412c808d1222043c07b8e35266a00aa084c08d1222016c0878879021200442d4886d125e01c40e1814501ba178a084c08d00b6043c43c816f1222087a046c14502de016c0878109031607f40d3808d125e087c0d381fd03160044436807103860372046c16f00b60234087410982de016c08781090246023607b82591c6a0232091c10902de016c0878123061211d410f412391a6048a084c0490032012e02586ee81bb004c128405b82de016a06bd0d121a6278486740c184ba40aa051c9e1209501a67a68f4903263d3a02dc1a700d2002402d409383160af202dc05b021e01a412c818d12421c740a287f70d4e028c0498087028e09a472d4093812627840c980aba08e08b47f7409381263fc41169048814f436409590d0814700ac00f8109266247c4053814d02d2037438380a2814f062c04f81e5048e035a051c0031f9e437c14f8c23046632dc101814c812704ac828822d1ff1021e82b806b845a3ffa034c05b021e1bac01580ab0316004c0a282cc80b7016c07b84c30d921b4c4978069028a043c0e185e3005a01ac128917c80d7051402ec02d031d016e087818d020e1bf402d81450fee029c02e4063a1a61d648a4405d80ba048c109885d050a01ac4a4405d80d21bf401681a701ce063c049805c80b71bac0a2800900d2016c01681a701ce063c060805c80b70024034810f020e05340ea8213027601ac03182c7020e1fc405189e900b608c448180870b4e15c44064231862e099c58641d580120514091413b810204ea053c01f006a0754053815083ab043409d40a7803e01ec08f81d5014e042c58240dd84620372130ce8122050976812812b204109663bc86ea84a71de4376412f803e260c4648150824704bc09142518f62065e0cb8241046a31fa0b8c17100b900f6166803d034b069416a41d582020752087c175021d093e1dd91f0821f0404087414b9bc2272c67f40058296001201fc03f000907b60f68004807b00f4002424ba11e) (q (ReplayFast.packedGroup 6 0x40aa00dc01b0bc500de36e852302ea07d403e800c8037008c01081cd0035003602a851f27220034335873c8067405c01f40298292042c08d9024804f02648be8fad025a45aa011c0230016009c014818b263d00c628e81a68053008c00582cf004f0e4480b84c68047002c02a84a90dba27049c8866b094e008ca0a818d0495008e20d824c8043002c4a980fd00aa4e4433584a70dba007c0a8807d001a0892005c021005616a401184b1094e240c43680950016007c2f1803103fe06ac02f815100ae0efc15c810722fd008e010802b0962129c2d4890310da0254038800b003e05d417f8151077e07ac0838816804307f40109333009a217c08880770d8616a40118111266601240254023803a05340eb802502e500860fe93330092066a00ec1690181002e95a8175042a00ac2d489bb096221b470886710cce01c400e865f001603740e2401d805616a40e3801b80260b32005c5a9036a178a002c0050265002600f8151029e01ec4fa4005811609a40c991128003007c0c58005005200c40008023025e002411f800b0d26512400e801b0042237409a402183ce07aa00dc01b0d8a018a00ec023003e443400e847121a900763a6801f022e006c35786c50d8e454c89890ab00e64354170940080370114374400b8052002411f818b000204bc0118031003e033407084710016512408c400b81e2018a004c6eb000300c4014818b003e0074101809f000213e40d79345126a405c942847b074a12bc00580070012333466d8d0d1a0e006c61b400988f608fc0dd811d04b604ac8194001803a02740c580010012007c0c7893700a60432004c029000208fc01880050316007c06b806f001205b409e40098f96096c09d914c800300740fe8203005200140c5801f004e00240a0852b0002035c058875f19fe14347e489e11f8900060c58005005200c400e820303fa009c00481410a56027c04e801f120602e449b800102f233fc286813f008e336c1d88fb68013062c00280290062007410181fd004e027400f814f019200cc49b81750a8e02dc0048021115d00ce00f811701ae02c43af81c30f9607ec7fb914d00da44c2013c01f004e00cc0c780d700de038c15a81468067023407b8217023e089a013c01f0282068c013808d09160af48a740278346007c0c78eb701ae022c0b4860709fa01bc032816714be105c20e82f309060af40349084803b00c40c5801d038600d200ec18b0062013c07e80bd003e13e40d7801d268a405c0748037004e037c666803319d1013e00f8151039e045c027816d0f9600d427c801d202e1e04008853d012e07ac04c909d215e43c401c8fac806b1f2c01a4031819e00c202bc04f031a041c00f815101fa015c01580e50ff2056c104408ba20e2784881406f84c211c44f0910680d30dec66040458d361a740b7824a80631bac014801f006242f423082bb082e01a4022809d03fa02a2034c01f091604a485e818b035e00749c882bf06c207f43fc80fc806300a400f806909f206bc00e9345202e029407e8151006e02f407480db0ff200c41048d4f149e13ca034c029000a062c00f8045040607f410880d700d205040d182bd220e0b4c2388c2a80d3051c4f080aa808b062c00f80fd02a200ac4818081277a1b4c1ee87f9008100a60228029040e1bac02040638f52079c12d4045840e007c01481af008a015e00f81510056013c29e8053811a1e02022c01f005206bc103818b025e034c0454043803e06bc0a8818b0dd600ac040853d277a067407b86d3000e07ec0384029840e03f405e8205031611ec072802907fa010c2928007008a009c6664045803e05740b540438052081c0c589b30eca0fec72686eb006b07ac0384029840e03f407280eb005213e494a81ec8053081c07e820508f603e405e801f02a200140c580290dfa12a401a80430dd600ac040853d077e29940ee81650fe21fdc1d380310e0e018a021c7110053081c07e80e5040a11ec05e81ed273e00dc014803102de013a018c18b0016020c0f08ccd0b56379a014c20701fa03949c889c1273e081423d801f02a203fc0ff818b07f212bc01486090426010c0f581bb03c208dc0184043822e0264831903323323eb4021909c8063020c6db858f1bcd00a600f820702a203f40ff8a5f0e01001624f804503da01bc0c5804500d2064c134849f003e0014058802b21b6081c3af911319fe11c411f8ce0800b01bc0c5804500d2031c134849f003e02fc00280fd019a1d7c67f8031040a3cfc02b849f0206014c52a80ad04e21ba408c802907f21b142bf81e701b1015e1348045031601a40378005018e007c07d8009195900c60378269008a062c03480bf093e007c00280cd0ebe33fc06381171ed608fc2388dd3050200c47ab80fb067900c60378269008a062c03480bf093e007c00280cd0ebe33fc11f80c71ed611c46ea80fd02a202cc7198053006208247a58123140a0ebc02b8f5a824709a4022818b00d201bc002801f02a203f405980bf093e03343af8cff047e031c7b584711baa014c018810302ed03c646e808a8063374c07f807d006206d42c78a04800b007c10381fd0362001481e858d2085001600f82070362080c0c581230cd6199c34e889301e2049410386eb03fa062c00281c3053500161b08004824b35e45028dbd07de1e8488b40f18756) (ReplayFast.packedGroup 5 0x166c06183be800b07440ed80170006044400c801d000a215c4e180f5011a1f5a008c175042a0064001801f02a2004405d80508033042408780030125005e08a80030bc6040410d40158026097a008c0750285003e00085e28007043c000c00103e21bac005400183e21bac000801303e20174001801b0081000e00081f1002601740f88013031600041a982bc8003000c00080188007006c0c58f0b1f2a000c82b8903216600448be800f002e05d400a809b007644da00bc00f01f2062c00d8013000600448be8f0b022e04844dd80dd010201e411489e4801f073c00d80130006079489b800f022e08ac0b8400f8036000c0c581cf03ca44dc043853d22f23e5401d81f1002600448be89032166003c86f8139003e032c0104011a0ae1b4c9de808100d5000e00b91590026062c01289bb04923e5401584f90dba069c95d80031f9e004434282a5004e45f425783ab00c242cc1e5801700564aec0c5802722fa12bc01281a7002213e400186dd1f9e0a947ca9159002626ec12486850756018485983d507a60822013c02b002e16748bd802522b2004c0c589bb0b26415c0ff87d5223500968ac81cf022e007c86f801b1f2a00ac0a9806709f212a40128002802f062c785822503ee005c84681dc802f45640e7801b1f2a00ac03384f90006005c7ca8117003e054c86f84a9004b00e400840178036062c009802d002e26ea00dc1fd000d005e0fa8f0b044a4564015802704a2164c0899057002e00dc1054007800e00660098190800f006400981f1003e043c000809d0316081c37580a501e6016c00383df126e08440bc8161010633fc0fd817a800f0064087818b013a03cc02d81f10026081c37580a5031a080c00080a7000a02c423887f5226e052c0038d8b03de32dc0a08543121a140400d401985b6004c0bf82cc802700640128013004600f410c8013004a06840e680290f9605148cd4029816a08d40764019803208640d0876480330fec10c81e903d600640f886eb040200940098219039e01c401381a503ca3c7c0ba8014804b006410c81f1003e000401283fd07f6080402186eb02a626cc072876503d600d47888027202e087a012c01f01c5004e00c821903e2004c6c581d70876007c9108203217a010a011c1f10dd5008606e89ba8037297c0324019828a045200ac0f9042602bc80b8031003200540f9400d80fe006c00690468037064c1349052801b028c03f400b8016008c00d8199038206fc0198021020a269c00681a28043002c4a9801b0b52008c0e081bf006600a40c5802109f20b3401281ca80670f4c11c8a0f00b215940778032805305240149027025a))) (q (ReplayFast.packedGroup 3 0x6da00ec70700420072002cb8b0026001200fc00b004e004c004801e806311242238c228007000c073402d8006023a015c003032d00a60018090800b0214002402783e20952012c003011100861368004803f00140f88194803b0fac002401b800626ea00cc2350009005e09b800480230904002400f86620012006c1270009002e11d800582ea08540018b13000a000c237802d01a900160d680d100020014001822f16250026001801300590016001823d04822b72001c00302ea08743754003821e003c00c80030142043c0088017020e002c007801900060014004800c800b043c00b8107001e000c00280098012) (q (ReplayFast.packedGroup 2 0x21240fc8031001e168a003c00700262e1a003c707002200a4000802f01a2319c0018457004218cc3d98809132626544cb88471092222c00385a30c8e1bf401881f90f3a00b43f24007802200a4000800d002e0bac0cf8007004600b47d040058022001400e8021002605344d981de80430044014802b0002) (ReplayFast.packedGroup 1 0xb0002002411780248003002c00f8019000a00440038015003600a400080d100061c1c12b8101041e06e463f808d08be391c06289950f3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37388 : (runProg 6 (evenMask 217) (s37388,get4 s37388 0) p37388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h100 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s37388 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 (R Z3209 u125 125) 126),(R Z7147 u104 104),(R u1 Z3 1)⟩,⟨Z605,Z4143,Z605,Z605⟩,⟨(R Z1462 u124 124),Z5008,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2318 109),(R Z5797 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z127 65),Z3452,Z7520,(R u65 Z127 65)⟩,⟨(R Z983 u84 84),Z4498,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1650,(R Z5148 u100 100),Z1650,Z1650⟩,⟨(R u113 Z2519 113),Z6198,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3645,(R Z7687 u64 64),(R u15 Z308 15)⟩,⟨Z1182,Z4759,Z1182,Z1182⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5389 u20 20) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2744,Z6586,Z2744,Z2744⟩⟩,⟨⟨Z483,Z3860,(R Z7808 u104 104),Z483⟩,⟨Z1327,Z4894,Z1327,Z1327⟩,⟨Z2157,Z5602,Z2157,Z2157⟩,⟨(R Z2889 u104 104),Z6846,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u126 Z3292 126),(R Z7249 u104 104),(R u65 Z25 65)⟩,⟨Z715,Z4187,Z715,Z715⟩,⟨(R u93 Z1491 93),Z5053,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z5954,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3501,(R Z7566 u64 64),(R Z188 u84 84)⟩,⟨Z1108,Z4539,Z1108,Z1108⟩,⟨Z1723,Z5189,Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6350,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3708,Z7718,(R u16 Z358 16)⟩,⟨Z1203,(R (R Z4798 u20 20) u84 84),Z1203,Z1203⟩,⟨Z1967,(R Z5433 u100 100),Z1967,Z1967⟩,⟨Z2789,(R Z6670 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u15 Z513 15),Z3979,(R Z7848 u64 64),(R u15 Z513 15)⟩,⟨Z1355,(R (R Z4937 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2220,(R Z5634 u106 106),Z2220,Z2220⟩,⟨(R u60 Z2962 60),Z6863,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,(R Z7342 u64 64),(R u1 Z42 1)⟩,⟨(R u16 (R u15 Z785 15) 16),(R (R Z4310 u20 20) u84 84),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 Z1532 93),Z5096,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z6022,Z2435,Z2435⟩⟩,⟨⟨Z255,Z3566,Z7634,Z255⟩,⟨Z1134,(R Z4655 u106 106),Z1134,Z1134⟩,⟨(R Z1791 u39 39),(R (R Z5341 u20 20) u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2590 49),Z6430,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z380,Z3759,Z7748,Z380⟩,⟨Z1230,Z4822,Z1230,Z1230⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5488 u106 106),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2827 103),(R Z6756 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z558,Z4016,Z558,Z558⟩,⟨Z1390,Z4957,Z1390,Z1390⟩,⟨Z2243,Z5675,Z2243,Z2243⟩,⟨Z3043,Z6986,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3380,Z7383,(R u1 Z89 1)⟩,⟨(R Z904 u20 20),(R Z4394 u106 106),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1580 93),Z5122,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),Z6090,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z284,Z3596,(R Z7662 u104 104),Z284⟩,⟨Z1155,Z4737,Z1155,Z1155⟩,⟨Z1830,(R (R Z5364 u20 20) u84 84),Z1830,Z1830⟩,⟨(R Z2651 u20 20),Z6514,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z446 65),Z3811,(R (R Z7775 u64 64) u104 104),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),(R Z4852 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2053 u39 39),(R Z5535 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2859,Z6819,Z2859,Z2859⟩⟩,⟨⟨Z574,Z4080,Z574,Z574⟩,⟨Z1412,(R Z4981 u100 100),Z1412,Z1412⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5734 u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u60 Z3068 60),Z7107,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3234 u64 64),Z7158,(R u1 Z9 1)⟩,⟨(R Z612 u80 80),Z4148,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5016 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z5807,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z139,Z3463,(R Z7539 u104 104),Z139⟩,⟨Z988,Z4519,Z988,Z988⟩,⟨(R Z1656 u80 80),(R Z5153 u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2524 49),Z6214,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3652,Z7692,(R u103 Z330 103)⟩,⟨Z1187,Z4767,Z1187,Z1187⟩,⟨Z1936,(R (R (R Z5402 u20 20) u84 84) u106 106),Z1936,Z1936⟩,⟨(R u126 Z2762 126),(R Z6602 u104 104),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z491,Z3868,(R (R Z7817 u64 64) u104 104),Z491⟩,⟨Z1337,Z4906,Z1337,Z1337⟩,⟨Z2162,(R Z5608 u100 100),Z2162,Z2162⟩,⟨Z2893,Z6850,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3299,Z7263,(R u65 Z29 65)⟩,⟨(R Z721 u80 80),(R (R Z4258 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5076 u20 20) u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2383 45),Z5974,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3527,Z7579,(R (R Z192 u84 84) u100 100)⟩,⟨Z1117,(R Z4553 u100 100),Z1117,Z1117⟩,⟨Z1736,(R (R Z5316 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z6366,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3715,Z7734,(R u16 Z362 16)⟩,⟨Z1210,(R Z4803 u100 100),Z1210,Z1210⟩,⟨(R Z1972 u104 104),Z5448,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2809,Z6682,Z2809,Z2809⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z3987 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1359,(R (R Z4941 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2224,Z5646,Z2224,Z2224⟩,⟨Z2999,Z6870,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3335,(R Z7354 u104 104),(R u65 Z62 65)⟩,⟨(R u16 Z790 16),Z4322,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5103,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2456 u64 64),Z6038,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z262,Z3574,Z7638,Z262⟩,⟨Z1138,Z4679,Z1138,Z1138⟩,⟨(R Z1815 u100 100),(R (R Z5346 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2604 113),Z6454,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3763,Z7755,(R Z400 u80 80)⟩,⟨Z1237,(R Z4828 u100 100),Z1237,Z1237⟩,⟨(R (R u103 Z2028 103) u104 104),Z5502,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2833 103),Z6769,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z562,Z4031,Z562,Z562⟩,⟨Z1394,Z4962,Z1394,Z1394⟩,⟨(R u60 Z2250 60),Z5694,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3047 u124 124),Z6995,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3386,(R Z7397 u64 64),(R u1 Z99 1)⟩,⟨Z929,Z4422,Z929,Z929⟩,⟨(R u93 Z1592 93),(R Z5128 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z6122,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z288,Z3616,Z7667,Z288⟩,⟨Z1165,(R Z4741 u100 100),Z1165,Z1165⟩,⟨Z1834,(R (R Z5369 u20 20) u84 84),Z1834,Z1834⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z6538 u104 104),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z459,Z3820,Z7784,Z459⟩,⟨(R u93 Z1292 93),(R Z4859 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R (R Z5544 u100 100) u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2865 u64 64),Z6829,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z579,Z4103,Z579,Z579⟩,⟨(R u60 Z1417 60),Z4991,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2297 45),Z5742,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7115,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3243,(R Z7180 u104 104),(R u1 Z15 1)⟩,⟨(R Z617 u80 80),(R Z4163 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1477 29),Z5023,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),(R Z5842 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3488,(R Z7543 u104 104),(R Z162 u20 20)⟩,⟨(R u93 Z1070 93),(R Z4528 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5161,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6254,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3672,(R Z7697 u104 104),(R u103 Z342 103)⟩,⟨Z1194,(R (R Z4787 u20 20) u84 84),Z1194,Z1194⟩,⟨Z1945,(R (R Z5408 u20 20) u84 84),Z1945,Z1945⟩,⟨(R u126 Z2774 126),(R Z6622 u104 104),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z502,Z3882,(R Z7832 u64 64),Z502⟩,⟨Z1345,Z4910,Z1345,Z1345⟩,⟨Z2199,(R Z5613 u100 100),Z2199,Z2199⟩,⟨(R u113 Z2927 113),(R Z6855 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z3306 126),Z7278,(R u65 Z34 65)⟩,⟨(R u15 (R Z750 u13 13) 15),(R (R (R Z4274 u20 20) u84 84) u100 100),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1505 29),(R (R (R Z5081 u20 20) u84 84) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5990,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨(R Z218 u13 13),Z3536,Z7603,(R Z218 u13 13)⟩,⟨Z1121,(R Z4595 u106 106),Z1121,Z1121⟩,⟨(R Z1761 u100 100),(R (R Z5322 u20 20) u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2576 49),Z6386,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z366,Z3722,Z7739,Z366⟩,⟨Z1217,Z4809,Z1217,Z1217⟩,⟨(R Z1976 u104 104),(R Z5464 u100 100),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2813 u39 39),Z6720,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u15 Z531 15),Z3994,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1369,(R (R Z4946 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2232,(R Z5656 u106 106),Z2232,Z2232⟩,⟨(R u60 Z3005 60),Z6876,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,(R Z7362 u104 104),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4342 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5109,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R Z2484 u80 80),Z6058,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z269,Z3581,(R Z7644 u104 104),Z269⟩,⟨Z1144,Z4696,Z1144,Z1144⟩,⟨Z1822,(R (R Z5352 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2614 113),Z6470,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3773,Z7761,(R (R Z404 u80 80) u104 104)⟩,⟨Z1247,Z4834,Z1247,Z1247⟩,⟨Z2043,Z5512,Z2043,Z2043⟩,⟨Z2843,Z6774,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z566 16),Z4047,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1401,Z4968,Z1401,Z1401⟩,⟨(R u60 Z2258 60),(R Z5716 u100 100),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3054 60),(R (R Z7015 u64 64) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3405,(R Z7504 u104 104),(R u1 Z103 1)⟩,⟨(R Z933 u84 84),Z4450,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u16 Z1623 16),Z5133,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2511 113),Z6142,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3632,Z7676,Z293⟩,⟨Z1172,Z4746,Z1172,Z1172⟩,⟨Z1838,(R (R (R Z5376 u20 20) u84 84) u100 100),Z1838,Z1838⟩,⟨Z2705,Z6554,Z2705,Z2705⟩⟩,⟨⟨Z469,Z3826,(R Z7797 u104 104),Z469⟩,⟨Z1307,(R Z4869 u106 106),Z1307,Z1307⟩,⟨(R u109 Z2128 109),(R Z5567 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2870,Z6833,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z584 16),Z4119,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u60 Z1429 60),Z4996,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2303 45),(R Z5757 u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u126 Z3195 126),(R Z7129 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3259 u125 125),(R Z7240 u104 104),(R u65 Z21 65)⟩,⟨Z671,Z4171,Z671,Z671⟩,⟨(R u93 Z1486 93),Z5043,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z5853,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3495,(R Z7551 u64 64),(R Z166 u20 20)⟩,⟨Z1091,Z4534,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6270,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z354,Z3689,Z7703,Z354⟩,⟨Z1198,(R (R (R Z4792 u20 20) u84 84) u106 106),Z1198,Z1198⟩,⟨Z1949,Z5422,Z1949,Z1949⟩,⟨(R u126 Z2778 126),(R Z6651 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z509 u106 106),Z3886,Z7840,(R Z509 u106 106)⟩,⟨Z1349,Z4915,Z1349,Z1349⟩,⟨Z2212,Z5620,Z2212,Z2212⟩,⟨(R u113 Z2939 113),(R Z6859 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3318,(R Z7312 u104 104),(R u1 Z38 1)⟩,⟨(R u16 (R u15 Z781 15) 16),(R (R Z4294 u20 20) u84 84),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1528 93),(R (R Z5087 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),Z6006,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,(R Z7617 u64 64),(R u65 Z232 65)⟩,⟨Z1127,Z4607,Z1127,Z1127⟩,⟨Z1773,(R (R Z5331 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u49 Z2586 49),Z6414,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3737,(R Z7743 u104 104),(R u16 Z371 16)⟩,⟨Z1225,Z4815,Z1225,Z1225⟩,⟨(R u103 Z2020 103),(R Z5472 u100 100),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2819 103),Z6746,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z546,Z4006,Z546,Z546⟩,⟨Z1382,Z4952,Z1382,Z1382⟩,⟨Z2239,Z5662,Z2239,Z2239⟩,⟨Z3037,Z6972,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3370,(R Z7372 u104 104),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4370,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5117 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z6074,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z276,Z3591,(R Z7652 u104 104),Z276⟩,⟨Z1148,Z4719,Z1148,Z1148⟩,⟨Z1826,(R (R Z5358 u20 20) u84 84),Z1826,Z1826⟩,⟨Z2628,(R Z6490 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z429 u13 13),Z3795,(R Z7770 u104 104),(R Z429 u13 13)⟩,⟨Z1251,(R Z4842 u106 106),Z1251,Z1251⟩,⟨Z2047,Z5517,Z2047,Z2047⟩,⟨Z2850,(R Z6798 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4060 u20 20) u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1408,Z4974,Z1408,Z1408⟩,⟨Z2264,Z5721,Z2264,Z2264⟩,⟨(R u60 Z3061 60),(R Z7033 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3418,Z7509,(R u65 Z117 65)⟩,⟨(R Z959 u20 20),Z4466,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1641,Z5142,Z1641,Z1641⟩,⟨(R u113 Z2515 113),Z6170,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z297,Z3639,(R Z7681 u64 64),Z297⟩,⟨Z1178,Z4753,Z1178,Z1178⟩,⟨(R u45 Z1880 45),(R (R (R Z5383 u20 20) u84 84) u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2726 113),(R Z6570 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z478,Z3831,(R Z7804 u104 104),Z478⟩,⟨Z1318,(R Z4884 u106 106),Z1318,Z1318⟩,⟨Z2150,Z5589,Z2150,Z2150⟩,⟨Z2877,Z6841,Z2877,Z2877⟩⟩,⟨⟨Z595,Z4135,Z595,Z595⟩,⟨Z1442,Z5003,Z1442,Z1442⟩,⟨(R u109 Z2313 109),(R (R Z5773 u100 100) u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7137 u104 104),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3211,(R Z7148 u104 104),(R u1 Z4 1)⟩,⟨Z606,Z4144,Z606,Z606⟩,⟨(R (R Z1463 u84 84) u124 124),Z5011,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),(R Z5798 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3454,(R Z7523 u104 104),(R u65 Z128 65)⟩,⟨(R Z984 u84 84),Z4510,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1653 u80 80),(R (R Z5150 u100 100) u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2521 113),(R Z6202 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3647,Z7688,(R u15 Z314 15)⟩,⟨Z1183,(R Z4761 u106 106),Z1183,Z1183⟩,⟨Z1924,(R (R (R Z5397 u20 20) u84 84) u106 106),Z1924,Z1924⟩,⟨Z2750,Z6594,Z2750,Z2750⟩⟩,⟨⟨Z485,Z3861,(R Z7810 u104 104),Z485⟩,⟨Z1330,Z4897,Z1330,Z1330⟩,⟨Z2158,Z5603,Z2158,Z2158⟩,⟨(R Z2890 u104 104),(R Z6847 u64 64),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 Z3293 126),Z7251,(R u65 Z26 65)⟩,⟨(R Z718 u80 80),Z4188,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5073 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5958,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z189 u100 100),Z3503,Z7567,(R Z189 u100 100)⟩,⟨Z1111,Z4550,Z1111,Z1111⟩,⟨Z1727,(R (R Z5313 u20 20) u84 84),Z1727,Z1727⟩,⟨(R u113 Z2553 113),Z6354,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z359,Z3710,Z7725,Z359⟩,⟨Z1204,Z4799,Z1204,Z1204⟩,⟨Z1968,Z5434,Z1968,Z1968⟩,⟨Z2792,(R Z6671 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u15 Z518 15),Z3980,(R Z7851 u64 64),(R u15 Z518 15)⟩,⟨Z1356,(R (R Z4938 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2221,(R Z5637 u106 106),Z2221,Z2221⟩,⟨(R u126 Z2979 126),Z6864,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,Z7344,(R u1 Z43 1)⟩,⟨(R u16 (R u15 Z786 15) 16),(R (R Z4312 u20 20) u84 84),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5097,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u16 Z2444 16),(R Z6026 u64 64),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z256,Z3569,(R Z7635 u104 104),Z256⟩,⟨Z1135,(R Z4659 u106 106),Z1135,Z1135⟩,⟨(R u103 Z1808 103),(R (R (R Z5342 u20 20) u84 84) u100 100),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2591 49),Z6434,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z382,Z3760,Z7749,Z382⟩,⟨Z1231,Z4825,Z1231,Z1231⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5489 u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2829 103),Z6757,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4022 u106 106),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1391,(R Z4959 u106 106),Z1391,Z1391⟩,⟨Z2244,(R Z5688 u106 106),Z2244,Z2244⟩,⟨Z3044,Z6987,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3382,Z7386,(R u1 Z90 1)⟩,⟨(R Z906 u20 20),Z4402,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1581 93),Z5123,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),Z6094,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z285,Z3613,(R Z7663 u104 104),Z285⟩,⟨Z1157,Z4738,Z1157,Z1157⟩,⟨Z1831,(R (R (R Z5366 u20 20) u84 84) u106 106),Z1831,Z1831⟩,⟨(R (R Z2675 u100 100) u124 124),Z6518,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3813,Z7776,(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),Z4854,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2054 u39 39),Z5537,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2861 u64 64),Z6820,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z576 16),Z4087,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1413,Z4985,Z1413,Z1413⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),(R Z5737 u106 106),(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,⟨(R u60 Z3072 60),Z7108,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3235 u64 64),Z7165,(R u1 Z10 1)⟩,⟨(R Z613 u80 80),(R Z4151 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5017 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z5810,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z141,Z3465,(R Z7540 u104 104),Z141⟩,⟨Z1042,Z4520,Z1042,Z1042⟩,⟨(R Z1657 u80 80),(R Z5156 u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2525 49),Z6218,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z332,Z3653,Z7694,Z332⟩,⟨Z1191,(R (R Z4784 u20 20) u84 84),Z1191,Z1191⟩,⟨Z1937,(R (R Z5403 u20 20) u84 84),Z1937,Z1937⟩,⟨(R u126 Z2768 126),(R Z6606 u104 104),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z496,Z3875,Z7818,Z496⟩,⟨Z1342,Z4907,Z1342,Z1342⟩,⟨Z2189,(R (R Z5610 u100 100) u106 106),Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z6851,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3300,(R Z7266 u104 104),(R u65 Z30 65)⟩,⟨Z722,(R (R Z4266 u20 20) u84 84),Z722,Z722⟩,⟨(R u29 Z1501 29),(R (R Z5077 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z5978,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3528,Z7595,(R (R Z193 u84 84) u100 100)⟩,⟨Z1118,(R Z4554 u100 100),Z1118,Z1118⟩,⟨Z1737,(R (R (R Z5317 u20 20) u84 84) u100 100),Z1737,Z1737⟩,⟨(R u113 Z2557 113),(R Z6370 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z363,Z3716,Z7735,Z363⟩,⟨Z1211,Z4804,Z1211,Z1211⟩,⟨(R Z1973 u104 104),Z5449,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2810 u39 39),Z6683,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z3988 u20 20) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1360,(R (R (R Z4942 u20 20) u84 84) u100 100),Z1360,Z1360⟩,⟨Z2225,Z5649,Z2225,Z2225⟩,⟨(R u60 Z3000 60),Z6871,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,Z7356,(R u65 Z63 65)⟩,⟨(R u16 Z791 16),Z4327,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1553,Z5104,Z1553,Z1553⟩,⟨Z2467,Z6046,Z2467,Z2467⟩⟩,⟨⟨Z263,Z3575,Z7639,Z263⟩,⟨Z1140,Z4691,Z1140,Z1140⟩,⟨Z1819,(R (R Z5347 u20 20) u84 84),Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6458,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3765,Z7756,(R (R Z401 u80 80) u104 104)⟩,⟨Z1241,Z4829,Z1241,Z1241⟩,⟨(R u103 Z2029 103),Z5509,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2835,Z6770,Z2835,Z2835⟩⟩,⟨⟨(R Z563 u79 79),Z4034,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1395,Z4965,Z1395,Z1395⟩,⟨Z2253,Z5701,Z2253,Z2253⟩,⟨(R Z3048 u124 124),Z6999,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3388,(R Z7493 u104 104),(R u1 Z100 1)⟩,⟨(R Z930 u84 84),Z4426,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1594 93),Z5129,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),Z6130,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z289,Z3617,Z7671,Z289⟩,⟨Z1167,Z4742,Z1167,Z1167⟩,⟨Z1835,(R (R Z5372 u20 20) u84 84),Z1835,Z1835⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z6542,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z460,Z3821,Z7785,Z460⟩,⟨(R u93 Z1293 93),(R (R Z4861 u100 100) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2089 45),(R Z5546 u100 100),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2866 u64 64),Z6830,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z580,Z4104,Z580,Z580⟩,⟨(R u60 Z1420 60),(R Z4992 u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2298 45),Z5743,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7116,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3245,Z7183,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4167,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5038 u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2331 45),(R Z5843 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z163,Z3489,(R Z7544 u104 104),Z163⟩,⟨(R u93 Z1076 93),Z4530,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5164,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6255,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3674,Z7699,(R u103 Z345 103)⟩,⟨Z1195,(R (R Z4788 u20 20) u84 84),Z1195,Z1195⟩,⟨Z1946,(R (R Z5411 u20 20) u84 84),Z1946,Z1946⟩,⟨(R u126 Z2775 126),(R (R Z6626 u64 64) u104 104),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z506,Z3883,Z7833,Z506⟩,⟨Z1346,(R Z4911 u100 100),Z1346,Z1346⟩,⟨Z2209,(R Z5616 u100 100),Z2209,Z2209⟩,⟨(R u113 Z2928 113),(R Z6856 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z35,Z3310,Z7281,Z35⟩,⟨(R u16 (R u15 Z778 15) 16),(R (R (R Z4276 u20 20) u84 84) u100 100),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 Z1506 29),(R (R Z5082 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5994,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3540,(R Z7606 u104 104),(R u65 Z221 65)⟩,⟨Z1122,(R Z4596 u106 106),Z1122,Z1122⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5323 u20 20) u84 84),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2577 49),(R Z6398 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3725,(R Z7740 u64 64),(R u16 Z367 16)⟩,⟨Z1221,Z4812,Z1221,Z1221⟩,⟨(R u103 Z2015 103),(R (R Z5466 u100 100) u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2815,(R Z6740 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z536,Z3998,Z536,Z536⟩,⟨Z1370,(R (R Z4947 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2235,Z5657,Z2235,Z2235⟩,⟨(R u60 Z3006 60),(R Z6877 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3355,Z7364,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4350,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z5110,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6062,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z270,Z3582,Z7646,Z270⟩,⟨Z1145,Z4706,Z1145,Z1145⟩,⟨Z1823,(R (R (R Z5353 u20 20) u84 84) u100 100),Z1823,Z1823⟩,⟨(R u113 Z2615 113),Z6474,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3774,Z7764,(R (R Z405 u80 80) u104 104)⟩,⟨(R Z1248 u84 84),Z4837,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2044,(R Z5514 u106 106),Z2044,Z2044⟩,⟨Z2844,Z6777,Z2844,Z2844⟩⟩,⟨⟨Z567,Z4051,Z567,Z567⟩,⟨Z1404,Z4970,Z1404,Z1404⟩,⟨(R u60 Z2259 60),(R Z5718 u106 106),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3055 60),Z7022,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3412,Z7505,(R u1 Z104 1)⟩,⟨Z934,Z4451,Z934,Z934⟩,⟨(R Z1628 u64 64),Z5137,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2512 113),Z6146,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z294,Z3633,(R Z7677 u64 64),Z294⟩,⟨Z1173,Z4747,Z1173,Z1173⟩,⟨Z1839,(R (R (R Z5377 u20 20) u84 84) u100 100),Z1839,Z1839⟩,⟨(R u113 Z2708 113),Z6562,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,Z3827,(R Z7798 u104 104),Z471⟩,⟨Z1309,Z4871,Z1309,Z1309⟩,⟨(R Z2133 u106 106),(R Z5568 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2871,Z6834,Z2871,Z2871⟩⟩,⟨⟨Z585,(R (R Z4126 u20 20) u84 84),Z585,Z585⟩,⟨(R u60 Z1432 60),Z4997,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2306 45),(R (R Z5768 u100 100) u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 Z3196 126),Z7131,(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3260 u125 125),Z7241,(R u65 Z22 65)⟩,⟨(R u16 Z682 16),Z4172,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1487 93),Z5046,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z5859,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3496,Z7553,(R Z167 u20 20)⟩,⟨Z1095,Z4535,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5179,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6274,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3690,(R Z7706 u104 104),(R u16 Z355 16)⟩,⟨Z1199,(R (R Z4793 u20 20) u84 84),Z1199,Z1199⟩,⟨Z1950,Z5426,Z1950,Z1950⟩,⟨(R u126 Z2780 126),Z6654,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z510 u106 106),Z3974,(R Z7842 u64 64),(R Z510 u106 106)⟩,⟨Z1350,Z4916,Z1350,Z1350⟩,⟨Z2217,Z5621,Z2217,Z2217⟩,⟨(R Z2942 u125 125),(R Z6860 u104 104),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,Z7330,(R u1 Z39 1)⟩,⟨(R u16 (R u15 Z782 15) 16),(R (R Z4295 u20 20) u84 84),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u93 Z1529 93),Z5089,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6010,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z244,Z3550,Z7618,Z244⟩,⟨Z1131,Z4608,Z1131,Z1131⟩,⟨(R Z1787 u39 39),(R (R (R Z5333 u20 20) u84 84) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6418 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z372,Z3739,(R Z7745 u104 104),Z372⟩,⟨(R Z1226 u20 20),Z4817,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u103 Z2021 103),Z5476,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2821 103),Z6753,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z547,Z4007,Z547,Z547⟩,⟨Z1383,Z4953,Z1383,Z1383⟩,⟨Z2240,(R Z5667 u100 100),Z2240,Z2240⟩,⟨Z3038,(R Z6974 u104 104),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,Z7377,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4374,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5118,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2491 49),Z6078,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z277,Z3593,Z7654,Z277⟩,⟨Z1149,Z4733,Z1149,Z1149⟩,⟨Z1827,(R (R Z5359 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u60 Z2636 60),Z6494,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R Z7771 u104 104),(R u65 Z434 65)⟩,⟨(R Z1252 u84 84),Z4844,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2048,Z5520,Z2048,Z2048⟩,⟨Z2852,Z6809,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z571 16),Z4077,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1409,Z4975,Z1409,Z1409⟩,⟨Z2275,Z5724,Z2275,Z2275⟩,⟨(R u60 Z3062 60),Z7066,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3422,Z7510,(R u65 Z118 65)⟩,⟨(R Z960 u20 20),Z4470,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1643,Z5143,Z1643,Z1643⟩,⟨(R u113 Z2516 113),Z6178,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z298,Z3641,Z7682,Z298⟩,⟨Z1179,Z4756,Z1179,Z1179⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5384 u20 20) u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2731 u125 125),Z6574,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z479,Z3833,(R Z7805 u104 104),Z479⟩,⟨Z1321,(R Z4885 u106 106),Z1321,Z1321⟩,⟨Z2151,Z5593,Z2151,Z2151⟩,⟨Z2879,Z6842,Z2879,Z2879⟩⟩,⟨⟨Z599,Z4138,Z599,Z599⟩,⟨Z1445,(R Z5005 u106 106),Z1445,Z1445⟩,⟨(R u109 Z2314 109),(R Z5782 u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7139,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3232 u64 64),(R Z7150 u104 104),(R u1 Z5 1)⟩,⟨Z607,Z4146,Z607,Z607⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5014 u100 100) u106 106),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),(R Z5801 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3458,Z7525,(R u65 Z129 65)⟩,⟨(R Z985 u84 84),(R Z4515 u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1654,(R Z5151 u100 100),Z1654,Z1654⟩,⟨Z2522,Z6206,Z2522,Z2522⟩⟩,⟨⟨(R Z323 u39 39),Z3649,(R Z7689 u104 104),(R Z323 u39 39)⟩,⟨Z1184,Z4763,Z1184,Z1184⟩,⟨Z1925,(R (R (R Z5398 u20 20) u84 84) u106 106),Z1925,Z1925⟩,⟨Z2753,(R Z6598 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z486,Z3864,(R (R Z7811 u64 64) u104 104),Z486⟩,⟨Z1335,Z4900,Z1335,Z1335⟩,⟨Z2159,Z5604,Z2159,Z2159⟩,⟨(R Z2891 u104 104),(R Z6848 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z3294 126),(R Z7257 u104 104),(R u65 Z27 65)⟩,⟨(R Z719 u80 80),(R (R Z4254 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5074 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),Z5962,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3505,(R Z7570 u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨Z1114,Z4551,Z1114,Z1114⟩,⟨Z1734,(R (R Z5314 u20 20) u84 84),Z1734,Z1734⟩,⟨(R u113 Z2554 113),Z6358,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z360,Z3712,Z7730,Z360⟩,⟨Z1205,Z4800,Z1205,Z1205⟩,⟨Z1969,(R Z5436 u106 106),Z1969,Z1969⟩,⟨Z2796,Z6674,Z2796,Z2796⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z3985 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1357,(R (R Z4939 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2222,Z5639,Z2222,Z2222⟩,⟨(R u126 Z2990 126),(R Z6868 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R Z7345 u104 104),(R u1 Z44 1)⟩,⟨(R u16 (R u15 Z787 15) 16),Z4314,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1534 93),Z5101,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u16 Z2448 16),Z6030,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨Z257,Z3570,Z7636,Z257⟩,⟨Z1136,(R Z4670 u106 106),Z1136,Z1136⟩,⟨(R u103 Z1809 103),(R (R Z5343 u20 20) u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2602 113),Z6450,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z385,Z3761,(R Z7753 u64 64),Z385⟩,⟨Z1235,Z4826,Z1235,Z1235⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5490 u106 106),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2830 103),Z6758,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4023 u106 106),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1392,Z4960,Z1392,Z1392⟩,⟨(R u60 Z2245 60),(R Z5689 u106 106),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3045,Z6992,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3384,Z7390,(R u1 Z91 1)⟩,⟨(R Z907 u20 20),Z4406,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1583 93),Z5126,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),Z6114,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z286,Z3614,(R Z7665 u104 104),Z286⟩,⟨Z1158,Z4739,Z1158,Z1158⟩,⟨Z1832,(R (R Z5367 u20 20) u84 84),Z1832,Z1832⟩,⟨(R (R Z2676 u84 84) u124 124),Z6534,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z3816,(R Z7781 u64 64),(R u65 Z452 65)⟩,⟨(R u93 Z1286 93),Z4855,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2055 u39 39),Z5538,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2862 u64 64),(R Z6821 u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4088,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1414,Z4986,Z1414,Z1414⟩,⟨(R (R Z2293 u100 100) u124 124),Z5738,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7110 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3237,Z7167,(R u1 Z11 1)⟩,⟨(R Z614 u80 80),Z4155,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5020 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5813,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z154,Z3470,(R Z7541 u104 104),Z154⟩,⟨(R u29 Z1044 29),(R Z4526 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1658 u80 80),(R Z5158 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2526 49),Z6238,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3654,Z7695,(R u103 Z333 103)⟩,⟨Z1192,(R (R Z4785 u20 20) u84 84),Z1192,Z1192⟩,⟨Z1940,(R (R Z5404 u20 20) u84 84),Z1940,Z1940⟩,⟨(R u126 Z2769 126),(R Z6610 u104 104),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z497,Z3880,(R Z7822 u64 64),Z497⟩,⟨Z1343,Z4908,Z1343,Z1343⟩,⟨Z2197,(R Z5611 u100 100),Z2197,Z2197⟩,⟨Z2916,Z6853,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3304 126),(R Z7269 u104 104),(R u65 Z31 65)⟩,⟨(R u16 (R u15 Z729 15) 16),(R (R Z4270 u20 20) u84 84),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1502 29),(R (R (R Z5078 u20 20) u84 84) u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5982,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3530,(R Z7597 u104 104),(R u1 Z195 1)⟩,⟨Z1119,(R Z4556 u100 100),Z1119,Z1119⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5318 u20 20) u84 84),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2558 113),Z6378,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3718,Z7736,(R u16 Z364 16)⟩,⟨Z1215,(R Z4806 u106 106),Z1215,Z1215⟩,⟨(R Z1974 u104 104),Z5459,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2811 u39 39),(R Z6686 u64 64),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u15 Z529 15),Z3990,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1362,(R (R Z4943 u20 20) u84 84),Z1362,Z1362⟩,⟨Z2229,(R Z5653 u100 100),Z2229,Z2229⟩,⟨(R u60 Z3003 60),Z6872,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,Z7357,(R u65 Z64 65)⟩,⟨(R u16 Z794 16),Z4334,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1554 29),(R Z5105 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2473,Z6050,Z2473,Z2473⟩⟩,⟨⟨Z267,Z3578,Z7641,Z267⟩,⟨Z1142,Z4694,Z1142,Z1142⟩,⟨Z1820,(R (R Z5348 u20 20) u84 84),Z1820,Z1820⟩,⟨(R u113 Z2612 113),(R Z6462 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z402 u104 104),Z3767,Z7757,(R Z402 u104 104)⟩,⟨Z1242,(R Z4831 u106 106),Z1242,Z1242⟩,⟨Z2041,Z5510,Z2041,Z2041⟩,⟨Z2840,(R Z6771 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z564 u79 79),Z4035,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1396,Z4966,Z1396,Z1396⟩,⟨(R u60 Z2254 60),Z5704,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3049 u124 124),Z7004,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3390,Z7502,(R u1 Z101 1)⟩,⟨(R Z931 u84 84),(R Z4430 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1604 u79 79),(R Z5131 u106 106),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2509 113),Z6131,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3619,Z7673,Z290⟩,⟨Z1170,(R Z4744 u106 106),Z1170,Z1170⟩,⟨Z1836,(R (R (R Z5373 u20 20) u84 84) u100 100),Z1836,Z1836⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z6546,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z463,Z3823,(R Z7786 u64 64),Z463⟩,⟨(R u93 Z1299 93),(R Z4864 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),(R Z5552 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,(R Z6831 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z582 16),Z4105,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u60 Z1423 60),Z4993,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2299 45),Z5746,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7117 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3246,Z7203,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4168,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5041 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),(R Z5846 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3491,(R (R Z7545 u64 64) u104 104),(R Z164 u20 20)⟩,⟨(R u93 Z1082 93),Z4531,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5172 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6258,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z347 u79 79),Z3675,Z7700,(R Z347 u79 79)⟩,⟨Z1196,(R (R (R Z4789 u20 20) u84 84) u100 100),Z1196,Z1196⟩,⟨Z1947,(R (R Z5414 u20 20) u84 84),Z1947,Z1947⟩,⟨Z2776,Z6630,Z2776,Z2776⟩⟩,⟨⟨(R Z507 u106 106),Z3884,Z7835,(R Z507 u106 106)⟩,⟨Z1347,Z4912,Z1347,Z1347⟩,⟨Z2210,(R Z5618 u106 106),Z2210,Z2210⟩,⟨(R u113 Z2933 113),(R Z6857 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3315 u124 124),Z7285,(R u1 Z36 1)⟩,⟨(R u16 (R u15 Z779 15) 16),(R (R Z4279 u20 20) u84 84),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u29 Z1508 29),(R (R Z5083 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),(R Z5998 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3545,(R Z7608 u104 104),(R u65 Z226 65)⟩,⟨Z1124,Z4599,Z1124,Z1124⟩,⟨(R Z1763 u106 106),(R (R Z5329 u20 20) u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2578 49),Z6402,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z369,Z3733,(R Z7741 u104 104),Z369⟩,⟨(R Z1222 u20 20),Z4813,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u103 Z2016 103),(R Z5468 u100 100),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2816 103),Z6742,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z541,Z4002,Z541,Z541⟩,⟨Z1374,(R (R Z4948 u20 20) u84 84),Z1374,Z1374⟩,⟨Z2237,Z5658,Z2237,Z2237⟩,⟨(R u60 Z3009 60),(R Z6951 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,Z7365,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4354,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5114,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6066,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z273,Z3585,Z7650,Z273⟩,⟨Z1146,Z4707,Z1146,Z1146⟩,⟨Z1824,(R (R Z5354 u20 20) u84 84),Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z6482,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z3793,(R Z7768 u64 64),Z406⟩,⟨(R Z1249 u84 84),Z4838,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2045,Z5515,Z2045,Z2045⟩,⟨Z2846,Z6794,Z2846,Z2846⟩⟩,⟨⟨Z568,Z4052,Z568,Z568⟩,⟨Z1406,(R Z4972 u106 106),Z1406,Z1406⟩,⟨(R u60 Z2261 60),Z5719,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3056 60),Z7025,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3413,Z7506,(R u65 Z115 65)⟩,⟨Z936,Z4454,Z936,Z936⟩,⟨Z1637,Z5139,Z1637,Z1637⟩,⟨(R u113 Z2513 113),Z6150,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z295,Z3635,Z7678,Z295⟩,⟨Z1175,Z4750,Z1175,Z1175⟩,⟨Z1844,(R (R (R Z5378 u20 20) u84 84) u100 100),Z1844,Z1844⟩,⟨(R u113 Z2714 113),(R Z6566 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z472,Z3829,(R (R Z7802 u64 64) u104 104),Z472⟩,⟨Z1315,Z4872,Z1315,Z1315⟩,⟨Z2138,Z5580,Z2138,Z2138⟩,⟨Z2873,Z6839,Z2873,Z2873⟩⟩,⟨⟨Z593,(R (R Z4128 u20 20) u84 84),Z593,Z593⟩,⟨(R Z1434 u20 20),Z4998,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2307 45),(R (R Z5769 u100 100) u106 106),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 Z3197 126),Z7132,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3261 u125 125),Z7245,(R u65 Z23 65)⟩,⟨(R Z696 u13 13),Z4174,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1489 93),Z5047,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z5865,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z172,Z3498,Z7555,Z172⟩,⟨Z1096,Z4536,Z1096,Z1096⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5182,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6278,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z356,Z3691,(R Z7707 u104 104),Z356⟩,⟨Z1200,(R (R Z4794 u20 20) u84 84),Z1200,Z1200⟩,⟨Z1956,Z5427,Z1956,Z1956⟩,⟨Z2783,Z6658,Z2783,Z2783⟩⟩,⟨⟨(R Z511 u106 106),Z3975,Z7844,(R Z511 u106 106)⟩,⟨Z1353,Z4917,Z1353,Z1353⟩,⟨Z2218,Z5624,Z2218,Z2218⟩,⟨Z2946,(R Z6861 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3320,Z7334,(R u1 Z40 1)⟩,⟨(R u16 (R u15 Z783 15) 16),(R (R Z4296 u20 20) u84 84),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5093,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2420 109),Z6014,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z247,Z3563,Z7625,Z247⟩,⟨Z1132,Z4619,Z1132,Z1132⟩,⟨(R Z1788 u39 39),(R (R Z5335 u20 20) u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),Z6422,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3756,(R Z7746 u104 104),(R u16 Z373 16)⟩,⟨(R Z1227 u20 20),(R Z4819 u106 106),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u103 Z2022 103),Z5477,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2822,Z6754,Z2822,Z2822⟩⟩,⟨⟨Z548,Z4008,Z548,Z548⟩,⟨Z1388,Z4954,Z1388,Z1388⟩,⟨Z2241,(R Z5673 u106 106),Z2241,Z2241⟩,⟨Z3041,Z6982,Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z87,Z3373,Z7381,Z87⟩,⟨(R u113 (R u65 Z876 65) 113),Z4378,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5120 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2493 49),Z6082,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z281,Z3594,Z7655,Z281⟩,⟨Z1152,(R (R Z4735 u20 20) u84 84),Z1152,Z1152⟩,⟨Z1828,(R (R Z5362 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u60 Z2642 60),Z6498,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,(R Z7773 u104 104),(R u65 Z440 65)⟩,⟨(R Z1253 u84 84),Z4848,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2049,Z5527,Z2049,Z2049⟩,⟨Z2853,Z6812,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z572 16),Z4078,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1410,Z4978,Z1410,Z1410⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R Z5732 u106 106),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u60 Z3066 60),(R Z7087 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3425,(R Z7511 u64 64),(R u65 Z125 65)⟩,⟨Z962,(R Z4486 u106 106),Z962,Z962⟩,⟨Z1645,Z5144,Z1645,Z1645⟩,⟨(R u113 Z2517 113),Z6186,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z299,Z3642,Z7683,Z299⟩,⟨Z1180,Z4757,Z1180,Z1180⟩,⟨(R u109 Z1906 109),(R (R Z5385 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6578,Z2734,Z2734⟩⟩,⟨⟨Z480,Z3854,(R Z7806 u104 104),Z480⟩,⟨Z1322,(R Z4888 u106 106),Z1322,Z1322⟩,⟨Z2152,Z5599,Z2152,Z2152⟩,⟨Z2881,Z6843,Z2881,Z2881⟩⟩,⟨⟨Z600,Z4139,Z600,Z600⟩,⟨Z1451,Z5006,Z1451,Z1451⟩,⟨(R u109 Z2315 109),(R Z5785 u100 100),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u126 (R Z3207 u125 125) 126),Z7140,(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3233 u64 64),Z7156,(R u1 Z8 1)⟩,⟨Z611,Z4147,Z611,Z611⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5015 u100 100),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z5806,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3462,(R Z7531 u104 104),(R u65 Z130 65)⟩,⟨(R Z986 u84 84),(R Z4516 u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1655 u80 80),(R Z5152 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2523 49),Z6210,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z329,Z3651,Z7691,Z329⟩,⟨Z1186,Z4764,Z1186,Z1186⟩,⟨Z1930,(R (R (R Z5399 u20 20) u84 84) u106 106),Z1930,Z1930⟩,⟨Z2757,(R Z6599 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z488,Z3866,(R Z7813 u104 104),Z488⟩,⟨Z1336,(R (R Z4905 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2160,Z5607,Z2160,Z2160⟩,⟨(R Z2892 u104 104),Z6849,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3298,Z7259,(R u65 Z28 65)⟩,⟨(R Z720 u80 80),(R (R Z4256 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5075 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z5966,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3506,Z7576,(R (R Z191 u84 84) u100 100)⟩,⟨Z1116,Z4552,Z1116,Z1116⟩,⟨Z1735,(R (R Z5315 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z6362,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3713,(R Z7733 u104 104),(R u16 Z361 16)⟩,⟨Z1209,Z4802,Z1209,Z1209⟩,⟨(R Z1971 u104 104),Z5438,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2808 u39 39),Z6678,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z522,(R (R Z3986 u20 20) u84 84),Z522,Z522⟩,⟨Z1358,(R (R Z4940 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2223,Z5643,Z2223,Z2223⟩,⟨(R (R Z2996 u106 106) u124 124),Z6869,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3333,Z7353,(R u1 Z45 1)⟩,⟨(R u16 Z789 16),Z4318,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5102,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u16 Z2453 16),Z6034,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z261,Z3572,Z7637,Z261⟩,⟨Z1137,(R Z4671 u106 106),Z1137,Z1137⟩,⟨(R u103 Z1810 103),(R (R (R Z5345 u20 20) u84 84) u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2603 113),Z6451,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z391,Z3762,Z7754,Z391⟩,⟨Z1236,Z4827,Z1236,Z1236⟩,⟨(R (R u103 Z2027 103) u104 104),Z5499,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2832 103),Z6759,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z561 u79 79),Z4030,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1393,Z4961,Z1393,Z1393⟩,⟨(R u60 Z2248 60),Z5693,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3046 u124 124),(R Z6993 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3385,(R Z7394 u64 64),(R u1 Z92 1)⟩,⟨Z926,Z4418,Z926,Z926⟩,⟨(R u93 Z1590 93),Z5127,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6118,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z287,Z3615,(R (R Z7666 u64 64) u104 104),Z287⟩,⟨Z1160,Z4740,Z1160,Z1160⟩,⟨Z1833,(R (R Z5368 u20 20) u84 84),Z1833,Z1833⟩,⟨(R (R Z2677 u84 84) u100 100),Z6535,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z455,Z3818,Z7782,Z455⟩,⟨(R u93 Z1287 93),Z4858,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z5541,Z2083,Z2083⟩,⟨(R Z2864 u64 64),Z6823,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4095 u106 106),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1416,Z4987,Z1416,Z1416⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),Z5739,(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7114,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3242,(R Z7169 u64 64),(R u1 Z13 1)⟩,⟨(R Z616 u80 80),Z4156,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5022 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R Z5839 u106 106),Z2329,Z2329⟩⟩,⟨⟨Z159,Z3471,(R Z7542 u104 104),Z159⟩,⟨(R u29 Z1056 29),(R Z4527 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5159,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z6246,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3671,(R Z7696 u64 64),(R u103 Z336 103)⟩,⟨Z1193,(R (R Z4786 u20 20) u84 84),Z1193,Z1193⟩,⟨Z1943,(R (R Z5407 u20 20) u84 84),Z1943,Z1943⟩,⟨(R u126 Z2771 126),(R Z6614 u104 104),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z499,Z3881,Z7825,Z499⟩,⟨Z1344,Z4909,Z1344,Z1344⟩,⟨Z2198,(R Z5612 u100 100),Z2198,Z2198⟩,⟨(R u113 Z2921 113),Z6854,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3305 126),(R Z7270 u104 104),(R u65 Z32 65)⟩,⟨(R u16 (R u15 Z732 15) 16),(R (R Z4272 u20 20) u84 84),(R u16 (R u15 Z732 15) 16),(R u16 (R u15 Z732 15) 16)⟩,⟨(R u29 Z1503 29),(R (R Z5079 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),Z5986,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3533,Z7599,(R u1 Z206 1)⟩,⟨Z1120,(R (R Z4563 u100 100) u106 106),Z1120,Z1120⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R (R Z5320 u20 20) u84 84) u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2575,Z6382,Z2575,Z2575⟩⟩,⟨⟨Z365,Z3719,Z7738,Z365⟩,⟨Z1216,Z4808,Z1216,Z1216⟩,⟨Z1975,Z5460,Z1975,Z1975⟩,⟨(R Z2812 u39 39),(R Z6710 u64 64),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u15 Z530 15),Z3991,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1368,(R (R (R Z4945 u20 20) u84 84) u106 106),Z1368,Z1368⟩,⟨Z2230,Z5654,Z2230,Z2230⟩,⟨(R u60 Z3004 60),(R Z6873 u64 64),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,Z7360,(R u65 Z65 65)⟩,⟨(R u16 Z803 16),Z4336,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u29 Z1555 29),(R Z5108 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6054,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z268,Z3579,Z7643,Z268⟩,⟨Z1143,Z4695,Z1143,Z1143⟩,⟨Z1821,(R (R Z5351 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z6466,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3769,(R Z7758 u64 64),(R (R Z403 u80 80) u104 104)⟩,⟨Z1243,Z4833,Z1243,Z1243⟩,⟨Z2042,(R Z5511 u100 100),Z2042,Z2042⟩,⟨Z2841,Z6773,Z2841,Z2841⟩⟩,⟨⟨Z565,Z4046,Z565,Z565⟩,⟨Z1400,Z4967,Z1400,Z1400⟩,⟨(R u60 Z2256 60),(R Z5713 u100 100),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3050 u124 124),(R Z7010 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3395,Z7503,(R u1 Z102 1)⟩,⟨(R Z932 u84 84),(R Z4432 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1606,Z5132,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z6138 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z291,Z3620,Z7674,Z291⟩,⟨Z1171,Z4745,Z1171,Z1171⟩,⟨Z1837,(R (R (R (R Z5375 u20 20) u84 84) u100 100) u106 106),Z1837,Z1837⟩,⟨(R u49 Z2682 49),Z6550,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z466,Z3825,Z7789,Z466⟩,⟨Z1304,(R Z4867 u100 100),Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z5554,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2868,Z6832,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z583 16),Z4107,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u60 Z1426 60),(R Z4995 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2302 45),Z5749,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7128,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3258 u125 125),(R Z7207 u104 104),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4170,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z5042,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R Z5849 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3493,Z7546,(R Z165 u20 20)⟩,⟨(R u93 Z1083 93),Z4532,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5174 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6262 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z353,Z3677,Z7702,Z353⟩,⟨Z1197,(R (R Z4790 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1948,Z5420,Z1948,Z1948⟩,⟨(R u126 Z2777 126),Z6634,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z508 u106 106),Z3885,(R Z7836 u64 64),(R Z508 u106 106)⟩,⟨Z1348,(R Z4914 u106 106),Z1348,Z1348⟩,⟨Z2211,Z5619,Z2211,Z2211⟩,⟨(R u113 Z2934 113),(R Z6858 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3317,(R Z7289 u64 64),(R u1 Z37 1)⟩,⟨(R u16 (R u15 Z780 15) 16),(R (R Z4280 u20 20) u84 84),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1527 93),(R (R Z5084 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6002,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3546,Z7615,(R u65 Z227 65)⟩,⟨Z1125,Z4603,Z1125,Z1125⟩,⟨Z1765,(R (R (R Z5330 u20 20) u84 84) u100 100),Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z6410,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3735,(R Z7742 u104 104),(R u16 Z370 16)⟩,⟨(R Z1224 u20 20),Z4814,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2019 103),(R Z5469 u100 100),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2818,Z6743,Z2818,Z2818⟩⟩,⟨⟨Z542,Z4003,Z542,Z542⟩,⟨Z1380,(R (R Z4951 u20 20) u84 84),Z1380,Z1380⟩,⟨Z2238,Z5659,Z2238,Z2238⟩,⟨Z3018,Z6961,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,(R Z7371 u104 104),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4355,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5115,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6070 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z275,Z3589,(R Z7651 u64 64),Z275⟩,⟨Z1147,Z4718,Z1147,Z1147⟩,⟨Z1825,(R (R Z5357 u20 20) u84 84),Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z6486,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3794,(R Z7769 u104 104),(R u1 Z408 1)⟩,⟨(R Z1250 u84 84),(R Z4839 u100 100),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2046,Z5516,Z2046,Z2046⟩,⟨Z2847,Z6797,Z2847,Z2847⟩⟩,⟨⟨Z569,(R (R Z4058 u20 20) u84 84),Z569,Z569⟩,⟨Z1407,Z4973,Z1407,Z1407⟩,⟨(R u60 Z2262 60),Z5720,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3060 60),Z7029,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3417,Z7507,(R u65 Z116 65)⟩,⟨(R Z957 u20 20),Z4455,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1639,(R Z5141 u106 106),Z1639,Z1639⟩,⟨(R u113 Z2514 113),Z6154,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z296,Z3637,Z7680,Z296⟩,⟨Z1177,(R (R Z4752 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1871,(R (R (R Z5381 u20 20) u84 84) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R Z6567 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,Z3830,(R Z7803 u104 104),Z475⟩,⟨Z1316,Z4875,Z1316,Z1316⟩,⟨Z2145,(R Z5588 u100 100),Z2145,Z2145⟩,⟨Z2875,(R Z6840 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z594,Z4134,Z594,Z594⟩,⟨Z1440,Z5001,Z1440,Z1440⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5770 u100 100) u106 106),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u126 Z3199 126),Z7135,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3263 u125 125),Z7248,(R u65 Z24 65)⟩,⟨Z714,Z4175,Z714,Z714⟩,⟨(R u93 Z1490 93),Z5050,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5935,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z178,Z3500,Z7559,Z178⟩,⟨Z1107,Z4538,Z1107,Z1107⟩,⟨Z1712,Z5186,Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R Z6291 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z357,Z3707,(R (R Z7711 u64 64) u104 104),Z357⟩,⟨Z1201,(R (R Z4795 u20 20) u84 84),Z1201,Z1201⟩,⟨Z1957,Z5432,Z1957,Z1957⟩,⟨Z2787,Z6666,Z2787,Z2787⟩⟩,⟨⟨Z512,Z3978,Z7846,Z512⟩,⟨Z1354,Z4920,Z1354,Z1354⟩,⟨Z2219,(R Z5633 u106 106),Z2219,Z2219⟩,⟨(R u60 Z2960 60),(R (R Z6862 u64 64) u104 104),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,Z7341,(R u1 Z41 1)⟩,⟨(R u16 (R u15 Z784 15) 16),(R (R Z4298 u20 20) u84 84),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1531 93),(R Z5095 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6018,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z250,Z3564,(R Z7632 u64 64),Z250⟩,⟨Z1133,(R Z4651 u106 106),Z1133,Z1133⟩,⟨Z1789,(R (R Z5340 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6426,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z376,Z3758,(R (R Z7747 u64 64) u104 104),Z376⟩,⟨Z1229,Z4821,Z1229,Z1229⟩,⟨(R u103 Z2023 103),Z5480,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2823 103),Z6755,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z554,Z4014,Z554,Z554⟩,⟨Z1389,Z4955,Z1389,Z1389⟩,⟨Z2242,Z5674,Z2242,Z2242⟩,⟨Z3042,(R Z6984 u104 104),Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z88,Z3375,(R Z7382 u64 64),Z88⟩,⟨Z883,Z4386,Z883,Z883⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5121,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2494 49),Z6086,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z282,Z3595,(R Z7661 u104 104),Z282⟩,⟨Z1154,Z4736,Z1154,Z1154⟩,⟨Z1829,(R (R (R Z5363 u20 20) u84 84) u100 100),Z1829,Z1829⟩,⟨(R u60 Z2645 60),Z6510,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3801,(R Z7774 u104 104),(R u65 Z441 65)⟩,⟨Z1254,Z4850,Z1254,Z1254⟩,⟨Z2050,Z5533,Z2050,Z2050⟩,⟨Z2856,Z6818,Z2856,Z2856⟩⟩,⟨⟨Z573,Z4079,Z573,Z573⟩,⟨Z1411,Z4980,Z1411,Z1411⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z5733 u106 106),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u60 Z3067 60),(R Z7099 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3427,(R Z7514 u104 104),(R u65 Z126 65)⟩,⟨Z979,Z4494,Z979,Z979⟩,⟨Z1647,Z5147,Z1647,Z1647⟩,⟨(R u113 Z2518 113),Z6194,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3644,(R Z7684 u64 64),Z300⟩,⟨Z1181,(R Z4758 u100 100),Z1181,Z1181⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5386 u20 20) u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2737,Z6582,Z2737,Z2737⟩⟩,⟨⟨Z481,Z3858,(R (R Z7807 u64 64) u104 104),Z481⟩,⟨Z1323,Z4889,Z1323,Z1323⟩,⟨Z2156,(R Z5601 u106 106),Z2156,Z2156⟩,⟨Z2884,Z6845,Z2884,Z2884⟩⟩,⟨⟨Z601,Z4142,Z601,Z601⟩,⟨(R (R Z1461 u84 84) u124 124),Z5007,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),(R Z5796 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7146 u104 104),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37388 ok37388)
