import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s32316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 135253218738246) (lf 57349)) (node (lf 3825541129) (lf 954870336271843392) (lf 3825541129) (lf 3825541129)) (node (lf 14027399305) (lf 1134992876326469660) (lf 14027399305) (lf 14027399305)) (node (lf 16577798375) (lf 9150666042126304673878) (lf 16577798375) (lf 16577798375))) (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 1135024762163740739) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 1008901980485435432) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574827) (lf 1130494776001740822) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013723795) (lf 13691805772) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 16643981352) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711950537) (lf 9372026947921477763116) (lf 16711950537) (lf 16711950537)) (node (lf 9298276040563618513076) (lf 1130537660848177232) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10671546511) (lf 112161125400616) (lf 10671546511) (lf 10671546511)) (node (lf 581699) (lf 116561655005256) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 8855401025763917086774) (lf 17114587351) (lf 17114587351)) (node (lf 2056427) (lf 7305586271203111387150) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335435) (lf 3506497) (lf 1335435) (lf 1335435)) (node (lf 11611234469) (lf 1117002671837872200) (lf 11611234469) (lf 11611234469)) (node (lf 12249052440094493458444) (lf 1134993975837786142) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129453998121) (lf 1130504670667014152) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7453250302387237781643) (lf 3277175) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 1144050657881211000) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 1116992771199516712) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080995317913796782) (lf 882796796832153638) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954862087519248530) (lf 16912449603) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564851) (lf 139649520484396) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 900815588220796974) (lf 1810635) (lf 1810635)) (node (lf 113039213249465437307715638) (lf 5239505895649074839560) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 303139) (lf 1080958479508570156) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 14362001486) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 9298276011418640646208) (lf 942183) (lf 942183)) (node (lf 1148555359906676926) (lf 134149948997646) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 9463472261) (lf 9463472261)) (node (lf 131404458746023) (lf 1117004870861127756) (lf 131404458746023) (lf 131404458746023)) (node (lf 8117504253868195217548) (lf 7527091324072197799966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117020816129425608) (lf 1130481581190922252) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 131951865233436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295802005) (lf 1008918473160097832) (lf 14295802005) (lf 14295802005)) (node (lf 16443662547) (lf 1130537659237564472) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 1134992876326379548) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 109963242962996) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 7379517383576880857140) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363734) (lf 8560036922513145774088) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1026919682161262724) (lf 1116999921649516590) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 963880284776317062) (lf 131956428636256) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990851) (lf 1080976068271784012) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 127554355527716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3490135) (lf 1543626759) (lf 1543626759)) (node (lf 368681) (lf 139646433083459) (lf 368681) (lf 368681)) (node (lf 53331750412361) (lf 9372062969021915398174) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175112397) (lf 891797947900542990) (lf 16175112397) (lf 16175112397))) (node (node (lf 1006739465) (lf 13087637548) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651925142) (lf 131951999451166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038151) (lf 1144052852273938472) (lf 14967038151) (lf 14967038151)) (node (lf 136905641320661) (lf 16845930564) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269899) (lf 954870333990141982) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 131953610063926) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 1080962874132250676) (lf 14832738461) (lf 14832738461)) (node (lf 16712130805) (lf 114358336749576) (lf 16712130805) (lf 16712130805))) (node (node (lf 2751782949) (lf 1008905283517022260) (lf 2751782949) (lf 2751782949)) (node (lf 114912455614661) (lf 819740899323330588) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876165) (lf 1008923970718318670) (lf 1876165) (lf 1876165)) (node (lf 3473693) (lf 8781695115361749106744) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 135253889826896) (lf 548883)) (node (lf 1400875) (lf 1080969471201927232) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9371954881531346681884) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 85221681618958) (lf 16040911047) (lf 16040911047))) (node (node (lf 9195012228) (lf 3178857) (lf 9195012228) (lf 9195012228)) (node (lf 64325255864341) (lf 1135030262339436640) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734856) (lf 1144009971319816232) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438324303) (lf 1130531059885998102) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116998273120780468) (lf 98967589650476) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136353804878024) (lf 9297969756748374245422) (lf 136353804878024) (lf 136353804878024)) (node (lf 9298276040562678857908) (lf 13959651408) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14966579343) (lf 131954482479144) (lf 14966579343) (lf 14966579343)) (node (lf 1630403) (lf 136352864600136) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 9150485886046581620800) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675216444) (lf 8560036925811680657422) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 1144024269602144328) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 9371720695450234617886) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751456828358694338600) (lf 1130512367248523272) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5167751181) (lf 3449251) (lf 5167751181) (lf 5167751181)) (node (lf 1098979476296319140) (lf 10469310492) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327135043605) (lf 1080969471201902632) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 936839992360697894) (lf 1974385) (lf 1974385))) (node (node (lf 47830836371475) (lf 17046683715) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 109962840309806) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 963865983540903982) (lf 1827019) (lf 1827019)) (node (lf 140204444672231) (lf 7674485120582419595272) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1400995) (lf 1144021519279570988) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 16912449614) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 8855355999663247949896) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 134150351650836) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 10000375941) (lf 10000375941)) (node (lf 1071952929991475342) (lf 1144026463994478659) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028197556295) (lf 918821190637289502) (lf 61028197556295) (lf 61028197556295)) (node (lf 1958123) (lf 936833944040112140) (lf 1958123) (lf 1958123))) (node (node (lf 3154370575) (lf 3506559) (lf 3154370575) (lf 3154370575)) (node (lf 135802505339063) (lf 10603528222) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 123151745400872) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 891820488761327684) (lf 16309182643) (lf 16309182643))) (node (node (lf 963857191810515078) (lf 878296495940796446) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107741) (lf 123157382692916) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 7379562419573154644020) (lf 6241820701) (lf 6241820701)) (node (lf 9372063017957162926262) (lf 7674674271766769500168) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88859811084653856798556166) (lf 1144009973803499566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 136355548954736) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 9298113888429124780108) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 7674737338654227218470) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 4764917767) (lf 4764917767)) (node (lf 925741) (lf 1008922871206674499) (lf 925741) (lf 925741)) (node (lf 7583965263) (lf 864785690750451752) (lf 7583965263) (lf 7583965263)) (node (lf 16174915757) (lf 1044920335231418382) (lf 16174915757) (lf 16174915757))) (node (node (lf 5435940873) (lf 13087653934) (lf 5435940873) (lf 5435940873)) (node (lf 1515577) (lf 11543085096) (lf 1515577) (lf 1515577)) (node (lf 16577650839) (lf 7084369473998944649260) (lf 16577650839) (lf 16577650839)) (node (lf 134706483601589) (lf 1130531063107223622) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164998020038606860) (lf 1080971123556745246) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 109964048269376) (lf 12819292335) (lf 12819292335)) (node (lf 6510338127) (lf 9371900851529957670964) (lf 6510338127) (lf 6510338127)) (node (lf 16712130745) (lf 135249057988616) (lf 16712130745) (lf 16712130745))) (node (node (lf 3825541159) (lf 918834390481076278) (lf 3825541159) (lf 3825541159)) (node (lf 128107132035271) (lf 864776895597117468) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 1080987063388209230) (lf 15369543845) (lf 15369543845)) (node (lf 3408159) (lf 7674737355146901635140) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 1144019866924638272) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 9298275991627431346204) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15503777959) (lf 2056219) (lf 15503777959) (lf 15503777959))) (node (node (lf 13422895238) (lf 3342697) (lf 13422895238) (lf 13422895238)) (node (lf 93091568025198314593337364) (lf 1144037459110920259) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080987069898653896) (lf 954862082686615592) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203907735787) (lf 747687708499165220) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516339626131) (lf 15033172035) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 112161729380396) (lf 516157) (lf 516157)) (node (lf 761939) (lf 9371765740242601426990) (lf 761939) (lf 761939)) (node (lf 66528440148023) (lf 1130538761970434152) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15100797085) (lf 139651063988264) (lf 15100797085) (lf 15100797085)) (node (lf 46734412161093) (lf 116561923440716) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 9371864829330008408128) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529118) (lf 7674737325460087685134) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (node (lf 4228243471) (lf 954875284275494988) (lf 4228243471) (lf 4228243471)) (node (lf 121510062301381) (lf 7895990176750040891422) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835915977) (lf 1130531058946473992) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 100066027552796) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 963880277192015912) (lf 14295916741) (lf 14295916741)) (node (lf 7584161873) (lf 1071947981182058534) (lf 7584161873) (lf 7584161873))) (node (node (lf 10256777031044682629126) (lf 878297595318222876) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056363) (lf 117659421818926) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1144009971320078382) (lf 2056403) (lf 2056403)) (node (lf 136905775440055) (lf 6125057697579801018376) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88255274378863047984037892) (lf 918829992434565166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 136353669906516) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 9298113886230101524552) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 114359276273686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (node (lf 3154485289) (lf 117653516173379) (lf 3154485289) (lf 3154485289)) (node (lf 100948774286038799349235726) (lf 1134993975838097438) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 1130538755796418572) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911371) (lf 10940039198) (lf 96217938911371) (lf 96217938911371)) (node (lf 100617327796375) (lf 100066161770526) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 1080981565829988392) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329415253) (lf 1071964473856475204) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269787) (lf 878301993499017246) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 139650057355316) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 9150449850652492824628) (lf 15101305045) (lf 15101305045)) (node (lf 66528440393785) (lf 7674728314962298044424) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 127005875364007) (lf 900818892459933748) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 139654620758136) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 9371909871923351961676) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 7305793459875714990136) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 1117009268907638868) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 1080958476085461032) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980222125) (lf 10403037198) (lf 16980222125) (lf 16980222125))) (node (node (lf 663565) (lf 13087719478) (lf 663565) (lf 663565)) (node (lf 35737953558569) (lf 12885426216) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430150857) (lf 900814488709169196) (lf 14430150857) (lf 14430150857)) (node (lf 136905641205973) (lf 13288128539) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14832345229) (lf 1135014319085289502) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 117660629778496) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 7527136373262611120182) (lf 8523604055) (lf 8523604055)) (node (lf 16712016057) (lf 82472767504396) (lf 16712016057) (lf 16712016057))) (node (node (lf 57728185999399) (lf 963870381587324982) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147913) (lf 7822338307344378200092) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274567) (lf 1135043453861691470) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 8560226106682844512324) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 109964249645128) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 819741997224230942) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738633) (lf 1130484879457419272) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476770955) (lf 3195253) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 1135039055815114819) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309199059) (lf 918834384642424872) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735727) (lf 1130531060825522212) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525670533) (lf 16107724912) (lf 117108525670533) (lf 117108525670533)) (node (lf 516139) (lf 123156845821996) (lf 516139) (lf 516139)) (node (lf 680011) (lf 8855301942174068244526) (lf 680011) (lf 680011)) (node (lf 113039213253971786519593014) (lf 16846274670) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 15033680028) (lf 107213927071788) (lf 15033680028) (lf 15033680028)) (node (lf 97926681079912863791333380) (lf 136353133035596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321425) (lf 1144019866924728384) (lf 15101321425) (lf 15101321425)) (node (lf 140204310388959) (lf 9002947934765865107470) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 96218744414351) (lf 1008918479804039244) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432077) (lf 9371729702649489375262) (lf 14027432077) (lf 14027432077)) (node (lf 136905372803273) (lf 1130538755527983112) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 774704907278172292) (lf 3473789) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424633258007) (lf 10469621788) (lf 65424633258007) (lf 65424633258007)) (node (lf 117112149942421) (lf 1144024264971190312) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175145169) (lf 1130511270958104632) (lf 16175145169) (lf 16175145169))) (node (node (lf 100615985488019) (lf 954848888547205148) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 138550143057966) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 9298122879135705120814) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323415) (lf 90169080578056) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229502117) (lf 1008901984982138926) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 131955757547606) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 9298276015816687157320) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 8560036937906308562980) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 385065) (lf 136347495546947) (lf 385065) (lf 385065)) (node (lf 44535523156041) (lf 9150548917749667250206) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980467917) (lf 738675560569667598) (lf 16980467917) (lf 16980467917))) (node (node (lf 95667109314694) (lf 548904) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802505322663) (lf 10603839518) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248672278) (lf 1144037459110920232) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329169461) (lf 1130538759554515012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221195) (lf 918841536971112478) (lf 221195) (lf 221195)) (node (lf 8523341879) (lf 12214452278) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 8855337974269622157364) (lf 14832804045) (lf 14832804045)) (node (lf 1693419988264583224) (lf 7674737322161552801800) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1035927981531652258) (lf 954862082686738484) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120437257) (lf 1008892084880736284) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 9298276018015710412876) (lf 16443580645) (lf 16443580645)) (node (lf 3293463) (lf 8560226100085774745656) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 16308936883) (lf 1008923970718318659) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 819750793317302312) (lf 6510223433) (lf 6510223433)) (node (lf 1135039063197843628) (lf 1130511268542185492) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023605) (lf 14227767336) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711868617) (lf 1135001672419491884) (lf 16711868617) (lf 16711868617)) (node (lf 139104664461493) (lf 1044949473161969744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960965571011592206) (lf 95668450738216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575609) (lf 138551351017536) (lf 12953575609) (lf 12953575609)) (node (lf 8523603999) (lf 9371810780636921724982) (lf 8523603999) (lf 8523603999)) (node (lf 1040507) (lf 114358605185036) (lf 1040507) (lf 1040507))) (node (node (lf 7046766629) (lf 918839882200670272) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 9298077833243826683932) (lf 15638012101) (lf 15638012101)) (node (lf 7986798663) (lf 9372062998708729348180) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 134153572876356) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 127557308317776) (lf 548869)) (node (lf 7046897705) (lf 963875879145463872) (lf 7046897705) (lf 7046897705)) (node (lf 128107132035209) (lf 9298113862040845713436) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 9298239994716249522262) (lf 15638257863) (lf 15638257863))) (node (node (lf 1122313) (lf 3195235) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1135024766928781398) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 1080959575597105192) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574799) (lf 1130504671606538262) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161436819) (lf 639043) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 16912449576) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867253227720) (lf 9372080991117006307372) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9298276040563618382004) (lf 1130538760359821392) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12819095703) (lf 10939383848) (lf 12819095703) (lf 12819095703)) (node (lf 614467) (lf 117661166649416) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 9150666024534118629430) (lf 14967038111) (lf 14967038111)) (node (lf 2072701) (lf 7674521152677973508110) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 11611234445) (lf 1135017065582231619) (lf 11611234445) (lf 11611234445)) (node (lf 12249052440094493409292) (lf 1144001175226744862) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 108807751488355205487820872) (lf 882790748243132424) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1155085) (lf 3309943) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 1144052854756982908) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 1135007169977434152) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374702) (lf 1130511269750145062) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 954862087049461892) (lf 16913031292) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 98967723868206) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 8855337970971087274030) (lf 2056413) (lf 2056413)) (node (lf 140204444672243) (lf 7674476113383164837896) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 319523) (lf 1116999921515298860) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 15033172046) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 9372062987713613070400) (lf 843843) (lf 843843)) (node (lf 9408965512754617893054) (lf 135249460641806) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 1135019267223158860) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 7896026205547059920926) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117024664621465800) (lf 1130484879725854732) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 918828892453707908) (lf 3408255) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101717107957927) (lf 136349911810076) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416725) (lf 1117004865827602472) (lf 16443416725) (lf 16443416725)) (node (lf 16443662515) (lf 1130538758749208632) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 1135014318951071772) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 112162266251316) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 819754093462863924) (lf 6510321693) (lf 6510321693)) (node (lf 9372063017957968363702) (lf 91268592222216) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8412526040113556504708) (lf 1135002774548742190) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 136354475212896) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990819) (lf 1117004865827618892) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 135250937036836) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3539287) (lf 2617368583) (lf 2617368583)) (node (lf 7583670313) (lf 139651063988302) (lf 7583670313) (lf 7583670313)) (node (lf 5436465225) (lf 9372080983420424912926) (lf 5436465225) (lf 5436465225)) (node (lf 16175112365) (lf 1130512367651176462) (lf 16175112365) (lf 16175112365))) (node (node (lf 122893) (lf 11677319203) (lf 122893) (lf 122893)) (node (lf 9076626847213796245654) (lf 136350046027806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038103) (lf 7084333445201925619756) (lf 14967038103) (lf 14967038103)) (node (lf 136905641320629) (lf 936857584546742342) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1286173) (lf 963857187447791646) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 136351656640566) (lf 12953575599) (lf 12953575599)) (node (lf 16980353181) (lf 1116991671688085556) (lf 16980353181) (lf 16980353181)) (node (lf 136905775554745) (lf 127552476479496) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31338833174565) (lf 1116991674574110772) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512069) (lf 9150404801462079504412) (lf 13490512069) (lf 13490512069)) (node (lf 1876133) (lf 1080981565829988430) (lf 1876133) (lf 1876133)) (node (lf 3490077) (lf 127555697705016) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 134155988795496) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1116998268757762112) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 9150666010240467468316) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 137998775836694) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960357789828) (lf 3211625) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987297813) (lf 1135030259721961539) (lf 64324987297813) (lf 64324987297813)) (node (lf 131955422757064) (lf 819754091852234792) (lf 131955422757064) (lf 131955422757064)) (node (lf 61030076637231) (lf 1130534358420930582) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10182836931262867980292) (lf 14362001475) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136351858475188) (lf 100067101294636) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354475983048) (lf 7084369475098456277038) (lf 136354475983048) (lf 136354475983048)) (node (lf 2023543) (lf 16846028880) (lf 2023543) (lf 2023543))) (node (node (lf 122606218043535) (lf 136352529055784) (lf 122606218043535) (lf 122606218043535)) (node (lf 1663171) (lf 138551887888456) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 918839882334961728) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1711436586065559612) (lf 91268994875406) (lf 1711436586065559612) (lf 1711436586065559612)))) (node (node (node (lf 1089541) (lf 3260741) (lf 1089541) (lf 1089541)) (node (lf 4228243495) (lf 112155421147203) (lf 4228243495) (lf 4228243495)) (node (lf 13758980293) (lf 6641611579735509680158) (lf 13758980293) (lf 13758980293)) (node (lf 108807751488355205487591464) (lf 936833943771676680) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 42334217805837) (lf 3506553) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098979476296319124) (lf 94568469331996) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12544308438262509879364) (lf 1116998268757737512) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856913489) (lf 1130517866820010022) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832447049751) (lf 17047249022) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 112161863598126) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 1080959575597367342) (lf 2056415) (lf 2056415)) (node (lf 140204444672215) (lf 8559928836122088685576) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1466531) (lf 810743601377476654) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 17046683726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 1080973869248528456) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 91269531746326) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664260750) (lf 1144026468625399884) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61029271330887) (lf 963857187447881758) (lf 61029271330887) (lf 61029271330887)) (node (lf 1925323) (lf 1130531059214909452) (lf 1925323) (lf 1925323))) (node (node (lf 5301854223) (lf 10940022812) (lf 5301854223) (lf 5301854223)) (node (lf 101717107859607) (lf 94568603549726) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 131948912164904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 1130512371275055172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870386419851410) (lf 783713201077731358) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564735) (lf 131953475846196) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 7527136372163099492404) (lf 8389369933) (lf 8389369933)) (node (lf 9372058511608756486326) (lf 8560117987306438590472) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811120682653817520134) (lf 1144021519413788718) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 138554572243056) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 9371900864724097204300) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 8560226090190170095654) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3473755) (lf 4765048839) (lf 4765048839)) (node (lf 532521) (lf 1008922877850550356) (lf 532521) (lf 532521)) (node (lf 53331750395977) (lf 94563234840616) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980418765) (lf 1071941932995690510) (lf 16980418765) (lf 16980418765))) (node (node (lf 663567) (lf 12080930868) (lf 663567) (lf 663567)) (node (lf 35737953558581) (lf 11677319208) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 9297978762848117375020) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028069) (lf 1071965573368102982) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663780156267462668) (lf 1116979577060089886) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 112163071557696) (lf 12819292319) (lf 12819292319)) (node (lf 8523620447) (lf 8265105214304626065460) (lf 8523620447) (lf 8523620447)) (node (lf 16712114409) (lf 7674485122781442850828) (lf 16712114409) (lf 16712114409))) (node (node (lf 2751782921) (lf 100060793167926) (lf 2751782921) (lf 2751782921)) (node (lf 114912455614601) (lf 7822284264148849655836) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 1144037459110920270) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 8560181070686570725444) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 918844280247222339) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 9372080982320913285148) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 698134917183275016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13422895236) (lf 3285391) (lf 13422895236) (lf 13422895236)) (node (lf 101716973740197) (lf 1144037463741677664) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1116991671687872552) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 882795697320525860) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525670547) (lf 15033983072) (lf 117108525670547) (lf 117108525670547)) (node (lf 499739) (lf 11543363628) (lf 499739) (lf 499739)) (node (lf 761931) (lf 7527136368864564609070) (lf 761931) (lf 761931)) (node (lf 69826975260759) (lf 16846225512) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15101075615) (lf 864785697394393132) (lf 15101075615) (lf 15101075615)) (node (lf 55531042086981) (lf 117661435084876) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818512) (lf 954868679756595264) (lf 193520556818512) (lf 193520556818512)) (node (lf 14093884496544902398014) (lf 8560181040999756775438) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 7449600047) (lf 963882476215304259) (lf 7449600047) (lf 7449600047)) (node (lf 14027432133) (lf 8855220868584682405918) (lf 14027432133) (lf 14027432133)) (node (lf 136905372803301) (lf 1071941932593037320) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772698647) (lf 105563585773596) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416787) (lf 1008916274136809512) (lf 16443416787) (lf 16443416787)) (node (lf 16175194345) (lf 1130534359494672422) (lf 16175194345) (lf 16175194345))) (node (node (lf 10256777044239291965458) (lf 900827138327379996) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2056347) (lf 123156980039726) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 9298113871936450363438) (lf 1728667) (lf 1728667)) (node (lf 136905775308983) (lf 6789140484234552836104) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88255274414891845003001860) (lf 107214061289518) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 138552693194836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 9150593976835685220424) (lf 1925351) (lf 1925351)) (node (lf 3416479) (lf 127553416003606) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 4362461229) (lf 117660831105102) (lf 4362461229) (lf 4362461229)) (node (lf 100949364644900102929465358) (lf 1144001175227056158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980517099) (lf 10403020812) (lf 16980517099) (lf 16980517099))) (node (node (lf 96217938911367) (lf 10603749406) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968418983) (lf 105563719991326) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 1117010363385823272) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867093) (lf 1130534361507938372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 237595) (lf 864777994370547742) (lf 237595) (lf 237595)) (node (lf 8523358271) (lf 105565330604086) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 9298023803242437673012) (lf 15101305037) (lf 15101305037)) (node (lf 66528440295481) (lf 8560172030501967134728) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 127005338427527) (lf 900827139937992756) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453641) (lf 139654889193596) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 8855446073854818779212) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 8560172056890246201400) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 3691421747) (lf 1135023662652096579) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 1116987273641295912) (lf 6510223437) (lf 6510223437)) (node (lf 1135039063198040268) (lf 9530466318) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 663561) (lf 12886237248) (lf 663561) (lf 663561)) (node (lf 66524816023607) (lf 13422362664) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711868629) (lf 9371846803936382615596) (lf 16711868629) (lf 16711868629)) (node (lf 136905641205941) (lf 13288824902) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 990878240020267148) (lf 1144001175226966046) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325151) (lf 123158187999296) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 864791189248278582) (lf 6376054815) (lf 6376054815)) (node (lf 1121531563521933496) (lf 7674674273965792755724) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727112241161) (lf 1008906383028650038) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027399365) (lf 7896125283639350624284) (lf 14027399365) (lf 14027399365)) (node (lf 7047274535) (lf 1144052852273938510) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 114362363281476) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 3020201997) (lf 954873077803057219) (lf 3020201997) (lf 3020201997)) (node (lf 12249052440094493458500) (lf 900806791724859422) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 57731139051561) (lf 1130485978969063432) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 13624254603) (lf 3277173) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573477) (lf 1135039060579942512) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916691) (lf 100060793061416) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485231) (lf 11007123492) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136348821) (lf 16643981379) (lf 117110136348821) (lf 117110136348821)) (node (lf 516123) (lf 131952938975276) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 9150449847353957941294) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113039213253971786519461942) (lf 16375832692) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 123158188507292) (lf 954857684640227372) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926681115941660810297348) (lf 138552156323916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843421) (lf 9150539929242110165056) (lf 1843421) (lf 1843421)) (node (lf 1148555360443678942) (lf 114358739402766) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971431) (lf 1080976068271767619) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832738501) (lf 810734799580200990) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052579048063176) (lf 10402988040) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918820095354028164) (lf 3506557) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633159703) (lf 116558702215196) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482325) (lf 112155421147176) (lf 16443482325) (lf 16443482325)) (node (lf 132507124957392) (lf 1130512370469748792) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 118208171532435) (lf 1080971123422527516) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575901) (lf 139649654702126) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 8855446057362144362542) (lf 1810525) (lf 1810525)) (node (lf 140204310323383) (lf 6789149491433807593480) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125906229436549) (lf 1008901980485607470) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 136353804124246) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 9372062992111659581512) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 91270471270436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 1543577607) (lf 1543577607)) (node (lf 532527) (lf 136352529055822) (lf 532527) (lf 532527)) (node (lf 53331750412365) (lf 9298122870339612098590) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980467885) (lf 747682759824424974) (lf 16980467885) (lf 16980467885))) (node (node (lf 95668115988618) (lf 1597480) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968320663) (lf 116558836432926) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134471) (lf 1117024657037197352) (lf 14430134471) (lf 14430134471)) (node (lf 112434676557187077582389300) (lf 13153894427) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1286299) (lf 86866653634590) (lf 1286299) (lf 1286299)) (node (lf 4228243487) (lf 116560447045686) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 9150485879449511854132) (lf 16980353237) (lf 16980353237)) (node (lf 1693419988264484920) (lf 8560181037701221892104) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1035923583015338118) (lf 954870335466537012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 1144000075715117084) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 1080980466318344270) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 8781587028970692018232) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 1080981565829988419) (lf 12282388627) (lf 12282388627)) (node (lf 7583965257) (lf 864786790262095912) (lf 7583965257) (lf 7583965257)) (node (lf 1135035764260307116) (lf 936833944576983060) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 10134659219) (lf 13423370312) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 14362001448) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101239497) (lf 9298113870836938735660) (lf 15101239497) (lf 15101239497)) (node (lf 139104664330421) (lf 1130531063778312272) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613777399830) (lf 107214061027368) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953567416) (lf 139650862661696) (lf 12953567416) (lf 12953567416)) (node (lf 15101321431) (lf 9150485880549023481910) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 127552744914956) (lf 2072827) (lf 2072827))) (node (node (lf 31338833158153) (lf 105558351306816) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490495625) (lf 9371864809538799108124) (lf 13490495625) (lf 13490495625)) (node (lf 7986798631) (lf 9372081013107238862932) (lf 7986798631) (lf 7986798631)) (node (lf 3326245) (lf 8560226107782356140102) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 130855843250256) (lf 155655)) (node (lf 7046766601) (lf 1008911876090257472) (lf 7046766601) (lf 7046766601)) (node (lf 15638012041) (lf 9371900838335818137628) (lf 15638012041) (lf 15638012041)) (node (lf 15638257831) (lf 9372026971011221946454) (lf 15638257831) (lf 15638257831))) (node (node (lf 4899282953) (lf 3309923) (lf 4899282953) (lf 4899282953)) (node (lf 31339638464533) (lf 1144031961552699459) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 1116988373152940072) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574767) (lf 882790749182656534) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 1597518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 17046683688) (lf 136902151184567) (lf 136902151184567)) (node (lf 123159665344712) (lf 7084360467899201519662) (lf 123159665344712) (lf 123159665344712)) (node (lf 9150688575524852891828) (lf 13959299099) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14966579351) (lf 116561319460904) (lf 14966579351) (lf 14966579351)) (node (lf 680003) (lf 123158724870216) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 9372026953419035902006) (lf 17114587295) (lf 17114587295)) (node (lf 1711436586065756252) (lf 82472901722126) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 11611185293) (lf 1135017070347386952) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082885) (lf 6420241643651337650206) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205487820840) (lf 1130511267736879112) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3020136461) (lf 3342711) (lf 3020136461) (lf 3020136461)) (node (lf 134702322458773) (lf 1144052856904466556) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 105558351282216) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144046262788341934) (lf 891803996086911014) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 954862087519248516) (lf 17046683683) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564827) (lf 100067235512366) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 9371846805035894243374) (lf 1810587) (lf 1810587)) (node (lf 136905775538391) (lf 76974940848136) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1351843) (lf 1135014320024813612) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 16107044942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942147) (lf 9372081002112122585152) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 114359142055956) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3539277) (lf 11074084997) (lf 11074084997)) (node (lf 855780147877691534) (lf 1135019269370642508) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523106831) (lf 9150404802561591132190) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117024664621449416) (lf 1130494775330652172) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 138548935098396) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206597) (lf 1144026463994478632) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 16845832248) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145159) (lf 1144021518205829148) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094009373) (lf 12080234548) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 7822239241346715402292) (lf 6241820749) (lf 6241820749)) (node (lf 9372063017957968232630) (lf 7231952413996934955016) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1368103) (lf 1135002771931029550) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 138553498501216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1597603) (lf 1135019264605536332) (lf 1597603) (lf 1597603)) (node (lf 3293449) (lf 8560118003799113007142) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 4764852231) (lf 4764852231)) (node (lf 532525) (lf 963886874261880899) (lf 532525) (lf 532525)) (node (lf 62128917192783) (lf 783720896249823272) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980517069) (lf 936833944174329870) (lf 16980517069) (lf 16980517069))) (node (node (lf 5435940877) (lf 11678277678) (lf 5435940877) (lf 5435940877)) (node (lf 9076653869361651826838) (lf 138549069316126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650887) (lf 783720898397323308) (lf 16577650887) (lf 16577650887)) (node (lf 139104664576213) (lf 1130517868967493702) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164980977407000588) (lf 963877533244899358) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 138550679928886) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 1135006070466002996) (lf 1826911) (lf 1826911)) (node (lf 16712130793) (lf 130851011411976) (lf 16712130793) (lf 16712130793))) (node (node (lf 22542605918217) (lf 1116999922052169780) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 9371765730346996776988) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1135024762163740750) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 134152767569976) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 135255500439656) (lf 1106053)) (node (lf 11745468587) (lf 1135012667535679552) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 9298239962830412316700) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 137999849668635) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960357789828) (lf 3260777) (lf 109960357789828) (lf 109960357789828)) (node (lf 93089501971846011145191444) (lf 1135030264486920288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131956429430988) (lf 864790088797028392) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826438291535) (lf 1130537656955863062) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182981059645083369476) (lf 14362894422) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136352328261814) (lf 105564659515436) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354475966664) (lf 819750794927980590) (lf 136354475966664) (lf 136354475966664)) (node (lf 69827109511255) (lf 1130534363923857512) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8191210140077751713934) (lf 138551552344104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 139651399532616) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348688) (lf 7822338327135587500096) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139105000128732) (lf 7674674275065304383502) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 3154436111) (lf 112163272900684) (lf 3154436111) (lf 3154436111)) (node (lf 112713566560397) (lf 6715398556030482104350) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803303) (lf 1130517864806744072) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95118293049483) (lf 3187075) (lf 95118293049483) (lf 95118293049483)) (node (lf 1098977826827436180) (lf 95667980976156) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12544200348022960848916) (lf 1135012667535654952) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7584211049) (lf 1044926383417786406) (lf 7584211049) (lf 7584211049))) (node (node (lf 47832446984199) (lf 878288799225069596) (lf 47832446984199) (lf 47832446984199)) (node (lf 2056371) (lf 11677581358) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 1116988373153202222) (lf 1826971) (lf 1826971)) (node (lf 140204444672183) (lf 78074452492296) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1351717) (lf 864786796906020910) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 123159530176596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 1135017065582280776) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 107762206408726) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664227982) (lf 116553870327875) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197523471) (lf 1080950779504345118) (lf 61028197523471) (lf 61028197523471)) (node (lf 1925291) (lf 1130534357749841932) (lf 1925291) (lf 1925291))) (node (node (lf 5301985295) (lf 10469531676) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 95668115193886) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 136347495546920) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 936856485035114564) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 878297595452440606) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 136351522422836) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 864790089736650804) (lf 6241755165) (lf 6241755165)) (node (lf 2039929) (lf 101164197019656) (lf 2039929) (lf 2039929))) (node (node (lf 88859811120685952352403462) (lf 819754092724666420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 139654083887216) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 8265105227498765598796) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 114360350015526) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 9597689991) (lf 9597689991)) (node (lf 925737) (lf 1080980466318344259) (lf 925737) (lf 925737)) (node (lf 62127843418185) (lf 963864884028997672) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980418733) (lf 1130534357884059662) (lf 16980418733) (lf 16980418733))) (node (node (lf 106505) (lf 12080144436) (lf 106505) (lf 106505)) (node (lf 31339772813353) (lf 12080021544) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 9371765739143089799212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028053) (lf 1130534361642156102) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537312397) (lf 1116999920575774750) (lf 10537312397) (lf 10537312397)) (node (lf 17114325175) (lf 12885540928) (lf 17114325175) (lf 17114325175)) (node (lf 6510338079) (lf 9372080995515052818484) (lf 6510338079) (lf 6510338079)) (node (lf 136905641238713) (lf 78074720927756) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7046766631) (lf 107214598160438) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 8855301932278463594524) (lf 15638012103) (lf 15638012103)) (node (lf 7449944167) (lf 1117024657037197390) (lf 7449944167) (lf 7449944167)) (node (lf 3473695) (lf 9076689904751377694788) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 15772016811) (lf 918844288233209928) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921925) (lf 774706000279437342) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 1130480481410842632) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 1117024662070427760) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 1135006070465789992) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 891802896575283236) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136283283) (lf 16107462768) (lf 117110136283283) (lf 117110136283283)) (node (lf 1007677) (lf 116559775957036) (lf 1007677) (lf 1007677)) (node (lf 778323) (lf 7822284274044454305838) (lf 778323) (lf 778323)) (node (lf 69826975031351) (lf 1130537662861443182) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15101075613) (lf 878307491996762156) (lf 15101075613) (lf 15101075613)) (node (lf 46734412128261) (lf 123158993305676) (lf 46734412128261) (lf 46734412128261)) (node (lf 193520556802128) (lf 1116998268757852224) (lf 193520556802128) (lf 193520556802128)) (node (lf 14093884496544365527102) (lf 108861181181966) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1409392645) (lf 1409392645)) (node (lf 7449468943) (lf 1008918477656555596) (lf 7449468943) (lf 7449468943)) (node (lf 114912724033677) (lf 9150368773764572102686) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 1130534357481406472) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508519) (lf 109961632350236) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916693) (lf 1117002666804314152) (lf 14295916693) (lf 14295916693)) (node (lf 16175194321) (lf 1130537658029604902) (lf 16175194321) (lf 16175194321))) (node (node (lf 10256777044238822162438) (lf 918841536836894748) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1126004372394033306) (lf 131953073193006) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056395) (lf 8265105211006091182126) (lf 2056395) (lf 2056395)) (node (lf 140204310421719) (lf 7305649318299359805448) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274414894044026257412) (lf 954870335063883822) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 139652204838996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 9150666034429723279432) (lf 1990887) (lf 1990887)) (node (lf 3449251) (lf 130851950936086) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7231862348606289805445) (lf 3473749) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 385069) (lf 131948912164931) (lf 385069) (lf 385069)) (node (lf 100949364644899552838074382) (lf 8265105202209998159902) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175161549) (lf 16845471756) (lf 16175161549) (lf 16175161549))) (node (node (lf 783713206178758790) (lf 13087522846) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418967) (lf 109961766567966) (lf 135801968418967) (lf 135801968418967)) (node (lf 12618104422856248672326) (lf 1144031961552699432) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727597867061) (lf 1130537660042870852) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 253979) (lf 900806791725080606) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 109963377180726) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 9371810779537410097204) (lf 16980386013) (lf 16980386013)) (node (lf 66528306077753) (lf 8781532959386884407304) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005875298439) (lf 918833285130903604) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259986953) (lf 810733698323644444) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 9371954907919625748556) (lf 6778560549) (lf 6778560549)) (node (lf 3162391) (lf 7674737348549831868472) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 10134610055) (lf 10134610055)) (node (lf 12282405043) (lf 1144030862041055299) (lf 12282405043) (lf 12282405043)) (node (lf 7583965261) (lf 1135001672419213352) (lf 7583965261) (lf 7583965261)) (node (lf 1135039063198040236) (lf 16845488142) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 1225023080049508360) (lf 12885450816) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 66524279136297) (lf 13690830888) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101255881) (lf 1080958476085739564) (lf 15101255881) (lf 15101255881)) (node (lf 136905641074869) (lf 13288562758) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1302559) (lf 1144021518340046878) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (node (lf 8523604047) (lf 7822284278442500816950) (lf 8523604047) (lf 8523604047)) (node (lf 2056315) (lf 9076626823570268815372) (lf 2056315) (lf 2056315))) (node (node (lf 3825541157) (lf 1144014371850010678) (lf 3825541157) (lf 3825541157)) (node (lf 128107132035269) (lf 8265060165114212745244) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927751) (lf 9298239993616737894484) (lf 7449927751) (lf 7449927751)) (node (lf 3195173) (lf 127556503011396) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 11068316684945203691532) (lf 1080973869248479299) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344237589254090412032012) (lf 86866653413406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642313) (lf 747682759421771784) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476787339) (lf 3309941) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573461) (lf 1144046255204073539) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 963870381587218472) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 16845668388) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283269) (lf 16644595832) (lf 117110136283269) (lf 117110136283269)) (node (lf 1007679) (lf 136350985551916) (lf 1007679) (lf 1007679)) (node (lf 1827037) (lf 9298023799943902789678) (lf 1827037) (lf 1827037)) (node (lf 113038991888536552793096246) (lf 16846323828) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15033958558) (lf 954870334929666092) (lf 15033958558) (lf 15033958558)) (node (lf 117111747322053) (lf 139651667968076) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843409) (lf 9298113881832055013440) (lf 1843409) (lf 1843409)) (node (lf 1148555360443678910) (lf 127552879132686) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 1080976073842098252) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758931085) (lf 7896017198347805163550) (lf 13758931085) (lf 13758931085)) (node (lf 1117024664621465828) (lf 16845438984) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 918828891447050372) (lf 3539325) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 117658213859356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832803989) (lf 954875276826345512) (lf 14832803989) (lf 14832803989)) (node (lf 7986913395) (lf 1130531062167699512) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 1116978477548462108) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 100067638165556) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 9372062977818008420398) (lf 6510321749) (lf 6510321749)) (node (lf 140204310192311) (lf 7305658325498614562824) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1026919682631049378) (lf 1080959579020197934) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044231) (lf 138552827412566) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925315) (lf 963882476215320652) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 8560118002699601379364) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 925743) (lf 138546787237955) (lf 925743) (lf 925743)) (node (lf 62127843434573) (lf 9371909846634584522782) (lf 62127843434573) (lf 62127843434573)) (node (lf 15772262573) (lf 1130494775464869902) (lf 15772262573) (lf 15772262573))) (node (node (lf 95668115988614) (lf 11544059948) (lf 95668115988614) (lf 95668115988614)) (node (lf 7010591510958326464662) (lf 117658348077086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650899) (lf 1135043453861691432) (lf 16577650899) (lf 16577650899)) (node (lf 112434528969722038816768052) (lf 13154607172) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1302683) (lf 107212987547678) (lf 1302683) (lf 1302683)) (node (lf 8523341871) (lf 117659958689846) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 9298059832039456702516) (lf 14832803997) (lf 14832803997)) (node (lf 1693419988130267192) (lf 108860778528776) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1035927981061849222) (lf 963869282075697204) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 8855247889082935050268) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1135023662652096590) (lf 15638241445) (lf 15638241445)) (node (lf 3391773) (lf 9076734934150581715000) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 1117010363385823299) (lf 16308953267) (lf 16308953267)) (node (lf 7584096337) (lf 900815587817930792) (lf 7584096337) (lf 7584096337)) (node (lf 1135039062795190444) (lf 1130531059751780372) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 12013707411) (lf 13691543628) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 15033172008) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711950549) (lf 9371900847131911159852) (lf 16711950549) (lf 16711950549)) (node (lf 134705544077493) (lf 1071971070926241872) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960982613777399822) (lf 109962102112296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1597507) (lf 112163608428616) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 1116992771199713334) (lf 17114603743) (lf 17114603743)) (node (lf 2089211) (lf 134149814779916) (lf 2089211) (lf 2089211))) (node (node (lf 57728185999397) (lf 107215269249088) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 1080949679992717340) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 8855446079352376918102) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 114362497499206) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548871) (lf 3457325) (lf 134154378182736) (lf 548871)) (node (lf 57728185999369) (lf 1080969474624847936) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560226109437932765320) (lf 8855446047466539712540) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 9372063014101892137072) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740205152082650513412) (lf 3342691) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325255864357) (lf 1117015863829921888) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353737) (lf 1135002771930857512) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856700463) (lf 936833944711200790) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1220629) (lf 14227767363) (lf 1220629) (lf 1220629)) (node (lf 136902151184565) (lf 95669054717996) (lf 136902151184565) (lf 136902151184565)) (node (lf 136354475983060) (lf 810743595673223214) (lf 136354475983060) (lf 136354475983060)) (node (lf 9298262528114529304756) (lf 13959913552) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12819095695) (lf 123158389325864) (lf 12819095695) (lf 12819095695)) (node (lf 1614019) (lf 131954818023496) (lf 1614019) (lf 1614019)) (node (lf 1144037465621446814) (lf 9298276005921082507318) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1711436586065756220) (lf 90169483231246) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 95119165653132) (lf 1144024264971190339) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027432139) (lf 774706002561171486) (lf 14027432139) (lf 14027432139)) (node (lf 108807456308923179341512744) (lf 891797947497889800) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5167620109) (lf 3424633) (lf 5167620109) (lf 5167620109)) (node (lf 828761849185206420) (lf 86871887822876) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 64327672045637) (lf 1008911876090232872) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144045712696983726) (lf 1130512369261789222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237015) (lf 17046986878) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 105564793733166) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 918829986730311726) (lf 1827027) (lf 1827027)) (node (lf 136905775538359) (lf 6124958618387998687240) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1368227) (lf 1144008871808360492) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 16643981390) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 918844280381472840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 127553281785876) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260774) (lf 1144026466477916236) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806735) (lf 9297978755151535980574) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960523) (lf 1130504670935449612) (lf 7449960523) (lf 7449960523))) (node (node (lf 2080497675) (lf 3473791) (lf 2080497675) (lf 2080497675)) (node (lf 105015777091751) (lf 139648446742556) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330671253) (lf 117653516173352) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 891820483057057819) (lf 16577880243) (lf 16577880243))) (node (node (lf 819742003734659206) (lf 107212987236382) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107757) (lf 116560312827956) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 9150404814656219037748) (lf 8389369941) (lf 8389369941)) (node (lf 9150697582724241866934) (lf 7305739390291907379208) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 30239724216359) (lf 1135014320159031342) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 139653010145376) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 1144026463994495052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 7305793449980110340134) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 2617434119) (lf 2617434119)) (node (lf 7583834157) (lf 963886881576763476) (lf 7583834157) (lf 7583834157)) (node (lf 6510223439) (lf 819749693805658152) (lf 6510223439) (lf 6510223439)) (node (lf 16980517037) (lf 1130517865209397262) (lf 16980517037) (lf 16980517037))) (node (node (lf 122889) (lf 11677491246) (lf 122889) (lf 122889)) (node (lf 9076653868811560468630) (lf 139648580960286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430036119) (lf 7895990184446622285868) (lf 14430036119) (lf 14430036119)) (node (lf 139104664576181) (lf 1044943975603830854) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020038606868) (lf 1008895937332641822) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 139650191573046) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 9150539922645040398388) (lf 6510338135) (lf 6510338135)) (node (lf 136905775456441) (lf 134149546344456) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57727112241189) (lf 1144021519816441908) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399367) (lf 7527136358968959959068) (lf 14027399367) (lf 14027399367)) (node (lf 16443547813) (lf 1144031961552699470) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 135252279214136) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 135256305746036) (lf 1138821)) (node (lf 11611234443) (lf 1135014321366990912) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 9372026939125384740892) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 138005084799003) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960357789828) (lf 3309929) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568025198314593337380) (lf 1144037461594194016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131956429430984) (lf 900818886352863272) (lf 131956429430984) (lf 131956429430984)) (node (lf 69826438094895) (lf 16845553686) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 83418980840616371454885892) (lf 15033720928) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136352328261812) (lf 109962706092076) (lf 136352328261812) (lf 136352328261812)) (node (lf 778333) (lf 7896026214343152943150) (lf 778333) (lf 778333)) (node (lf 69827109511223) (lf 1130537662458789992) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12953313437) (lf 139648916504616) (lf 12953313437) (lf 12953313437)) (node (lf 1613893) (lf 13690847308) (lf 1613893) (lf 1613893)) (node (lf 193520556818524) (lf 8855355995265201438784) (lf 193520556818524) (lf 193520556818524)) (node (lf 2089087) (lf 101164599672846) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 7449468967) (lf 954875276826345539) (lf 7449468967) (lf 7449468967)) (node (lf 13758980237) (lf 7527055295275178770462) (lf 13758980237) (lf 13758980237)) (node (lf 132506789404873) (lf 1044920334828765192) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112710479093899) (lf 3219847) (lf 112710479093899) (lf 112710479093899)) (node (lf 1098979476296204436) (lf 98966515908636) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12544308438262509879316) (lf 1144019866924613672) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584211025) (lf 1130531060959739942) (lf 7584211025) (lf 7584211025))) (node (node (lf 10256632915856606773254) (lf 107212853018652) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1400987) (lf 116559910174766) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 1135002771931119662) (lf 1728715) (lf 1728715)) (node (lf 136905775440087) (lf 82472499068936) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 29140078370853) (lf 864786790463569966) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 131955623329876) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1144024264971239496) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 108861718052886) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3375445) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 116561319460942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 1116979577060179998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 1130537656284774412) (lf 16040943819) (lf 16040943819))) (node (node (lf 43433863667727) (lf 13087506460) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669463) (lf 98966650126366) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 138546787237928) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867123) (lf 1130531062973005892) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 963870386419851398) (lf 878300893987373086) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592303) (lf 138550545711156) (lf 4362592303) (lf 4362592303)) (node (lf 8389369885) (lf 7822284277342989189172) (lf 8389369885) (lf 8389369885)) (node (lf 66528440393833) (lf 7305793433487435923464) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100617059360903) (lf 864790088998453300) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 138555109113976) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 9298122895628379537484) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 127554489745446) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 10134560903) (lf 10134560903)) (node (lf 925761) (lf 1117009263874179139) (lf 925761) (lf 925761)) (node (lf 5436448841) (lf 1008900880973791272) (lf 5436448841) (lf 5436448841)) (node (lf 15369609389) (lf 1130537656418992142) (lf 15369609389) (lf 15369609389))) (node (node (lf 5435924489) (lf 12214362166) (lf 5435924489) (lf 5435924489)) (node (lf 66524279136309) (lf 12214255656) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101255893) (lf 8855301941074556616748) (lf 15101255893) (lf 15101255893)) (node (lf 139104933028021) (lf 1130537660177088582) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14832345237) (lf 1134993975838007326) (lf 14832345237) (lf 14832345237)) (node (lf 12819226783) (lf 116561118134336) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 7379562420672666271798) (lf 6376054863) (lf 6376054863)) (node (lf 16712114361) (lf 7674512144379207122956) (lf 16712114361) (lf 16712114361))) (node (node (lf 31338833174537) (lf 954863182198366262) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512009) (lf 9150485866255372320796) (lf 13490512009) (lf 13490512009)) (node (lf 7986815079) (lf 1144046255204073550) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 108864805060676) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 109956397858883) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 783713199668396062) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227529) (lf 1130481580922486792) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9597722763) (lf 3178869) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025331) (lf 1135039058432458864) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430150867) (lf 900819985864507432) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 1044925283906158628) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626117) (lf 16107044931) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 117659287601196) (lf 516147) (lf 516147)) (node (lf 778315) (lf 8265006131814288850990) (lf 778315) (lf 778315)) (node (lf 113039213253971786519593046) (lf 1130538762373087342) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 12886196380) (lf 900827139401121836) (lf 12886196380) (lf 12886196380)) (node (lf 97926681115943860034904130) (lf 131955086458956) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843423) (lf 1135012667535769664) (lf 1843423) (lf 1843423)) (node (lf 115457101795695841518534718) (lf 8781587005880947834894) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 1008918473160097859) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832771277) (lf 9297942726354516951070) (lf 14832771277) (lf 14832771277)) (node (lf 136904835899593) (lf 1130537656016338952) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508503) (lf 112160655638556) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319301) (lf 1135017065582231592) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074449) (lf 16845684774) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10256777044239291965446) (lf 107212853329948) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575925) (lf 136351119769646) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 8855401021365870575662) (lf 1663131) (lf 1663131)) (node (lf 140204310421687) (lf 8560027915313891016712) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99517413499013) (lf 963865983540813870) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 123159664394326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 9372026963314640552008) (lf 1892547) (lf 1892547)) (node (lf 3482023) (lf 6789149506826970382372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (node (lf 7583686701) (lf 131954482479182) (lf 7583686701) (lf 7583686701)) (node (lf 1712209) (lf 8855401012569777553438) (lf 1712209) (lf 1712209)) (node (lf 16175161517) (lf 675618017685717006) (lf 16175161517) (lf 16175161517))) (node (node (lf 86871016292486) (lf 1335336) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015642742935) (lf 112160789856286) (lf 105015642742935) (lf 105015642742935)) (node (lf 12617996332616565440534) (lf 1117015860944044072) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528305913909) (lf 1107993270875504708) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 221203) (lf 900827138461597726) (lf 221203) (lf 221203)) (node (lf 4228309023) (lf 112162400469046) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 7822320306140008218676) (lf 15101304989) (lf 15101304989)) (node (lf 13872496543863466164280) (lf 107761266884616) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 819750800901554310) (lf 107214463942708) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874309) (lf 819740897712603164) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908965) (lf 9298239989218691383372) (lf 1908965) (lf 1908965)) (node (lf 3277079) (lf 8560181064089500958776) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 12148170899) (lf 1144030866671910996) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 1144008871808172072) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080992568731861164) (lf 1130504671472320532) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (node (lf 35737953542185) (lf 639016) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711950551) (lf 1116987273641574444) (lf 16711950551) (lf 16711950551)) (node (lf 139104664461525) (lf 16845946950) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551816850382935736334) (lf 107213926793256) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 136352327729216) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6375989279) (lf 9298023804341949300790) (lf 6375989279) (lf 6375989279)) (node (lf 1024123) (lf 101164465455116) (lf 1024123) (lf 1024123))) (node (node (lf 2751766537) (lf 900827140743299136) (lf 2751766537) (lf 2751766537)) (node (lf 114912455598217) (lf 9150503880653881835548) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 9372026969911710318676) (lf 7449927719) (lf 7449927719)) (node (lf 3260709) (lf 130855037943876) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 1080973874818842696) (lf 95119232770189) (lf 95119232770189)) (node (lf 12248998395249496195084) (lf 1080950779504033822) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66528037642281) (lf 1130494775062216712) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624270987) (lf 3211639) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 1135043458626453624) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 1008906378532012072) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374758) (lf 1130504672680280102) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954848892909928580) (lf 16912769148) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558540946620442) (lf 138550008840236) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 9371810776238875213870) (lf 1810643) (lf 1810643)) (node (lf 113039213253971785714155574) (lf 16846340214) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 15033958556) (lf 963864884029186092) (lf 15033958556) (lf 15033958556)) (node (lf 112713432342661) (lf 14227767374) (lf 112713432342661) (lf 112713432342661)) (node (lf 827459) (lf 9371900858127027437632) (lf 827459) (lf 827459)) (node (lf 1148555360443547838) (lf 130851414065166) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 105015105872015) (lf 1117004865827602499) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832738445) (lf 9371756724247253647390) (lf 14832738445) (lf 14832738445)) (node (lf 1080992019110461640) (lf 698136016963354636) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828892453707914) (lf 3359103) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93696104730989123407855654) (lf 123155772080156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443416773) (lf 963882476215304232) (lf 16443416773) (lf 16443416773)) (node (lf 16577896691) (lf 1130534360702631992) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 1116999920441557020) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 105565196386356) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 7084369478396991160372) (lf 6510321741) (lf 6510321741)) (node (lf 135805189939383) (lf 7674593206973476683784) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1026915284114751620) (lf 1080971124630487086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575462789314) (lf 139652339056726) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925283) (lf 1008918473160114252) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 114360215797796) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3473751) (lf 4764803079) (lf 4764803079)) (node (lf 4362444841) (lf 138551552344142) (lf 4362444841) (lf 4362444841)) (node (lf 5436465229) (lf 9372026940224896368670) (lf 5436465229) (lf 5436465229)) (node (lf 16980517093) (lf 882790748645785614) (lf 16980517093) (lf 16980517093))) (node (node (lf 783713206178758790) (lf 11543273516) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 123155906297886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134423) (lf 1144050653250650152) (lf 14430134423) (lf 14430134423)) (node (lf 139104933028083) (lf 13154345028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269907) (lf 954849988058832926) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 123157516910646) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 9298077846437966217268) (lf 16980353229) (lf 16980353229)) (node (lf 136905775554793) (lf 8560226073697495678984) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8486322024707295297670) (lf 963877534721294388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532530700077023300) (lf 9297969746852769595420) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2007269) (lf 1144030862041055310) (lf 2007269) (lf 2007269)) (node (lf 3440925) (lf 114361557975096) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 16308920467) (lf 1117010368419266646) (lf 16308920467) (lf 16308920467)) (node (lf 101553901350691461298487368) (lf 95662746484776) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1957999) (lf 16845537300) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 13690830915) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750364200) (lf 16107044904) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16711852233) (lf 8855401020266358947884) (lf 16711852233) (lf 16711852233)) (node (lf 9298276040563618513108) (lf 1130534362313244752) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 86441664369572064459407374) (lf 109964249595944) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 13422411848) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 9150539923744552026166) (lf 15101321375) (lf 15101321375)) (node (lf 2056435) (lf 135249326424076) (lf 2056435) (lf 2056435))) (node (node (lf 57727112224777) (lf 954868679756505152) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638077641) (lf 1116978477548552220) (lf 15638077641) (lf 15638077641)) (node (lf 16040927463) (lf 9298167937122211463254) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 127556637229126) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p32316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459e35985ff0d414596158814ca2bb0e1c8ae514da29a19ca38fc7dd0fd11c6e10a83348b431c7c2d0871aa2c7068c2fd82bb03954576028915ca2c3068c2fe81caa2bf1814860515d87f20eaa8adc83722a607228acc00d003a179425f83aaa2af20a441951558e8a1d1c3038422a2a721c440144e38b761a9a26fc4e309be14e28a8d0ed1111453e11781c8a29b16ec37f514b8e861a6c2e3507d80fe41f28a4c5e5097e43e2411c3871045451e024816d223944ee15d913a906b0e041da8131227220d28a2c5f909a60ed28a1d12d00be223c04387c590e21f12172c60d00e60f12171c2e306420b928a0c5d90ed6190289fc5d90eda1902872c1a121c944ee0d1913aa27b139c1e2513b8be6019c0e547638d7e1d8c3a343bf87120efa09ac135100244e644987d6a26f1014048513580f20f0a831c07f20c544ce27283be829f148c28e836d0f3d052e0a78019029544c639690bc8e130bdc381cb4d05fa2cfa33ec7090b5a1c0a33cc67d0b5619e2403c895100d367636a86d71b3944be8978ba508be2e5a897c47508d22e3a896c5f10c5112e625c8538a257025c05c51298d7e1c02164c5e50e010b1616482c50669449e1b482dc9f2f11a406686871f2d36fe234847d08ea36fa448c81b1121449608d82aa8e93025c05e47458e8a16d43a441df8c1e077a891c36320ed448616088c5101f22a4407511f8e221c345b3511d812e02ea88dc16102b602ea24cc4990d9522664578898a233025c06b51178352083c0145115856a072a889c01b0b8d44462fe83b387020eca887c38100d60ed244dc8931135443613a8334a217014408f5109834e182c2e351078c1601c40ed51058c4e440e0e4884b8d4a2222418d0ed10951efe41888ad0f7d42e600c90b8a2030f741e88e28a1ff083412250fd8da6324287dc4ab116e214e4548852a1f30e1c1fd8047075543de2e3877f0d8a14e287ac3f90c7522ce2ff863c8f6722cc3d988750b1d43ce45b88a78eb21ed63da88a6a1e315043c2439986fe0e62877c7f321db22b441850eb856a325a0d8c1a103611e1e3bb8786a1d301bc04546c18efe1b02873c37f0b9a0f5c1cc46c18d8214e2872c2850b9e00ec0d950e38df61e32870c40b0a7e1072061c58506e61e8205fc0bf001e030a86fc559073a110286ec77d0b021cf43cf50db82aa0d6c067817ca1b30d9c3be87230f3d1bde37b86e50b8d435e3bc870d0f2143561a3878aa1a721ec43e8820a1a31df41b3857d0f3e181c2aa86490249108e2be90ce883f107c2898422a19f1df41b387a0a19b1364865d05b0fd504963bd878d0d7e177c2e34121824200440924093834a01142f382a103810246049800d01211ea602883a68f4f002c3d487a6a193193c20843c780fa0f1a863c77d0e461e7c29386caa18b16443ca90c3917e21ca1e3c38909d618341e350c1834e0b2c0ee462b8d5a17b431550bf8b9e06c285ec36d0f391f4e26185068f5f1fe408587af0fa5131627283c4896f12dc2628538a17718140ee50b9803e035a85bc27d066942d613a82dea167014409148138fea204a3d1c77d0f450f061c483c0a1630e1c0d28053005142be24b8538a15b178421d83a4a157429431450a9841a089a3e7c8af0f9d22763d7889ca14f39b47358538a14b1fd444550a38bd2014c1d450a190e220b23fac8af0fe9427e35f8746a13b0bac57643c189ce0f9c1e0509b87d242663019092a12f03f419a48c7809e0a9409147fb8302231a3d8c7b10ff502860b080a0a12b0e241e0509387120f0a848c609210f1844123507d8712421a3f3d07d0fcd423e33f824aa11b1144845c7b70fd91ef63de87e68f0b1ddc3c248c781ae007c0a34849918e2122844c77d03be182c30787a2a10f18441e150858c1e0772841c1a703bd420607d8146a0ff2b4c0c88ab2908f211c83ec8c110e541ee08c8113005141e63638746a0ef0834125507587120f1a839c193032a2a9a838d05d0b2141be1c48611078d41b62a98481088141ae24b84caa0d3230442347d191261f42833c6bf0dfd41962a98440905322bc41450638c220772830c87310b3230442c505f8fba21d23dbc7b710911ef63de88730b21417680f887490c321f4430505b8f6a217282ccae720af2dec0c78ac6a0ab20b443887f8a0a7202c45487de8f3b1df43ce5051905222bc445504f82ba058406b504d8daa0d0c3c4504b8c9219d2824c80b115222da823c20d048d19162d487428c87190c2d48644a08b16d42dd869ea08716a42d5869ea0831ee445d503f8c0e1d0a815c345205540f645f88b0a0771de42ba86830f2140d61a09034a0730ca41275037835206ac19a47fd8ffa22b441348818eee220281ac7770a9e1b543c45033a0460dda818c81f0fbb22d43ee4809916a2022817c38b071a14e2816c293204d40ae2a7878aa05309d4813c20d066940960a9854f02cd408e80f881ea04309cc16048818a9e1e22411c5e507551a9645687fc8d471a8c2d986a481bb032c80c40db81b6005c06e47bb8f76208a3d2c7a51102169a463c895118d407e45a88b2a0331de480c501d903a406e46087e6a03315dc0aa868306be1e540be901791921fbe43e87ee917f230445f47e3917e230440e47b98f721f8a80ac465202715a42c8501182a6150c19d81668b2b05542b6835102f5164e2ca850f0b25) (ReplayFast.packedGroup 6 0x7c8b2515d8bfa01ac117844322b945f62fe806b0d4a45f40e452118486182c84151d1848643d225ed1d121cd12d625e84b4a13f183c84f520f8dbe171a84fc2db213d48269048f86a403088c3269200a41b0d841bd520b8b1e205c43a520981d63efa903c275054d481610a85c6899313241d652038ca2480604c8216a3ff16240cd51fda08622ca8fdc5ff0bae1acc31e51f98bae18f23afc5d90c021d7c31e51f786da0cd28fac16323e716240cc51f1a08a1d2a8f7c06f011147b62f08672a327182483a514580ce464a031c063228947ae2e686b10c4e2224352919a887f10fc29c51e9822a04128f3c5cb0eaa18a2873c03921cd47962e8839aa3c713041d547678c021d9c32051e184ee04128efc0710119468e300875f2345440e8818fbd03da3eda8abd15707691e9e07c8035012a1e9a411c4c9104547762c2818ca3b7103c05051d98ed6132a8ebc1ed22c147468289190a37b17c41d9519b80c608b42f981c8a32317343135187a2a64582873c41921cd45768829110a2b717841d4514b8752132a8a2d1d70bfa08b48825143a03e21b2882c839100a0722881c20303d23ee287ac60b03b5002e3e8800aa1c718441e250e18c0e452a41ac0691069435e1ea9142a1ab17cc88250d18be6440a85fc5f3237942262fa915aa0ff0fe48ae47fb80ea1fea839c1a7211141361c391d0a0571dbc8c848c180d6461a45ac381228922a6035919a8e130dd438448a1834242fa44ac77721a9224e3bd90e2910b4344211487d8ae2435a43dc45b21c121c62ed90f490df41cc83f416782a6059a0bbc15502ed05f60aa817c836b06840da41b3834206ca0b4c15302d105ae0a9816a82cb054c0b2439786fe0e5a0bfc15502fd05ee0aa817a82f305540bc41cd834607321dac381076907260d181c88f2f1de43cb47938ef21e4a3c8c7790f2121b63bb902a904b1ddc82647898eee1e221dbc381076d1e2e3bb878a8f2b1de43ca4811904a20423f8c8250fe11f9641287e48f9720943e5481990fa206240dc87d10f51f1e40d87c68f5b21c43d6483790e220da3ecc8710fb1210e44a88429077225441d47c9912a1f22405c8a91015205e45a88168f5722d43d5483f916a20fa432c8c110c92036460880c90d7224c45045a7910a169a28dc86f0a3521a6434851a90cf21ac28d486590ca146a40cc86d0a35205e433851a863f206418f47ab902e0c7a005c7ab00151eb63d6800aa3af17f403584450765475630483bea34301948d051d380de46528b0c06b22c144d61c4913489331dfc24c511180d64442864c38b2191436e2bb90daa1cb07f487247a9870e1ea21e0c07d078142b61c390ac820b057c08246cb8efe1b2a10bc1a9042d1e6e3be879a8f3f1df43cf47a18efa1e820edc1a703b507660d381d888230e2c208417382b605ca0e1c1a5038507060d281c0837b06940de41bf834a06fa0ebc1a703ad0e9e1c383a6875b0e1c1d6478d8ef61e321e2c38907890a060d5828089430e34250418d82ba0632440c34911010ea61c383a8874b0e1c1d2508580f64212275c60d09d5457e03d915ea1bb0db486e40c38efa030a851c3872145474621a83a8a3770ca419182de839717cc0d191bb0395473e0399092a20b07b4882518380e6441e304909285cb0fbc1c484e505c940a62f0918284830da481441dd80e2069c883860b047609040ee51cd80e245b2402c81b1009464e0f89192a3970dbc0ce41dd83ba47261618334a38f096c59b510383da068c315822f2205471604491c3801e0362882c1a3045e1ab488251c19096189a8dfc04707f643a242ec6070c92171a26cc51b10ba13628dec1f10ea644548ddc84b0c5142160d382db210945468a88626a13f1d8484f516d834e45b2899c60d226546e643a8851916a21428dbc033010d131e30782cd0ec512e626384b887370dfc1cd51a78ede469a8dac1a30395464e0d185f32325456e0d191a1046e456a0efc07b034e0b6c0ef402f805e021a8a7c1a3229d46ce2608508a363135428d885d90ba22a443451af80f241d28d6c5cd0bda1ab4313516d8c1e45b28d5c223066941be03f906e912322443e34887900a169c40d8886a27b01f489e44b5896a14e2275c38900fa13ac1e250c58ad643128d4c5d109521b7209ac05f01f20aec269813522c1469e25f8508902b176c40a51a5830205228aec04701152056260915c8faf230440a831e8f871f5c44987c2a2df180c8b751a38d7e1d028d0c5f5089a0eca8cfc5bb0d4146762548c90a3370acc8b043f18086022a1e1c3890c060fc41e15063834e418a457c71d115e20128ccc4c30a1942ee0d390baa32f010c04443ab870e0eaa8cac041011122b6020808a8fab22b43ea51938566072a8c1c387009a460a8c8c2a309861c128c7c295066944560d19114a31b05b40cb513d8c060e241f6913ca317060406b51898b6e16e4014518787020aec8a2916122a7454c41b51858f82021a8c1c43d0751460602d8086a2df176c8b7517f89d205328bec22901b113161c4860107da13128bdc16d009202ea8bcc7230b8d0b66361833485a70b4c16c8334a2ef1acc8b448af90362292441c8af1106169a44ec1a703b920b644e882ca2eb176c32051738346017488ac5fb222945c63248676a2df0f9431d516d859a07728b5c37f00660e6a8b4c6490d41)) (q (ReplayFast.packedGroup 6 0x4d2e173830ca68f11149bb8b2c9c7f0acc63c400b80160432709ce3f26964d1c709534b9c7e056c0ae80f101da4d2c715537b8d6e4a0271fd37500da4d3471f5379a6f230c40668c4aa6f3032459843f78d5a287a1d4c5e1008e0fdc1d45375a69a4dd29bbce69045a3ab28b3c64922cd38fe71f8f06a6eb3c1c8278e3fa6ea03ac71f537581e23c1a99dc32f064a4cea9b9d04f214d4dc675483d91d414dbe77e83d91da14db636f878ca6c70fcc9b1533b848e4cea9b5c15b02ba06629b2c30305554d262929348a20f0f24883936b07b60f549b2536b9c4e0f34711536981ce39929b3d36707b60f7476653679c560f5c7115087865e0c940b0815d01be421c89a5365a69e3b229b1c4bf07494d868278e58a6bf01ac86a535d80be0ed29adc64922114d660db8226a6af17841f983a988660ea29aac1fb010d4d269a4878ca313057c0b09188a6a716cc33d535187f21dc4320534f87ce441a9a6c15b02ba4d2e2ce8198a69317643b5863aa68f03b4729534582c205749a1c24301bd4d062b69308a67f1394170533da67a08d41168eb0a67b14dc29685250a66396c11790a6a67705840ae80dea67307847df4e9786a20dda748ce9703f207b47484e979d2e07847565337a09e0912910d2211141224e2ad8892a66b02ac0b446558caa19842e353338a8240cc3c553318ac61e3436f9322a65f1e043278538a65b06a40d38244a65704ec0a08028a65313b424b850ca64f084c12553258a7e4b62991c65f0ca6171a990c6e70df2171a98fc56b2516430c2c7531d8b6a16a4382485f88a21edc42f531b8a864c12945c35925154c662a19305262f417c2c7531588ce15a4989c543260a4c4682f8590a61f032c233817d261b1f9c2c947cb8f9621fa985c0b302e54c260be93078fce163a982c345014a05a27f8cff11ebe0f3c7fd530387b20f5c7b153019fe63d5c1ee8ff4a5ff1574376c6ed0f19146645f92cc882b146420a84aca5fb1cac126c5810f3d092612683230491225629f9071112935ee34c92f89a8335ec6ad82f31a8135ee17c82eb1af54bee2be92f986e21e8297bd01f252d4bd642187ec9b631b5436b8db0901f09cc40752f38c1e0762978c54110494bbe24f8104851b06bc146417f8af20d7c38a817ea5db01dc0eb52eb86be15e43ca52e98b02433a973c5e3037d4ace08392b2a5cb0d1494386d90fca22f496f52e38a961e2a934c6c724d105fe0958797202e05fa847c0c5211d06f62f181bca093412414752e18a7a162a945c56b2515229e4538876a5bf152c3c452dd8a96225296dc10709594b662058420a5af1bbc3c651718bbe45c2893c1cf224d4b5633186570b8d4ae62b892b8a5a70d4c3c952bb8aea4aea968c3430db21e22455c81b11554a162b9835f0e1a4a1494b52cf841a0dc412552cd8aee0d7c95d52cb8d0a1e52964c27505554b1e2f083aaa58b15e494652c38aaa1e32407c3570ae604ac388817f05821fae40787eaa583182c0ec52bf8d320dc4123807704954af645f879490af1f9442b52bb8d061e5295cc70d0f254ade11392b58bc60702959c6cd05550afe0e382bea563102c22952af80ee00a26abc6d30daa355a956d08b08a547c630391f0a5570d7c3c992a9a02e05f2953c60d077d4a96424844ea54715d4205929ca5431a3c3ca4e018e1e1c54700529fa03e209294ec7951092114a94dc5470da61e2294cc57525194a5e3698880a52b40f43c4481990322322949c85309554a461b1824a896712cc29c528f8e2a1e4a946c35925171c3c3c9528984e61f5a93ed27d08394a1e19f8545015604240b55285a07a1e4a941d043250317fc31f527f884249f642187e090c32184464527b882214e293cc8b91086108293bc4c30cf949d6093870b05c149ce3db8450a4e301f484a47bf810e1efc1da40378baa00da937c045037d0bfe91e828705fd49b62fe81c8a4d74434382526981fa0a02933d24d0669484603b9210a34b01d48d2526586e616143cf52638afa1e7a930c079220d479625491e4a4bf1edc433525d87aa2bca8e8c07723a1467e2da919ea4b7012c0df44e18bd2138292cc6c30501495e0ed82411139430603d90c0a4ab013c2f382a50381494e5d2845b1781494642d84d4874f01341d351e387c6478a927c5e900a60eb2864c09b219149363288216a49716ec2d58704a493173c2f686ad244200da07dc0fb053e048a270c0530755136e27084db0a7141361f0904ca29f17348a751518bda1aac2219150a31701d48c552478b3a14121fac5db07ea4132411c05110454136026904ca29f0e6c1cc8545092a108442188668bef17dc8a7524582da44aa921c29f038148f6143923ca48301f484c523f8baa0e621f4c60307d148f62e981b2902709d417042ff90260bfa91dc77107fe190a1f4c3e9226948e6301877107da190291bc61103b548d62008090a4670acc57752318796018a917c4cd0b3a142a916c7d50fe545468a883b284370e648288626806f00dc10d81b0a457019c15991b4a45300fc1e681b3214a44b2913c27506d20b82912c5a9037d488e2ee81bea4431fd44458626a43f01ac2fe914ea20b44141da521d808a022a90dc5d5036241541cd52198bd2070290bc5e9037d0f0e03983c2a42b0114044521380da022a8f5c5f323d545f62f981f303914596352917d22c2) (ReplayFast.packedGroup 6 0x45e2719c3730b0a030c3cf869522f138be1b991dc887710ac21d85389c57177c9ad485f8ade125442f84d69c4f00c42e790d69c4703f492c4e1d80ba45f2264c0510991384e038907e9c1318043b286409923324410281eb1f11324679381ed1e553216642825b19551ff632487a78c121a7a31fc5df229914de2f7874f0c5114ce14581b28a5b01ac8a8444990524e62192c4a9051632420e4d159212505868e081c880c70acc0e5402d8ffa00b403983ef0a6d00b63fe85330a6e4d34036802d1dc603ac730402d80da39c474d8533005a4d34038806f00ae4e540ad816100c6384c0759029017202ec7048ecd0432104c7df85cd0a59018e1c08e9b079a0f447668ea91d0e178487c90290346466c2608e490ffe1e9c73d402da69a1124773802d1c5e14cc74d832f064a3be429b807100da018c9be8245268d14de45693748a67112474d83c90ffa0fec20093950a663b9c77c8063209e03ac734406380e201b475680631cd114ce9c78e1307923a6c0ad8161017202ec10c84130a6601c403692090b9e14b47648ecd1d42018c72f453382b6058405d84130172086429985cd0a5a413c70e4533a09e388a296c03f1cd5112e0359088889300b422484051c7511262eb84490896181431f444b8892175c9408e13089600340ad81610a5a086405c452d8896003402b87fd272e40a40368e9b0a5a056c0b080b9044a389a296c5370a5a14942998eb11da23bf47759231214d389e70e8e2303621fcc35285f7270603ac72d4e239d9a03ac72f4e1d9f7e03ac72c47fd805a38ea0d8c03f0baa06c2225ce9b005a4dd481487fd00823a9422547fda6ea40a422485d7005a3a6c9c99189269219cc21c8e1c889300b43fe93750892010471d4e1da6ea22b422547fd801a1124709444b9c4e38ac7198e231c3a0f2c8ae444982b6058405c81518cd202ea016c02d02a20f249a690872052384a0a8ce1302a201e42244151871239949c38151065e0c94122844b005a0f240a89241071239949c3933d064a0cbc122802d079240a419587fd26e24dbc89982e71e0e0f6472f8e851dae111c15d8d0c8ffb39949cb402d9cca00b49cb8e12805b00b47798e130ffa112485847fd80f242c2225c60322ed00b622587fd005a394a225ce6508961ff2704c15b02c238223fece651c264e5c3fe8e1320aa42c40ae909b80ee446282ac32f064a057412380db21611ff670981510bae192435990550ce619d421c8225213610e42ff86b30c921a8411487fd048642c607993688ffb10e4209805f1d3603cc75493a324da1ff491f509b81e63efa82ace131cca056c0b080bb0ce202e2749c01d222539ae1cc9055036139960068151065e0c9473286051cd64e8412581da9cd705447328605001a4dd42eb86490d6639aa732ce65001a4dd40a885d72162003499d80e71cb53996749800d26ea05442eb8e9b21363a9473290b18c921acc2ff8e6b9d2a192400980150a4a4e7c34f4e65838a003499d80e71cc239948ae8e6a9d4b00349ba83ff1d49426e0069375009a0f247529087a10e0f3c1ec8ee2a10f3b241e98ecc9d4b1ae421c848a9d2b19cc05a86749d270544006909b01e63c1a0a8c0831c2605441e490291d260f541ed93671d924e5c0069107210e46120a8c1511d27384c0ae8e93001a039c88c8e689d2703cc9cb8ef882a303cc0a88e131d263a54752914f1d2a0e249c39345009a4612752ce1302a203cc7498e9507123a949c3804d24413a96709815101e63a4c74a815f02c24884858911b1f7e3bf475485cf1d494886827918581ce397a88dc5e120993a569d1800d22353a4e07981511c263a4c0068079272e4da2749ce9501e60544749914fa29e413c9b4514f865e0c9499b939c9d273a542e6904f01ce396c7498ea580ba435274ac0f302a23a5403f832f064a413c12592369d2b01fc9a2934f26d13a4e29b852d0a4a14cc9b9444982ba44620a8ce1302a21124015844b806603cc9d244499d36056c0b0844b01e602ec9cb80b91d260864112882f08923efa749c41327324e8a704c2250171112e74d800d1d26112c2098e0910524e6407993a29d27012c0068e9b043238243fa88a101ce4d82704d18502c2057402f805d00b23a949a18e608897056c05f44498f6222820a8ce130a6e14b4292853301ce03cc74a8151214e3bf49d0939682a317c474d815b0d5a05449d1911b017e00ac026804b04323a4c2e7922082a317c402f80a31d3605440ae8033235a17344458889105243b41cc83b3076a104c22584492236453c00691191c113a5674d815b1dd63b8c21c9397271602fc015804b1d92086474a91ad214a22829d2d11b274710e421e8ecca7430034827539f824a14b4192879ea73317341cc43e187c24e629cec6490c121ad4350539ba0e21e2a9ccc43321453a6e74d8e132353012c9cc4e9b9d2238ec0fb8e9a905b20b48d453998bc608940df53978872446a748ce91272b00340209374a727057c0b085bd0b7e00a2748d38f011201c489b8e90a71f178c9c781bea723181c350538f844a384a9c6c6b924754d8e2f29362a717013421a911aa7130f3c1d9538782be05840d3807f00514e162bc817ca1cf188c82890e6a7073bf42fb8ea8a70314b419287a0a6ff153c1a4878aa03b40741bb537d9cd20f44730523780fe48da9bbc54f0f15))) (q (q (ReplayFast.packedGroup 6 0x1e4a5eccbd919b1495e0ae820d0efa4a841209257267601ec71749878b6616a49f14693a80a08348238245130e06640ad92bf0cc61a5c34994091d26035c010802327ad4f361e68f58a57f501c57e4cc1801a005c0dc82270cde02ea547c35f2799261ea02815d208e2f141bd83070602063c6608987257e2a3a4c3c15d208e261ca03c26d1781261e4c38cd8998305748238cc11226243c9eb502da80e38f481654098b82170c9eb4cc18f1e41148218b5f11662f6481f8bc317821c3c30f900c993f3d0c0f68f6297b3327c5ec88c315270d249bb49878efa261c5ec8de90cde3302547ca93151e4f5a957c06f255d501e7a181e11e714eae1a4854f2755501657e82591665500e1108334a80338f49ffc0e71ce94ff645888bf1d594fee3ee8e5ea77f4efc7a14e85853e3a128c4c55d23114fe67628f13040e38f29fbc3350a6a02827bbcf2d1f3a081c7c74e339c663dda9fac63d116618043ce53f38c021d0a9f8c00f01a94fbe2508538a75f15cc1af8ead02564eba9f6c35b279d4b7e1ae92b899830d240b192df208233029f5c29906694fa60db8117054d471603691c4a7ab02c49ea53c5a78a2dca9f3d2a121824cec71753e58082089a9acd35901114f8e0db8e95044d4f361068245208e031433f93cd27094f8696092f30f394f7e03791ef27bb00440a653db83a2091a9ecc24b048a182c038889ca6b346549ac53d78cc61a4c34b9179269f1dfc9a753d582da02b49b082a6a7a7005c05d53d180860aba9e7c68523d64f3680b92ea9bd30dc46f453cb8e5a49929e4d34d016e0a7c11353c786de409a9e2c26b15f94f0e0588226a783050c170523f8aba48fa9dfcf3903ce3d8a7a6c275264a09043bf8f4ca77b02145c253bb802a44720efc58506e6077a9dcc32905594ede19e8788a76b1cf43d153b38dde3caa7a6c27504820da43c0917c9c6703847a64de98d3a1a6c9a74dbf81861a447194c079b7e301c22f8de8a6e71c7c72c5335a05e0492950c3710d3a091c307924083bf077c9b99240a5330cec72c4cd78cfe1c2c9204cc98aea4a8264fccd7193e4a6466452bf8d324afc99a92cea57f0dbc1068699257e49048b69046a7630d4494053afa02e05ea93acec924ea05ea9d6c1ab26c133069718cc0a11f4bac8479384a7571e2c8208e5ea6ef407c9bb53a986420a9a9d3c78104220cd2992c1b90de60aa28f5c57926493a6e74d91eaa69b02dc9a653a588c60ec422853a386b605f29d0c15f04ee409a9cfc54f06924e4c0b3536981a64da29cecfcd1f620acc7ef5397822e4c2a9cac0c906b647929c9d04111014e3e3668788905b1af43a7882ca717450c3f453898dfe0aaa9a8c111022e00a2863c36d04ea18e486391310e5a4d4486e86910d2a499416f82e11d2644240138148a70f14740b953838a9648829bec3290532089a839c11b033d077e0ef907300ee38ba9b9d21120e601ec0c6537184de2f02197c329065e48129b7c32905514da60688028a6cf09e4365482d905a429a9b2c2a90556013c0df50c784f21b8c8634bf58a96153c5fa536184ee00a29a8c6f30ee54d3e813903704f2171a9a6c56102e54d268d482aca4531cec9144c6f84d609946375347848e4cec1255345881a103c10b5205a06e481419a5343809644aa99ec07722d94cee03b889ca66f18e435d53358efa036c1b8820d1ba64afc88c533384f20cd2992c0c902f905de0958176a61f16b42d48746a5bf330472c8bd8a5b3022420352d1a3de38ba966c04d07594b2e00f814c990309ac12d8c80a58f1b142e352b388721232957c06d1c5d4aae03881d69ba70834016902d044d301e6e980b7180d4a3e04e8216a503032c2bb817ca4db49949c880c2a4930a4c19a52418b0a0dcc3d1523f823605ca918c69d0b8d48a639b85c6a44302a490dc45f25b1485e1a69032a3d71eec1bb51e58ae605f28f1c7dd1cb147761b58334a38304ac8cdc57302f5462608d80b702e546162a7930490db21b42a79041260945f62e3917d03a20b7a8bec7270e62171a8bcc6930d2e171a862c77921893b5e2ae8ed68a5b0f4429644158a2610528bbc33d266545762b4930ea2a3175491444bd87ae12f28a7c3d723d53b3637a8ecc8ba70d7496545378b9614da299c5d30a65453602f9388a267116c992511b8bb64d42889c5792555441e0fc9248a1c700fc90d4eeb868a3baa764c5791d913ab61ac8eac9cbf0d2472f50d7807e48fa866c06b24d942c62a392d0a14f00f48f2509f868e4b7a844c4e9213d421e02891e2a0ab07b48cd504f871244ca45ac0691169388e14e8e22899317942644f8980a6485a795c5630f193c9e03f90e290bb0d9c867885d0f3d3bf696690c320293be629f84710b213bae2a693349dc7428c81482269daf46a42f181c11da304640b94ecd84ea046c9b24ec986be1e4a758c3490a9e1f7480f816725662202756c571251d3aa639387310ca93a962be836d0f3d3a862a493049d3715e480d88bf02f60adc3c94e598a9a3962743c56b0b1d3a1629181729cf7159c2a1858e9ce31a640614095a19a05ea005c095006a002a735c56d0ef2164486288730cfe406c89180c502f939a62c78e65a1861e4a04bc2470496025c9574e61867a4a6a72fc54f02d112e602884b9258d396e2c4819c9cb3029c0b44e5386e21a643ce4e498e52) (ReplayFast.packedGroup 6 0x422ca3e546186d25182a57c733029152b61399052a957013c11354a9867a1e2aa53c7250e5e1952a52c4e90e9543de30690f68f57082c19f87aaa9471a3ca3e54a186861e22a4fc04b02e552762da84e2a8ff0d84a3f45878b0e14e29b9d373250145f6010801b22f9526e2f18672a0a70d048299458a9331c7c9ca54978042006c06a5495813e1042a49c01f00320362a48c0bb044d10b62ac8539085a132a944c35525111b0e3618700a5c70d24971548f8d92127c140545f86c6517a147c273051d5236a4380f101e63c92a45cf9b2913039c7b054879ef203b47b054858efe09fc19a508fa03622fc84754698aea2e8a3cbd469208d04de19b9478826715c43cb4005826e00140995483a8b24104858548186ca0c2c1bd547f860a0dea376c55b0dd951f6205845f08a5414e0849052a8f703640c6547986a651de17c8376a8eb11a422754738cfe091a9dac36d2769483e2af878d0cb219ac90754718c06171aa37c68708a551b600680d8a7770dac9dd428986920a22a35c335013b08f404e512186b21c548908eaca8d319fc3858790a8cf1b343b95465839e0912a31c27d0dc21262a30d01b117e49d4194908ea8bf083454988c30fd2423a81ed035207a4ae2a2ec7e5117a40d2a2dc48f1f7d51661a085490212059aa2bc34d06ed423e1af908ea5c7375482092e2a3830d5c8e054558daa3cc2a29c6d31e6151464588824a4330d6495d50258cfe4d1a3f5c05324310a263ee901f204a0a2444042c1825615cc16087eb02f5513e3498b48a89b17643805053a0a60a42378c6f10b8d512e0258049054d51261a992baa4631a6c91853dda8764f7405e5447917e4b4aa22c5cf0365510e88c807900da101aa20c00d023d50fe155804f055150f63038248a877005c00680bca8731d147f354378046005405c54358af20d7c0bd538586be4e12a19c527031950c610980af23b550be33f80c5049150b62dd85b30e8d1a4e3499417a82e2bf209fc13f224d50ae2ef8674a853045c0ddc1bb055d509e3078746a53b18b494e54258e1e032c8895423963209945b954218352069c123541f839e449c03a8248a7cf16043d1532da47e046c9f342bd8fd60af2954d2eb06be15e4954509b8496426c123517d81ae4cb2603c2a727c606fa3cbc7150f2d1f5e13a86f30dc645f238dc7810e350ae645f8c070ef20d5c0aa901b117e4e1415c80c50fae08241254139827e04e4014541da49a01ec122541b86ae4a0215cc3590af23b2415c817aa6671dfc99954198092012c157541784c22c62926c24b048a182c44e50af8ab242ba04ec09d249950568ca8041002e02e2a09d03717b3158c0ad8bd90c92030a3d2c55f0cb22f62367c6cf0f494abe957808aa72f15849cb5411a32e46540b9540f8fba4c12322c6bf0c8a1bfaa06c86109a9502e24f8538946b28d451c8028a8131bd489253e7a7c6496c15352758af20d7c80d88bf24e94bd697a921aa7c70a9c2f382aaa7ab09d489251dd84ea477218fc7ef063d4d9615485e326c94f4e1bd83650331051e03a8146a78b01b404453c18b0606327b7c0a71edd4ef613a93c0a777160c0a1818ca727183c3a14f31a72646120fecf3b1e6207f47a053778fb64d661ae901b23d54cd62c2902ea53b183c3b95031a0620dda8e5c7111903125404ac57301291ff68ca804127a51a4e34987fd033e06749b58c8123960c341b591aaa3971a4c3fe902da766067a69dc5752539345e1069359198301b40388244994f22741224c819a7608343fe86930ef6329c9b5819f033a409c81b82410ac6320414e829b02e6199c32d8bd9198216dc34f934699831dec32d820d27864e849b493d52642074c1224ca79a761ff48e54c818ac61dec6408329194e4ddc1574ca785322172640c33504420aa25ecc77b24ca030c2c28607266922ce6408ca704b2345a42ec22502e51ff634993e31a7608341b183010ef6224c338866d249e4dac3339027206e46ac6e98279052e06643c6851d10ba1ff457e485d86c64f9c42e93bb04891ff60cc836306020c1c5ec88b30ffa182c66047fda6d6083412280d3232a12343fe8407277a40b25ecd36b041a0d8c1808307048e448c83193c500ee46542468407277a2f628d5c77b0ac63cac1518297235605caa03c2932805493e1d6924f009a089a9f1cd3b27af0d8c1bd53c3836e4f0a9e4c5b70b7a1a7a9e2c20d0c0a47ec9a3534f836e4f9293fc36706f534ee69d8afca4af465c0218019023d34ee34986671a753a16302863c9bd7029c0b24d3b84b209b469d46938d2650141b191ca9bab0d2472c4cd9840208140f58fc4980f19fc9754bf5869240924c3c49d0e4a1b8c9b3440388060242349d3c5280a0834349837b130e2fd40b1815b2792301c30581d3224644641138e851ba5301e1808307034e083444e9347003a01c49eb848d0c924d3c0dc822723f6301c57e8fbf03ee30267b181f91e712fd60cc8987831e5014349837b24ae0c0418381a7041a2f14660860b03a618148919359130e1aec334845717ea33646f58c091baa102c1a480a724fe396266cc301060e33625ecce3d1ec6409c0fc82931e71261e2db820d130e4da45ec93a11c7a08147894cc182ba083444e9347003a3304324934ea6ef05b4113534fa69e442266ccabf16be2f0c5d1834906b21c3c2ba93771186)) (q (ReplayFast.packedGroup 6 0xc9c12381ed18f13a260ac8e891c620f24a734159834a17740ac4e8987b20f2419883271df63c9cab58f1107823a24ab290631d5e0aec8c38f0d048e07ac63cc22f18f15596ab58327065a48ce83e82e69e4f0f241e08ebd064e0cb47448f271d5e0b740f79232a67f1dfc3be860d2ac93c9e831933f1e4d55c602d91b69faf1e043bf83891fad55be274877f0efa183c16d874aaadb1dfc3be860f0e8103ee02780faaad71dfc3be87692a9555a61e690a6a8e31dfc3bd9470aa9718342728740a6af17341ed916aa0ab1ab431245f7a0aa17dc77f8ee524c2399a029c05326ad3bbe2e58f0107c23bbaa64c77f0ef60a843b794c8a0a317343bf877b0542179c38394c909461d341cd90512a9551c615094c8a30f1e0419883270efa182493082450d4d41362f480ed1c9641340798efa9b131dfc3be87410e86133415891869adf1c3478f4d4997122d541798b689a8335046b78d4905de36228c3d187221d3836274874082b31e043bf838928e1055e0ab81591c1a068c3d655678f0214d4199852b0a463b64765838921ed34963bd874d0e9e3b0425f94da9a4734943418d229d573aac75183e11d4d46de1ed91b6aacb13943a5556387aa0f6c76555619dee557e77083cf1c79557626186feaab7128c28252719d8a1d4c78f4ebf89ce49c275dcebb00d63a7a3d3c6070d4d18ae3c0877f034a0e1c2f485c68be71e043be862b1d3e3ae42f991ad23223afc35487a68c570e243c085350efe0ccc2958523034a178c87b85c70bd61824aad8ed31db21d4c315555b8b9a46b431487531e2d55667748ecf079e38c2aabc5cd0b963b52aaac1ed00d60582aa9c7e51ba9554618393d6aa9f11c49cd554d8b9a0f34896554b8be618a20b0c5f302c154ae1a985412a55552634290c4aa8f11f40649542aa8b0d1c9cd4de98efa37a2aa1c56d0a82535aaa0c56d273554fe065846729b154f61799456aa770d9c3cf410b81f200f40855539a04e4e9c3505537879202421fec3fd0121443e2fe910eaa6b00fc0da553385e22bfaa98c073011d36a623c84731b5154162b59504a8830064a20552f86460deaa96c54f0b164174440471f97ea1c7c0bd552b867a3a1c661887510fe407c3dd93b70ea20dda879d0f3276d54a61b8879caa4f0dd4a7155258c060efaa3cc59321a651e2a91c35f2571548619b9476aa3f033c956551d8682059aa8dc35d198521760ad94070a4621726f5c54d1bd5431e18190c69c4f07fc713514f83da453a0bbc35702ed33261ae8cc88a6700ec299551980623efa735c35f1cd5459603a9164812f508404b539b8a824e6aa8bd351275a0ab2a8ac3591a1540c619d9030a90b057ca42551395ce4c7c56852bd8ad64af42c7530789ce4c1aa88c353069e0d34688550f8552208c153550d868e1e224a1c5410a86250aa85c56b0ada308a818d03102d131762b5856d0ace3172a84c5e50759534e06494d2a083410496e53a381924e8aa83c0e701c603ac7914f2181e603c4790530780fa0f12966d3070b213f5e30885c69f9710f49664f4783fe07947e54cbd8a7e14f465e4f459e8a0f347a34fd39fa60f3c7eb485d853e2172a82ce650b214af695e8872aa07163c83084d6aa0315ac96954ff803e004405e40ff81fe047aa7ec1e103ee3cfaa7dc353218953e6a0c911ca9ef0ca413a9346a3d3126c8f4449984f212628eec15d23b9538613594e0a9eb50643a447c38f8604c2a79c47329e311e45be4f3b8bb2177415443ab8bb60eaa734d05d0f112fc62a1853f0a7a2fc24a8c95112ea4c7c4b64cc58a7e4c7a661c56b1cd132666628cc3263e326266cccd929e207b41018f3aa9e333647a081e91e954fbe13b832d04f24fbaa77d3ad05560aa40d29350a9db09d41b682dca3d309dc8f454eb8bc649ba9a9c5a926a512ee2a085430a7e2fe224cc6e9093112ce25d84b2980715042a1853d180553a62f083a4a59b178496654e780e64872983c7e702f547de2b6930702f53ef63be827523ed3ede2b3858e9e672bbc58082f315e107f60c0810483c7078c7db8f3303ce07fc0fe4fb783c6081c0f881fc9e673ccc0f98fb683c73ef4a7381e303f607f2a73cfc503ca3d2a7decfbd1f7207bc79b54e5a20e3efaa71c589033d53861328c149bb3150429f8dd8a9bb5334a6e5361a06e4d8419a54dda9ba537e12c825518d15376671826118f5536e2da85a90dfd40ce730833d206553662b6835129af16443f3817ca9ab07b4866501da03a05f2a69c35b26814e264ac894925ba25c215fc355057d37262a0853f0a7a3722984c56d06a24c2235fc2ab0d7e4f8c9c454d184b609ac57554cf9036164a632c25b04d63192a66c25b04ca2c1a965c56709a91bc600b92ca8dc31b8437854c782ba531c0c65171a2e23caa37bc55b0dee1e32829c6d720a5532e19a82c3048953262f38700a7e301b49f8808aa98f0b5419a5267803e09ec933541386e6056c3be9412a97b0dcc9e592fd02990b5616a94bc9c6738cc7c7546d801e51b2a62c00f001a035a963d02f258e14e2a61d0b9050153069b493908f4b05743be90370f4952fe2c092f885830d5c1768273058152f608094bb8d8e0a02a5cc2ef1fc9528e2ba80cd294544860959120a96f33040444ed18aba02c476854b582e6495411354b383ce3d7a099c359026547ae1ae91eaa963) (q (ReplayFast.packedGroup 6 0x43b43e2802f1d82383c76a820309b238dc66d8e8d1152221c75a44d98be200cc8b5957126ba45341cc84950ade102c2a284d8805f020c12781a50bce49543158d0f1db239e44bf84011c4a017c017497fa1da1a943c0877f0efa25fc65c85c70c1e181c7518ed322221a3c8664d0fa4aa179c127877f0ef6343c37f84a307364d5c01e92351c31343e3b08f1e8d9f17c407d824f0efe1dec78e85e724aa18ac314874d0dfe128c7708ec51cfe00f41cd8827105e1a943e386cf1c7a336c74788a9143f221c75b46cf80be46da315d2550bce17c407d8083049e1dfc3bd82031d863ae473b8761007a1bfc251839b104e43b431590892ada3a0c2668069076918ae2f883af049e0c9c3be832d1d763a7c1da81f3099a38843a28cdb05b903eea648f1d01063c7ca6483e1049e1da416680fb1d5e188c73e8c790b5248d46c481eb1c61188e76785d1059a3abc03585fd03460e04291877b0efa14c408384a9214e132c41386a521da188c88791110c0e1334786874505620734347868b1bf21b3c6fd40fb8ed20b3407d8eb6859b1dfc3be860f059a1d0a07dd4c90ed2093c3be80fb0c56443c26687450562287c8eb462b8c5620ca50fc7ff0c5720a465046238efe1df43a08743099a0b348878eae81f71da41f0824f18f20a7c2d4830b059a48d407d8e310c563aba07dce3d1d6e07cc6c4408381f6343c04186a90bf20f8412794c908023b8450f8e311c6e17343a78623111620a4ab48e190bc631e250fc0831dc20f84789805f0bf217346db888f0f8a08148db40fb9a1e020c77094c90d5217e41f0824f143e336c04785cd1a22128c07d8db51c6e36dc44490ed1a4936de354824f040a189a692c5f91a4936d625185cd0d5217e43a784a90c4622248768e191a4b4d7426692469a23532412785230a62178c63c84cb1701287e789852b049e1c2c29883af09da17e42e68a1f0c46222c444882921da22d4688859d2ab64d5a688c0911c35343e0478ee101060f8469285cd0d5217e41278ec50ea6343c311888921da22d468893f89a4b3b1412785f90d52464444490ed116a17346878d111a4a46847478e751c7a4d7426691a5003e462a688ccdb1a21349678c8e8f1d6e336c8e894009a23221c7404d0f80d642fa66dc045080243a2041c08307c23c4c78c83f787ee3b8250fc70b0fd6532493843f78b9a093c3c0877b0efa46a42f186731caa104c01c8399104e1a940718e7523a21a8c75b822929a9020e04786ad07c2020c2d4808f049e287c68794c907ee36d466d840127f1343e2fc83e1049e1facaab8db519b6188c200888b1a1e4fe250fc3e1010616a404785f90e16093c3a68a1f2aae1dcc311888b1a1f20a463c8ca19e3a3b84ab48e7e98f3013c9214a1f8e9a020c2d4808f0bf2093c3c0877b24aa3b8473f85cd007a188c44588290732104c3394887808a10048ef408f87c23c4a041c3e10f021dfc0d285e30b8e020c0478f1287ef1c2c938408fa9920f84127888708020fda041c1a50efe1e042e3801503823a4c1f0808f0106093c3568a1f080238f2041c3e10fd6020c3568989152a07cc1818897913a3ada041c3e10106221e9fc86ad1311023e00a808f1c6246a40768e4a811f100404747eb9e261d3c78e43e187fe0f82315c1eb1b1107be0f7917287c30f8431585dd26f6093c3c083310efe0c9c0d287eb12fe171c302824708063ada3f5c7eb0c0a07ac75b47eb8bba093c3c0877f034a23ec2e3462b8bba4dec78c461b8c361a1c3478db68c3736bc3428daa880708bc63e43e1880638f2127c3c92a6e093c851862a849f54dc12783c907c21384ab046178a6a148c8d4844087c354dc12795610c2e20541f0461787c20f2430b86432352186a315c24f2ac1186e29a85230cd23e2435c84408c2f0f8429185310c2e1fac8ec4617865a1bd43b882aa87c30f84a9b824f2ab238c477483d300a63bea2f4d5631c520f3471243e1849e54dc1f085e91c520f340298e248bd3093ca9b83e107b60f540298eca87c3440471683d51dc9093e1e4824f29ce185a127c24f02b20f84767815920990f8612783c907ba186c2f4820507c117a63a688870c5617a43a9874f1a4a51c40298f008bd314ac1c481a50a461e0429a83330bd243dc0298f02910f1d343bf877d0d12552c76c46898e9a1d4c3a78eb928e23b521f0c389075e1e0429a83330a56148c0d28ee10bd21fac31584e11fae43dc141860909463aac1f08eff1e2e12fc78a86bd0dba225c35285f7a2760f0474543e18c5617ac82a805d11121a941d783e10bed186e12783af07923b8427084bf1ddd186615a8ca08c2f093c0ac83c91c6238947c487eb21461384344861b0b96185c30c8e370cd21bd466d4689834a093c71285e91fae387c31586091c6a14ac1c485230f0214d419990f71c720564718868907c238b2344c3c909c2128c31585eb0fd60a0c35584bf1c6e1d3c35e86dd1132222c0f68624849f0e243c083310a6a1dfc199852b064e148c3be832d034a0dfc74485cd07b6178c7eb90f70b8e17ac3048c7900ae01f403c8073077a386c173824f1c2e387c71c8e35057608dc0d18d0f1a1a34440e686890e26221a63cce8907b606942f18fd707920f5c90e8e1f0efe1e041c485c70c1214ac2918535066643dc71c8e2d064e0cb41e08e1b05ce0aec71a8e1f0662) (ReplayFast.packedGroup 6 0x53416582b11d6e01ac0e6911104521a2c3538f18930b1dec7058a250daa288247dc98509fe23ec705c3891dee0e1c00e80150116557a6fcc74d005e3a74196828305521dc41f88f131c7a07fc8a84985805e3a7419685b7003a36e44ed82a906061dc47898985113a36ee0f38eb69b7300bc74e8027002a0a0c14581231cfd36de1c5838d1e363c7429c4db5a8fa41a43ed499d936a09544ce4db388ce295a6d3c875203e42c2692c4730b213446183837a9a1f430c2c54cdbaa5e089a525c15b0aae13624d4ca4b25ba26a2659ca25083224ca4dfc969019226fa650c36321fd325ea6788ba97df46e42564a6b8b0214e2516c69912e2436c4e34419883217dc4bfc97f07120e2c1c6882d0b2e166c1e58ef31dee14e24bfc3870b2e166c7708edd205d17de20c838912fe17dc1ec83cb1eba0f245164a3987b64f324bfc97f070e3fcc1c483871fde10641e4838707a628b47ab4a31a0823baa516c01d002a022a50fc35b2a8d25fe22b85f7922628642c944198bee10644894887894a219220cc419105b16742cb859b1e0e3c2c81746cf81964e122fbca190832153c2fb464d814e49f22fbc82d0b2112f6421841a883323ec20c84bd0bee140448945f78bee242425e84fb122517de3c185af0b82128c37f891d070e1b4c7fc44bd8c9a2a4c4bf441991f6106422b85f7110e12f42a786cf14332a4c43a46cf8b1e1b3c2b484f1149d221e22b84fb110e28c225eca6b1472156425e45f7883217dc4bfc87512fe153c489882d0b1d1b3e367858e92ff115c443890091530d4c1bb48878aa612f2440c91912021174482482d8ad22412367c5690ace294a344c9010c9b116c48246238c4628b42388a568c47116c2328a3c8c2f119c4ae441988324eaa2fbc7dd203e2fd425488808be71b34083939e89b31df42be902e897b0e2c1c3844101464eaa163c2c723910fde324864d04950fae2d485b30ced0f8603883f08737016c1cd43b38b9e189a1cdc03126a90e5e7e584c902e50bfe1a385410f15093e3aa82fe83d307d47ec4159807e0e6a047c0ed1ca9014e5f78db31b7636e42b5952c805f023c7858053005d023e017808f02af0fec048408f81e646a40788e14807311142218e6c805f00bc0798038805f00bc04781591ded023e017808f1c5200e40178ecb1dd201140ab8ea7229e4f14731415780e2485207dc4471cc5023e01c84570c2e069407d808f1c4a46a42f183b303d238547eb86a90bda055c70f41e9871200e422b86170f021dfc0d291a90bc60ecc7eb85c70d5217ac3048e4d1d66055e0f684bc81f70e2401c84570c2e1e04198877f064e069476791a90bc6392c7eb85c708323abc3048f0d048e08bc595408f808a01cc04440399e1600bc77b8159007246a472580ed011e38c201cc3890f021dfc0d280390c12178c2e34039834a00e407d85e31fad03ee0f682051c3e023e1f594e6807300e4017824f06620c9c0d28ed30bc63f5cab38ea3048e1a2411790d118fa01741f58e2480730e2412787810a6a0ccc2958523034a023c8d691a90bc639347eb90f700723acc2f98f1720a214dc78a408f91121a941c487810a6a0ccc2958523034a023c2f18fd721ee3acc2fb8f16811f2224352808f07ce41f2047c331064e091c1278eb7045e387463e83eb1c7900be01783e080cb1e042ff877d0d3d00be0178617011e01942ee87810ef61acc33940659dc2055c789806507ee023a032c08f1dc200bc30b824f03d246a472580651c8203ec8e88397040a136470f439783da03ea032c5cd075e11140328da71066101c4149399072e00f42518e7f1caa05b492b41e99dc21aa412781e91e2617c42e690e683d300bc30b85e3011e03ec3678eb703d63adc07d81ed1c621d3407d824f03da07a475e809318f23c3c3f58e7d0c463c42367c77f23a24d6c51684451ce9023e0478f1889b301b490a408f805e185c04783b38f021deca4d408f805e185c77083af0d9e110c07d824f0f021dfc291877b0a6206948d485e30cf6221c1d992d5143228b420384190406391c63c80930996023c72784a9149d0ece77091a90bc6221c07d824f0b6e0ecc20c8203040a07b47238e151c8a31e404980450c1e023c72781c11ca20a0c41643b39dc2110c8d4802f0c2e221c2e680fb075e093c6d3840709b20e6441483b2910f03c472544d98bc646a401e80391c86136463c82031c8d0ece22185f5049e20cc1d9805724291dd61ae854119851b3e2ee84430f021dec33985dd049e1e043bf81a50d52055c315cdc11b4e28b431785c680cb019422291bc81f703ec77044d98f021dfc3bd81a52352178c72585c70c5e19ca07dc0fb07c300bc78540fb81f6055e20c91a91ca903ee017861715e9023e20c91a91c85020e0f68eb6805f023c01780fb0106093c315840107c238f476285cb0be2479c4458889111e20a487681571e3d0f86315840101f60f849fc41579dc2017c3e283810eea55c426c80331c1655bc0ab462b811e03ec1f08ec50c5607c450f93f88c57023c01780fb1d8a1d547088ee10b3a172c2f886cd0106093c3ba877b0efa0cb43148cb7197232cc4458889111e1504a8d8cc3105243b43e28c7d06b20d7c65084d9192e306c0278e3d027e022a2f3d0610b1900be047802f0b9a3b82017c0fb0106093c3ba86cf1116222444788290d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x16243e940df93fa056c16780df0ac2262c072854112e2297c1a8915c81cb27f406f815b0ac2262c3be89470b0219a407282cf2a7e0b3c132894881bf24044bd82cf13fa056c3be871d01be157481785650b02039422d8591121221cc4d1901b0d322792484c45b0efa056c8178565059e24242c840e5859e24744fe40df859e27f40ad877d01be40bc2c080e5123b297c52d895d14a60d444eb8fb681cb1df44fe815b01be40bc2c08565059e116c205859101ca2426439894f12c2406c51640e5953e29c44b68a7f0eee055424a920a81bf14744bb801d004635ec06f85af0b821bfc16789fd02e2242452f8a5b149e26cc369834f1efa275c7d080e50b21242628e89771af627f422d89090b221f9c4f2471d92f60b3c4fe815b06ea262c73880c30aba19fc4f6856908b6102c2c8887310ea41a480f8453123a1c7473080cd138d27b652d8a5f149e398445d881b08e6164a4ebc33d10ea21fc80f87bb1cc24edc412953d06ee293c36689d713da0ba49ea493386e224ca4b0c15b1316116c2b482cf0b2221cc80d894f12e2536486d80c5138e4b3c4d2825f1319253e2b4845b0b2221d480f8387071a39849db88250d9a54fc4b0894f0236132a4d1c45b0ad22a7c4b694d90b22031406788751382407c96e92cf134524262ae845b0ad20b3c2c88875203e248c7308908942b434c1bb4a0f88b61642500c15d131524fe49f8419153d27f6a9382ce926f24dc20c8a5e93cf0dcc97e49e594b625b486d89c093bf0c1c93f41e983f207a24dfc7b710f216324dac873132f406c8e04991a53e21d2167c2cf132e26424cec35b11d1265e00e802301ae265c46d825911d1265e34c8e53049245b493f49919cb60b3e47b801d004639c493280d91c5e0b3c93f49898b120674013801d004616147388373297a51ea4bdc5410a7e29124bbc5690ada25724a8c0cd28f9251e0ad8561205d24d623389369137119c4fe42c3860249fa0f1c5430a7e24d206ac62b0586008c2de8671042e16dc2d7801d002a076c0c7808903c6226c4a3947f0c7a03544bb82691311226e795815b0ef60a5c44d494782b61dec01385c10502226e1bc833483c7007400a8f2b0ce202240c785b703b616bc0df837b06ce078c44d876b19b1226e4bb897b04ae2622161c62b1e56158c0ad877b0b7a16dc2d7801d002a19dc0c7889b02e648041128951058651fc84180890ed62642161c5b7003a0b0c1bd836706c2420c0f1c5b70b5e007400a80890c7a078c4a342c3803a16dc2d78027002a17041bc833505020b0c044863d132303544bd825d1311035600e802301aa324413689be928f26444bd894727da26224a8c56302e608940ad895106f246aa4a8d3a906f5226e31585bd0b5e19dc795816d0b5e009c2e084c32056231c66d462b8cca3cac333818f0ac6226c0b98913132e4f5c4da83c906f60d841a5927f0f62159401380150986048c9d985b70b7a1a9c4ce853d0c561634439901b12a2276e0be928113a703244d9462b8d5217142de85af0b82115c23384730c561aea4dac027002a130c8cc93b30245265e7958563113605cc2d785c12055262e3be933490af516442b84ae905720ac7e98f4a930b0a04a3549338d32092a47dd0231d2d226e00a80230cca199c05e489786024832167c027003a0b3c8bf482f8abe4b5a415cf4507aa0f6c7e848278ab6132a3d8c77b02b6158c817471d936a096c50046dd84ea0c0415546d186c20b72345c45b1129174682f8592815724cc50a80ab132d129e2338a5e83430684817878d03cb056c0e6c8cf0832248a0d0c3871dc200bc3bd877d065a16dc01380150b82068425184a91b7239fc08f8123055207340f287410a0e3c7c25386d3154a1c3454144a78efa17042db87411e3e0e2477b8027003a29fc2698e8f032205220f2c02f1d3a0e2477b83871dc216dc00e874d06061dc4789889d1b7645420e6c1a10946009c00a83871dc212a473f812307123bdc00e81cd09f237e20e6c4cd005e0cb40d084a3004e00541c38ee1095239fc09182a91b7217441c48ef70ef616dc00e838d039a0f240f28a9f0da2129c2768f1f0d161b74419910f112d1b761c38ee1005e3a7401f877b0b7a16bc41487f521ae06d420982190cf51a2e2fc82b105961c7475b88a3106e443a253c02f1d3a0b3475b81e11315079627a802f065a128c0138015070e3b842548e7f02460aa4253877b0efa16dc2e086d3151a2a940f2870b0e860c04507837d86a6330a0f2c77b005e0cb41548e9d07120e342768f1f0fd6457c2028eb71c7a07944c641cd8ef6382c51286d3144106861c38ee10ba200bc19688fb034236e44ed82a9039a0df41e48e0a86fb13341c38ee1005e3a741c48ef70b6e0e340ac882721da443c75b82cd218213b20e6ca710efa29dc2db85c114ce1d046b741a191f60e1c770802f1d3a00fc2e883891dee1df419685b7004e00742e0838d0996068414182a9023607341e484f102b21d04413882b105e3c7c876889b0f621af445a81b30dba3a3c3f5814d0596101475b81e51c7907363bd8e0b196506860d081cd09e2382c4e941cd8efa279c4f285b70b821d046b789de834300bc74e81a1070e3b842e883891dee1df42de85b706fa009c00e85c1050e3b144c283c909e205643a0882721423c7c35290ed0bf21af445a85a71d1e) (ReplayFast.packedGroup 6 0x15ac69245f79a1e4a2a2f4c6670b81171618088128b83238413088da8b7b150c467459ba81e21d22abd10303ea07e40f08fc4896b430c970444da0e220921c4c3670f390e1e3b5840683cb15ac41340c18046007406c802707123ff480280c11f35078e1ae868f019a34ea0d0c7b30f1500e62cd8597007103ee1e883dd1e9d00e601c877b096900e62ce80270326065400e80230b2e035c0f2902f126e03ec01c8eff089a399a07dc02707123bb407d8ee4818311344e9895c815753f47df40278156244c0608195004e078c05589130182155c0ad85e9205e16f43c185af071217041c381a11dc23bdc78583cb0bee27da013c1e30156244c060855702b617a48178027090e17144fb41e38156244c060819103c617a42de87830156244c0608557149616bc2e0897f145206842fbc4fb0a021bfa0f1c3530b7a17a405589130182155c33f897f03421b342fb88b1117e078c97584f512ad17de19e87868bd302ac2cb89128b8b009c1c4801d002a0e1c35b808b0bd116f649180ab122603042cb87b0834306846db40c1804e171406044a783ee07840fc8f40818303040558913002a008c2cd85970176129c2de85af0cf5129e00e9375205e0cc41c5c02f044d030605589130b2e166c013801d002a008c3bd8667205e03049ba41e3a5d61e542b88964815702ac2fb41dda9624a02055c4a711e20e2430b8ffd070e3fcc785858926d60e2c01386a9002a008c11481e3031e02ec7bc862b27ae1acc516900301561734aaa840703ba3f32315c3630b5e005410693d7044e49240e041e3804e0d8c30b88f11e1616249b588810ad60e2c06f867f003a008c0f180d70c5625ec9eb8591105a409c4d445f791ee23c4440838b0cfe17dc48048f187161a2244dd55d054d220601380df1255209e2b48a62871b0e241c688f1121a160c0a184ec8f4b3f040f68fba8f3315ac3c847538cfe53ea2fbc53f29f513661ac90c4894f009c06f85bd0b6e1a9a1c5c4a70826009c354838907160e1c2fb86b30ac2185c2208ff31ffa400c51685f109b246a47df46178d6a009a2fbc0270b8b19940e645039eae140c7ae44d98b9a00fc0fc821a894f136401386690cca037c3a984a70b8a230c80f85410f160d1c23389988b8b19fc975861689b3009c332866909b224d40c785f7094e15042e2878a8bef009c26c8935031e037c45888bf0bee1d4e2338a628bef19fc2b5879506a6226a2e2c33d068e265226cc0270cd219942c485f7004e037c55289a50ad64c62013c4d912264f244eb802689b34f242e28553005a13622e2c881004d05260a485c5201a1d447f145c58e9e1d547f341499fca403c3a9900a804f4f242e281491402009c3cc8a4b03391e662e285bd0b5e19d49e48799122600b452b4799a79217140a48a01004e47fa281c3cd1ec512d6016902e829316f42d7892d0ced009e01385c50b7a16bc0a489490ced05260a493c912260b3c2e284b50f320d9c3d2850d091a209a25ac50327921df44a3802d096925262ce8958928f17143ccc5bd0b5e19d2281d3c90b0a15f40a4c199004f4f243be8a4b12260b3c0138149128e16044138a4b12260b3c2818a4b12260b3c0ad877d0aba40bc2c0850a829316f42e285af0ced009e9e48a4b0efa293c9e487990b0a16042b2851d0b7a16dc3508a4b12260b3c0ad83670b8a1df4013801d00460dec06b8507029220b419a823b05ce0e1c1c6830b0236224c26586cd131a15042c5887310ea406c80f87892a1a0c444cc92811291263654d89a504c62632416c15b0b6e007419494cb194d17169e4877d0b7a16dc00e8023105a056c52585c506ce1a8410689c714b628041bd80d7299649324e3d3c90efa056c5258913059e271c2ae902f0b02209c28549c793da4f242de8a4b12260b3c2d785070b0227f22e2c82d14a617124b8c9c712e1294e9e48a4b14a6067252dc5610919294e9e48a4b0efa1614527c947091917169e4882d149606749e4882d13da17142de85af17b219ca51ec56d0b1924be49784191319209e2db85af0712007400a8387104d20b64168a3d04da24ba416c82d279216f42db86a1149e008c00a80bb14a6067a52bc55509b1294e10683710efa16bc00a822706f6374c0e04a4f947a19c420c826d131928f649d882d1226150c20c8a9b14ae15a42c68875107e19c449d8a3d014e486a522c35f257928b61c483871fe63ff41e69002944b4c0c98048278c7a4b6225ac38b070e0e3425a84b3104d17a62f49558928b2a9420c8944944315ac2b68974935321cc43a88bf203e4e2497589a91549271e5419395138d27f63d8867293db0e2c1c38561016e11024acc5bd0b5e0e2c1c39437088224b62af867483c7078c2b590c50b220c441af8875125a478c4ac49e58bfa01ac88242cf81be16241c4801d002a0e1c4f2837314024bf44f686ed0abe123416792d90a0927b64f289ed031e07324f6c8f704de037c48c49e5920a162446a80cb033a008c00e80d711aa009c1b392fd029251fc48688f102563e124ebc0df134711f46d9498b86ae26260958c80926324c420c89c692c311f46d4494f87aa3d42167c76524c9037e06f82cf06ea262248ec40b09a2482a484c58d01cb210c43c40df93fa037c3d885811e56158c33287b10aca03940b980a3120214fc2c789050e3b21d441f913281cb)) (q (ReplayFast.packedGroup 6 0x173c78940579d8a00bc74e80631c7a07ec01883270efa0cb402b82b100ea01fc75b82dd028a01f477b91610ffe1fd491e8f1d23462204a228f1280ff015c762802f1d3a018c71e81fb0f021dfc295832700ee01fc03d81d5039e39d40c68ef71d260a1c78983d518fa032460d42879d8a00bc74e80631c7a07ec19685d90bb63cec78e955f050e323a03ac327065a0b7c03d82e080af3b140178e9d00c638f40fd852b0a62015c03f807b1dee3a3c03a8f1f09da0adc2698c9c80eb01fc77b8e3d005e3a743bf877d0c1e1d0c3b2874d1c4e3c4a02bc0571e3e01d4172d33f1ded01d602b8f1f1d6e3b140178e9d00c638f40fd87810efa17f41728803219a48ac1148e8f00ea39d411b87a71e310b9675b85fd00ae3c7c762802f1d3a018c71e81fb00621dfc3be90a105ca3c7491e87f30d4a43349158e8f00ea13a473a874b046e181c78c42e58ef61df43b0864522b2209c2518ee126ae3c4a02bceb700ae3b140178e9d00c638f40fd8031222a1ffc3fa923d1e3a210403e8ef705ca1ec2420cec5005e3a740318e3d03f600c475b8057222a1ffc3fa923d1e3a200c3e28e8f07360b9477b807927fd0b968ac955e80c73b140178e9d06620c9c19681f500c601b4038806f1cea091475b8e8f05ba08b471f4063805e3a7476281f5065a018c38382e50ed60aa457642e59d8a018c38382e5005e3a740fa85230ef60cb4298882d1e3a0aa44208e1307e2325464984cb21f921063bf83270efa0cb416f82dd0c023832416c02f0efe1dec196882c8e0f00bc74e877f0ef60a0c1438f1d0ed65132172c063005e3a7476281f5064e0dec3bf877b065a0b94383882d8bb2226ca2647079d8a00bc19682a90e0d209e3bf877d27e51c1e6458c8d05e6324a172c063005e3a7476281f50a460cb4298876b1e3a0aa41f8907f1cfe3b84265919c80c700540178e9d1d8a07d43bf877d065a3c4c38382e51dee220441388410e9a1d84416915105523c2c77086b107a2018c0238d5913a23adc94e874b294e456a420cec50e0e2204413802f0efe1dec3be832d0e8621042d494db119f44a426182a6910300bc74e877b05060a1c1428f1d1cfe1d8493b48279e261c1c1728ef70be200bc74e85cf1d8a07d43bd882710824524770803f079a06cc3fc87f52142222c0ac83990c4e128c20986a90c7d2106789870705ca3bdc762802f065a3c741548755105a356c1e88f0a904f0054789870705ca3bdc0178e9d1d8a07d4196874d0ec220b48a882a91e163b8435883d1008e35644e88ea922b51c1e7898ec524e2209c3b9884122923b840178e9d03ea1dfc3bd88cf1cfe130c44082830bbe1c1a440c02f11023a72467c02f1d3a07d41428881a2a241f477b48419e3e00bc74e8ec503ea0c9c1968eb705be0ad41f88e7f054e0a1464548279e2649c478f802f1d3a3b140fa8327065a209c75b82df0c31209e78992711d8a41f477b8827105b00bc74e81f5105a1fd4445954d07523b82416c02f1d3a43941f88e7e904f3c4c0178e9d1d8a07d478583d11969072e2d4874080c700bc74e85cf0efe1df41728ef700d614b478c86071b121d340e580630562529474747b1864e0cb438582df21d50f860178e9d03ee078471e83e11d6d1e566d88d571ab91ade23390128c4700b412045d386ce4f9a2e0c329054d16f63b286428b5f19e42f0844088332bc458082f915d90e3600a85e326b50b3e23e8daa83cb041c80841cd9992405c86d40df867654f2060c8531081005600a80c111ed03562418504818309ac46d40238a863a1c8698022807311f42c940278afa1e6a011c33b115100761b687a0802b00e448980d5002a1704060801d059e19c454f854103c9007606a85c1004e007401185bc818300e448980d5002a037c311838d0832073424680c08833037c2e0803912262a544b68aa114820d7c9e7853f1cd627021c6c0391226035400a82cf148214fc0f240d5804e0e3449580150b8216bc0c784190ce224fc0e680d48833037c2e0893b083219c454d45af8072244c2b580df0b82009c48c89011df221cc45f90690ba623a489180c5120a1a0ca3e40d58072244c23e8943128a19ec4984015802a16bc0c780391226150429d815b01be1704013801d0046268c06b91230d6e1df481785810b2621cc80d80d512e11ade01385c10046007400a818f0b7b035c89187948b5f00540c781e581be170401c8913004e007401189a301ae25dc89181e512d209744a641e58b2221cc80d899d13b5005635b8015120a16bc01c89130b7a00e448981e501be268c2c88873117e40ec49546b7804e1adc1c6c585219d0056013870b071200541c6879581be1e522e2c3610b891e5648c892b11aa4fb4474438d8e16009c920892b0e1e0e323c3c301216916de2b585d2871b009c385924112561c341c645af81be246200ac70b01be170401383632246083431586b7123217042db85af003a005444e81810b8a0704113911d0ce209b449746b780720662344c47d0cf70d74aa4462b86c6411a2f4d3bf094e08147e041cd8b8251fc01385b706c608349a340df8bd207342f4862b0072244c06f85c10cd2063c510867b10e6406c45f85c1004e007401180d722461a2453189cb21b625d2344c68912ba47ac4d946898d9e33244a6467b8d121642315c5c10072244c334897a8c2f) (q (ReplayFast.packedGroup 6 0x1604395879a80ff15042b58cc30b1e0c44734407d8a8215ac0d0404980924912018c031230101d63dd806385d6515a02bc1f903c23aba01fcce50196309201dc61b1a46348201bc03b1e26015c3b88075007e0f8401b802f1d3a148c29881e11d6e1814031913f0996142203ac03f00763c4c02b802f1d3a446c30281e11d6d00fe01d8f1300ae1dc403a803b1e26015c01b8ef7007e01fc2ed852b0efa14c43b38f1f00fa3a3c27684d319a901fe77083cb271a3c2a03ac03f00763c4c01b8ef700ae01d4300815880eb00fc01d8f13006e3bdc295853100ea13b403f807da37e38f41e98f0b07ea023a03ac057006e3bdc01d8f13007e01d478f807d064e0cb4669870f193a0b9c3028159a23601fa03ec07500763c4c01b8ef700ae457c75b8cd30e1e45843ff87f5007e00ec78980371dee01f403fd1372abd01f602b802f00fe3a7203ac03b1e26133403e80751e3d01fe8d391b31e3a14cc73f407d8efe1df4300874080eb00dc77b803f07621c34666403f80763c4c02b877d00ea13343b8803f1d6e55b465c8d6f196900fe00a803b1e2601f478c85ff00ea133401b8ef700ae00bc74e87810efe1dec3be897d196e32e489f85c71e3a17242ed8ee1007e1ffc8b082b10e2a1d2c78f407d8cfe07141988327048e100a03ac03b1e2600dc77b8057196201d478c85f500fa20e44028063243e3ada031c52b0a62018a03ed10f076a3adc034915f1d1d01d600a8cb100763c4c01b8ef700ae00bc74e87810efe14ac3bd85310bfe25f465b913f0b8e3c742e485db1dc200fc419910f1d6e018e8af84ed0eca0b3201fc03f10521fd40ac86d9036500ee01b8ef700ea38f401d83cd07a23b841d48f0a8077015c0318769059a3adc01d802f1d3a173c01b8ef71b12181c9af8f1880eb015c0318769059a3adc01d80371dee17c40178e9d0b9e00c41ea8d890b52181c78c852d1e1601d4917935c80eb00bc74e87810ef620cc41b87f5111e22841d982190d5219d2031c03b006e3bdc2f8802f1d3a3c7c0488e3d00620f540318e8f116a20cc41b87f5111e228413483b280c700dc77b80911c7a0f540178e9d1e3e00ec2f885cf0c2a018c75b807d225a0ecc3a687eb0d5201d203ec3d500be17c444486a521da38749ae91bd099a03348b28e7480eb00bc74e87810efe1dec2ef942b0dfe086425184bf21c63b82031c0371dee015c165801507aa17c40178e9d0b9e18543bf8063225a0ecc3f586ad1c563c62031c3d5005e3a740768e55006217c444588890fea43b4450935d0432133407986f127ba10e4785403b805e07e474e4037805e3a7401b803b1e26079c031403b806e0f8473f80751e3e015c0178e9d064e148c3be832d0a62180c89f8f1d055a0a2c88d8ee1099612a46b4913d0ee2359c38792331a8900de02b803700763c4c2ed9238807700dc03a8f1f00ae00bc74e86150b9e17bc03e807f1cfe00ec3fa888b039e3c2c1ee8e3d22921fac3588624839f015c01b802f1d3a173c03f8e7f00761fd444580751e3e10cc2f7802f1d3a173c30a87810ef64d8c3f586250d5247b203fc037210e16a403f8e55226a038c73a407f806e13043d4807d086a3c2c1ee8e3d00e622b203ec02f1d3a173c01b80751e3e015c03e8e8f00fe00ec73f85e1210d01fe3f987f50d4a222c89d85371d6e3c740d385e51fad00ee0178e9d00761dfc3bd81b30a660a0c78e876f059101f601b80751e3e015c0178e9d260e139c2d491a7210e3c7473f8537214a14ca01bc0751e3e3b8401b807d1c7a073c03f8f1303de0f0474741efaae217bc0178e9d0baa00fc3bd87c10f8a20a43fa888f02b206cc29b862909460a0c78e874d0cf9073e03e8e3d01e63c2a03ec03700fa3c4c039802f1d3a460c4568f19220e395201bcee100ea3c7c0178e9d06620c9c0e78f1307b638f40399183115a39548e786111d6e091c01b87f301c61a9473a913b01b6060474741cf9dc201f471e83d91e1601fe1f493fe80fb180c770802f1d3a148c196853100e60fc48a08e7f055a3c74265832480eb55ac02b4063a0fa3ada02bc0631c7a01d403e80571e2601fc172802f1c4e3a7203fc02f1d3a015c789807500fa018c71e807f20fa389c77b407f80ae3c7c03f87731e263b140178e9d00c638f40fd8eb703de1ec43ff83db0fea3b8487288231cfd01fe02b8f1300ea01f40318e3d005e3a747138ef720c601f4762802f1d3a38f40fd86191d6d015e03a80571e3e1d94413405780ea015c762802f1d3a018c71e81fb006201fc3b58f1d247a1fcc35281ef21763ada03fc0151d8a1c1c03a807d00c600bc3c0877f065a20b41548d5b1a8e278c15a82b71d6e3a3c30293070b8e3bdc2ed955e80fb3b143a6807d104e3c7c3a8882d1e3901f63a68ec5005e1dfc3bd877d065a3c4c3aa92711e3a1d0c32285a9119d01d60318e3d00fe3c4c03a81a700fa3bdc7eb802f1d3a3b1401881fb0562093c2ef8f1c80ff01d403e8ef70c22015c193832d098a4c1c170407d802a01d40d387810efe01f478986050bae171a03ecec5005e3a740318e3d03f600c4193832d07aa173c03e8e8f05c20e6c3e087f5110206ca03ec02f1d3a018c71e807505b649c4713407585623b140178e9d00c638f40fd8031064e1df41968eb705be0b742758ef722c21ffc3fa923d1e3a220427481b32346) (ReplayFast.packedGroup 6 0x9f4170442588621094258853891970044006814c916b087c16241e983d23efa414c369065209f444544eb860613aa40fc02f28051f0e1ab893a8f0f05749e34207840e55c2368c3d714711aa602191ee8ce70dc445a45f386c21e1a2e1c5d52a6908c61918230813710bc04d45bf805e3a722dcc369299516c60af926689d70da4275432b86564fba2b7c32129ed0fa60ad91aa86ab00bca03432f8ade4e9216fc30307d108d6017924884630cc419741618b020582116c58104570d9c0d441ab8a7e2bd40418665010619c40d341a99052433a0d3cae904d22bfa0b0c8030f3d05462c990c32a4502ee233847d1995020e2a08b02804b0d9c97e4021942a163a00dc7c310e5004e46e8013004a08d401680bb035206941138083016e008400d89c3135627244d883430a961e2c45d881b032a185c4dc401b82a223542d8802d0176069c2e18195031e525c16f870102c2006c4b3890d019239ba0b0c22b0462397200dc2591302069c12c801b131d054601680bb034e06540c7949711ca05444fa89e913e60d7400d415186aa05440d38aa314862a2400dc53f003505461aa81a711fa243c493854b0035008604188e50352069411380b7034e00840c7917b292e255c1bc89131d6e08b473a40838352069411380a3010502ee0d481ab0efa0d9c19a402580260094479408391964eac48f40578ef60cd2012c25b04d625e200dc47301064312009c8dd0b7e16e40d381a900360694009862b11d232843be82270d3e44640c786d0802723cc46e81a9034a004c11a88cb044e028c05b891f004a22e442188fd04d6152c90d89828027015c1748375002606a40d2802102c602ec0b085f3044e05444a4416191d60bdc46b40bb8cce02ea02bc05702c60dd4478819e80af08a42df85b90b62069c0d485c30356069411a88cb02b6089c05b86730d52207c123824522fa100c35980371d3a015c7898eb70792173c0c0816100ce3a3a40fc5bf0b6208d446581a9034a089c05b8673120a0dbc468881f067a247a4b2c371066925261378a96903f069c74b8949103e291c551901f0a9652a2012c0130036009401094a90a82152c4788a349293252474b495984e64482498c1e103f23f3a495c56b262124160d381a9126123a61b18912846b1dec48988e912320d2c495890506c6199c11a492b92b20dbc4958965140e096c4de492b8cce2462474c92b11e225a41b388e892d324ac4ac496584de09744d648e991d206624acc8f1033924561a08e58846b245449388e5279e234205dc0130042256411a86710175257635a824892b306a40d28227123124160ae877b120924c61b8893092af06ac0d282a6929b52648c245f38356069415485f3054d252640e901b117e24da4a3c2eb128b0cf490b878891f70cf417c88fb1049250e82e8fb6927f15049db492b82ba24aa49dc12b239524de9c2942f25d524d680f92f092631a64123492f8a82163a496c76924c924ae3be8373206d248e274850a9203158c0b942359202281c1348992845f15b41a3954e82ff1a3c067817e810708d41178f8a80af069c0d2808300ae3a6210dc3d70435246646b826111b9244e0d481ab005a0cd2486ca8713c21b54544490586ca40da16fc30505bd2406132826f134123c648088f3032a235c130826d11ba2454368c66911e10b7e0d3801b004a06ac1b082df0da1240613588d691ef121c99b46d1834e06ac36848f1802606a40d28021292123a60ad877b206d23862a08fb691ab056c46a48db8afa35ea16fd4af05bd23561b09036919f0f8485e47c58e721f1222ec45d256122d634c87a2915b541c7908f2901da3daa450c47d08ce33d244dc47d08ce2e92448c5891122494c5cb489188ca11c45c7488f816e0662445c24b076a0912444c8730d6d221612594210951005e00b800d0175220609582ef0e220d5c81048578a9a029c81848419b6a396241cc4790b2520de394869d2a5120ce858905d25c120c6367882d8fce1ada414c1250f3d209e8c7830a9047159c32a48038e721cd40e747f58ada4e8a08cc56302324c2a3d9c56b0a7a1ecc85847f3892a16348dc84ae871b0834122838d044d1fae2be953a8faf511c3ed40e581ca106a3e2c5810f351f0e80d90da8f8342e492c47b18afa15543cf81250f411ea6a8f90da8f4f1b5417c90f28eab152408488568a4b1e3428e85250f3e40dc1e6474b87a211fc41891bc8e834db4336865b039d0496303864902491c1e3968ea48def01e484a46e18c9218240e746a5aa860c449cd46558a7a163a005cbf50016397a314c4950ace135a29bc56d2599021e04388910a6d186e3a38fbd0e81026e325809b0821005600a94ee8c330054a8b45f5802a4eb22f8c0152981179600a93608bb3005437b45c7802a4d42299c0150dc104e600a81388a5b005490744eb802a1f5a262c015246112a600a9368886700546f44403802a4812197c015065d0fd600a8dbe87d300547a643e1802a48a204bc015012d0f3600a8e488783005475443b5802a4d6a1d9c0151c550ea600a92d4873700548bc4325802a4caa172c01526610b6e00a9322859b005432a42c9802a4c82145c01520f50a1e00a90e0849f005488b41fb802a44220f7c0151109049600a8124839f00542e34029802a00a20e2d09302b316cc208403180b603e43e18030811f)))) (q (q (ReplayFast.packedGroup 6 0xe047fe8ff322de400a40cd0cb09ad0ace22c88ff10ce12144aa891b0cca24840ea84fd032223e427b815d120e242c466854702a60acc494948304ca206447688df11de0b7c12d88e6856713dc48584fd120e15fc0ea838107061c1c9328d7b1386240c0ef88ef0ed2239c2318fc9019a217c1598fd492ab240c4d8846312a9260e3f48982937b276c2318a5c9303260423189029303274c481495593a6234a326c57507020e0c4c0445984de245c32689550afa35ec4a589b111a6240c22c88e693530efc95389bc88b311644d449558c9a07544eb8954930727244694955944e255450b83530196117c4c149d78c9a11bc4eb835311a6271c48149db92de271c52e49d792e629844e9c351138d27461bf838521621b6487d49cb92361fc449049c98d9e240a4e3c0cb1305252e1a783511295270e82792649383259c92849bd8d2a009a4dcc4c30966026c48049a58b561042326c9b90c9a26924dcc1d508de23e24d6c9ad1235011e02395308183106c06084aa9367277496b8a7c9363075447c48198ef20e141c1857110323ab24d4c0cf1305264e1b887b083ab26a44c9850109ea246c0ea89ad86a626ac48541d583aa248449488d306e61ec236bc6d70ea926ae1c283810ae21c34a0692b8935313ec2808993120e1fc448d49a5832223324d1c54f0a9229ca4d0c54f06fe0e1425586d31235264e47a81931325267648d854f06fe0e1494b86d321f5264e0ea88d2931b15d41c083830d0651d2326c37f07064a642a6864c93070e041c18577211a05f24c0d4490d064a92462c3810706117c2284869867a3a5a433c26f122d218693988668fe30dfc1c286d30a8e43ec73045bf9206037448b452b870a0e04287c12b09ae218c3f891c0812b1c441ab812b0129135628788612a4507560aa850109ea13ec485891b120e15cc3e188ef03aa24840c2c547030907562b98385070214ac26a905b118a0754a9189288a571c2c3868ea512510b763698547095507561b687b0830b0dfc1c283830eee1b4c9498868827304e406680c9189904e669580cb186502660b694ab024501061b5827502b6157408d923f0322063c09c8041131a53748f493a7016202b4014818500ee07540c6852b013106161b5827529ba4e9c4bd82dd05ce06144c088b50b7e02668ee80990dfa1ba40e749819f7a0f8437e8098830b537413a897b0e76061445ac693010631ec652891f195d061613a86010b7e24c445a87a4808309d408d923f0aba0dac0ad871b030a16fc8ee809912f21bf437482a1039e07444c0804113060b9c0c082490bfe17a24c1c6010bd126062ae811b247e09d40ad836b0e3606142df91dd01321ba437e81cf03a2264c8f482e7095250f20c2c139031e2bc209cd23f023615741b5826f04d60994a688185030226044c182cb0272091412480b1013231c437e86e907350616a68826504d626747668185247e046c13a815b23d22684254804b01620ab463586cd11ae417449f49a186d60634717852b048231dca958c728b7f1dfc01785bf055a07840fc86fd1d6e3c4c30281ce933b06443494999895206324cac91f164d264e4c1813892f348fc08d932d043e0a9a04cc09906d609d4156804b043e3e2409c8979099647a42d585270052085c069818c931f05d44bfc16320b1061613a811b247e25ec4bf818523d2263c05880ad00520dac12d826b190e08342549464931f25fc13a811b247e25ec135826518e925f62338ba8830b0dac0c08981059648fc4c1813904ea046c02582ad131a0914198815b0e3625f40c284110965263691f8983027202c40c794dc930726041658181247e063c1b580ad01320914a6e4981a47e09d4996944b015a04e24bed39712f925fe13a811b247e25ec0c78b7892fb02bc09c497b8df64d224bcc27524b60ab21eac3d51fea0f3c7ff43d587b60f547f747098e1210624bbc0cb261a05e20f1c91f0a26078a4bac91912e3417c48a496d9ca61ca439183a892d3152c30b496787060e1440b450f8a22143c38684d492af0d249cd4949881605f43f487ed107e1f243db841d01ea0f3c228493b85e60bbc59f4927969a0bac5bb491f86ba119c34790c4923314fc30b401386ce157c0094913860e1bb4090490f864240e2486c371208d241623e931291fb2d0455a8109170106a60fc90ab035106ce2ef864b039d06a60fc81b28027004c0d4422b802608aa116c013045905860098160919f004c46746e180261b82401c0131005049600981248e83004c3a047b180261ec230cc0130c3117c600985f091e7004c96345d9802617622e3c0130b8d14ce00985328273004c09c452d802614b2275c01309d5131600984c48953004c25443f580260fd216fc01305bd0f8600983e0879b004c1e643c180260f021d4c01307510e6e009839a864b004c19242e580260b9216dc01305b50b3600982cc8593004c164428b80260a2a143c013050d07be00981ee839f004c0e74029802600a2478c81f037d019e033916285b30b643c6432f88160cba475c1f71e8523a60f58f388027246410c801291cb15042b484610899079e7ce81e71f1523769808a2520060f6c7b048d78a821ada46ac47d2a89234694a95228e4f071c7c542d78c921aea168c1b70be9076e16b82d1066906960d280290426093c91281da886309ec977427d8e4e) (ReplayFast.packedGroup 6 0x5d426b484f8e5616040608a8b07020e0c6bd808f24ca29744e2894b0cfe25bc2b480cf08aa422c0be471781822442170c56908ca0b8225ec7170566213c4b1826f097a29ea42ac56914a1213e395926506ea2046060819c8e2f030453c8581257e35ec12d89ba897b39c412d89b688d70e041c18569089d106e1c28383072f05542b6920a856b127c09d811123c1001e15a80c106fe0e1479586ed0d9a001c5488a4914ea14f433886650956269c54e885110ea099c508847d031e28f44b94007856a0e5c0038a330ce219944cf826714f5001e79586ed0ac64b5c3bd815b000e16040288fcb0876240424f90b2872f1bb415a80c1097a1c5c1cb853d0a3629e42358a04872f1bb425e8f2b0d9a03041bf83850956213c8348397011e009420d867f140a15a440843979e561b341c2837f0dda12f4255885110ea504c0608a7908fa0e5a38bc2b50e2e29ec3328a328e2f1bb47958563000e00940288665141112f65178a6513fe11ae2c08012883700944fd4397947a258a15ac41b0826158c0608f2b0dda1b341cb851b056a504c003896314f215b443342b58826146c060837f070a0e0c5488a75153a12ac23884bd10a9001e36f85df0e9a16941bf80070b460e0439592fd011e0dc437083b322ce3fb47e38feb0e2e10744528fd1100a0ad40f891b48837104c060837f070a0e0c97f8f2b05ca146c366886309562154421841b08d629e442d8a9090c7299442d8a7488d711ac22d8a5110b613e4513485b8d2a023a408c3810706119422747d989ca3bd2159c56d056518a642385928a930e041c185458ad2114228dc0c10a1e29a42a28a368a1f14f429f8a2e89af0d4426aca5d08ce276a159c15507060e143bb8541102e21d4497412f81822444466812f0a7a1504483892105660f7e97f891a85670304488812f0a7a241c29f88ff0a822484335837f07023cac44986590dca23b40e782b311a6135449483df0e2223bc4678609097e3fba1efc0c112220e141c092cb10c6204444088ef0e76233c304900085670304488812f0a8224843a684cd282624a44d6818f11e904be060891107020e14097870b056504be060891107020e1409782b3a596416c43b8fb6825f04bc49082b309ae24a2159c0c11222159c266877907be246c06089110dda0aca26bc0c11222159c1c283812826234c26b836d0a1e23ba26bc0c112221e7433f890305c20304488846508b6245c33288fe85c30e041c189bf089d04be09788ef018224442b383850702146c26b812b056e234c0c7893d11e904be1708777018224442b3838507060ac42a489430eee030448885a50012001c1c285a3070605d4097818f0fb2163c90588f5114621d4189893d0e32407c3a887888a37030428d89108a9303042a4891085c31ddc06089110ace0dfc1c2838107be1c5448d88ef12aa241c4e888ed06060b84093862910b6214425684ab020e1b3496442e184ea030448882e106d625044694955818224441ef891b0ace3b34476895511ea24f417b88d892830e141c1894092ab030448887770ace0e141c1818f1287234c4a0c155241521861c283830b1e218443983150626219249ec541067a2182326c4650c9924e62a08943104923e640d803890cf0dfc1c283831dbe3b6c9054861870a0e0c010831b063a482a193c37f070614fc239832690bf11f42338a549077099c4cd422b8ab608aa2a4c381070a159ca81451ba0b621dc2c7446f8b0a004a028cfcb120201442f083ac883b1dbc3c6432792121072159c0c106fe0e141c0838324163b6c77883e30a0907561c283812596418441140c1864e0654466846f03aa15240a9883b064e03041bf838507061de428d88650fca213ca2c84ad0956041c366890b11da1b74159446f88de24a241dc46f018220ec2bc8573150920ee2378327032603044b1857112e511be193819508dd0f7e1ef831b13550ace3bc815310761c5447741d5856623d40ea8195125211be0c9846f11a520ee1c28381138111be0f789210182242c3bb81550fd61c2c1c283810ae623342a789c083ab0acc47a81d508dd12c60c7896283ab0c9c258891b120e1bb40ea81931076153c511896f06be26f241dc15311a61de41c283830af2205c4c144b1864e12c40c988d30702054c26a83de8963030448543df8ef20e141c083830ae21c348d840c187be23fc27780c1120d11661bf8383014e153420e40c188b20c9c27b80c10a8a12c442a819510762684430483b92820b7449e44b188b20c9c1bf838310861074053846f832a2332060c54506fe0e141c192c30d9a030222cc1d511f20f7c23788fe87bf13bc0ea83df143611642318a4c88b313bc0ea83df143613dc537845910be29b222cc4ef07be0c9c3328193032a257c49c81551346116452643df89ee12c44ce84f7123612c4430892110aa20ec0ea866506fe0e0447c891708f60f7a430c54906fe0e1425586cd25862482258c4b111990b761bf838505b912c60ca832687bf18741ef4459870a0e041c189c7019615dc18e8860864f23d4159c1d511f2240c23182b308b223fc277859d12aa15fc0ea838110ce12c47fe815d1d7e425403c818d064e10ea433c37f1fe50ace159845911fe2604332874d10cd2606481846305661d3448b885f8c3a217a4aac98111a5217e2ce885e90cf272c483485f86fe)) (q (ReplayFast.packedGroup 6 0x1b3400387170a860e141bf84590b1e21d442884ab0706054c905831510fe1eec18e846100060e0406f947703aa030c9328ef521ba181c1e3433b88c2000c39e814305ba29320eac9ef0df62732072c4610006279c26b80c10e2e146c292870b067603944ff81d514050cee38b89ef03aa27c2072c0070676143c292870b09ae12f438b945705d603940ea89d914e612b42358a6c895b143c26b87170a4a1c2c003833b097a515c17580e503aa29cc41d87170a4a1c2c07281d509ae12b43388a2e895b1c5c23884ac81cb12c4287874d0e2e2a044ee89b308d6157c53d80e51465149693280028a374f2c00144b189621c5a26bc4d70dda248226bc4d70a1f001c3bb87170a86054c1c283831216159c90544d793ce000a26ac0c111e912f600188211036279c38b80071cf6242a258c56710a9000e00188d28183030449080070e2e150c0a98777120615a44b3887511ad116638b841b8ad2240a060c0070e2e150c0a983850706118406084bd0456159490540c188c21c5c00380c10aca106c009859311fe21d441f84588183118400387170a86054c060838507020e0c90588671dea0f8c28680250a09106e2b280130e2e15a42398a2a8007001c38b85430006106c086c7771241000e001837502ea2042001c003021a156c230822d11e911862588928821b000c38b856d02ea12c4003854302c603041c0841b10ce3bd41f1819b0a1a009449440098ce253a2001c00309aa1bb448d4003800e1c5c2a1841b062a15b42c788750fba059c428887310b213543c184b10b4a0e142d1838108c214ac9658719113e1f3c44c800328b2241a001c0070e2e150c2d2837f0012000c1c2859f021a1b6c2554461800e1c5c2a1838108c229f496b88671dea0f8c85644d58e9a1354060850689ab001c38b8543083612f62ad837f0f1a12fc76f44b1800e1c5c2a1838507061de40a9856b241512b638b8567000e1c5c2a183850702179c96543c7a0ea0f1c03c8e2e88ef14cc3b9863328c6073a230ca6508c22772235c77b25ae1bbc28f851d0cbe194c29283cd06421b2c3cd869505b5118638b800728b204243ef885308d50f7e3978725039d0e5e18093d6864f156c3c642ef893a4d9a170c27305de414a16ed241092e16141cb8e2e85671cf4339412f8b060c940c640b3815e02cc01440e586fe0e0c29f847101ca3be2003c8cd000e1c5c0978541070a0e0c3bc856b24160c6c95e867f0b1e21cc834841b11a6063c47a825b04ca09bc47388df122e0dbc3349077120623fc06288c4825f04bc48580070e2e233415982dd031e234c17086650b7d0b86170835f22ba28aa170c7790a7e106a16ec8cd0566001c38b818f12de0d7c26a42b39242001c38b856b119a0b7408388f5064e0f7c15989070cca13c423082e108ee2952230c64d08c228721efc4ad0072164c43f87bb11da04dc1ef44ad8b26041c43a8851120e11ae1bf83850a7a12b2193c56b06fe0e0c19388ff0a7e03942c5432788e623fa16ec0070e2e11ac16e8a0908fa164c4399069131a27ea16ec8cd1202158c3bd8717000e056c0608327033a160c16e8497013614e216ec9010ac61dec2b5877902b60e141c182dd24160dfc1c0843d085e136c7634327800e1c5c23588cd0ad60c9c0038717119a00e427984bd0a7e28ec3268a2a88d72334003871708d623d433284b1007212f429f8a3f13aa0cdca3c847909e2284a25ec0070e2e15ac4308313123512c648085630ef615ac3bc815b06fe0e141c083830a1e01449058ec70136136a16ec53d05b911ae2b592ff0cca0c9e287805110cd0b7628d934d04ca266a159c37f070a14f45f786548073125c2ae84f10df6046c91f90290995001e0608911000e246c193853d120e0c9c29f803911fd046634a87c480730b7424b88cd064e14ec29f8007025e00e449082b30ef6056c08c866b1252160429c840f081a200c40884558b02125c1b98325248206341cbc4ed09e24982159c22d031e29244b9866510be0acc5304327825e2334003803912420b744668563064e08b40c7897308360c748ae8a60864f23d44668929064e21842b685692826256a193c2fd11b10c4e17c88ec85bb04bc48542b3819618a42a440398072242a0c2c5690d1500e6494871705661c5c01c839711a615040c288251176206c0c788d713f506160c2818f0eee15042c0877d02b60e141c189cf13fe125c08d923f13f6028c2b486b724160c9c43a831313f2407c9c7842c830b0b7442988b725360c4c0c28569031e27ea1cbca0b031e25aa01cc0391235023e1b9873d277900e638b8039011e0ba417988ef0e7a0db41cb881311d90e5e0a188d2811f1fc449e8569011e208440d859308f20b8652684f1142d023e19e85812a7a0ddc1a5879f0e7a27aa01cc5410b4a168c2cf86d50f4e0be441289450e4209bc45b88bb10d61ed440d888d0eba164c13584790c4d001e466812f0182001c494803908d6023c53c80251409023e3bb8541011e280c20d84b0811f15043bb838507020e0c2c0872b004a0b845048d7b011e49944fd89af0cfe254c2b480cf02aa497c22a42e1804a15043bb838507060b841cb895285c300943958541248219fc17089fa88d72a040128a0c8073030425e8a8b15021cac4278a9908fa00e4439906909ae25bc920867f08d6297226bc0c11516) (q (ReplayFast.packedGroup 6 0xda40058f2b0cda1c12462d0b11b2d21866e48bd3173a2d445da847310c1217e6e48d1d1a0a345442f8d12918711cc5c748a3966e12f45d348859b922d9498f8bce8c2f15042b588850c2e21cc12d88bf164a4a3459b44b58612354433e84b4913f36846e4931f1aed226614187830f6619f425a8d9a911b096c59d488984b62c8a441cdc91106096c5974883910622165c7891f1655220e30b887504b6407c8588b38910326545b6486b92322daa433c46708e6362a1c0cd651a120e046af486388ce11cc6e148619b4e164242fd0b120ba185a42cd5011192206c30b86b719750afe17a82be90934b0497985d288bb11cc2b4845d108e4b82419cd4b1a0a15946a644b5896a35e44248d54896b15ac25a8d711aea34fc6bb8473106512d62b588492516352c25a8d4e90933674a5c47f191d63eea258c41b0cce12c23e7c2c520f111862c481990447106c111866708c11f06163800b0736091a2c3cf2b05ca1db434b86ba8a57026c2c344d787c2394a1f4c019001a048a1e6c3cd0d2a0e22111c5a5032a135c20d85a50ac63cac2ef8195257e212448087cf02b61dec3c2852b016e088c9eb836305b20cd41f4888b018a217c62e87c106161fc4163887310b2091c834826d0cfe32fca3e8cc68f831f3c2d2947f0f81217e1b184c52135213e9458b5c9093106c2b1816d1092213c795485b82b6083404c80fd00ad216645f901b18ae24dc7024855884e1232427c785041a52d2422c5630f1a083442243eb8ac60faa424c849083619c43ae48498f9e036c9bc85a5032a135c2468f9a908b158ca5a47f18fe2164429f8dd08f9f063c2d244d789ae1f3c6fe483b819615dc3678683296104060808244905b394c394872305b5204e33683cc90230f34a9447f192322e4a3ecc0b10051100e33680c30f8a49921f5c7e706e2056c3bd93b30fb23cac36f86eb07d6131420191311c460a04a7f89008fb33cac335852d0dbe1f623f3c66d0e824db43ecc4c50e5254a23e7c4691bc11f1639184c48f7b150c29f8bf28f5b19b432d81ce88bb15a4066868708b901d619b80748f4f4114140479b9c0a38046c047518a9e4a6442b87e50ea222f49db47858f0a31b41348cd08f0b09b41308cfe8ebb1d7469b826919cd1d7612e825519fd0b4e16986c7284d1cae6ea905f12d112d623984b482d30d040b447218fea406c439856d0a7e349238cc01722311c5e40d86b68ce744e400246278ada19ca2d3c6270b4d1b6e4c886b68d1f1adc3f3941a8d1b187c17d875c8d1720b43fa46738ad2312a0f8cf8f1f1607c47ce464da6ee37522d1c56d0f7a1fd20eec67f019615dc0ee441b977a168c20d400b8efe42da001c0030015169e00185a68c53000c441462780061eb220dc45916e2106c31484b1032a236c0c98abd177e2b745d086270d9d18a65c98b7108b2065455e80a70a962e8490d95531089106e5b884590a562cc420d819315ba0d6c0ca8abd17424a04313c7e90fba46143348b1688372cc40ca8abd1726106c1a4835b26e62e82295c52b1661106e0c98adc87830f0420d461b819621022f3c0f11ed916fe366878488b311642d2cb710b4709ac57d459f84f612a20fec68d0f2217e42274111841a0dbc0ae866326664f0c1cd824b110a04449d082770a6207f222cc459176d1596a5188491991143e2b48ba088b32ef422c850f1742152650c88d68a770e742854533a666186a295c25d177114961b28d108a374e9ca6394930501135e23384d68a1f063c55e44d58686553a25ec46703c5116622c819c800f0c040034459976e1164258cbb904da2bea255c67f0c55116622c936b09562ef42a08add0ada2efc3be927f1ca62e8423384b116ba1ef4a0d44b195f60b141068261162d12ae5de84ab15b912b643988d68957150459887f5203622245d0445988c211646ff8c55095637f406e8de089571a4c6b5834318aa12ac69a820d06c619a46e6854b211e22c43c544ab897a315222cc461095612b410683630962116484788730a1d11662b58c570a1e11f443988bf27360c441a18793187a4f5c183830108b112b6256854109aa143c439901b23d61b3c694450f8a8215ac46b859109af11f46f144d598621a2462b44ab88c212ac10683630cd2135456e908f10e625a446b8dbc89ab19a41b1820d18b6373c8478873123112f60e68de08963316c70180dd1bc912b662d8d3927da380a255cbbd15ba2cc49ac887311ae2e82230cb1704c22bea22ccc590e1e310a22ac68f08b64a8a067c577019d106ea338788819f1a1c06790db211611721e3c40b21b6033c34792ac870b3ef418083e103724dba0a6c66d09890406080814c87074a6c82e8654829b01ec0a6438188b61a3ca7d437f88ca551219dc3710d32394c82386c70c1e0ea2189c35b08ca033caa1400784ea3ac4003410d867a4a343f1953c81cb08341b48a8f2666037e0e883a881830c8c93a40078fd2230c76494350e16049c2e2400381ca001c38b8a590ad2000a003c0df000e1c5c2a18153070a0e0c060810d2415030606f80c10e2e15a42588a5d13f61fc419d89eb05e607961a6917683ab200c22a40df8e2e106c26a80df000e1c5c2a1858f10c221d417482f306261f7447781e52591000e2308003000e1c5c2a18153070a0e041c1920b0186499477a86070fb20f1a06fc0c111ea) (ReplayFast.packedGroup 6 0x4ca4804807920fa3e6c7e6823705762c9201dc1630b1206740ba803b06ee022c82c934d016e22341b7827b01fa09fa1bbc08b269a02dc01d8589033a160c76886710226036427984f1038a0f542c98875203e22341bb43d588f2119c6d743779aaa368c9788da4869742c45da42078c6218dc0e7408b8076022c103813a8517119c2398dc684ff08340ad828a840f081c0458589033a160c0ad84970aba3b4427880370a7209fc0b680ad082216ec2d58701229509fe0ad84970b1206742c1855d09e200dc29c8ed1040e00ec0b18173022609fc9dd809f0c96104213fc4f129e6164c43f87bb0b1206742c18175061209fc0e290592a222f44a908b5084ff060427384c0840f022c01d84f3027507161b78998827721842b48baa824711f42338dee812f056c09d81410306060419282d5049e02b49fb408b8b12067409188e7024601442c4819d012e158c01d84cd0e9a199c20e84f9091a2584336865b07be3cac7d88ff320123f7c3b582b72006168445288050f8e45141038fcd1ec201c43cb808a824716240ce85630ef6160c0ad84970a723cac261809b02e5025e2b1877b02b6050c09d81410306137c04b8377001e10442dd8281274d04162b1877b02b6015c140865b093a49ea04bc15b1da2093c0e2805680ff0f54281403b812e4d3405b8589033a056c338807f024600ec082818704fe083413d80fd05170e2c19a427b841a0a2a082c67d0b0616240c6832106460d2c1b7810519861c2c365850d0cba0a2c24f84ed077209ea145c099269900ee0918097269a01fc2c48671016e15840ce858302b613e401b828b0076061c13f820d066a03f4399403b89f2160c2c4818d06960dbc0828cc3257a1c2c01d84ec851714bc24f90b30f26110201dc3e907e2424c84c85a9210e19a424788dd007509fe1f4949304fd048e03f8589012e19c49a680b7033a050c09d81810246010c27486eb0cfa0c242868e330516115c1ff8593029221d4493901f1a8e35fc8588d8685170a2c9a646eb8b12067404b807f030204ec27c86eb0f2719a424746eba69a048c145c043016e22b2082c5410a7a234a03fc589012e19c49a680b70ac206742c1815b092e3b4408980d909e613c426180370a72103c14586eb0e161394082834b06a60d740c684a91a36347468286d500fd04162b581050f261504464881b0b2611e42338dac8dd7160c32e84ed077a01e40c683210d9609ee33781ce81b305040c08325049e476a04bc0d90a7e15045cd8589033a09ec06c853f0a822e6c04b84f30b1206742c18883031a025c06c853f06de0d2c27894f10b2621fc3dd8b6b114654845a140d9812e3b442c4819d01b2060419280ad0dd513062c484c109e253ca375c5890dd5130627890e9098212247198f611fe63ff41e78d408dd713c48748489115909ee09d814302b6025c7688141049e060c0c08325015a028429a8335038b49647954105892e160c276870b1985036604b84f30b1206742c180d9031a0dbc1a593bb0ad60414433859110e622fc46f891f1a364c7c68541058ad6163c439887f117e1eec46c891f166e548459140d98b1206740c38097092e15ac2c18883020a036427686eb0e1620cc2c7951b10ea347480f882509e6346a06cc55d092e056c03c80d9013e14e42788036820b3b442ae84970b06056c10680d301a212a41459485020a0cb413d88890b6613cc0ad855d092e0cb429c874309da13c40e248838b12067404b855d092e160c0ad877b0a72027c32d8410812f025c25ac53d0a7e2e421c0c0b10649025e25a8589033a0e041b7820d012e050c0a087fb2499217e09d8325024602b40b985210141025e04b84b5070216240ce836f10d621cc45f8583031a227c00880b10e6708340ad8099044e05cc40f851f11321ccca5d438190d621d480f885f110652a41c0489f8b1206740c3856b0952083444f870b0e661cbc8128790913f127c2c1889989da13e43a0486b92321adc5c74741a0fa498482346eb91de13b225ac6670b120674246874110d63cac04b86670b1206742c18741031a0dbc24680510dbe1bac32d81cf09f21dac04884b511011d062c48097033a3cac0c38741001e003405880d910b624023a0c6670ac61dec0ad87410cb61cbc44486a329260ddc03c80770ed6184a444c58301a223ac254486b827605041bb80b1115a1e5e0588043120112d61a988dd096a0ee44b0803b29f512d6203803b25790dde0918029015a240213fd1c30245025e1bb827f096a16240ce93bb06d6050c4358873117e15ac0ad886711020834069800b0f2e4744444816d016210c404b4797861e1e5c1714889841a0744113921507521234a4344b5861212d444c889e90bf217c41984bd118a364a13fc3770b12067413f888086ef16240ce837711ea2222365c49d0d952226441888891eb1624473819c91df1c2c1be48e79e56492c2b1877b0b06056c47388ed803e23ae24f927a91cf3cac2b1858302b619b432d87050d82104404d88cd801e048c48043778ad609fc38483771042206c2c7437786a609ac1bb8337067a3252461c467118509fe106836f0b06056c3bd85631e56233402b925904fe007c24f8705134a14e246fcd95251635ca46cc8d91ac6018c6be48d986a654849458d4280c70cdc03148d39bba12f469947d9815a1f62466c15b041a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f7a06cc2b5000a160405b939701b207140b9cb2702e30964578416fa4ca1cd439c803482931f6448040b186a621cc74d887e814315ac26a40699276249a01dc27505cd00d6337865d039d00162c4819d0b0600ec15a8005016e4d348c4939701b201a401a818d0646476c2e3867101420eec28640a1800a00ec2c4806923121434002934d0076162405b819d056a4e5c06c8583038a01a401a818d0646476c2e380a1053e06e415293bb02de19a4351865d1d26052403881710e16180405881f10802043a0b8c4050c2505260408e33115a4bcc74284570292164c43a901f02e23ddc07182031ef505c62c48083116a52a466e416f8b6a0bbc0ec870b0102100420280b103e2043e07584c2814306742c1818d0646089a01ac589033a00ec15a8005272e061c05b934d02b6148400286710b12067401d8005030e4d340ad80a1006902c62c48083116a0df458240358b1201b40ce80050b0602dc2b0815b006a1dfc24e85390cd22154a4640358b120674002803b272e02dc15a80d900d2061c03b9189269a02dc058865d006a1cfc3378e92806b4624322830d006902c633786ff26fa4d2c154408b8b121432034c589033a160c00280b700760ad49cb80d9269a261c034818d0646060c8ed85c701160ef432e8e92811700149a6803b016e01a42c4819d0b060ad49cb80d9031a0c8c8ed85c7038a4eec11382a5053e13e4048808125e60764302877280d300ec00289870b1206742c1808b269a02dc2b0815b00f2171c20786690cde19740e783b9006e123c034408b8b12067401d8005030e022c9a6815b01430a6440f408b89f200ec002808b0ec21da401ac0350551022e01b8589033a160c00280b700760ad49cb80d9269a15840ad84ed0a5e1e4c034c4b9088100d69a680b726f900160028589033a00ec01a8583014205b403493bb031a0c848d4808a815b32f4666931f1935022e18682a680d300d401d8589033a056c0c3810f1e5601a410f829b00ad01a6087803b0b120014045819d056a00d405680b1005201dc03680c50a1a05b405180a102ea1334158806908fa119c23986671b8101a61e4859310f21f2403480f4821f16240ce803b056a00d405680b1005201dc03680c5011600142868583014207140b680a302ea133411b859310f21f2407a91a90b120f2403483ff0bd222d4642825b191254ac64340699f623e947df80ab006100162c4819d00760ad401a80b10b0602840e2816d02e2022c0ba8163099a01a427c83a7091253cc08580c50009042e7cd8091291101a63778225083a0aba01ac0a1011616240ce803b056a160c034810b006a05cc291890102b604440e28241036e0f7a01ac08b00d2042c480823702e6148c28f85890142067401d82b50b06056c0b184cd0a1a164c4398877101a1ed40b7818728da00d41f3840107fe13b4385810f044216248ee8335064a22341388da31af2347c15f88b4821f1c2c2c4946d1202372411383290b82093c15682e900ee1b342f48759116a216466f4035920208dc0b985231f4a162411b8fb101f23de42c98875203e21cc286828302b6058c10c80351f7e043c127806d290d043e8ee8235064a4bb430b4035806a3c2478283c91b9206d47f985d50b861fdc3fc87d12142043c1cc90a7094a105c87888650ad615a46f9416f82ea4eec1bb410b81161624034819d0b06028401d82b5022e07140b7810702b6042c0c3827b070208dc2c9887510a2372419483310422083c127841100ee14e424984dd05ce0c944468d9f1b46369414ec6d3095d06d61d681b50b5216ac3539004836b0f241d683f907c60fec2e490031ffa3d840da85ed21de4d7213dc19d030e09ec14e82b18cce123214ec06d2919042e2c4819d0b06028401d82b5022e0714034808b27760634191810b064a22341138d9f1b4636646d28d1f054a1b4c0668fa08517119c2398dc084ff3e6c8028ffd08963f3211bc46708e6219c431828b2a563712085c589033a160c050818d064600ec15a808b1e56231c11340698142022c2c4819d00760ad42c184cd27660a7427c85a129d201a4a7480c502ea058c002c589091253cc7d280051f6101a60e281b701220152002cdc9000a16ec5c6400581f253cc2c4848905063fcc13f8fdf02161f343ea800502620ac415b8069046d09fe3b8809111b908de6e48237111a0a2c6c88d990d6e102c4238544846f09fc11b4617911a0a2c9ce8d78853b00ec050808b0b1206749d98583056a045c0e2817502c60a746e485bba9a22202290c24f0703089c01793ea846f15ac732886a83070c8c0dc82268143022c2c4819d00760ad40a181410306060411b85bb0a1a09ec1c081730a4202840db86170c6206dc08883de8c630c94446828b1b32347c0668f9a8c2f10041f980548b7716240ce82370302168627c8589091253cc281cf9b0987038c7bc44c19fe21b444a78fe887bf18fc18682ae87030ad40a08183030208dc0ad8117049e028429a937d06690dde14e83259b92220430b888484ff0d4c13f429d911a416213fc35d2a2902860a08325049e028213dc15b1202045c795824f053a015a11bc0ad0701022e2c4819d00760ad42c1815b092e1574768804109e648fc0568325005207142788037011614e207ec5410a7e2e6a045c58921921224a798411200a3ec42dd85b30e86) (ReplayFast.packedGroup 6 0x2bd49718b0287ff1df453543f195522c0c94b8af887d3465c90a82ae87cf16049da43e3893a10ea1efcd31263e34321ddcd2d10620eea1decb03160a2aa43958af48277020c09d43bb98c2168c69e43158b261f2c07a416f8fea05240b792f118a212f46314145828a006215fcae7056312f456c42a9959a3b2459d4299aa260522127cab9156e528c563413d893a1bfa050c18f0532240202ecacd01962cb200cd3bb03321f640b6813d086100260028589004a0284004820d2aa20d8c9eb947f033205742c182bf0ed201748918ca10032075e0c68697218101763fd889880130284002858927a613e400280a109e60c540048671060a0c1c20e876f12260ac43b8851f0a3a199c02e9237049e075a02ec9610b121244048805d01560894154808516fa23f47b78ab480bb0244a4390031ec23f34804900711ba0894a8c805d010d0c5605080050b124f4c2798005004a0c1c18a43a796ce2d44a568bb485631c941d3401f803e0324158401f98a6033461c4011803e0044a49812e875b1dfc01a43a78e5e1eb21becbaf17962d2ca418ac086ef083495b433da42a089a192c497075907a605d81e8811b0834660808d008a4f92188c181033107a6a858083062216442d188731906322428c8c7e82bf057c84b40a189f2001405085631e5619c43768667031e00942c4849112c21dbc3b593d706f60c8ca5a822503d232f418885a315d5028627c80a082172b9c2d18b3a81db1aec16b86a681cf03240668ad881430014050818f0b12039caa880db0cd21224a79810a81cf024400280a101ce19a4a7985890912063c9eb80db2915039e27980a10cd253cc2c48489000a024401280e70ee203b404294e91ebe13040f6907d1e7d0c56073825905cf2cbc5918b3b0f662ce2076cb41171a2e2c3d98b8081cf2bb457c8b050f662c0a071c0e31e5a03b47b640e381ce038c792401986c6448c6508019208a410c38d81fa80330d8c106924d224600643d342a99e7e07b47af40a1800a162405095510552063c05b84f9091e027c17342a981420014aa88025031e0aa2188cc23182e19ec60f413b95d6168c56440a1800a028405b934d027608349eb82cf844e0a7c63c413b81424d3405b8005031e162406d84f307d20b3a050c15b000a00942c480a1041a0d8c0c7947f1122123409d8f0b1da20cd4a5b8f61291a039c84d8f9b208a530a177ccc123290a7e2f18226814300140128589053e224424686a301b640140508f9a85cf523408793f11f350b767e681eb1ec10b3e27c83f1091e22b2159c00b006904ee6e48891000a0d8c1068025059e19fc159856d0b2221cc847813a856737241598ae6859f0d8c106912321361fec85c873301324e1a15fc531291e0cd2159c56b218a13641888b611882553c62340a182720acc050856d019634bc68384d51a4d0ace06680c905650aa615482a48563032c69840a1987230dc6158c33014230ba154c8910562097415442b38d0a314a158c5a30a8214fc12e8dd68553313425e8c5e854b2cd459d8acd165a20ec595429f831e001214dd04929410a661f4908085172db406e8ad28037006c80a427b8b0235ea138c6bb0c5a0ea2058c33d0161093e03d84ec846f145432a4221a63e2f5a10fc5690816116c22842038a86054c2b48e59014e102c6f58315110e21ea0f8cb5905c22e7a0f1cc97252d076633f947c836f1604159416f987630fc0f18c2a8293313c63081e3186904162a1853d17d503866b68dfb28b2304a04fc46708f20b3a04bc15f2815001600294e2811f1df41068964807715b4a6b40058b12067401d89e7000900ee2c4819d000a00ec333808f0ce222442c4848d02b61df42c08563092e14e404d867102b61df42c08563092e14e401c8ed11202025c9dd806906123dcc7c684f101c24abc7a4409786e616040c0809f012e0b7420893b524d24e9a047c589033a00141b9803b011e196c2b185810efa056c33888ed02de08340a48e2f2776217c00781048293034c0a4837310b5053612d826f1669023e2c4819d000a00ec0b7815b06e60834999808f029a49020b7c03b02de09bc33381b584b62cd20b7c03b0cce19c45b78b6b164e2dd422e8b6c812f193ca4a408f8e6a1ce43d6403b8b1200ec0ce4069811e01a201dc005007606d424b855d1da2061c04b406980d22d4a04bc5810efa056c0b780c324ca4cbc04b88ed0be238ba0dac15b000a1df42c084970aba14e404d923e83074e443d0408f80d206da01dc589033a023c01d81b5030506de5b182f9167906d60028069030e43740da81b683731b543698b468077060c002803b011e06e408891c705e62d945ad8b59067a15a41c141b985d2001401d85890186499439a8739006a12340da886309d238bc908939d036f09bc6c141b585e6050e1378b6080770dcc2c093b50e7a4eec0a191d10075060e047826f0306061c0024183800a499439a8739006a0a2c0c1408f800a023c0da806921ba2d4a0dac005011e06d433e90dd06123f920dac1b51aa2368436c8d9a836b36746a986d31a9d036623e84731b1d023e00280d905d2023c5bb8b5305ea2bc206cc0d910ce164c43b87b510e641a40028183022206d45bc8b6d16d62dbc5938569019a1b4ca3e8cd70eb106d60888d1b04b232aa0c3c3730cae198c0b04183800a162424690dd061a)) (q (ReplayFast.packedGroup 6 0x433c303822b21ba00942c4801108b611c49298ab9174e0b240f88b448023001486e81df0b0208b42b190cf0456162400886b5091900460ba858106ce1e7c2668fcd09d213940088e2f1f623ff4a3685fd023e20d407c8fa486bb0d7422a443f8bc623c221bc53f141d0eb623e83ac872b159c1ca437988b60de21f5c82d07d50f362d983cc86ff15a41bf43f186ea1c221efc32912f10ef61b0910c8777002425843b780da465210dc5cd04350eb62b686a4872b14f43f942c98ca60df4164851f0cbe0b6c401936687274b74586437d85921e3219ecac71dd62c82192c3950726169a18acd7725ba33a2177c89525ba145c93c413b960e2cb409d8b38858f2ab49bf8b38800b0014a6682c685cf095459042cf960e3bac55642c7964e0024a6f42998ad617da126cb530e1e2dda0e1cb1d25162c2a09dc569112902b6134825d19c502060e1804f0096240200cc045008617049a74009810219a40568005003200b41b193d7010208340048589049a066409d830b01be0024002801927ae02041b1802d041a093431582878d2e0ea20ebc20503d63f3a09dd3d706c60834331885d0736426c85440ad800a0064016808104f64f5c1b1820d0012160c0c7813b018a0604333866303ae09341d4839b0c5e0ee431586bb03a24cf422b830b09da0d5424b90a901460c542c98875015a07b610281f71f8102b641f87dd097632640f6921b0159093600593330615075e04080050032063c9eb8583027606040ba836302de002410c84cd0b121224a79824c82770d8c89181d719410206002801927ae08342c480810276066413fd34d016e0b3a09dc589000a002400c808104fe0a1c09d8298845308340e883ad058d04ee22b85890452225c0c7867109e204ec136837c8533162400280090032020413f822902ba0d8c0b7820d291a226c05a8f0b09390a1e2c4800500120064040827f045206042c1815d27ae0d8c1068741091e027c9948f0b058908a60c0858302ba19c49eb8363041a0c2c1aa93330cba19bc11380351d2a08a4254849f23d213b41dc850c84ff4f5c1b191231942182c86083ad278208349b581990b72209c9a64229850e18aca5f93928103133400c820d000a0d8c2c4848d112205bc0f4808104fe0f24114948d213644648e8807905ba3f344f28ffc84ff001400c8589091a22441b1816f03d21d04004864303633d847fe9003040a4972040c00500320d8c9eb816f03d222442c4848d041a08642668175031e0604040802d1e160b1c0d84081800a00641b193d702de07a44488589091a00b40048219099a0c2c1aa8fbf03023d840fb8080849b1d04994933d036105be1068cc102dd07a62c48187891a12ba040c175031e02020b7c20d05de0cf209ec77b0ac6061a085c69102c1006600c8009000a042c09e80db0b1200140048019021604f40b781e9090609fa0f4c10b000a002400c813d0ce2093422592e903d109fe447810e82df0244085413da38a02441b2858302ba19c49dd818d290205048f791d30d524d3c90a810f09e219bc213843706520cc429c813d0559042e08580db021600642c4888f01c5042e00c8669021505261f88b008217001400c818f0b06057433880090216226c225813a82171624247809f0116125c085413b95522c0c58081e309e22be2085cf0b290e10bc21f4019800a05bc44b83250032036c461810b01224aac1e4827f0cce04ec91a810f1f9a089499c410b801200140b7889700324ba419288c301b61624257848d0912199c0a484f11b920a642d183df1062042a0b7c2e707920c9400c827f02de48d420286ba82df0c94002801905ce0f2413f866701b64ba400484af08ae13c40b7427f81b616242468891095e043c7cd9195027201cc038826d04fd0b9e04883250b12122406d84ae82df164c173887310ea406c80f816e864b0c94002818f00324ba433383bd04b22cec5958aad0e562ce20f6c4bb17b6337c67081ed1cbd0c96002818f0b1212344488325238a1ff40874325895e521ca36911c844340147bc94e5200506c67b0808103d63f32040d4871f623d8488e91470096013402d8fbf1fe6020491681b083db3264053822117b5061e16c87ac803300248fd80050012006406d946d03da1a8c2c4818f062247142c181870d6a1a8c076860706490de62b492b0864b1a8c07686630c1213b4192840683db0d942c1879f0e6a1ce41d4824c830f036c2c1848924c24ca43039169030e03b20a2cfcd1ffa3ec4801900903da2302098c5fd076d02067d28fb101f204c200cd16700320244200837921ba1a8c0028667293a4eec44b800901da198c30387010a0500661bc90dd0d461624a4e86b5115a198c1da86e1003205140404379805a00240028589049a138c1dd949d09f214549e987fd06164f4c04886630cce06641bc8583031a0d54354822706521294156451581220024002818f0cce100427880ed29b6140e4618149200640243a7900689f3001412686b5095d138e002824d0b020d9c3cf86950e6a0ea2126c6a306ce1924126416186ce05821ddd03f0c0e138a0a4c1491bb2168c1dd44c396b22e9c9458baa89730d8400544afa91603cc0758f2c821f043c2f38502894b13c437f424d8d464e44126449d8b3e0cd2249c53f1cd5124606e8b7e88bb1a0c596444b84da096459a44319552) (ReplayFast.packedGroup 6 0x4fb4595401782ea2e5c00b825d16550d3621881b5032a2b046ea87db20360d340c98ae0869b0d345e6945f23d62cd21a6c175002e0d3459a465d955a2cdc6ea8707004a1f6c59289971661191612e8aac886306541368430802f06549eb802d041a0d8c3be84230fd6023c34d869d058a1b1c0e7829f002e1c6492641b5836a2f4c5e58b9b03262b9441d8ba8836b2f2c0da863f84d22c7a0dacb9b08ea06d412e8b38836b108c33f87eb0efa2e6c9eb820d032600b41628ba915ca06d45b246378fc2210c90d8b6c836b102ca0d857701964ab207cc6370cba4dc432e81b50c7d000e07c8002869b436c5d241b5836a09bc5cb41dd82b6023a0dac77d04de099458d81dd16c20db43838bc9069a2b840da815d032209045608b4b28ba4a621a6c2651636152c47d8b4b04ea00b4813814c83bb0774570834d0322191456041dd869a053497d81dd174919765ba826d15e118fe32e863e8cdb03745d4465d8cae19740b1866d16e621bc06e8b6c8cdb09bc32b465d8cae18c4137862316d5195e5ba864b84d62bfa324c26f16d51916a9988568c7f2dec1378bcc8c6f2f2c318c26f16f1188e9718ab28c2f2ef42d8cbd3275e2d9226bc65f0cce158c329815b0efa0db42fe84d70b61085e93282170e8d184e2a094a88bfb194c1be85a90bf9182e233897685b71cdc16d45fd8d2a233a2eac2130051100e06192650c0e100c8b4421781861a44738926506e605743be86c70cce0cd410b928f0ba916c646786950b62176416d800b2406233410b44778e5a44c486383030d221a5423b85048bef442c15745f38dde0c0c13a9364886f0dac0ae820d086d135e329865f09ad17c61b981011c5d179e299809d813a085c2eac6f11c5d16e69c886a10c1617ca2cdc6c7011d1516002846086770cec04743cd84ea046c4bd923e870b158c3c685df079a0b92107c20d06ce1df434c890d27021e744b682d3011d01ee1b6877d04ea056c19a820f274e0c049f48385002a171403d90b48a331a7484d44cf8fa62402227c6070a650e2e106838b0f0d105e05184170a3110de005866307520e6c9ed433397d20c6e3bc840b0d0640ec95d844f099e0c6c40b424f9d5a30b496f8c448407159c2b48de683fb0b7c199862283b324d443a41b78b36164a002c009000a017e588826115e9007e5889313156d0016239801f04ca007c29f80050ad210dc43a883f2441001600f8589000a123400481d916da02a40c780bf1ef1007e2c48005091a00240ec8b1b003e063c1378b0c803f02fc55580a71ef10016002827b003e09940db801f801207640fe801f16f62db448c80a90e39007e00281d90012017c0fe8175031e007c2b4843710e621d445f87dd1dd64164558928b15865544130824e83fb2c34589818f0405017e02f8265036f002407ac26b15d1017e0ec93bb018a00140db8009099a16e45bd8b6d0a8a2c3448c80a9081621cc43a8879117e41a441f87c908a207f443d80f5079e00cc02f82610f7d16e60ec8005036e00240c7801f0ad210dc43a87dd04063bac2aec2611551080e2b4843710ea20fc3ee887315562c844ba8dd504062c2458f88931629007e29f8bab1256007a2a2c5690ad636620ecc55d03b22b4c00494e088e3099c56541d98aba00142c485b904f6002456581d90a8a2b920eccae1015211c40ec45b98aba2b9c2b58009159611cc054853f0b2221d441f913315b115762c4819d0b7215742c485450a7e11cc2b6859110ea407c004844b21ba09a42b6859110e6406c0048b0b28362c4a2ddc895160516e6002827b0ab90a361a28b59168a2e7c57b827302120a322d5cb1d1dd62b0a2d3cb1b1dd62b022d0c1af15ed1576004856d0a7e157459084730152164443a883f0b3f486c5d5455d8aba14fc418826115ed1576004853f10622c4a20ed3d70ac610722a2c4b1033114c6012819c8a47224c2ec852183a20c2a01fc697007d147e0e982488a334b6c48045178606489a28ad2191831140e847945089f30834854802d053e00bc3e044e38ad6343c3c843c796260f1c565437984aa2c7a002c00506f22caa258c5630459116e23e8c9705fd0de6004800504aa2c42177c34707050016239800485cf116c59641d98a7e0bba09dc18f15c9004612b8bca800b004400280090275001600282e7031e00241bc8569086e21cc80d906921b60afc2c090cf019a07621bcc53f0b46095461342e78012004400291f30b060b9c0668b1306bb2ae45188ba885cf12941738569086e433c439867f06f10b9e252835d05cd129612a8b1286f341a41bc449fa5ba2c4a24ec45d1669122657292dd1595115645f84c283771bf408e81ba88972c6c96e8bca859f1bbc3338d11060e0c849b2424f955225d4576423397ca3bac67641f1822a0474014403f8c5e1aea008c4730021007e55c8eeb1625004600880050a7e00240f8818f003e15ac2c8887310ea406c41f8233007e02a48998b2c807f00fc9c28c24846714fc2b5859110e622fc66485a315b1007e06d8589003e3e6c24686b51f3e2cec119803b04aa30a20f8c009002214fc0ef856b0b2221d43ee82cf0a7e15ac2c888750fba21cc83488bf001233245899305049d077e1738b3a823f2eac59d90db15cd004600280250b0208ac2c4850d00220014116856323e500461e48005045a158c2c083670f3e))) (q (q (ReplayFast.packedGroup 6 0x6d40c98acb16264bd43674093811a015c00b80e5032a06d405f8375078e024c07b886f032628c457240f781ca065405f81b501260d7c2ae834526e60d72049c1950326024c553854d1dd61f84421921b15b1024e329819506be024c07b86970aba0d1477587db0fc2406c4219385018a0924302937307221aea049c35f27ae4b0c1f883451dd61f6c3f0901b10864e1406293730722024c5a24391a7ae194c22b848712ba107c5bf852307222e7a049c0c52a0e024c2d0920887e306542ae43c7811a015c00b80e5032a06d446d8ac7068a39643f08843032a236c563854d0b3d0dae5c5808516050bce9b98b2c83bf2bac1308b0681cb039458882551655039607281df05e60cbe0c98aca85e7077c12a81931599077e2bc817503be09541308aea83bf2c1c589845f078d03960ef82f3032a0cbc0da80e504e2397c3ed901b069a436c252434d965a506c59241df83be0bce0c98acb04aa2b320efc195065e039413881df032a06d472f87db2036437420d857305e62c1c86d8b1285e706540da8e5f0fca22f484f8897032a06d472f87db20364e8c179432f83de077a179c34d0daa2c8a138c3791671094658e870d162d093659b870d166107f6561870d157904365e7870d177903965558aad04a22aa2046c057002e0cec3338599011a2dac5bc854b01ca2b4c0c88ab301f22db2072c8db011a2dec1af857916d600b40728b6d01964a043f687b728fa19fc47b8b69065e0fc2072c66716f2039456981910c4503963338b7911b62dec5bb854b01ca093488980cb16d9039610683690a06039459f408d86d60834086802d0c6e0d4c04684b705e606441b781fd0cc64ccc1cd827111ee4d1c0488ee30d72424403f82f184d62bca0fec2f103f9104655482f7155d07f642b8656811b043431b808d0c924ebc1f8408d821a18dc2bc820d06d202342a5908f116252a2046c1fd06d205d4016820d0cce2ea406593b10816117c3f687b728fa114433f83af001623dc84d827117163b8c04684f908221ae441543f189ee1692178c3f105e242721f8caef05ee2cf2086c02d0b4e18dc1f885c3021a00b42d3863707e212da32bc26b155112de21b82f384d62b22086c353096e064432b810d05e615d442b8ab88caf0d4c5ac8ab10aea4a643a887d6896f12dc56843f18af20fc4324810d0b8519261358aee87e308341b4908f103a0fc4434463791b609ac58245a78cce169a1f8c0e507e112de1a9810d05e615c481984b70b49170e1358b008b4f09ac5814599a9a205ca2aac6d90ea9132622f8ba8896f13bc56d448b85e22d8a23ac45f1571117633f87a888332c0c1788b6488232c0c17b8b4e87c32ab40e68ab886fb0f84752436b84d62bd219dc0f505b32c341308af0854b19745e9420fa98a484a07ac26501e904de4c48b1481ef15541be4057802e2e5402b94170cce2f142a580f71746063c55f80f99baa029c3f08843243503de00b8057282e50145ca8693005a08341b18adf06762f1c1af857917464a0406587ed0f6e51f433f9123213603e2056c27b041d015e5ca801716e602b4459805716be508c333896d178a2f1ca27854b00c6251c36c881d175a22fc75684f3176d015e4598b73002e015c0ce40ad91662dcc5e180170d262d240ce8e71178e04dc40e88bf00ae2d7c387946925a5015e21b8c6e80a3083425c81d10f59005e95f801700a202b402b8195054a2e5c5608b3503de2f342a6819315c247ac05387e9107e03da152c0ad00ae07bc35180ad00ae07bc0c980db054a039c3508f9e80af4b0c2ef85550ef60d8c10693d7005a015c16c8193032a0a5c445871901f353141bb40ad815a2c6c5cb80a9032a2b042d3854d01f10896342845c815b02b41348b10815b07bc0c9826916422b2c41d8b1280a3005c02880ad16ea08661328b1a815b0864056821904ce319210cc26f16d62c3405482191566153431b8eea843309bc5b5819113262b4c5bd883b16d90496564826315950146028865681f31f8442180f7a4362e9204dc0cb174901463248017024a026c280809b0dda01441b5409b81f2056c2aa878d0ef603dc02884c91126240423a8225013612dc2cc8fa51f7e0c3c7ef8419050a1c0a07bc411041a155427d85970b3a13d43c684751fe6122c0ad81630f1a177c10c877b12023e94112809b007a3efc36085390e0a128414180f70f5e170a245c16d296911b61378af088230834771841106d7122c1b5846d1fe60e442bfc26f16dd10462aa878d02b61dec2cb89b886d709bc5b44125802e049407c819702ba15549b686ed0cb61e342ef877b041a0dbc02b836f041a15fc0ae888b01a2104429c810309ee128215bcab316de042459f4125824a005a123c41907e21c0c17d8b76824b0adc07c819706d61554016878d0bbe1dec106824100ae002c41487ad030207441238125061e0b8a15bc2b701f11a8634386a4856f065c2bf8555005a196c3c685df0ef608341b7805705b21eb444580d10ff6104429c81030502224c14b832b249e167427a84dd0d421a9c6a4846d07223ec480482b716b51a9e23a8fde8d4b1a145d546a19fe61abc3588ff70bfe3fd207cc25d029a2c9a00bd2bf01f2005c33c465d94622b1a1a6c1950326197456641b58152029c5554017836a0d3400b843183262b5a00bc195172e2adc00b8b9d28be) (ReplayFast.packedGroup 6 0x27604e8b230a060d9404e81191a22116459d8b35166e15ac23e818f155a150c9898591160e21cc1dd88bf044a21f222ccb3508fa11640028b2b166214fc2b3858b10ea407c0c78391058d116659a847d0b0a004c0c78b39155a21b458383bb0ace255a086c10d0a71046622c809d0a062c8c0c78119165a2ce42a48aac88b30274281845916562cec239818f155a1cac59c8b3b0ad64c4c3338b0688b31624332853b08b2159c0c786690a9914ee0c780090a7507f61a381fc8a9b2ab498c8b068a772ab458393151659140e04e83f1a9a22c9a140c6c90501027629d809d29a20fc428183bb0b0a2cfc2a6825d1695153655785430ace433c33f8b450d6e21cc83489510cd22d0a28dc77d02ba49b4108851a8a77534404e850316122abc292d3151689140e0c78b3e884311f421043f1813a0fc2252c8751045078e2fa8c06821b14bc086417182e22c7c56284a5179505c60b8845b0a061b4c0f18f311141140e4368b1488b72aac22d8ac082e32c744368ac2821b156429d84ca813b04349328171013a002406186070a4a140c93f83010e8e1b140ae818f023219fc2c2877d0a9a04340b8818f0a4a02740048503023203f41dd85670b1e21d43ee825915ea2aa46ea8b028a9b0eec2b385710ab214e420482590106153457b45719806163c12c814990ea407c0a4454d8992211c35b44c988ce0334229409d89920014292837302ba030c93286070a66194444b809c89931614009818f0a4a1df40ae80c324ca15342a593911136193ca1690af06f2159426481e304aa2c522b2c2551639153629292650186225c348854d0cc2200a2a6c60706e605742f3454b8b7219441de4523817e3de42c881b510ea2adc58891431735143e56093191635140e1b9815d018649949c88607042214ca0b8d4d102e113e66348ca911aa32b218ac87310ea22fc80f8ead062a35c226ec70d17c5127e24f8b8e8863332421841fd8ad60e0a086c10d29a205d482c84dd03fa15ac0c784f9000a2adc55e853f08e614945618d0f25bd13e6332825d158113760fe8b7b0ad6224c5b78b6d0a7a33242338d0e83fb07f45bd84bd16d907f6292905703fa00240c784c984aa2aaa0fec18f158a07f43ba44b99d5a2d4a25bc2ff1619043608684bd065f0964582410da9a20cbc0028543171e11445d58473096e043498986671625043600285432a3613245bc852502190cbea6884b90cca2eac26e83bb0ad6150c2c788750fba058c264832e89bb150ca8d870d0992365c2928df089930d2403e44b98a862eac25bc89b0cf62e92252c47d0ba24c6a0eac3a307420752243c70d09c511d67568b2488bf3bac58b445d8abe1bec24b843b20d50466235811888a3159c28744318b6e2e92210c4671ac10fc65a284bd16a10f862a0854317bd0f1e3868cc2874f11f42338bfc872316241aec8930a0d0d167438baa865f33e498d8c00857b1c54a8242858b1240b210ec25b167105ae0b582850439085e39d87370599071e13981c7238204ac15e4119829e030c08c8695042d0c9e19386590cd61b9426288ce85b719ac29685b30d3a2042040c5e301010b26190832904f2222a08cc1190591053e2fe814f0e760b6a060c32901810be61b887e70a3a4be43cf869b10250bce17c901c854b125436b405d81ce017214ec6d506862342146caa702562ac2143c71516c503e61a48347155503de2b88575174103961a18349155d024e24a829c811b1c3c5ae405f8f421e7c8cf860727221d1c26e932e80af4d4c9a34017802e015c046805f0cce064c04988db032a03945cd8ad7173a517c55b40e58326024c0ca93d7050e00b433380e5154e2b9456c854d01f103969eb82e9032a0d8c46d81930cce03dc1af828d2aa2039419780a705e6397c3ed901b23820a92197c35f01ca2abc4ac82a589ee106a072cb6516b20394558428d8cce064c46d8363032a4f5c07b828d054a517c179c0a70a9a199c0c988db06c606549eb80f706be15e41068ba90992032c9b9894906822e2c5a78487007e4ccc1d442a59586509455c428d96ca517c5584287805a08341b184f909720586143909a81ef08345d58bd3158e15dc065834910824dcc33f8357213613e45b3409381262cac12c8af481cb0d249b940938326199c0ca80f701260d7c07283e10692193417940f7832603dc08fcacd04b22b2207bc66701ca03dc333828d02ea37543ed901b023e0d349ca84230d22106c3318160851b0d240ba8dd50fb6406c08f842321ba19fc20d8573272a186c59640f7955a2b1c55c84750846102c2bb845c81cb2ce412c8b0281272b342b28ad880bf023402b8017032a017c04980f701ca2c4455b8b9b230a1f6c80d8b8f0d9e10c2072c09301ca55440ca828d15560cbc584835f06824dcc589428d81ca065407b80932aa20dd41468eeb0fc2210c152819315ca4e0c56c42a5868a0d7c9b98ba9168a4b9427e8b9e851b2b1455c9383107a406c367886e81ef0394aa881950dda4b0ca3f93d70cbe1b3436f876d05d20e6c35d8457051a03dc55b8b43172252b45ab40f7836a03da146caab16122c54a568b0a81ef15742a68eeb0fc21f7c421880b0842102c146409381ca065446d8b9d16420a940ca88db158e554437692c328fe4f5c36682e9074d017e02f808d00ae005c0728093032a2aac2a688db1642)) (q (ReplayFast.packedGroup 6 0x132409780a30202116c562412f8b120fdc33a85af0a161004071410190ea1f7443988bf0a864c1472f8ceb1d5a340a05cc4cd27be1bc446580978172038a03fc22d0061016619482750be101569cb819e80a70ca408040318506039c1b280311ce2014c0c788970836199409c405386ca0a0c07380310b12160c00280530ab24f5c44b805901a6060427891e9012212a408e83a320d61bf437482a10736015421c86bb21321d9c99440598ab2160c1b7815d278213c40a08091249a0cc410990af025e04741d1906b0dfa1ba4150839b00aa0924214915f0d75014e2c4850d00620a0c07383651ce2063c0028665112e01fc02c80d300a600fc44e808b080a119c16e809681170dbc0ae86bb047a4ccc166405980b2001203fc36500620a0c073818f112e0dbc2c493c102824934109812f0a1a0a0c0738005112e016401f889d0506039c1248005073e0164359800909ce101ca0a810e80b3120c04540538cca300c22a834480631624018800506ba106a018c3bb0f0a0eec1b2828301ce0dbc0ae8589031e00c40f8805901a205c42ac84f1013e0244029877d25d2499403f869b047a200c19a93d30dfa0a5483540538506039c27886430ab21624801818123d212a408e83a320d62374366805315e6187c5c3407f892e05742ac83ff081a075202cc1f10b06104c14180e706de05742c493c1029213c401b80910c86027c8578f6120063e6c2078059025e00ac1d1892309ce01fc7f990091ffa17341cc85f922ad05261b28031031e05220b8c18f02e107c60188365031e16240a484f1091d05261dd8170812f05242c94049a66607ea018c3650776025c213828301ce157c3c681810df2196437381cf02ba160c06880d303e2063c0ba85890a1a0f241dc889b05460fe4202875f1d0a13b4297844100924d0c7df8fa51f6253f40188f608547157c3c686f90cb21b9c0e7815d0b060a0c073842701a2034c0f885890a1a0ee41e4877b0302063c1b7845d05460a5c15092ef066a12a411e839f080e5054110445d8506039c1b7837a83e31dec0f8845c884f157c3bd828301ce05741b793c109be10bc08740978506039c1b7809727821dec2af815d084e137a2b0c26d0a1d025e1b285890506039c247877b0abe160c1b783f308021e342138439012e12a41bd82a30542015222ac45510e51536122904520861824118446b87ee50aa1b2c28301ce16242d2800502ce067a15ac47d181e340498a8dee82cf0dbc15a9397095250c4097401180222c7a073c365007201ec04e80e713be16240cc846b28fe059c4118873203622fc3fa8ad11d5a2b9a2a4c89b0b21112e57085491595039e1b2889701cd093e2258b9681cf027403d803901ce093c439854c82cf059c56d454d8ace08b42a6892f0b6115364708ae4849f406c45f87f5049e2b9a116c4cd0721039e1b28367007201ec04e822d01b64f8407387f5203621cc2c988e112f9152e2c48506845b162411644c99136164a235c30728120c841bd414f829e199c2f9846b08c32d4c9d78b7a829f2ddc0a7889316dd0ef629f83c6829f14f43e183c716a6053c5bd42cf96ea2c3446a8b78857f2d5c9d78b9c82cf2d6c9d78bb482731ef45dd8bbf263e2d7201cc09d08c200e415f405f8a8215b42c78875203e0bfa01cc36500f6027401c809d00f6017c002866529a61504281405f800a19942c48581219e19fc085854b0ada4e8c3f687b729a6144c2648166807300e406d80090b12017c278809f091e03247cd405f8272153201cc589033200e402f856d29a6144c29e82cf077a1a1c23287a8877b4fb46ef405f800a16240cc83bd0ac24dac2c0802506ce017a09cc54106b6287c09c93408a9b0d6c2b680c902fa406c43986551bea095c67d42bf86ca01ec04e82be83fb2b2c5728adb03fa2b9a15fc2bf01b6437442480e79592039c3938ad08a97156437e83a120d6046c0cc454995b20dfc572453b85fe3082001c3490ada4d048fb858f20be000a23bc4771bb9140e5d481cd17a511de0e68dfa88b315042a18ac487cf150429e8bb2859f376c0e68df6833711f42d141678a8214f46ee4093904621d480f861280070184001816680f72c8c0cd807b013a024c56689df16760b3c1c1cb390a820d864188b2c81272b34049800516562cc42b68b35060e3be4439901b23822c941b0827524ea277c59d4093905e2ce42a08b35159a277c0498b3a869b2c1c1bf8b2c833702742c4819b013a01ec59393b316721504566953f16590b1e86e847680f7027403d836481273bf4596407b959a05542b6807b0a8a2cac29f858f10e6406c83480db00ba2cb47398179123a087a03dc589033201ec59b8acd0b12024c58380092312141a049c665167215b41a38383165e046c2a0856d0b1e21cc43a901b203e543436686dd069901ee2c480930a8a2b3459b8b351656159c4488ef90a7e054443988751676406c80f91c1164a08b459c83e7058e16fc03d422d8332224c060c5630459024e8f980c1166e11641dd9189269a159c15481070b1e21d44288b3901262cba22ccacd0ada0f9e59a8b0711aa2ce21dec15b0efa152c1f342a98a8214f469940c1966e16240cc889302b62b342b6855f0ef61624597865510e622fc11682a916761c3c0608b24845b08b428340c1860203041de4365813a396a08cc8ab0eb5) (q (ReplayFast.packedGroup 6 0xa0c07395510b4a021c02b80fd0112016a02bc28301ce5544142402b807e006401588c30046015a043cae904ca2bc202bc28301ce022c04380568117034c068811129f242a4168838a80af0a0c07380312aa20dbc0ae94e31e56078c08b9333259250a41cd80568113159c2c88873117e097c0c04087865208349b24023807e0014018828301ce55442d285671ce2057436686ef01fa16444398875117e407c043805b05be04440c0893f00462b12043c0050b4a159c07e859110ea407ca86806f84ca2de202dcae904d62c32015c02b095d01360f8805a805700fc00280310506039c00c95510b4a0dbc22b802b009a016c35a824a80b700fc00280310506039caa885a50ace39c42c4820d0426067c79580b301fa014e2c88873117e06240c0825f0b762bd2026c00500620a0c07395510b4a115c015941901c500ae2b380310506039caa88e7106de1b3437986ef0dc603f41cd8591049621cc43a887f041a085445f901f0f7613ac0c48181127e0ce45e984191151006601f80050b12141401f800500620064183830311220a0c073858907920134246805301a64f1490a802b1f7e016c3a687690ee2402480190070bde172c0d4405b80621dbc00c4053a7be12341e4836f27b238bc0c6821500a614740cf941100e2092482291f1040e0512026c03f000a00c400c830711220a0c073836f02ba162404580d101a612343b7804d00b608d430c819e80b71624246820d017a5232026c303119601bc11a80d50ee200ac1e48407009a016c121822080df00ac1e482390ee2016e3b48f612012400c80382dd1f62016c043404386de0034465924d031a0ca428e819f022e527c1564019807e00142c48505007e224400280310506039c1b7858900860344069848d08a200649e285f500de005488e838b034e007c0da8f7304023c8a037c6ef2a1201bc06a8386803300fc14180e70086034c0188089003206ec3778678811300fc2c4848d01125064a4640d5a12246ba044c03f0506039c2c480310dde01bc33c93d72786067a037c20d0cf1010e1e4803f1122001414180e706de1624045804325a202240298cc100de01c42468329042a449c124869f23e217fc0a240438506039c1b780450086170490393d8811707a401fc0310506039c0b886692aa2162401f809109060524371827929d6067c0ac82ad02da043a01fc28301ce16240ea81670a0a075414180e702ce00c40b88639090600fc045858901aa12ba0acd3970cd219840ac41d580620a0c073836f0b1234440cf4171806207543b88031105e075418381fb0506039c0b38223045a05c49cb836f02ba07e49e281ed03ae08e411a422d841a09fa0fcc1d503f608b414180e72862059c111939700620c1c41782950c320a640b881ed23de01cc904876903f2091214cc171246a07b214ac1fb272e4b9a143c245040a3da47ae84d31e5d09168068fff09a63eca0b8c56702e108f61328c70845b1dbc01841ed83da30220ebc1d7193d07ee2c4803103aa0c1c0cf41d58506039c1b7815d03aa07ec10680b707024d320fdc1d50506039c0b38031105e07d20f1c0d101a6171c0f141f5831e088c2b380f5059d05c60b884f883e30ca4a1f402396f22f4c20c802283ab0a0c073836f0b120dec0cf41bba42a4f420c4cb0b1d5a2c820c0c4b916f505c61328ae882b3034406981bf0c3104fe24f8ba88093447c1438bd0806300c42668589030204fc02481710302063c14180e7022239c401884cd02ba1d1405c923f093250ec0ea80d1031248fc3a4830d265a53d40dd832d073612cc0ac856e83ab0dbc18683df249905c60c08031099a16240b8813f8082141a059c275027e02ca0b8c0490506039c7388031099a16243a2817083030a0c07380491ce200c4266836f02ba16240cf889706f606041c880fd1186164c0ea887310ea0d5445f883f2152130c0519133173a2d5c14c8b9883ab02fc26687450ace007c2c981b510ea3dfc3ee911f0b550606018828301ce01247388589033e225c26687450506039c2c48171817212642858149890600fc16641418b562e6209cc5d5249904be34b851e820301c404440b38b8e301a03fc499039d012e2c4850a809301fc0c7804903020a0c07380d30062159c26685890a96224c91f804123d20c3425487d90166012c448848d1f7e0b3c7ef81f504de2bfa05ac26f16a5012603f818f00620a0c073836f0b12012471780b900820c341ef924d1982061c14180e71126462405a40b9899a152a029d06f0a9a0922024c031099a162414180e700fe063c283836f02ba41cc020830d00a60f7c9f1871b048a012412540b5861a02d4194824b2086412a05ac46b26c9025e5e78bc92a9e2e6203fd4e30062133414180e706de057403f8189012e433c932823d0d3a14ca04bc28301ce0dbc03f818101a60344062837b112e00c4266815d0b121d1404b820d02de0d5411392b30992226c43990091f623c2c7df8f61117e41a426985e503ee130c10f80b515e9025e01885670ac2069a03fc28301ce225c01884cd00fe1df4717805927be1bc44658787012d01fe14180e706de00c40ae807f017204041068ca122464ccc82183b48203224407e85670b12123429140b98506039c1b7815d017208343379333111502e603f828301ce0dbc44b8031099a02e40c6851d0a52) (ReplayFast.packedGroup 6 0x15407e858f10ea407c03f80bb033901560418059079a0152041c041000a005462e8059112603f42c7887310ea406c80f807f0106007c8e0809f177d016600c8041002a0a0c0738589096a0164045882d058e02be00284510b1e21cc43a901b203e01fc09f8083238200145c98bbd030a2c5a049cb5715623bac5854059808212d400280150506039c045955100b22b9c5bd8bbf176a0d4404991f717a604ac2f98b6680b3022c02084b500870a0c07395510082001400a8c5d0b1e21cc43a88bf203e010c9d9807f06be47dc76481270e16145c02c80830162185a021c041000a005462e858f10ea1f7443988bf0506039c0298043275e0d7c8fb8ec9024e1c2c28b8ab100be3bac0c4409f800a017c29f858f198621cc02488bf109e2eea045c041002a02e42a240558082001400a8c5d0032021c02a858f10ea1f740298043112e027c1a88141078e0cf45ce4089aaa20672020c28301ce0104aa880888083162400a8041033901be0378b1e8083006414180e701661a64057856d0b12022c4498559002a09ec86782c324fe149c29482e91ca6198438580bd0c2a1ae4300876721be1d8c1ce80a30996041c08d804108b22b0c08c858e817b1a6435d8199087248fa059c589002a02cc0ce400388b22f4c5bd8925158e0d4400140b3815e022c44980b3017709d418080bb265a116205dc30104ea0a0c073856d0b1e21cc43a9461203e2f4c590950d1d621b348928ac68167224c00f80b30a8245745d440b3803e02cc8ae8baa815f022c449801515ca2b2c2a0834715b215a40d0408b8a96006414180e704f600542c4819d01160054057856d01760f9c05940bb97a22f4c59082ef176902ce2b6858f10e622fc80d835f286a3b24093870b0b8a457426140af83fa2b8a04fc01515a62dc40a7835f16f5022e3328019803202262c480150339007e1af801e80330a0c07395510031017e00282bf172501662308b708033005400c805901fa017c2b38fb710ea407c04482cf049e099ca548b1e8113016400c80fd002a017c7db8875203e01fc439901b2382020c141839701cd020e5ab8b0b25ba2d9203fc48915ad017e0028add17262ee458b822f1779016e1a8835716a5016600c805880ab021c0028c5d00aa163a02cc005072101564398875203622fc3ee804300a6012415f91c11d9208ca029c0051726117c55e404395ae2a9c7758aca8083150c98b81648053159c313401f86ae2d9a00cc589002a06649cb801f247e02bc0ce88970506039c9b5811b00821df4029814b23d200a4111889300860d8c1bd936b00aa0064080805b005500661b1837b112e075c0f68235037e0a4c11d930f003101562eb93f48083162400a819d112e007c4498199247e02bc9cb804104461d140a591e900520a0c073836306f6225c449811b247e0054021805521360ca402c80198932225c83180770202006437e82ad0bba0a1a02cc0550506039c12493c503ae488c91d889b015501568fe9043037e00ac08081ec80831624278848f013e0244321859320063d84439820515fe22fc04186ad008229141348c7680a7156424b858107fe10b420686fd0dd2200c26285d2803f162400f8015033a0664060889700aa014a02bc26f15c1010e2b380830b1e21cc43a901b203e010c8e08aee80ab09b41308b1a80a7005405d859310e621d480d901f008615b4029817d06ae319c17f8ca280a7032c635805f199d010e29d8c14803f00542c4801f0339010660e8c230a2a307a00fc897002a226c2c98873203622fc261801f0082506c3678b6680832b2c1318ae0806321cc564908f160900ae49887a4803f2b243678b0480334a4412481d304610056018801f0506039c00c802b2aa2057410686f506de162402080d101a6005411a819f1da2186200ac0d301a2067c7688014808355440ae82df041a0dbc2c4819f02224f640c3402b8506039c018801f2aa200642c49189033d007e018802b0606006400f889300860a0c07395511ce2014a015c01900620a0c07395510b120104018828301ce007caa88043000a16942b38019112603f473885891186067c015859100ae0c52029c0050b4a159c07e88c300a5010e01880190ab20a0c07395510dea05742c4804300aa12a48f4849b022a13fc0c584cb006e10ea021c03100b20c0c00c85590506039c00f95510dea0dbc2c48043011247a40c68139033e41cc293812f247e132c3b48771074210d416b807e81130a0c07380310032162437a955100b20c0c021836f283a0ca40ae819f023610fc9dc40438ab20e8c08e906b0085016614180e7003200c42c4955100b20106020819e80b3156437a836f033e046c9cb83df03c60abca0e8f8900b1021e2a1853f156d016e149843e80b350cc265404d8ad6080a00fc04d02e2001444880fd0836159c2c88875203e016400f813e80b305c4026800503e9015e00c923f2876001420d856701fa00c437a828301ce0dbca0494f52832005402c93270ea600aa026c8930031007e07e859110ea20fc00f81b5226500fe05f801f036a3de2015cb21173a22545e9402396362e9498a8ac0803300ac14180e700620064738803f06de230c01183031a2e015a011c019004600ac14180e706de0fa40268cc0805700fc018828301ce0064aa88e710b1200ac18188c300ae04440cf4057800a))))) (q (q (q (ReplayFast.packedGroup 6 0xf244608f848037012c05480cd022a14fc00d40cd8022004c8f98581044502a60258589015244bc05cc48d01b601747cd40a9899a004402585890abe47cc3c680db113601747cd8439099d0226141801100960d9c05491f52796100c04440a9802247d423785850456012c05c800507761d7200dc005022e04640cd8b3080230044004801b013a0a0c2c2804b06ce02a406693cb2a7643642c2851a819b027412e813c8153012c0d2401b8022012c004841b0ace006c03d8b3516720d0c23e939a80370044004841b0ace039c02580a90036287c23e8acf01630d0c9cd401b8a82006a054c04b04ba2f2a00dd4d315c10046008818f003602a4556886d160d02a6008809d0036097400180e500962c6c560815304161ddc0258f3126361b543ed8bc92512050200dc04b0c7e2f2a008c0a9004a000c025844b025a0044097820b0a820d1c066947f01622d1400d8b4a825f2c6c1898b12825b2cd41a68b38819b2e8400d8bb8816300443bb835b016206845b040ad958a2f3c04a8bb2815302b40258589033206fc05680a9044502b600181c68153226c09e81df0b461504008404b819a063c0258025070a088c054896d28fe052c06d805d1f0a047c0b8812b20362d642568b648153012c0548e530ed24f5a054c0cd00960e14001818f038e03340c7804b004a0e14097947f0097033400180ad09ae012c18593d68097000c066818f015a12c426b814b0052088c33281111e56199c04080db00ba3e1c0258f9b1f0a0f2435a86b924fe0e247cf8f9d098e173c0548f8b025a4352056c0cd0006063c0c380ad0012088c0e380db00ba04f40de804b1f36120c07e85a303bf2b8c49c8ae4830f061c0018b0904c22bb20c3c0cd030e09ec11181d312722c740eac2611601074e58f82611605061e0668003031e061c0e3c07b169e2b3c5a285410d15061e066818f030e06fe86e81bf159a2ce45968b250a821a3a0dfc379037e4bc42b241bf916222ec80d881b0fea235c56c41878446036c02e813d037a3e6c025848301fa168c0c341bd88ce25f449c8ba6819b03348f9892d24fd03362c480cd0cca00148f985850456141a066d1f31ce2027406681bb88b22b1456186db157106d6562893915850336738809d018619fc06683bb036a159459b41b58a86027413886d525e23cc445d8717162503362a184cd027a06d40668bcf174e286435b40cd8ace0d0449c8ba9019a21043348b9a836b159449c837881ab035448741a988ae1b3400282230ac60cfc3bd8589101206a4083890129fe128429541a9872a0a441398b5a834f4c14a2c8cfc834b2cd412c8afe8113030c932858502ba1df49368651298e524c04441a1964a095c585419f837a13fca2d40b182aa02c2071c51901c5067686e818b864e141a054cb0b16ae2d6429f80a91212486a097c0db0052106c02e81df030e4e8c3f4814b025e0954585412f86b60554139812b025e395c3d58ae8830f0954565412f85da04ba0c2caa9054a2be20bfcac7154e2ac4556817f157105c68e08b5921b62c92097c35b038d0416082856716d62acc5bd8b3f16de0adc09781530ef212543ed87df0fba21944298875082a16320b3c4950aa9022e266808a82cb24e45e44161974e24e45d4415996a2053e5e9893917a1051607e8b43173a2e6c14e8b9882834f2c5b0413d96622ce449c8b36823b2c9c08e806327962c9209cc66307e904be5b78ab3250e2c3208ec00508a204bc08e408b96762cb4126808a80d30c240348049287104be1738b2a823b2ce42268b36823715b41a882f28233001456e4117800a2ee2028c15b00a10356ab680d4822b00145c941119186005a087c4b5002d03f607e801681cf0a0c0734039850600e2081c1030501026604c812081c7056c09e40d586520b4a069c5670c15034623993111ba90306678883119e502fe2b6954481670cfc0d780b2804315ac01040bd88ce312205dcda7104500861a9802081670bb414740af88e602ba058c273063e4702057c9710b21027e25d856717f211345fb4095a8b21f7443a82370dad023675687e300c5022e232868309c502268cf898481071c5426e4059864a107a02ac47d1bd9010e135826518d500f61ab812b012a14448fb403188ce032c01d40198a82150c6084015977602345df4003802a0a0c073858901120a0c07380150b12000c1cb819c800700542c4819d00060a0c073820d002a0d8c9eb802d266608d4113816100060a0c073820d27ae0d8c00c802d046a089c00480150b122244018877d011e463c246909b052e3efc34e843323f614cc2e485e102de40248038fa520063fcc46e803d0bde1d3c0d4403180060a0c07393d706c6083401682350776002400a8745009205bc7e18f69099207dc0184019802a16240ce800305060064073404195c61c445684019802a16249eb822d0331000e020801900b2000c44980fd000a0a0c07384510d3200542c780af10e621d443f82750586406c80f87bb00fe010c02a8869127e165498482e90d9a049c0628933283e53b48f4936f03e2069202ac39316d5010e449806e80070054020805900aa224c0418ecd011603f414180e72aa2128c021800281172b5c5728acb14622a9a041c04100b2015444980fd000a005462e80430b1e2b9c5df89b516cd01560208005002a317402c85890106) (ReplayFast.packedGroup 6 0x150c29f8bfa80330024563401180222b3400882b1005200460378019070600640084039868601f200cc06f007615b4004801900720eec3fa901b10e601ec27f8095039a2ea42a085a308f20954060409580120f542c8854117a501ee3fa87e9203e01bc03d81cd00122e9c5a292f10a0501ee0048bd316a24bc45e840198076006403d84ff0fea406c439883904aa2c3a03dc00300de1fd43f788c900f6548c5a6807b039a058203dc0030012056202fc009029d006600c80091cb601eca3f87210cd2017a03dc0e700de0064390866900120512037d1f300de01ec1af915d165901ee008806f80321c840378665022901be00c803b00de1fd43f788c90e424bfc96f8665173101be00c866500dd00ee01d807b012a0aa41b04095807601ec0738095012e1504a694097801211da04ac7f50fd2407c25e809521622d1204ac0090a0501ee0048b3b00120d6c3fa901b10e601ec6fd88d71bbd01ee004853d00622eaa030c0090a8614f4602403b8076199400c403b807601bc04a805980f62cac4ba8aac807700142b681550032088c087806f0ef20d7c1e3809516562cbc4718b3708e6246424a82e5218a541401d853710ea482c2f586470e2601840638129107e214420b8058812b043ca69406f80122e743908b3a8033006403782b1159901be00c802980122b9a00cc019166a00a406e8019165900a6008801980321fd43f788c9086100660048bcd0fea1fb43db80c90ada066c23e851328de00245d54011967600260148011001239c404e4011800600245a5826f00222cfc004c01900220024014809513ce1694037941307ea39c410e85410ace198473880110222164443f87bb04b6047204ac06f011309bc325408188e602f2037c0090052279c0148585002201bc0408d7b16e90206008817280df004401494130b4a159c23e80b100222de202ac15f0131012e5b584d516f101063ee84a4807f2b0404a8bae8013002400c403d84de0862004c02928260022009c6cd0d1900260098019007a0d0c141801100120eec2b3893901762ddc5d88029007e025c738825b027900fe2c28ed100222ddc9a6811304b62cdc93281dd05aa071201ec013007a2ce41068bcf00222de419b826f179624cc062811b1ce22b9201ec01300222de45e7834f2a42208440d83bb037a164a011c1550ace032c01880d30816087c18e84d1102d004e0118029007a2c740098b37174e0dfc7388bc880270044009403d8046150400c89390daa088c01e894721ba0994585403d80464bc445d881b0022235c5b640298022396a011c01100dd006600894e28027094c5bb4011802200640048013007a008caa88028807b0be401440238026063c011402982ba023c10692a10efa49943e793d68027004400c820d06ce000c009804123e5004e0258013169e2d2c5678b4501960eb2011c0130032012c21080090836159c1f0859110ea2d3c5498bdd04da2f5200cc04b0026000c58482691695004e02585890052161400c8013282608ac448848d000a11442a58403007d006601485850506004402583670efa0064012818f279620dca9d90d90186114444d8459098a16443b288750fba008c10694c7053e4cec0b780a303ae05a455440238032009401484510096226c0c784590b2221d480f80230c7e03e43c540198052063c02a83bb0ace00a4004804b003212ec4488fb7010221d43ee803d179e0d0caa78a93013d00f649c8089036900662b3804b0142006401e859110ea2f3c5498ac28143004410692a102ba023c2c2828300960d9c3be858912722f2c23e859310ea1f7422c81b5015a54740b48559020e028c14f801b0d86040c08640558052012c0c78459037601540508ba7262a2c72050d0350daa22ec798881b163640545894055963e4c545d4403d88ce0152014c01106ce47cc014803d041a01060718844807b00a48f98f2b0bbe12c400883eb02b6012c1b38589007a19dc8b8871b2a520354a628749099d00f600880290096226c8f98f2b0d9a12c411183eb014202a49eb82e9007a2b8c02088a70b2500f605c803d04d22c2a05cc269163902a6258801107d616240c540a18022012c258822307d616245708bc9007a06745b04029a3e60a0c008804b06ce162405480290012077489780a1106e51fc246814b02de3ec47b084af291a42e499d91af02da52ec16e8fcd1ffa3e9409a9008814300a41dd85670152012c05080b9068624e404b40b984da2c0a054d1f3050600441b3877d00524d3405b820d02be089c76b80988053012c05480250052112c44d80b90c7e1504aa28b1328fe00c41ab8b0a8173012c44d802508360a0c2c48bcb16362bfc05d81af033e2eba054c04b015202e423e80cd0ada112a066c5412a8a16440ec8b1c8173012c31f80a997962b845e485410ada4bc445d881b0a9102860b28bca811324545cd408189760eec7db887501021f7454989151bad020660689391815008e02580228037083401682b28023006c044807b013a004402580a127662d140408b43159e033c5a5401b8112027400d40a1811202748f9408980220284a0980890096191456040a18506012c2c4801b0102224405c408180221bb402585890ce214b42af91f30b6a1ca43c680db1136017404083891f463e6ca3f8f8722ce0ecc304848f087202847c581e71f2a)) (q (ReplayFast.packedGroup 6 0x1994010856b0016143c1348aaa802700240094021801600140048021077600e43ee88750b26199415a403d8016538a01cc0210032008e1dd800b00c200240d3401980160062010c00b00122b1c009c03b17690016005800517e2004c20d85670b1e21d43ee8021000a106c00580a101762aec4ba8b908043002c00480e101760102009c00b17e2004c011833700420bdc005841112ea2bd2011c01300162fc42b5858f10e622fc43a87dd00723ab4011803d0cce024a01ec00b17e2004c2b5858f10ea1f7401c8023000a00242c48667020a51fc283403980160eec029402380162fc4009856b0b1e21cc45f8ead00462ac44ba8b568047004c011947f001600fc1368185160100c600591f28047002c5f8856b0b1e21d44399069117e026404f80d900760ccc5f340138052002e001800b00262cfc1358aec8027004c001800b169e1504011818f159e0d7c0188b44801700f4011800b0072012c2a080510cd201642338b5905d6079202cc56b0b22099443f807516150146011803900160014111808d0c91012e009897d0072002c0098b6500c6533c4104039809600e4011404b80262de44be80130016063c572801106c62d94011856b00962c7c19f82b910e6164413081aa8097008c1ac803d00260eec334871501fa5412005c00b01ea002c011804b00a251fc0c7805908ce2b64028947f0046002c025818f00b2119c5d3802325e222c480d80eb270901662a0856b0b2221d480f92f1163a02fc571405180160b62025c00b0026074a005c01106d200f400980230ad60834334843701fa04442c8887310ea423c80f800b15ca4bc4569947f15c500f6011804b00a201640a1808d077600f2028c07b1136004c5e580511636008c2b5806f059d01ee028804b004615ac23e807b0a82235458584d90d062c4a03dc023002615ac02882cf031e0132028c04b0026008c00183bb00a211f403d8b4f167a15041ac82bc80a30eec025802316ea2d849d7805080f7008c2b5847d01620eec009800916f216c409d4059800609bc5a5404b8112226c011856b0026012c167805917962c6c037c0bf00a10166011856b0026012c167818f0896037458988d5175101363368ae48097012c0018011041a4d3405b8227053e013c0e0404b8112004c07e80230ad644bc2c88875203e012c127804d096e2de2026c04b002603f4011856b225e164443a901f009a03f42b5912f0b2221d480f80dd027d012e897801301fa008c001801100962cfc735805880970044106801301fa008c2b5912f0b2221cc1b4804b211e063c5708ae509aa2b5a025c04b16e901360c7807e8027004c026866701e9013604480138026199400980230ad6000c0ad801100120014111804d0cce4f5c795818f05d2197c329806f25fe0c142c386df021e115c2c8887310ea22fc756818903522cf2037c01127ae199c00280030a961b942ec839b0a420924062806f15960984564406fa2261c340ea8250809b004c33382d88027004c338804d00d32c6c1308afe80b3063c567404d802619c4136826915d1004e0118003002244bc0098b3f16962d0c29f818f159e39ac1348b088027001411180230022004c0268b9716ea246443988bf1d5a2d8418293d6809b004c00282230046013402c818f001206040378b6a80b30014111802300b21074008405995a64ebc5a9404da25e01340028223004615ac0c78b6b16da14fc02c8918809b004ca3f8e5a80270014111912f004601340098bc916ea0544028c18f15c101360028223225e008c001800900d2063c02693af02a22d8a026cad715c633145684013a25e01340c780131156164a009caf116ee004c795404d800a088c8978023009a04940a880b8809b00441b480050446008c106804d15a62b5c57180510a7e51cc243404d80220d7c0a8807b09262e62011c0090046022c0268bcd0cd20272026c26f0115008e004802315ce263c0048b9d0a7e001402684730b2221fc3dd802315ce000c5a8801100c62d9c1378bcd086e02761328b20811700244bf80238012008c040cb2100af098458240238012000c5a8805717a60d0c0118669179a11f4aa040578012008c3388b210cca09a45e64023801200141118b9d0a7e15b4239859110e621d4834853f0012008c5d5400b86a600440ad80570102431433f800a80df430c48c405990e621d445f90690635002e10683690016037c823401180de004404e8059165a2cc400280af031e2ab404586651672520c59784f1165223942798b36811701bc02c8011015e063c0048b3b0ad60eec056405980de004404e8009099a159c05780bd01162cec5568b2d0a86119c02c85910cca21cc09e88bf28fe11d2045c0bd015e00442b3806f013a00242c486a316762ab40548b35093a226c2a180ad00b213640458591164a19c4182887516720a247ed84ff091d02f6008818f015f01bc1f840ad960e2cd44828aac815301bc008809d155a00ec59740978b1e164c2a183a680df01bc008809d012e12f455c854312ea095458984bd0d122e943348b8e81432b14a2c8bb2807f00fc5e4409f9b1a25d45f5409997da25d46c740978022063c03784bd012b096c5b6407b96d60ef45bb406f80120cba020c0090f06001420d85670a82372c0688c0480770104a2c4029805200240028ac7173a013405740298012) (q (ReplayFast.packedGroup 6 0x60188003109a0004224407f87c60b3203dcf7501e23f7203acf3300ea122c5bb407585fa0bd45a9403b9f12543a011c27d004500962038089000d002e369800a800f0bc45b4803b0326001c56a803b168201d45c681ef0fd61c2c03d8b8900fe00945aa841b05822bca03dc03b15aa001c5a080bb156a01eca2c8b8100ea2e340f78b8b01262e1c3f5870b017240d445b87b5013a2bca049c7eb03de005c46d927f09fa0174277821705d22e2420d880f16a901d605d8ab500f651645c08017007612445c38665171613bc20d807509fa2e22003c09300f6001c05d8ab5002e2e043388ea1161d001e0498ad5000e02cc18380bb156a01ec00b8b811d422c3c9eb8b2927da19a45c340b395aa024c00389df1719001e05d8ab500f62e2c5fa8107007602cc5aa82750602001c35f87eb171902ce5c480bb156a2e2c5c08b7f28364bdc3f44093912e02ec55a807b0126041c5fa88931715024e56a8b5506ae00ec04980bd1126106c8e087ef119213f45c692b91711024e01d89df09de1fac2a891550dd209e436282ad0996428c7c487eb0846181c1b3877d04f219a4016953880f700ec0c98ad50fb6406c04987db203601ec5a080b3170643745aa941b16fd02ce8e0889716a901ee3ed901b00f602cc05f817500762e0c8e08b550e0e024a05fc03b03262b52059c03b00f62e240598b8b03de2e343ed88bf03262b54a918b8281671f9445e80bb206a2ad203dc03b01762ad403d8b5501662e2417084ef170102ce012803b0fb6406c0c98093817e2b5203dc03b09ee00ec0c98ad5050602f486e807b0fb62e345c380bb024200ec0598b89018219f404940c1917e4bac961931d0bbe18ec3568fa6817b13bc01d407b807602f4277807b0f0600ec3ed901b0836064c56a93951652236c05fcb8d0d9e2dfa05ec07b017a02ec55a8b8102ce2e0a05ec03b09ee02ec55a807b0fca22f481a8b8880f701ec5c540bb807606541788b6881732d0436a8b8a80ff01fc01d40b3832a23f2058c18d032d02be270950e815347ec2eb80a880f301e48c940ad8abe005a054ce850c55029e7038e011b05027e2d681ca813b187c17d875681331fc40f088e8812f08ec8dd40938f2a3ea2046cbcd166a2e940e68ae081173efc7a394b31e7d022604484c10da203ea044c4c101120f641e58f5a81133d4c1e98fea810f15f4191820d0422060c9314083877e4a9c304802680ff2e343838b8880fb153c14d407780ee035a03dc665002d01d62a7829c80df3ee40f58f368007000c3a5406380062b7a030c0031631017e0018b3280b3000c5b9405380062d22028c003176d012e0018b5e8083000c5e3403f80062f0201ec003178900ee0018b848073000c57e4031800611fa014c0031745008e1cd8231049500863bf8781039d005e00180168027004c00cc37124c5004e3e292fa8023000c95f400ba7fa1e22004c0030d2500160aa83430eee09cc18f81768007000c0058009000a149458440098016014400280090cce2d3a004c00b002200242b5800500a24c6458440118016150c004856b0b1e21cc83488bf10ea00145a58b4f08fa241458483bb0ce22d0c18d8b44801700140058aae801300245a88005800a008c00880130ad600642a1858f10e621d445f87dd203e008402888250052106c279804a8053002498d8188804315ac2a1858f10e622fc5b293191d5a0eec58f4019802600140118019083613cc2b580290a8200e200cc0230022004c01485410ad6163c43988bf00160082009c0050046006401d801300810046011803d00620d0401f805300fa15ac182801106d2002c2c4897526322e6c58f820d003619bc2da873103a2222c18882e280a70014011803d006200fc01d801380a2004c279841a80a30eec50c8e7a807f0d0401f807d0081012e98c8b1c8083017c1dd800917a25154590403f8a8600441b4803b0ad6163c4398875117e1f740b48bcf014a029c58f8b9b0776006c43e81d1095500ee0048bd2806300f4a3f80310a8200642b580398b1e21d480f882500162b0a018c0230053002c5624023800a008c2b580290dda00c42a1858f10e622fc98c897503860eec756867116ad00c6376855b006215ac005803915622b0c043928b0cca232447c850e80631bb42b5800b0776199c041809710e622fc756879916c21a0c5f04029804615ac002803112ea4c6401486650cce2c42014c56b2632150c2c7887320d222fc376855b0ef6002c2c4803b0a1e11f401f8b17092e4dac0cc858327762c4c0148538807f2c74386903b162500ee2a183bb0ce244bc5cc8b97090e1a0c5c74031801600c4333855d155500c600286ed004615ac2ad877b00162b0c560847d0b2621cc45f906900762af424b803102ba160c9dd8539157200a60628409005100ee005870d20762ae2014c68308a5008e00c80230a86002c00480291642199409181b68047002c3388028802700242b393191641001600580051806004c2b5858f10ea1f74011834100fa0282011c00b000a004c55d800b180615ac2c788750fba1ecc0504013800a006400980230fca22f4004834b17a500e62b5858f10ea20240058ab115561e3455486cd016500867568ab0800b00842b5800500720eec2a1858f10ea1f74a2c931916290016010856b000a00e401d93190ce22c5201cc0050ce2) (ReplayFast.packedGroup 6 0x22fc3da88070f7221f433f86bb0cd218545658757014a05aa004c01f0036005c00986650022064c2428195083600245538ae515c60d242a780191596461405287db0fca22fc45e80230d7619fc0998ad1060a0f02011c6392a4a000c068809101ca3d62004c01700261994008841b003e006c0ca802300122b0c36787e90fba46143348b1c8013004c00b866928fe0024014801b06be005c00986650022106c00f80f703260654017828d02561b3c9c58b0a805f05ec3f4901f005e2abc8588aba805f05ec3f487dd0e3e461458a81091611002600d835f002e004c3328011083603dc0c981951a220024aa88307112e0c8407c80df02e205fc38f87e90a9e041c80f938f055500a627e80108047005c3328193179e1b3c3f487dd032a13f428080a10052225c5a7401f8036004c0088193032a2e8455c80191626005c3328ba90a9e0d2456c835f129a4c1459687db0fca406c45f88bd286a548c00f8ba7060a0f0431686330045004e00a82690022064c0ca8013002a09b457440118022018413080388023004400cc669002d0056081803f032a00540098068802b064c01f40138026001c0cb84230fd6181c8b44013800e065c21187eb0c0e005c01a802d0b35001e00b800709020064106803b032e00541b193d70efe00bc00982270cde10f40329443111500ee00b8007016e19bc01d8015802e001c00c85530b2e140427d84f5002a00b40cb93d706c6083400b80b300820cac1aa842f044d01060cb93d70616065c9eb8363002e19c4114816f0152075c0704015800e13d427d85010032083400b815b269a065400a83690482015200ac01b002a0104025403b890214d47858e5520da437c87c80ef1c79001e00380c50032006c107803b27ae004c33f824325522b2494181d68077001c1078017032e02dc2ce948c800f006c01d804d000e012402b404d809a406402bc26d159100ee00c801b002e19c456c8ba9174a00ec0ca805384de2db2026c091000e2bfc0428f2c8093005c338801b0032013401d8195008309bc145403b832e517c06e8ab88033006c02486a301b601747cf401386c60834891909b005a531411382352569001e04d8ae0800b006c0208005002e001c0098019032a001c46d80ea80532d945728ba91766032c04640198b3a001c00c870b0eca005c280808311b60b6c38380b909fa1da43b0804b00520dd405d8051012200947c480af00750146029805110de2b6c5728167159d01461ab812b00a1014e5588b5b16ca059c59e4051a33632043f48b151576450c5d9402980522dc45a98ad313162dba025cb6115c22ee44c58bae805311c402d8267162e04dc5854007817202ec383814b0a02036c02e8083000e06540148f810006025459640298052036456c4029802e04ac5a98b5904de03440018b61090a3e42003c007032d007e5ac812b15b1001e05c80bb0e0e00a400b85010106017406d87eb003e16f40258ae115b22b2400180071f25012e0958b6104ba2c92014c0170a02020c02e80db017202ec383814b1f02000c0cb801f15ee09b45d2401f8fd61ca42be90d905990016020801b00ae018400f8061002e0b6c01e8371017201440318059002220dc688947f00521a64029804b01964d1c104800480b3099402c40578036017c4b680108083006c020801700ae01f4009c66f002501f600d80571ce2004202bc05700bf017c12c803880af010409c819301a9010600b804100ae0182020c041002e015e02b819301d5015e1b992630e521c8c1664041802239c400fc25500bd006e02b8b2100362dec00b826f0cd22f3200dc081002e19a400d8bcd04ba2cea00dc10f15ce005c020867117a60654563937f1162406c1068349175615dc065817d275605e418b801f0146049c1cb810d003607441138b510c5606b4303807d05d20b8a088c0932005043e0c98040821b005c3388bd328fe0e5c5e886d516a104169a680168207040c135826d16e9040e2368afe81ff2be41358b6e81fb19a419d40fb81ea005c578826d04c22dd43348b0c81eb09bc132826b15fe005c3348ae881cb02145828af715522b2400b86cf0cca1fa49fd836a80470da48f2919b018a049c011401d86fa1a4400e40d5829a0352053c0a701ca1c346c240eb81d609ac136826119dd03ae075826904de31a2075c23d195101ce039919481cf019c15d88ae81cb1c44053408d8aee12540958003103205da024c78f044a023200ac0490029038657c8afb16022c145648b03250a2aa206fc12b051a2d94592894d161502be13b85f680130c1c6888321264a00240ca850109fa167405780df0d76038437186e101c7024401240e1860e002427e80af09ee16740ca82ab0ee60244a208607078a009206fc76b0eca18b4155943f075203fc9b340d980063e5206bc44f0f41035606a809d04ba31ea06ac09d1951001e310800681a70f6c0034085810a001a068c463000d033e23d8006819b0f6400340c987ae001a063c3d3000d030e1e8800681830f3c00340bf8796001a05ec3dd000d024e30e8006806300c4049400187a20002005c547001500161ab800480370d8c00d40838172020a010c02111e502ee2d281ef083502e627b89e70a6102ce106836306690276135826d04b23462049cfe10d5e3f62044c6110c0a0092018c6b10d5a3f6a001c3b1000d)))) (q (q (ReplayFast.packedGroup 6 0x1d3c0528007214617a2007c5a90b6a017425f86ff0a120e94056842b09b500360068f631ec201740008017001e190c0088f5d008644d479684470d663d92008c00d1ec601740008017001e3d841d791750045003e7b085b50c0a17fc3018601001e3d0c7b28f5d01520aec22184d30021003601b8001004a3c1c8018019102a3e9400b800d1ffa00ac80480130b6a181400381351f99004e02e88710026018403f402b8bb63822014c6d3200d006602e80010032180c014907d2a4a413c89a8fcd099a40247cd82bb002e00ac0338801019619ca015c00f0b5a1902014c05d0086190a012c065014d0006000803d1f6100060008fad004a00a40158faf018e0ff4797402b805200940008fad001b4264a92800d00820eaa014c02500023eb47d980bd01863cbc0238fae804b00040148fac80030094000838f08ae033404683c31e5d009601280f31e5d0096202800180560094000402b81e23dc2012c6b11f65000622b809b1f660e3c00b841300b600047978025006603a47c280791f6a17b410d906f0055000600b84131f66115c04d83ef1f5e000422283b71f0900ae0f98faa80530fec79783f301e63ec200fc03d01c5004e00b801f0006010a008d16122a600a2007c03d01f602bc003c00f000e018c04a400f80260044028805d000e018c00785ff22ea0062007c0130022017401591750c0a010c028800f000e0344055402b802600440218051001e001c031802b01120b32015c0ab0056031c06681eb1f8d00ae0158f3503c23cf2015c443017e3d52009c0fb00ba02bc321400f80ba003c321805b0025003e02c800700c6014400884e10031001e003800f00aa00ac04e400f801e00ae0038091002201bc35d80390cd21984937802a803f199420d400f801e001c060803b0139004602e862f0c6a0282007c05b0121001e0ab809100b6002489b800f000e01b490a802a800f44dc007805d000e0c341b48044800f003c12491370aae53ac8d485e30cd20e34262836f000d003e748806f00ba01c48ca80110a52003c00f804d012201bc89b807100620174187805b232a004429a85292822065c0c6804b27be421404b81da80630dbca088196803f01c48cb9215003e0abc2ef82c9054d007e0809397061a0da416580b0801f01bc0389195002204040079197242a3a44048913700b6016402e807723a208e411f804b269e007c18681d1059a03aa00fc535055e177c0d9926b0dfe183c95080750cca00c400f807a809701740258149002901be027809080c70204039809900c6022c02780b707de01ba05bc05b20dd018e30183e500c6103410391f8813302041f680b7010101ce0398081013202dc045804f00b641bc03740b7809e02dc35d8609029203b2050c2cd0c7902661f6808080df01bc00a408b8102022c1f7805b20de075a045c04f0c060f942ee81cf081a46a400840818116539c040907d03ad022e040907d00550206301808b0bba0202045c05d0c8102061e1907d013101be04584a70d6201ba032c0d10087010c00d80b9010202ec3a68051015e019403e85090216413c2f080a081730204059c041001102065b680b3010202e2059c01b008702cc02180bb002e2ae456c80c500822e7c0cb866517524a5ca4188b1168a22fc44b92c516b103160608043802e00ec5b68669008503060048196817701745d340b984b62cb2028c051002d02de0578017010219a4a6e40b380aa03ea057c05b001102a68009009018e3da2053c0cf002902962f786251096019a051c03d2005017602e80fa81373ec40648fb2811b02347d7405d80ba002202cc09b0082017ca92805f007a0164050c0910031026e01e805900be024402080250dee12ba02cc03d0135007602c801c8137017c0489029291902560d880950136031c7b1409b81860252017c74f005d02567ff80bd1eb900be35e802e811b3eb405f8fb0802341940084087810e0042041c7b10021009e01380108103236c008407d8fd60042035d155002101a60f7801080cb108c0084063a0da0042030c57b0021017e27d801080bb13dc008405b89ea004202cc57d002101560c9801080a31214008404f89020042026c55300210116016802b03ae011495a8275087d012e123830f006101262cb8010808313bc008403f820a004401d8191041a4634113804f06ed001e0038010807b1674008403b832a004201cc07121e900660118018806b063c07d402f8bf6039a014c06b0261008e01180bf018e3d5a011cf5d019a3fba010d1d5254e1e8a00fc0a70f35007606b879e80333fcc7b080c11ff9004e00480fa801700f400580150326236c10e8b78801700f40c986308013004400980090016236c0c9811e8017004c00b80110012199400580170022004c00487eb042e004c0048011002e02ec00c801d1352064c46d80db00ba19942428195029605c406f87e91f023e0c3ee800301e2397c55c401d802e154c01687eb0e16108c34a869111b60d9c2be8665032606541ba866109f600740e7802100a24d14999400b802e236c33482708013005c00986650836002400d800b2a4623243f786cf003d002e004801b002e004c332801103262b940ca8aa706922b74386874d003e12140118acf112e1d1456890090016034427d8ada8047153c1a4870d002e1b5481e9035063222c445b88b91176) (ReplayFast.packedGroup 4 0x12006c00d010d0056006919e8027003400a4005801a0054009803b00460a2c0024023802600ec5bb4013832e004c02e8ae2802701745d380130043037400d401380ba01a4009802108d2032c01e8f9b298a44ac057820f291900866f88bff10da33da009c00d009201f4867860722d201f49eb80131942473401e84ae802700349eb808700fa1df485c802d011e0b1436381470032004a00fc15b048200fa001c00d00921df402f80930c86008400180d1003e3b9c2128ffa8033016c003401380ba01aa008c00d0c85003e02e8508801b005c334800d0012016c02180d1001e0034004805b012201447b0400f801a005c004805b00ba1994008803b010a003a008c0b30019003e5748b0116062aa4a298af8801b03f400b4007812200f4000800d0c2a025400380111ec203247ab8615012a0174007850909c213342728f6920fa424c2f48f4322b200bc7b340118002034c05e8ff3209e402400881c9200d004605e80d31fe6003c2708fbf03fe017428484cd20fa00bc7e6400f80820efa003c00d0c2a025401b80010bd61824308860d004e001c06980bd1fe63c1c8028fcd2012003c0d181f3200e019c00d85cb0d7a1d3c3ff80a50d0218a2003c615012a183430886090b6a00dc7b08e3b1eca3d0c7b480c90d563d5c0078f670b96)) (q (ReplayFast.packedGroup 3 0x13a40034003802609bc00080af1565000601580190006088c01d81750002003c1b68083002e004c01d877d04de013c19d801f0cde0052001c05d000a0064111802b003a00b41b680130006005a016c019044600ec0ba80018296000409580b500250066009805b00310056002805d0afe2de4369801d08d2032c0ba80db164e3e647cb80150dfd00ae00e801b01ba004a008c05d0021009e00280cf0126028a012c0530025007600e8ab9002600ec029402382c605d40cb401d8026058c0ba8197015e0066002805d007a00440678110800b001402a80f500ba2dda006c37302ba4994006801d09d20062002c01304de) (q (ReplayFast.packedGroup 2 0x1c02d805f001e027c833800904de2db45bc846900510056338801180060cea007c001000a000c007800700b6169438692650035003e007801308d24022007c0030049002600180fe800f004401380128003000402b80128003000c0118000800700640044001803a004c01080f500060004559807d0012) (ReplayFast.packedGroup 1 0xb803d000201740018005002a00240058013002200d4003805f001a048433e81b91f5209bc15b400980ba000c0028013002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32316 : (runProg 6 (evenMask 217) (s32316,get4 s32316 0) p32316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h84 h88 h94 h103 h108 h118 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s32316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R (R Z7796 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u24 Z1006 24),Z4528,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u108 Z1862 108),(R Z5170 u103 103),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2603 113),Z5857,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z139,Z3765,Z139,Z139⟩,⟨Z1304,Z4687,Z1304,Z1304⟩,⟨Z2067,(R Z5335 u84 84),Z2067,Z2067⟩,⟨Z2789,Z6244,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4088 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,(R (R (R Z4949 u12 12) u76 76) u84 84),Z1440,Z1440⟩,⟨(R u108 Z2285 108),Z5505,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2994,Z6620,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z755 80),(R Z4278 u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5014 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2420 109),Z5694,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7059,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u118 Z1128 118),Z4580,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1948 u54 54),(R Z5206 u84 84),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2647,Z5988,Z2647,Z2647⟩⟩,⟨⟨Z244,Z3855,Z244,Z244⟩,⟨Z1348,Z4728,Z1348,Z1348⟩,⟨Z2133,(R Z5360 u84 84),Z2133,Z2133⟩,⟨(R Z2836 u103 103),Z6410,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4115 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),(R Z5543 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3025,Z6713,Z3025,Z3025⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4354,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z5750,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3261 u128 128),(R (R Z7171 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1192,Z4612,Z1192,Z1192⟩,⟨Z1972,Z5249,Z1972,Z1972⟩,⟨(R Z2678 u84 84),Z6032,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z298,Z3881,Z298,Z298⟩,⟨Z1383,(R (R Z4917 u12 12) u76 76),Z1383,Z1383⟩,⟨(R u108 Z2177 108),(R Z5385 u84 84),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2927 113),Z6524,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,Z4183,Z556,Z556⟩,⟨(R u29 Z1506 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),Z5588,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3046,Z6812,Z3046,Z3046⟩⟩,⟨⟨(R Z933 u84 84),Z4412,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z5047 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2518 113),(R Z5792 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,(R (R Z7556 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3722,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z4647 u103 103),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2035,Z5311,Z2035,Z2035⟩,⟨(R u118 Z2772 118),Z6134,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4064 u12 12) u76 76),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1409,(R (R Z4933 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u108 Z2220 108),(R Z5417 u84 84),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2975,(R (R Z6568 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4228,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2364 109),(R Z5628 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u108 Z3081 108),(R (R Z6862 u64 64) u128 128),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u24 Z990 24),Z4450,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1845,(R Z5130 u103 103),Z1845,Z1845⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z5823 u103 103),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3455,Z7719,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R (R Z7817 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z1042,Z4539,Z1042,Z1042⟩,⟨Z1871,Z5186,Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z5883,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3793,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1323,Z4702,Z1323,Z1323⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5339 u84 84),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2801,Z6272,Z2801,Z2801⟩⟩,⟨⟨Z478,(R (R Z4096 u12 12) u76 76),Z478,Z478⟩,⟨(R Z1462 u76 76),(R (R Z4953 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5519,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z2998,(R (R Z6627 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z759 80),(R Z4300 u84 84),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5018 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z5714,Z2435,Z2435⟩,⟨(R Z3181 u64 64),Z7101,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z4588,Z1148,Z1148⟩,⟨Z1954,Z5221,Z1954,Z1954⟩,⟨Z2652,Z5996,Z2652,Z2652⟩⟩,⟨⟨(R u8 Z263 8),Z3861,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1355 u94 94),(R (R (R Z4905 u12 12) u76 76) u84 84),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2156,(R Z5369 u84 84),Z2156,Z2156⟩,⟨Z2840,Z6418,Z2840,Z2840⟩⟩,⟨⟨Z525,(R (R Z4119 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1493 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R Z5560 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3030,Z6740,Z3030,Z3030⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4368,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1761,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2506 113),Z5757,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,(R (R Z7291 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1197 u88 88),Z4619,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1989,(R Z5277 u103 103),Z1989,Z1989⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6070,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u8 Z308 8),Z3885,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1393,(R (R (R Z4921 u12 12) u76 76) u84 84),Z1393,Z1393⟩,⟨Z2182,(R (R Z5392 u84 84) u103 103),Z2182,Z2182⟩,⟨(R u113 Z2939 113),Z6534,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4196,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1510 29),(R (R Z4986 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),Z5598,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3050,Z6831,Z3050,Z3050⟩⟩,⟨⟨Z959,Z4418,Z959,Z959⟩,⟨Z1818,(R (R Z5051 u12 12) u76 76),Z1818,Z1818⟩,⟨Z2522,Z5800,Z2522,Z2522⟩,⟨Z3395,Z7597,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4655,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u8 Z2040 8),(R Z5316 u84 84),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u118 Z2776 118),Z6146,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4068 u12 12) u76 76),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1413,(R (R (R Z4937 u12 12) u76 76) u84 84),Z1413,Z1413⟩,⟨(R u108 Z2225 108),Z5443,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2982,Z6580,Z2982,Z2982⟩⟩,⟨⟨(R Z695 u16 16),Z4240,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2384 45),Z5637,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u108 Z3088 108),(R (R Z6883 u64 64) u128 128),(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨(R u24 Z994 24),Z4478,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1850,(R Z5140 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z5828 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3462,Z7733,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z4551,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),Z5190,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z5950 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3800,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1330,Z4707,Z1330,Z1330⟩,⟨(R Z2082 u72 72),(R Z5345 u84 84),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2815,Z6350,Z2815,Z2815⟩⟩,⟨⟨Z491,(R (R Z4103 u12 12) u76 76),Z491,Z491⟩,⟨(R u29 Z1468 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),Z5531,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3009,Z6668,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z807 80),(R Z4312 u84 84),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1723,(R (R Z5022 u12 12) u76 76),Z1723,Z1723⟩,⟨(R (R Z2459 u16 16) u64 64),Z5724,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),Z7137,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1156 24),Z4596,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1961,Z5229,Z1961,Z1961⟩,⟨Z2662,Z6008,Z2662,Z2662⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨Z1360,(R (R Z4909 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u108 Z2164 108),(R Z5376 u84 84),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u24 Z2859 24),Z6434,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z534 u12 12),Z4136,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1497 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R Z5565 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3034,Z6793,Z3034,Z3034⟩⟩,⟨⟨Z906,Z4386,Z906,Z906⟩,⟨Z1770,(R (R Z5039 u12 12) u76 76),Z1770,Z1770⟩,⟨(R u113 Z2510 113),Z5772,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,(R (R Z7376 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1202 24),(R Z4627 u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1999,(R Z5290 u103 103),Z1999,Z1999⟩,⟨(R u113 Z2720 113),Z6096,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z340,(R (R Z4054 u12 12) u76 76),Z340,Z340⟩,⟨Z1400,(R (R Z4925 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2204,(R Z5404 u84 84),Z2204,Z2204⟩,⟨Z2952,Z6554,Z2952,Z2952⟩⟩,⟨⟨Z618,Z4208,Z618,Z618⟩,⟨(R u29 Z1556 29),(R (R Z4990 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z5605,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3056,Z6840,Z3056,Z3056⟩⟩,⟨⟨Z980,Z4430,Z980,Z980⟩,⟨Z1824,(R (R Z5055 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z5806,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3417,Z7688,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z4664,Z1254,Z1254⟩,⟨Z2044,(R Z5323 u84 84),Z2044,Z2044⟩,⟨(R u118 Z2780 118),(R (R Z6166 u64 64) u128 128),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4076 u12 12) u76 76),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1418,(R (R (R Z4941 u12 12) u76 76) u84 84),Z1418,Z1418⟩,⟨(R u108 Z2270 108),(R Z5465 u103 103),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2986,(R (R Z6597 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u80 Z712 80),Z4248,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1594 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),Z5654,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u108 Z3098 108),(R (R Z6931 u64 64) u128 128),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z998,Z4491,Z998,Z998⟩,⟨Z1854,Z5158,Z1854,Z1854⟩,⟨(R u49 Z2578 49),(R Z5835 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3467,Z7742,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z4560 u103 103),Z1095,Z1095⟩,⟨Z1937,(R Z5196 u84 84),Z1937,Z1937⟩,⟨Z2642,Z5964,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z226 65),Z3843,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,Z4715,Z1341,Z1341⟩,⟨(R u109 Z2115 109),(R Z5354 u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2822,Z6380,Z2822,Z2822⟩⟩,⟨⟨Z503,(R (R Z4108 u12 12) u76 76),Z503,Z503⟩,⟨(R u29 Z1474 29),(R (R Z4961 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),Z5538,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3021,(R (R Z6700 u64 64) u128 128),Z3021,Z3021⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4340 u103 103),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1735,(R (R Z5026 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u80 Z2470 80),(R Z5731 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3254,Z7149,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1186,Z4604,Z1186,Z1186⟩,⟨(R u118 Z1966 118),Z5234,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2671,Z6024,Z2671,Z2671⟩⟩,⟨⟨(R Z294 u72 72),Z3877,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1376,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1376,Z1376⟩,⟨Z2171,(R Z5381 u84 84),Z2171,Z2171⟩,⟨(R u118 Z2878 118),Z6496,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z550,Z4163,Z550,Z550⟩,⟨(R u29 Z1502 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),Z5575,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3042,(R (R Z6805 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z927,Z4402,Z927,Z927⟩,⟨Z1799,(R (R Z5043 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u113 Z2514 113),Z5786,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,Z7495,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z4639 u103 103),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2031,Z5300,Z2031,Z2031⟩,⟨(R u118 Z2768 118),Z6114,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4059 u12 12) u76 76) u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1404,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1404,Z1404⟩,⟨(R Z2212 u44 44),(R Z5411 u84 84),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2965,Z6564,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4220,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1566 29),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2360 109),Z5613,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6848,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z984 u84 84),Z4443,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1831,(R Z5083 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2550 113),Z5814,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3428,Z7706,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),Z4675,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2048 8),(R Z5328 u84 84),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u118 Z2784 118),Z6196,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4083 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1426,(R (R (R Z4945 u12 12) u76 76) u84 84),Z1426,Z1426⟩,⟨(R u108 Z2276 108),(R Z5486 u103 103),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2990,Z6606,Z2990,Z2990⟩⟩,⟨⟨(R Z746 u16 16),(R Z4258 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u80 Z1638 80),(R (R Z5010 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2398 45),Z5662,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7015 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u24 Z1002 24),Z4519,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u108 Z1858 108),Z5163,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2589 49),Z5851,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3495,(R (R Z7767 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R (R Z7807 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u24 Z1007 24),Z4531,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1863,Z5176,Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z5858,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z141,Z3767,Z141,Z141⟩,⟨Z1307,Z4688,Z1307,Z1307⟩,⟨Z2068,(R Z5336 u84 84),Z2068,Z2068⟩,⟨Z2795,Z6252,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1443,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1443,Z1443⟩,⟨(R u108 Z2289 108),Z5508,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2995,Z6624,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4282 u84 84) u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5015 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),Z5702,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3158,Z7060,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u118 Z1131 118),Z4583,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1950 u54 54),(R Z5207 u84 84),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2649,Z5990,Z2649,Z2649⟩⟩,⟨⟨Z247,Z3856,Z247,Z247⟩,⟨Z1349,Z4730,Z1349,Z1349⟩,⟨Z2136,(R Z5361 u84 84),Z2136,Z2136⟩,⟨(R Z2837 u103 103),Z6412,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4116 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z5547,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3026,Z6723,Z3026,Z3026⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4360,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2497 49),Z5751,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3263,(R (R Z7172 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z4614,Z1193,Z1193⟩,⟨Z1983,Z5252,Z1983,Z1983⟩,⟨(R Z2679 u84 84),Z6036,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z299 u72 72),Z3882,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1388,(R (R Z4918 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u108 Z2178 108),(R Z5387 u84 84),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2928 113),Z6528,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,Z4184,Z557,Z557⟩,⟨(R u29 Z1507 29),(R (R Z4982 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),(R Z5590 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3047,(R (R Z6817 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z934,Z4414,Z934,Z934⟩,⟨(R Z1814 u103 103),(R (R Z5048 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2519 113),(R Z5793 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3355,(R (R Z7566 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1214 24),(R Z4648 u103 103),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u8 Z2037 8),Z5312,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u118 Z2773 118),Z6136,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4065 u12 12) u76 76),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1410,(R (R Z4934 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u108 Z2222 108),Z5420,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2976,Z6570,Z2976,Z2976⟩⟩,⟨⟨Z671,Z4231,Z671,Z671⟩,⟨(R u93 Z1581 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2365 109),(R Z5629 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3082,(R (R Z6873 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z991,Z4458,Z991,Z991⟩,⟨(R u108 Z1846 108),Z5135,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z5824 u103 103),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3456,(R (R Z7722 u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R (R Z7841 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z4543,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),Z5187,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),Z5890,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3794,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1327,Z4703,Z1327,Z1327⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5340 u84 84),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2803,Z6280,Z2803,Z2803⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4099 u12 12) u76 76),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z4954 u12 12) u76 76),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5521,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z2999,(R (R Z6628 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z768,(R Z4304 u84 84),Z768,Z768⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5019 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5717 u103 103),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R (R Z3182 u54 54) u64 64),(R (R Z7106 u64 64) u128 128),(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3637,Z35,Z35⟩,⟨(R u24 Z1153 24),(R Z4591 u103 103),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u118 Z1956 118),Z5222,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2653,Z5998,Z2653,Z2653⟩⟩,⟨⟨Z267,Z3863,Z267,Z267⟩,⟨(R Z1356 u94 94),(R (R Z4906 u12 12) u76 76),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2157 u44 44),(R Z5370 u84 84),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2846,Z6420,Z2846,Z2846⟩⟩,⟨⟨Z531,(R (R Z4120 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1494 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),(R Z5562 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3031,Z6742,Z3031,Z3031⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4370,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1762,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2507 113),(R Z5764 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3323,(R (R Z7331 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1198 u88 88),Z4620,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1994,(R Z5286 u103 103),Z1994,Z1994⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6080,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4050 u12 12) u76 76),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1394,(R (R Z4922 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2187,(R (R Z5393 u84 84) u103 103),Z2187,Z2187⟩,⟨Z2942,Z6536,Z2942,Z2942⟩⟩,⟨⟨(R Z561 u76 76),Z4199,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1553,(R (R Z4987 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2337 45),Z5599,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3051,Z6833,Z3051,Z3051⟩⟩,⟨⟨Z960,Z4420,Z960,Z960⟩,⟨Z1819,(R (R Z5052 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u49 Z2524 49),Z5801,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,Z7606,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3738,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4656,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2041,(R (R Z5319 u84 84) u103 103),Z2041,Z2041⟩,⟨(R u118 Z2777 118),Z6154,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4070 u12 12) u76 76),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1414,(R (R (R Z4938 u12 12) u76 76) u84 84),Z1414,Z1414⟩,⟨Z2235,Z5452,Z2235,Z2235⟩,⟨Z2983,Z6586,Z2983,Z2983⟩⟩,⟨⟨Z696,Z4243,Z696,Z696⟩,⟨(R u93 Z1591 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2385 45),Z5638,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u108 Z3092 108),Z6893,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u24 Z995 24),(R Z4483 u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1851,Z5141,Z1851,Z1851⟩,⟨Z2575,(R Z5831 u103 103),Z2575,Z2575⟩,⟨Z3463,Z7735,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),Z4555,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z5192,Z1924,Z1924⟩,⟨Z2626,Z5954,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3823,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1335,Z4708,Z1335,Z1335⟩,⟨Z2083,(R Z5349 u84 84),Z2083,Z2083⟩,⟨Z2817,Z6362,Z2817,Z2817⟩⟩,⟨⟨Z492,(R (R Z4104 u12 12) u76 76),Z492,Z492⟩,⟨(R u29 Z1471 29),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2299 45),Z5533,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3011,(R (R Z6672 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R u80 Z813 80),Z4326,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1729,(R (R Z5023 u12 12) u76 76),Z1729,Z1729⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5725 u103 103),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3234 u64 64),Z7139,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1157 24),Z4599,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u118 Z1962 118),Z5231,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2665,Z6014,Z2665,Z2665⟩⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,⟨Z1368,(R (R Z4910 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u108 Z2165 108),(R Z5377 u84 84),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u118 Z2867 118),Z6436,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z535 u12 12),Z4152,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1498 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z5570,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3035,Z6795,Z3035,Z3035⟩⟩,⟨⟨Z907,(R Z4392 u103 103),Z907,Z907⟩,⟨Z1788,(R (R Z5040 u12 12) u76 76),Z1788,Z1788⟩,⟨(R u113 Z2511 113),Z5780,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3331,(R (R Z7387 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1203 24),(R Z4628 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2001,(R Z5291 u103 103),Z2001,Z2001⟩,⟨(R u118 Z2762 118),(R (R Z6098 u64 64) u128 128),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z343,(R (R Z4055 u12 12) u76 76),Z343,Z343⟩,⟨Z1401,(R (R Z4926 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2209,(R Z5405 u84 84),Z2209,Z2209⟩,⟨Z2958,Z6556,Z2958,Z2958⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4211,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2357 109),Z5606,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3061,Z6842,Z3061,Z3061⟩⟩,⟨⟨Z981,Z4432,Z981,Z981⟩,⟨Z1825,(R (R Z5056 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z5807,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3418,Z7691,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),Z4667,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2045 8),(R Z5324 u84 84),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u118 Z2781 118),(R (R Z6167 u64 64) u128 128),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4078 u12 12) u76 76),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1420,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1420,Z1420⟩,⟨(R u108 Z2271 108),Z5472,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2987,(R (R Z6598 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R Z722 u94 94),Z4251,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u93 Z1595 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2395 45),(R Z5655 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3100 u128 128),Z6984,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z999,Z4494,Z999,Z999⟩,⟨(R u108 Z1855 108),Z5159,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2579 49),(R Z5837 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3488,(R (R Z7747 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1107 24),Z4563,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1945 u54 54),(R Z5198 u84 84),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2644,Z5968,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1342,Z4716,Z1342,Z1342⟩,⟨(R u109 Z2116 109),(R (R Z5355 u84 84) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2828,(R (R Z6398 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z504,(R (R Z4111 u12 12) u76 76),Z504,Z504⟩,⟨(R u29 Z1475 29),(R (R Z4962 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),Z5539,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3022,(R (R Z6706 u64 64) u128 128),Z3022,Z3022⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4343,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1736,(R (R Z5027 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5735,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R Z3258 u128 128),(R (R Z7151 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1187,Z4607,Z1187,Z1187⟩,⟨(R u118 Z1967 118),(R Z5239 u103 103),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2675,(R (R Z6026 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R Z295 u72 72),Z3878,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1380,(R (R Z4914 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u108 Z2174 108),(R (R Z5382 u84 84) u103 103),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6500,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z551,Z4176,Z551,Z551⟩,⟨(R u29 Z1503 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z5577,Z2329,Z2329⟩,⟨Z3043,Z6807,Z3043,Z3043⟩⟩,⟨⟨Z929,Z4403,Z929,Z929⟩,⟨Z1800,(R (R Z5044 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u113 Z2515 113),Z5787,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,(R (R Z7500 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z4640 u103 103),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2032,Z5301,Z2032,Z2032⟩,⟨(R u118 Z2769 118),Z6118,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4060 u12 12) u76 76) u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1406,(R (R Z4930 u12 12) u76 76),Z1406,Z1406⟩,⟨(R u108 Z2217 108),(R Z5412 u84 84),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2968,(R (R Z6565 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4223 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2361 109),Z5614,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6850,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4444,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1834,(R Z5087 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2551 113),(R Z5819 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3451,Z7708,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),Z4679,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2049 8),(R Z5329 u84 84),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u118 Z2785 118),Z6202,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4084 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1428,(R (R (R Z4946 u12 12) u76 76) u84 84),Z1428,Z1428⟩,⟨(R u108 Z2279 108),Z5492,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2991,Z6608,Z2991,Z2991⟩⟩,⟨⟨(R Z747 u16 16),(R Z4260 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R Z5011 u12 12) u76 76),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u109 Z2409 109),Z5669,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7026 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1003,(R Z4523 u103 103),Z1003,Z1003⟩,⟨(R u108 Z1859 108),Z5164,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2590 49),Z5852,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3496,Z7770,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R (R Z7814 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u24 Z1008 24),Z4535,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u108 Z1864 108),Z5177,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2605 113),Z5859,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3773,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1321,Z4691,Z1321,Z1321⟩,⟨Z2070,(R Z5337 u84 84),Z2070,Z2070⟩,⟨Z2796,Z6254,Z2796,Z2796⟩⟩,⟨⟨Z455,(R (R (R Z4092 u12 12) u76 76) u103 103),Z455,Z455⟩,⟨Z1446,(R (R (R Z4951 u12 12) u76 76) u84 84),Z1446,Z1446⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5510,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2996,(R (R Z6625 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u80 Z757 80),(R Z4288 u84 84),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5016 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2424 109),Z5704,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R Z3179 u54 54) u64 64),(R (R Z7067 u64 64) u128 128),(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u118 Z1140 118),Z4584,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1951,Z5208,Z1951,Z1951⟩,⟨Z2650,Z5992,Z2650,Z2650⟩⟩,⟨⟨(R u8 Z261 8),Z3857,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1353,Z4732,Z1353,Z1353⟩,⟨Z2145,(R (R Z5365 u84 84) u103 103),Z2145,Z2145⟩,⟨(R Z2838 u103 103),Z6414,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4117 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z5550,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3028,(R (R Z6730 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4364,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1759,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1759,Z1759⟩,⟨(R u49 Z2502 49),Z5752,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3318,(R (R Z7271 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1195 u88 88),Z4616,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1984,Z5255,Z1984,Z1984⟩,⟨(R Z2680 u84 84),Z6052,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨Z1390,(R (R Z4919 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2179,(R Z5389 u84 84),Z2179,Z2179⟩,⟨(R u113 Z2933 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z558,Z4188,Z558,Z558⟩,⟨(R u29 Z1508 29),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),Z5591,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3048,Z6829,Z3048,Z3048⟩⟩,⟨⟨Z936,Z4415,Z936,Z936⟩,⟨Z1815,(R (R Z5049 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2520 113),(R Z5794 u103 103),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3357,Z7582,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4651,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2038,(R Z5313 u84 84),Z2038,Z2038⟩,⟨(R u118 Z2774 118),Z6138,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4066 u12 12) u76 76),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1411,(R (R Z4935 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u108 Z2223 108),(R Z5423 u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2978,Z6572,Z2978,Z2978⟩⟩,⟨⟨(R Z693 u16 16),Z4232,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,(R Z5630 u103 103),Z2382,Z2382⟩,⟨(R u108 Z3086 108),(R (R Z6880 u64 64) u128 128),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z992,Z4460,Z992,Z992⟩,⟨Z1847,Z5137,Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R Z5826 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3458,(R (R Z7731 u64 64) u128 128),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R (R Z7842 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z4547,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z5188,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),Z5902,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3797,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1328,Z4704,Z1328,Z1328⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5341 u84 84),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2804,Z6284,Z2804,Z2804⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4100 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z4955 u12 12) u76 76),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5524 u103 103),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3005,Z6660,Z3005,Z3005⟩⟩,⟨⟨Z776,(R Z4308 u84 84),Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5020 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5718,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7120,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1154 24),(R Z4592 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1957,Z5223,Z1957,Z1957⟩,⟨Z2659,Z6000,Z2659,Z2659⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨(R Z1358 u94 94),(R (R Z4907 u12 12) u76 76),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2158 u44 44),(R Z5371 u84 84),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u24 Z2847 24),Z6426,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z532,Z4124,Z532,Z532⟩,⟨(R u93 Z1495 93),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R Z5563 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3032,(R (R Z6747 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z883,Z4378,Z883,Z883⟩,⟨Z1763,(R (R Z5037 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u113 Z2508 113),(R Z5766 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,(R (R Z7361 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1199 u88 88),(R Z4623 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,(R Z5288 u103 103),Z1996,Z1996⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6088,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4051 u12 12) u76 76),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1395,(R (R Z4923 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2189,(R (R Z5394 u84 84) u103 103),Z2189,Z2189⟩,⟨Z2946,Z6538,Z2946,Z2946⟩⟩,⟨⟨(R Z562 u76 76),Z4200,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1554 29),(R (R Z4988 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),(R Z5600 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3052,(R (R Z6838 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z962,Z4423,Z962,Z962⟩,⟨Z1821,(R (R Z5053 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2525 49),Z5802,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3412,(R (R Z7611 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4659,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2042,(R Z5321 u84 84),Z2042,Z2042⟩,⟨(R u118 Z2778 118),Z6156,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4071 u12 12) u76 76),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1415,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1415,Z1415⟩,⟨Z2241,Z5453,Z2241,Z2241⟩,⟨Z2984,Z6588,Z2984,Z2984⟩⟩,⟨⟨(R u80 Z708 80),Z4244,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1592 93),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2386 45),Z5652,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3093,(R (R Z6900 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u24 Z996 24),(R Z4484 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u108 Z1852 108),Z5144,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2576 49),(R Z5832 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3464,Z7739,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),Z4556,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1925,(R Z5193 u84 84),Z1925,Z1925⟩,⟨Z2628,Z5956,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1336,Z4712,Z1336,Z1336⟩,⟨(R u45 Z2084 45),(R Z5350 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2818,Z6366,Z2818,Z2818⟩⟩,⟨⟨Z495,(R (R Z4106 u12 12) u76 76),Z495,Z495⟩,⟨(R u29 Z1472 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2302 45),Z5535,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3018,Z6692,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z819 80),Z4328,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1730,(R (R Z5024 u12 12) u76 76),Z1730,Z1730⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5729 u103 103),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3235 u64 64),(R (R Z7144 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1158 24),Z4602,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1963,Z5232,Z1963,Z1963⟩,⟨Z2666,Z6016,Z2666,Z2666⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨Z1369,(R (R Z4911 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u108 Z2166 108),(R Z5379 u84 84),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u118 Z2869 118),Z6440,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R Z536 u12 12),Z4156,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z4975 u12 12) u76 76),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2325 109),Z5572,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3037,Z6797,Z3037,Z3037⟩⟩,⟨⟨Z908,Z4396,Z908,Z908⟩,⟨Z1789,(R (R Z5041 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z5783,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3333,(R (R Z7394 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z87,Z3712,Z87,Z87⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z4635 u103 103),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2003,Z5298,Z2003,Z2003⟩,⟨(R u118 Z2763 118),(R (R Z6100 u64 64) u128 128),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4056 u12 12) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1402,(R (R Z4927 u12 12) u76 76),Z1402,Z1402⟩,⟨(R Z2210 u44 44),(R Z5407 u84 84),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2959,Z6560,Z2959,Z2959⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4215,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2358 109),Z5607,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3067,Z6844,Z3067,Z3067⟩⟩,⟨⟨Z982,Z4435,Z982,Z982⟩,⟨Z1828,(R Z5075 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z5810,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3422,Z7697,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),Z4671,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2046 8),(R Z5325 u84 84),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u118 Z2782 118),(R (R Z6168 u64 64) u128 128),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4079 u12 12) u76 76),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1422,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1422,Z1422⟩,⟨(R u108 Z2273 108),(R Z5484 u103 103),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2988,(R (R Z6599 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z724,Z4252,Z724,Z724⟩,⟨Z1606,(R (R Z5008 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u45 Z2396 45),Z5656,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3105,Z6990,Z3105,Z3105⟩⟩,⟨⟨(R u24 Z1000 24),Z4510,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1856,Z5160,Z1856,Z1856⟩,⟨(R u49 Z2587 49),Z5848,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3489,(R (R Z7758 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1120 u54 54),Z4575,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1946,(R (R Z5200 u84 84) u103 103),Z1946,Z1946⟩,⟨Z2645,Z5978,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,Z4719,Z1343,Z1343⟩,⟨(R u109 Z2121 109),(R Z5357 u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,(R (R Z6400 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z505,(R (R Z4112 u12 12) u76 76),Z505,Z505⟩,⟨(R u29 Z1476 29),(R (R Z4963 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2313 109),Z5540,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3023,(R (R Z6708 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4344,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1749,(R (R Z5028 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5736,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R Z3259 u128 128),(R (R Z7162 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,Z4608,Z1190,Z1190⟩,⟨(R u118 Z1969 118),Z5241,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2676 u84 84),(R (R Z6028 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z296 u72 72),Z3879,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1381,(R (R Z4915 u12 12) u76 76),Z1381,Z1381⟩,⟨(R u108 Z2175 108),(R Z5383 u84 84),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u49 Z2895 49),Z6512,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,Z4179,Z554,Z554⟩,⟨(R u29 Z1504 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),Z5585,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3044,Z6809,Z3044,Z3044⟩⟩,⟨⟨(R Z931 u84 84),Z4406,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1811,(R (R Z5045 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u113 Z2516 113),(R Z5790 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3341,Z7516,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z4643 u103 103),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2033,Z5302,Z2033,Z2033⟩,⟨(R u118 Z2770 118),Z6120,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4062 u12 12) u76 76),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1407,(R (R Z4931 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u108 Z2218 108),(R Z5415 u84 84),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2970,(R (R Z6566 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4224 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2362 109),Z5615,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z6855 u64 64) u128 128),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4447,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1837,Z5123,Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R Z5821 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3452,Z7710,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),Z4683,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2050 8),(R Z5330 u84 84),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u118 Z2786 118),Z6212,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4086 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1431,(R (R (R Z4947 u12 12) u76 76) u84 84),Z1431,Z1431⟩,⟨(R u108 Z2280 108),Z5493,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2992,Z6614,Z2992,Z2992⟩⟩,⟨⟨(R Z748 u16 16),(R Z4274 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1659,(R (R Z5012 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u109 Z2411 109),(R Z5684 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7035 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1004,(R Z4524 u103 103),Z1004,Z1004⟩,⟨Z1860,(R Z5168 u103 103),Z1860,Z1860⟩,⟨(R u49 Z2591 49),Z5853,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3498,(R (R Z7775 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3531,(R (R Z7816 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1009,Z4538,Z1009,Z1009⟩,⟨Z1867,Z5183,Z1867,Z1867⟩,⟨(R u113 Z2612 113),Z5870,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3774,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1322,Z4698,Z1322,Z1322⟩,⟨Z2073,(R Z5338 u84 84),Z2073,Z2073⟩,⟨Z2797,Z6262,Z2797,Z2797⟩⟩,⟨⟨Z459,(R (R Z4095 u12 12) u76 76),Z459,Z459⟩,⟨Z1452,(R (R Z4952 u12 12) u76 76),Z1452,Z1452⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5513 u103 103),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2997,(R (R Z6626 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z758 80),(R Z4296 u84 84),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5017 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2433 u103 103),Z5705,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R (R Z3180 u54 54) u64 64),(R (R Z7094 u64 64) u128 128),(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4587,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u118 Z1953 118),(R Z5214 u103 103),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2651,Z5994,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z262 8),Z3860,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1354 u94 94),(R (R Z4904 u12 12) u76 76),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2153,(R Z5368 u84 84),Z2153,Z2153⟩,⟨(R Z2839 u103 103),Z6416,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z512,(R (R Z4118 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1492 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),(R Z5551 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3029,Z6735,Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4367,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1760,(R (R (R Z5033 u12 12) u76 76) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2505 49),(R Z5753 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,(R (R Z7282 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1196 u88 88),Z4618,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1987,Z5256,Z1987,Z1987⟩,⟨(R u49 Z2693 49),Z6060,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3884,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1391,(R (R Z4920 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2180,(R (R Z5391 u84 84) u103 103),Z2180,Z2180⟩,⟨(R u113 Z2934 113),Z6533,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4192 u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1509 29),(R (R Z4984 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z5595,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3049,Z6830,Z3049,Z3049⟩⟩,⟨⟨Z941,Z4416,Z941,Z941⟩,⟨(R Z1817 u103 103),(R (R Z5050 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),(R Z5795 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3359,Z7588,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1216 24),Z4652,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u8 Z2039 8),(R Z5315 u84 84),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u118 Z2775 118),Z6140,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4067 u12 12) u76 76),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1412,(R (R Z4936 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u108 Z2224 108),Z5425,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2979,Z6578,Z2979,Z2979⟩⟩,⟨⟨(R Z694 u16 16),Z4234,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z5635,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3087,(R (R Z6882 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z993,Z4468,Z993,Z993⟩,⟨(R u108 Z1849 108),Z5139,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2557 113),(R Z5827 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3460,(R (R Z7732 u64 64) u128 128),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R (R Z7852 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z4548,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z5189,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),Z5942,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3799,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1329,Z4706,Z1329,Z1329⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5342 u84 84),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2807,(R (R Z6292 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨Z484,(R (R Z4102 u12 12) u76 76),Z484,Z484⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z4956 u12 12) u76 76),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2297 45),Z5526,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3006,Z6664,Z3006,Z3006⟩⟩,⟨⟨(R u80 Z806 80),(R Z4310 u84 84),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1712,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1712,Z1712⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5721,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3211,(R (R Z7127 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1155 24),Z4595,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u118 Z1960 118),Z5226,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2660,Z6006,Z2660,Z2660⟩⟩,⟨⟨Z282,Z3868,Z282,Z282⟩,⟨(R Z1359 u94 94),(R (R Z4908 u12 12) u76 76),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z2159 u44 44),(R Z5372 u84 84),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u24 Z2850 24),Z6428,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4128 u84 84),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1496 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R Z5564 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3033,(R (R Z6778 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z894,Z4379,Z894,Z894⟩,⟨Z1765,(R (R Z5038 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2509 113),(R Z5767 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3326,(R (R Z7369 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1200,(R Z4624 u103 103),Z1200,Z1200⟩,⟨Z1998,(R Z5289 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2719 113),Z6092,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z320,(R (R Z4052 u12 12) u76 76),Z320,Z320⟩,⟨Z1396,(R (R Z4924 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2203,(R (R Z5395 u84 84) u103 103),Z2203,Z2203⟩,⟨Z2947,Z6548,Z2947,Z2947⟩⟩,⟨⟨(R Z563 u76 76),Z4204,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z4989 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2339 45),Z5601,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3054,Z6839,Z3054,Z3054⟩⟩,⟨⟨Z979,Z4427,Z979,Z979⟩,⟨Z1822,(R (R Z5054 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u49 Z2526 49),Z5805,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3413,(R (R Z7622 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4663,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u8 Z2043 8),(R Z5322 u84 84),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u118 Z2779 118),Z6160,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4075 u12 12) u76 76),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1417,(R (R (R Z4940 u12 12) u76 76) u84 84),Z1417,Z1417⟩,⟨(R u108 Z2269 108),Z5460,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2985,Z6592,Z2985,Z2985⟩⟩,⟨⟨(R u80 Z710 80),Z4247,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1593 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2393 45),Z5653,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u108 Z3094 108),Z6909,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z997,Z4487,Z997,Z997⟩,⟨(R u108 Z1853 108),Z5154,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2577 49),(R Z5834 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3465,(R (R Z7740 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,(R Z4559 u103 103),Z1091,Z1091⟩,⟨Z1931,(R Z5194 u84 84),Z1931,Z1931⟩,⟨Z2640,Z5960,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z221 65),Z3842,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1337,Z4714,Z1337,Z1337⟩,⟨(R u109 Z2110 109),(R Z5353 u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2820,Z6378,Z2820,Z2820⟩⟩,⟨⟨Z502,(R (R Z4107 u12 12) u76 76),Z502,Z502⟩,⟨(R u29 Z1473 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),Z5537,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3020,Z6696,Z3020,Z3020⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4332,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1733,(R (R Z5025 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5730 u103 103),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3237,Z7148,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,Z4603,Z1167,Z1167⟩,⟨(R u118 Z1964 118),Z5233,(R u118 Z1964 118),(R u118 Z1964 118)⟩,⟨Z2668,Z6020,Z2668,Z2668⟩⟩,⟨⟨Z293,Z3876,Z293,Z293⟩,⟨Z1370,(R (R Z4912 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2170,(R Z5380 u84 84),Z2170,Z2170⟩,⟨Z2872,(R (R Z6448 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R Z537 u12 12),(R Z4160 u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1501 29),(R (R Z4976 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z5573,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3038,Z6800,Z3038,Z3038⟩⟩,⟨⟨Z926,Z4399,Z926,Z926⟩,⟨Z1791,(R (R Z5042 u12 12) u76 76),Z1791,Z1791⟩,⟨(R u113 Z2513 113),Z5785,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3335,Z7490,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,⟨(R u24 Z1205 24),(R Z4636 u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2030,Z5299,Z2030,Z2030⟩,⟨(R u118 Z2764 118),Z6107,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4058 u12 12) u76 76) u84 84),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1403,(R (R Z4928 u12 12) u76 76),Z1403,Z1403⟩,⟨(R Z2211 u44 44),(R Z5409 u84 84),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2962,Z6562,Z2962,Z2962⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4216,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1565 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),Z5610,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3074 u64 64),(R (R Z6847 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4440 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1830,(R Z5076 u84 84),Z1830,Z1830⟩,⟨(R u118 (R u113 Z2549 113) 118),Z5812,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3427,Z7699,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),Z4672,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,(R Z5326 u84 84),Z2047,Z2047⟩,⟨(R u118 Z2783 118),Z6192,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z406,(R (R Z4080 u12 12) u76 76),Z406,Z406⟩,⟨Z1424,(R (R (R (R Z4944 u12 12) u76 76) u84 84) u103 103),Z1424,Z1424⟩,⟨(R u108 Z2274 108),(R Z5485 u103 103),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2989,(R (R Z6600 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z745 u16 16),(R Z4256 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5009 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2397 45),Z5661,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6991 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u24 Z1001 24),Z4516,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1857,Z5162,Z1857,Z1857⟩,⟨(R u49 Z2588 49),Z5849,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3493,(R (R Z7765 u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,Z4576,Z1127,Z1127⟩,⟨(R Z1947 u54 54),(R Z5204 u84 84),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2646,Z5980,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z233 65),Z3852,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1347,Z4724,Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R Z5358 u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2834 u103 103),Z6408,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4114 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z4964 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z5541,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3024,(R (R Z6712 u64 64) u128 128),Z3024,Z3024⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4347,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1751,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1751,Z1751⟩,⟨(R u49 Z2493 49),Z5737,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3260 u128 128),(R (R Z7169 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1191,Z4611,Z1191,Z1191⟩,⟨(R u118 Z1970 118),Z5246,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2677 u84 84),Z6030,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z297 u72 72),Z3880,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1382,(R (R Z4916 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u108 Z2176 108),(R Z5384 u84 84),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2921 113),Z6520,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,Z4180,Z555,Z555⟩,⟨(R u29 Z1505 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z5587,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3045,Z6810,Z3045,Z3045⟩⟩,⟨⟨(R Z932 u84 84),Z4408,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1812 u103 103),(R (R Z5046 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2517 113),(R Z5791 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,(R (R Z7545 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1212 24),(R Z4644 u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u8 Z2034 8),Z5309,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u118 Z2771 118),Z6130,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4063 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1408,(R (R Z4932 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u108 Z2219 108),(R Z5416 u84 84),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2973,(R (R Z6567 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4227,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2363 109),Z5623,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3080,Z6857,Z3080,Z3080⟩⟩,⟨⟨Z988,Z4448,Z988,Z988⟩,⟨(R Z1839 u44 44),Z5125,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z5822 u103 103),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3454,(R (R Z7711 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),Z4684,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2051,(R (R Z5332 u84 84) u103 103),Z2051,Z2051⟩,⟨Z2787,(R (R Z6232 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4087 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1437 u12 12),(R (R (R Z4948 u12 12) u76 76) u84 84),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u108 Z2282 108),Z5495,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2993,Z6616,Z2993,Z2993⟩⟩,⟨⟨Z750,(R Z4276 u84 84),Z750,Z750⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),Z5690,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7036 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1005,Z4527,Z1005,Z1005⟩,⟨(R u108 Z1861 108),(R Z5169 u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2602 113),Z5855,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3500,(R (R Z7786 u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32316 ok32316)
