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
private def s39692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 57349) (lf 57349)) (node (lf 11745452171) (lf 105564391079976) (lf 11745452171) (lf 11745452171)) (node (lf 7047094345) (lf 131956428636256) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388457) (lf 8707691942095406694412) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7453250302387237781643) (lf 3195245) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 8855355984270085161004) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353737) (lf 1130504671606538262) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 9076897040647423164430) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182981059645083369476) (lf 7084360451406527102992) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622839) (lf 116560312827956) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248956272724) (lf 140751448268880) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 136905775538359) (lf 1153022670682914852) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10773348923201055662084) (lf 7084333437505344225310) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 9371810785588483047582) (lf 112163608428616) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876069) (lf 13959299080) (lf 1876069) (lf 1876069)) (node (lf 141304358969569) (lf 17181769832) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 1409392645) (lf 1409392645)) (node (lf 846771849111306380) (lf 112161460944936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 138001057775624) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 6124985643284297842702) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 3309943) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508503) (lf 9150666019036560490540) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 1130533259983028262) (lf 16309182611) (lf 16309182611)) (node (lf 1085498367919587536) (lf 7674674278363839266836) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671546515) (lf 105562780467216) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751533025017898) (lf 9150485880549023481910) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1728667) (lf 891789696731021320) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968232630) (lf 135251071254566) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1026919682631049348) (lf 8855337962174994251806) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940561512800755716) (lf 9372062992111659581512) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676933) (lf 936856480001851400) (lf 15906676933) (lf 15906676933)) (node (lf 3195139) (lf 8707800052675719594040) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 2617319431) (lf 2617319431)) (node (lf 131404458745999) (lf 9372026945722454507560) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301381) (lf 738675560435449868) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823917) (lf 7305658328797149446158) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387271) (lf 86871082516496) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015642742935) (lf 105564793733166) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653250196) (lf 16846274670) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528305913909) (lf 130851950936086) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416376981) (lf 131951059927056) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150015983770) (lf 131953610063926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523620447) (lf 140747017928712) (lf 8523620447) (lf 8523620447)) (node (lf 136905775554793) (lf 114361557975096) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 819750800968704134) (lf 9150548917749667250206) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1630279) (lf 131955086458956) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1108013059601661960) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 1153035866970128452) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133315338247) (lf 3391835) (lf 40133315338247) (lf 40133315338247)) (node (lf 29140480991253) (lf 100067101294636) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 16845488142) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 7305739393590442262542) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731956877) (lf 6715389541134645952528) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136297) (lf 9372062977818008420398) (lf 66524279136297) (lf 66524279136297)) (node (lf 999917328870719638) (lf 1130512371275055172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150688575524852891828) (lf 9002758795676143108132) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671546511) (lf 139647641436176) (lf 10671546511) (lf 10671546511)) (node (lf 8523358271) (lf 131954281152576) (lf 8523358271) (lf 8523358271)) (node (lf 17248821471) (lf 1044925280483049480) (lf 17248821471) (lf 17248821471)) (node (lf 2089211) (lf 127556637229126) (lf 2089211) (lf 2089211))) (node (node (lf 101716168335525) (lf 95668786282536) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453701) (lf 1966192) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 8559964867118130970636) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490077) (lf 9003056057440805912656) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 7527172394363048755240) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 139654620758136) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 7674728317161321299980) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1140957189) (lf 3285391) (lf 1140957189) (lf 1140957189)) (node (lf 134702859460757) (lf 116559775957036) (lf 134702859460757) (lf 134702859460757)) (node (lf 1008921229187940496) (lf 16845668388) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507192107241) (lf 91269397528596) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925125) (lf 98965710602256) (lf 12147925125) (lf 12147925125)) (node (lf 12416622761) (lf 139650057355316) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844770111562) (lf 140753058881640) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905775440087) (lf 8707908128071660404772) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 95119098552453) (lf 98966650126366) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 1638472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 16375513096) (lf 7047258149) (lf 7047258149)) (node (lf 141304358772929) (lf 17181802604) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 123156577386536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 114359611817992) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 82472901722126) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891648401546) (lf 3219847) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407855638) (lf 139649520484396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704818709) (lf 16845832248) (lf 5704818709) (lf 5704818709)) (node (lf 1990771) (lf 1153035863748902932) (lf 1990771) (lf 1990771))) (node (node (lf 12282224791) (lf 109960827043856) (lf 12282224791) (lf 12282224791)) (node (lf 1548443) (lf 7822338321638029361206) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 1107962482066030600) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 8560118003799113007142) (lf 2039929) (lf 2039929))) (node (node (lf 10846928735012546469894) (lf 112160789856286) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 125907840344261) (lf 131955086458956) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 936857579513495560) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 1153035866164822072) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260750) (lf 9150368781461153497132) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510062301325) (lf 1130504670935449612) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080994218402152620) (lf 9076545759876487626766) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 711647915559436422) (lf 6641584550441164013584) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7010591510958326464662) (lf 9150503890549486485550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667591) (lf 16846340214) (lf 7986667591) (lf 7986667591)) (node (lf 112434528969722038816768052) (lf 8707745990788493377558) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1302683) (lf 8855391997673941401616) (lf 1302683) (lf 1302683)) (node (lf 532541) (lf 7527172407557188288576) (lf 532541) (lf 532541)) (node (lf 8523603999) (lf 1062930883167813640) (lf 8523603999) (lf 8523603999)) (node (lf 136905775456441) (lf 134152767569976) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1035927981531652230) (lf 136350046027806) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12027736550504451858438) (lf 131955623329876) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257831) (lf 140753326931976) (lf 15638257831) (lf 15638257831)) (node (lf 3408145) (lf 1153051260133146692) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538661720085) (lf 7822284272944942678060) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750395921) (lf 1130494775867523092) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773485231) (lf 9076626824669780443150) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675923) (lf 9150359758868735950864) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023593) (lf 100067638165556) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798001593970114710) (lf 140750642962500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440377399) (lf 108862657576996) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 8191210140077751713934) (lf 7379454321087469649950) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 7896161332227578953792) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 11140382728) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 14093884496544902398014) (lf 135253218738246) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101166412513444) (lf 6715425583125804515368) (lf 101166412513444) (lf 101166412513444)) (node (lf 5436416071) (lf 2080894) (lf 5436416071) (lf 5436416071)) (node (lf 108807456308923179341512744) (lf 101164465455116) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440927) (lf 9076870055333542608976) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856059404) (lf 8265042157312772997160) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249747652) (lf 85221680726024) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150666052579048063176) (lf 8560226075896518934540) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3020005381) (lf 3482023) (lf 3020005381) (lf 3020005381)) (node (lf 9002857885867424759956) (lf 139649520484396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8855446076609772716176) (lf 1130534359360454692) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192074449) (lf 108861583835156) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954862087049461892) (lf 7527091316375616405520) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184553) (lf 139650057355316) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056413) (lf 1130538762373087342) (lf 2056413) (lf 2056413)) (node (lf 140204310421687) (lf 101166210285606) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99517413499013) (lf 9371765731446508404766) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 8855401035659521736776) (lf 12953575609) (lf 12953575609)) (node (lf 7852564549) (lf 891813885987192840) (lf 7852564549) (lf 7852564549)) (node (lf 1157564758855909600) (lf 135256305746036) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 11142112669538808283150) (lf 139649252048936) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59929625468997) (lf 138004547862536) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 6125057700878335901710) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 17043571204107) (lf 3408255) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015777091751) (lf 98967723868206) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 16845946950) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 91269531746326) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 112159850332176) (lf 14429905047) (lf 14429905047)) (node (lf 1564827) (lf 136351656640566) (lf 1564827) (lf 1564827)) (node (lf 761941) (lf 9529573384) (lf 761941) (lf 761941)) (node (lf 8121147497) (lf 1153029267886997542) (lf 8121147497) (lf 8121147497))) (node (node (lf 100617059377319) (lf 131951999451166) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907571875973) (lf 8265096220299510841420) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986815079) (lf 1044949469739221000) (lf 7986815079) (lf 7986815079)) (node (lf 3482023) (lf 9076843020541638803512) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3244369) (lf 10134610055) (lf 10134610055)) (node (lf 12282405043) (lf 98967589650476) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 1044920335097200652) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994217999302828) (lf 108861181181966) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 783713206178758790) (lf 7527028265980833103888) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651826838) (lf 136351119769646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 1130512370469748792) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706483601589) (lf 9076734915458884042774) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 156136825323532) (lf 9150548910053085855760) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953559221) (lf 9150485886046581620800) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 1044917583901540360) (lf 17114587351) (lf 17114587351)) (node (lf 141303956185273) (lf 114362363281476) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 57727112241189) (lf 6715389554328785485864) (lf 57727112241189) (lf 57727112241189)) (node (lf 127007083520135) (lf 131955757547606) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781959) (lf 78074720927756) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 8707800060372300988486) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006739467) (lf 3162467) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 9371810775139363586092) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843385361) (lf 1130512368053829652) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080995317913796782) (lf 8560181040999756775438) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 7527055287578597376016) (lf 12013723795) (lf 12013723795)) (node (lf 101717107974313) (lf 109963242962996) (lf 101717107974313) (lf 101717107974313)) (node (lf 8120967255) (lf 1130531063107223622) (lf 8120967255) (lf 8120967255)) (node (lf 69826975260727) (lf 130852890460196) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15101075615) (lf 8855193846986918133790) (lf 15101075615) (lf 15101075615)) (node (lf 12953575599) (lf 9150548936441364922432) (lf 12953575599) (lf 12953575599)) (node (lf 1594336947366314084) (lf 936839987327189000) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 141304358887647) (lf 130855843250256) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 127555698237606) (lf 7896017203845363302440) (lf 127555698237606) (lf 127555698237606)) (node (lf 4899528713) (lf 9150666041026793046100) (lf 4899528713) (lf 4899528713)) (node (lf 136905372803303) (lf 127552744914956) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195173) (lf 1153056758496673872) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 872488965) (lf 3211577) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 9371846801737359360040) (lf 103915460010125) (lf 103915460010125)) (node (lf 127557309112518) (lf 137999849668616) (lf 127557309112518) (lf 127557309112518)) (node (lf 9150666052579047833768) (lf 9003056020057410568204) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 112711552835723) (lf 3162487) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 16845684774) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347153) (lf 130851816718356) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 47832447049751) (lf 100065222246416) (lf 47832447049751) (lf 47832447049751)) (node (lf 516157) (lf 105565330604086) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 140754334695542) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 127554489745446) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 810742502202318980) (lf 7822284265248361283614) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1153027620231151800) (lf 9150593976835685220424) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1098979471933243400) (lf 16443580645) (lf 16443580645)) (node (lf 9482770504547611443392) (lf 8707746009480191049784) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 882795696851353733) (lf 3195205) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 131403384971407) (lf 117659019165736) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 17181138952) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873101) (lf 9076536752677232869390) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 25840603750407) (lf 6198817656675055681552) (lf 25840603750407) (lf 25840603750407)) (node (lf 135802102669463) (lf 7822239238048180518958) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 16846225512) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 108861718052886) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782210711) (lf 9371864802941729341456) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056371) (lf 9150539923744552026166) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 1062927584632881160) (lf 14832804045) (lf 14832804045)) (node (lf 66528306077753) (lf 9003056034351061729318) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005875314855) (lf 7896161313535881281566) (lf 127005875314855) (lf 127005875314855)) (node (lf 954875284611965060) (lf 8265105227498765598796) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7449927751) (lf 1107999865461932040) (lf 7449927751) (lf 7449927751)) (node (lf 3178761) (lf 7674737355146901635140) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3277145) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 7084369473998944649260) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 140754333827084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324271) (lf 134149948997646) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44531361898505) (lf 92368640737296) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772813353) (lf 116559910174766) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976533143) (lf 1130537659237564472) (lf 122609976533143) (lf 122609976533143)) (node (lf 134705544077493) (lf 6789149506826970382372) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1288063580368977934) (lf 9150666003643397701648) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564735) (lf 112163071557696) (lf 1564735) (lf 1564735)) (node (lf 6510321745) (lf 11006148616) (lf 6510321745) (lf 6510321745)) (node (lf 1153058410315186360) (lf 134153572876356) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 31338833158153) (lf 94569274638376) (lf 31338833158153) (lf 31338833158153)) (node (lf 126457260597382) (lf 136354475212896) (lf 126457260597382) (lf 126457260597382)) (node (lf 1908841) (lf 9076437672385918910476) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 1153049061244076102) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624254603) (lf 3211625) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 9371846803936382615596) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178579145) (lf 1130493676490096662) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 9076734911060837531662) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 9150368766067990708240) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 109963242962996) (lf 12953526455) (lf 12953526455)) (node (lf 8120868937) (lf 1044949473161969744) (lf 8120868937) (lf 8120868937)) (node (lf 113038991888536552793096246) (lf 7231952429390097743908) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 123158188507280) (lf 7084324430306089467934) (lf 123158188507280) (lf 123158188507280)) (node (lf 17114325175) (lf 139650862661696) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 140748628738056) (lf 1925351) (lf 1925351)) (node (lf 9445881521099733975230) (lf 129757942218856) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7181033515) (lf 100066832859176) (lf 7181033515) (lf 7181033515)) (node (lf 44535120437257) (lf 139652204838996) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915945) (lf 17181016076) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326245) (lf 1153056760107286632) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 15772016811) (lf 8855301938875533361192) (lf 15772016811) (lf 15772016811)) (node (lf 5436416009) (lf 9372063005305799114848) (lf 5436416009) (lf 5436416009)) (node (lf 136904835899593) (lf 9002839847275296391180) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 9150503889449974857772) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178546321) (lf 1107970730551590934) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488510992464) (lf 1153055654555844622) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925139) (lf 7379508356586416799760) (lf 12147925139) (lf 12147925139)) (node (lf 106115288703145) (lf 131953475846196) (lf 106115288703145) (lf 106115288703145)) (node (lf 1549304248285167688) (lf 140754334384208) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 140204444672231) (lf 8707745998485074772004) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10773348927599102173188) (lf 95668115193886) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1581121) (lf 117661166649416) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 15570108424) (lf 7315726437) (lf 7315726437)) (node (lf 141304358969537) (lf 130857722298476) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674276) (lf 9371864816135868874792) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 107762541953032) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 81373390077966) (lf 15906726091) (lf 15906726091))) (node (node (lf 774698310208405636) (lf 3342711) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65424633159703) (lf 9372026947921477763116) (lf 65424633159703) (lf 65424633159703)) (node (lf 1089988771796639890) (lf 1130534359494672422) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1153054011731837136) (lf 8560172037099036901396) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12282159251) (lf 9150449830861283524624) (lf 12282159251) (lf 12282159251)) (node (lf 1564861) (lf 109963377180726) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 936825693675814920) (lf 2056395) (lf 2056395)) (node (lf 9150697582724241866934) (lf 17181229094) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1368103) (lf 9150485867354883948574) (lf 1368103) (lf 1368103)) (node (lf 11953940565910847266820) (lf 139651399532616) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906676901) (lf 1044942872669356040) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 8781587028970692018232) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 4764803079) (lf 4764803079)) (node (lf 855780147877691534) (lf 136350717116456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323589) (lf 1130494775330652172) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 7674593210272011567118) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96217938911371) (lf 86871082516496) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505322663) (lf 105564793733166) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 16375832692) (lf 1761367) (lf 1761367)) (node (lf 13724918087124272316500) (lf 134150485868566) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1515671) (lf 136349106503696) (lf 1515671) (lf 1515671)) (node (lf 1548349) (lf 136351656640566) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 9932275720) (lf 6510338079) (lf 6510338079)) (node (lf 136905775554745) (lf 127555697705016) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1035927981531660455) (lf 117658348077086) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1468229559387750471) (lf 9372026965513663807564) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16040927463) (lf 140753058463752) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 8707908145663846449220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339638464533) (lf 7379562415175108132908) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 936833944174329870) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 7674674275065304383502) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026940559) (lf 7084324422609508073488) (lf 14026940559) (lf 14026940559)) (node (lf 35737953542185) (lf 139649654702126) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951382) (lf 1044942876092203076) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1103514964915290292) (lf 1153012775078117412) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14966579351) (lf 6420223629252828135454) (lf 14966579351) (lf 14966579351)) (node (lf 4228309039) (lf 136352327729216) (lf 4228309039) (lf 4228309039)) (node (lf 15101305041) (lf 1062939679260966920) (lf 15101305041) (lf 15101305041)) (node (lf 2056435) (lf 129755660517446) (lf 2056435) (lf 2056435))) (node (node (lf 128104447402149) (lf 9150368779262130241576) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899528773) (lf 139654083887216) (lf 4899528773) (lf 4899528773)) (node (lf 66527500509225) (lf 90169349013516) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522845) (lf 9076843033735778336848) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 109962437656616) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 1269883) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803241) (lf 8560172032700990390284) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3020038157) (lf 3342703) (lf 3020038157) (lf 3020038157)) (node (lf 134702322458773) (lf 123156845821996) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080978823225868432) (lf 1130504672546062372) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419363565) (lf 7674593213570546450452) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295408773) (lf 9371756716550672252944) (lf 14295408773) (lf 14295408773)) (node (lf 136901614280873) (lf 9150539922645040398388) (lf 136901614280873) (lf 136901614280873)) (node (lf 1827037) (lf 1130537662727225452) (lf 1827037) (lf 1827037)) (node (lf 136905775440055) (lf 9003056033251550101540) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125905692598437) (lf 98966650126366) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028284) (lf 139651399532616) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852630117) (lf 16509747208) (lf 7852630117) (lf 7852630117)) (node (lf 141303956250849) (lf 134156391448686) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763625100) (lf 131952670539816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 138002668584968) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 6789077437138304417806) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104703966975552176150) (lf 98967723868206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7852433429) (lf 13154607172) (lf 7852433429) (lf 7852433429)) (node (lf 7986913395) (lf 1153049057888632852) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429708439) (lf 7822320286348798918672) (lf 14429708439) (lf 14429708439)) (node (lf 2056381) (lf 8855355989767643299894) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 140746883694600) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393833) (lf 9002839861568947552294) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10847144907794660253702) (lf 9371864810638310735902) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 112713432342661) (lf 136353133035596) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 1044943972181000200) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 8707908139066776682552) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664227982) (lf 95669054717996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323533) (lf 882790748511567884) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 1153012773601722382) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783705509597364358) (lf 6715371526736136437776) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653869361651925158) (lf 116559910174766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839052823) (lf 2097307) (lf 5839052823) (lf 5839052823)) (node (lf 13724918087123332661300) (lf 1153029266813255702) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1269907) (lf 9150539902853831098384) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 109964048269376) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 140747420631048) (lf 15101321431) (lf 15101321431)) (node (lf 141303956283625) (lf 135252279214136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1384489) (lf 9372062969021915398174) (lf 1384489) (lf 1384489)) (node (lf 1468229559387742214) (lf 136353669906516) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577847527) (lf 140753461166088) (lf 16577847527) (lf 16577847527)) (node (lf 3457297) (lf 1153055658179723332) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987297813) (lf 7896071249239915102252) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418129) (lf 10403086356) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773452463) (lf 1153022669206519822) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 94567664025616) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289750364200) (lf 7379562419573154644020) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6510272597) (lf 140754334285892) (lf 6510272597) (lf 6510272597)) (node (lf 69827109511255) (lf 114360215797796) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1302673) (lf 7527028273677414498334) (lf 1302673) (lf 1302673)) (node (lf 8523341871) (lf 9150539929242110165056) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 828753594659684360) (lf 843877) (lf 843877)) (node (lf 14093884496544365527102) (lf 17181491270) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1044936279962468516) (lf 7084360464600666636328) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874311) (lf 9150548947436481200212) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751456828358694338600) (lf 107761535320076) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473695) (lf 1153052360450097232) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 8855337967672552390696) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362699792580) (lf 137998641561608) (lf 114362699792580) (lf 114362699792580)) (node (lf 9150666052579048063144) (lf 8707800028486463782924) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5167751181) (lf 3195253) (lf 5167751181) (lf 5167751181)) (node (lf 9002839869819446395028) (lf 7896161321232462676012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 1130537657895387172) (lf 1728595) (lf 1728595)) (node (lf 141303419363537) (lf 114359142055956) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 7379562420672666271798) (lf 16711688377) (lf 16711688377)) (node (lf 1810587) (lf 140754334629998) (lf 1810587) (lf 1810587)) (node (lf 135805995245751) (lf 107763280150566) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125906229502117) (lf 7379562407478526738462) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559295) (lf 9150548940839411433544) (lf 17248559295) (lf 17248559295)) (node (lf 7852564517) (lf 936849882931986440) (lf 7852564517) (lf 7852564517)) (node (lf 1157564758855909568) (lf 17181868148) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 7896161319033439420456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 138004682096648) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144652) (lf 90169483231246) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 17043571204103) (lf 3441023) (lf 17043571204103) (lf 17043571204103)) (node (lf 135802505339063) (lf 7379517380278345973806) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206597) (lf 13959913552) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 7674593214670058078230) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 7822338300747308433424) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056383) (lf 1490998) (lf 2056383) (lf 2056383)) (node (lf 761933) (lf 828740400519954440) (lf 761933) (lf 761933)) (node (lf 66528440295481) (lf 9076734924254977064998) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 96218610196615) (lf 136350046027806) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377247941) (lf 8855392030659290234956) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 1062963868517138440) (lf 7047274567) (lf 7047274567)) (node (lf 3514795) (lf 8781713129760258621496) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 11208351879) (lf 11208351879)) (node (lf 12148170899) (lf 7896017206044386557996) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 1130531059214909452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 114358739402766) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 92368640737296) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1425454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1130531062167699512) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641205973) (lf 1153035863883120662) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 156136825651220) (lf 117657408552976) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953559213) (lf 109964048269376) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 1062931982679457800) (lf 14967038111) (lf 14967038111)) (node (lf 1153058410315284712) (lf 127556503011396) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 31338833174537) (lf 7084324435803647606824) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023044231) (lf 1753174) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 6789041407241773760524) (lf 16577781927) (lf 16577781927)) (node (lf 3162391) (lf 9002947965552190685254) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2885804043) (lf 3195235) (lf 2885804043) (lf 2885804043)) (node (lf 134702591025331) (lf 109962706092076) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192721) (lf 1130533258775068692) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374702) (lf 8781541969884674048014) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161207443) (lf 95667175669776) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 7822320306140008218676) (lf 12416639157) (lf 12416639157)) (node (lf 8120885321) (lf 1130537660177088582) (lf 8120885321) (lf 8120885321)) (node (lf 69826975031351) (lf 134151425392676) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1581201) (lf 9150341752166807830558) (lf 1581201) (lf 1581201)) (node (lf 17114341567) (lf 117660629778496) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 1044926379994693640) (lf 1892581) (lf 1892581)) (node (lf 141304358887615) (lf 134154378182736) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127555698237604) (lf 9150395800859894513704) (lf 127555698237604) (lf 127555698237604)) (node (lf 57729259986953) (lf 131955623329876) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 130851279847436) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227941) (lf 1153052362060709992) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1409359877) (lf 3277113) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884133) (lf 112161460944936) (lf 130304812884133) (lf 130304812884133)) (node (lf 127557309112516) (lf 1269768) (lf 127557309112516) (lf 127557309112516)) (node (lf 9150666052578913616040) (lf 9076842996352382992396) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95117487743109) (lf 3211639) (lf 95117487743109) (lf 95117487743109)) (node (lf 65425170178103) (lf 9371900847131911159852) (lf 65425170178103) (lf 65425170178103)) (node (lf 14295916691) (lf 1130504672680280102) (lf 14295916691) (lf 14295916691)) (node (lf 141303419314385) (lf 134150351650836) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10256632915856606773254) (lf 9371765723749927010320) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516147) (lf 109963377180726) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 9395339272) (lf 1826971) (lf 1826971)) (node (lf 135805189939383) (lf 129753513033766) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1026919682631073957) (lf 105563719991326) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1613893) (lf 9150666034429723279432) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1107986671322202120) (lf 15638241477) (lf 15638241477)) (node (lf 1157561459784024256) (lf 1153029269094957112) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1105927) (lf 3260741) (lf 1105927) (lf 1105927)) (node (lf 105015105872015) (lf 8855446054063609479208) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 17181925384) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 91268994875406) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81604190059559036492267526) (lf 6346391609265000529936) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 100617327796375) (lf 9150404811357684154414) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 15838961772) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 114359276273686) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145159) (lf 116557896908816) (lf 118209782145159) (lf 118209782145159)) (node (lf 1400987) (lf 116560447045686) (lf 1400987) (lf 1400987)) (node (lf 123160135106764) (lf 1071934784021839880) (lf 123160135106764) (lf 123160135106764)) (node (lf 8121131065) (lf 1153049059096592422) (lf 8121131065) (lf 8121131065))) (node (node (lf 100617059360903) (lf 9150539910550412492830) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878649892996) (lf 117661435084876) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449927719) (lf 140751447654408) (lf 7449927719) (lf 7449927719)) (node (lf 3211529) (lf 1153030369411907652) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3293529) (lf 13356032135) (lf 13356032135)) (node (lf 16308920467) (lf 7822239236948668891180) (lf 16308920467) (lf 16308920467)) (node (lf 8707854107422429315212) (lf 747682759824424974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332567834670) (lf 135249460641806) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 44531361882121) (lf 9371702673355143708688) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136309) (lf 9371900848231422787630) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068439) (lf 1130538758749208632) (lf 135804653068439) (lf 135804653068439)) (node (lf 1117027414004498644) (lf 7231871364596804927524) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1288081172555022350) (lf 131951059927056) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362592311) (lf 9371864829330008408128) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348688) (lf 828752495148040200) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1153058410180968632) (lf 135253084520516) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 57728185999397) (lf 9150359772062875484200) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575462789254) (lf 1835104) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642343) (lf 8559955859918876213260) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 1153051260267364422) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11476787339) (lf 3260777) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 112161729380396) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912724066449) (lf 1130494776001740822) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946281) (lf 1153035863346249742) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3556941843) (lf 95667175669776) (lf 3556941843) (lf 3556941843)) (node (lf 136902151184567) (lf 9371846808334429126708) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967241) (lf 1130531063778312272) (lf 8120967241) (lf 8120967241)) (node (lf 113039213253971785714155574) (lf 8560118002699601379364) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1351717) (lf 7527046288075924013086) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 112163608428616) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 12348489736) (lf 1990887) (lf 1990887)) (node (lf 9445881521099197104318) (lf 130857453863016) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11745468587) (lf 8264961092519480180776) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 131955757547606) (lf 7047028805) (lf 7047028805)) (node (lf 128108608430249) (lf 7231952416195958210572) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162407) (lf 1153056760912593012) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 155655) (lf 155655)) (node (lf 15771984011) (lf 9150449844055423057960) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874249) (lf 136355548954736) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 1153022669072302092) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1140957195) (lf 3309933) (lf 1140957195) (lf 1140957195)) (node (lf 103915996881045) (lf 112161729380396) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353681) (lf 1130494776941264932) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792662138960) (lf 82473304375316) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14295408787) (lf 98965710602256) (lf 14295408787) (lf 14295408787)) (node (lf 12953526453) (lf 136351522422836) (lf 12953526453) (lf 12953526453)) (node (lf 1549304248956272712) (lf 1130533264412213352) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 140204444672215) (lf 1153029267752779812) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10773348927599370608644) (lf 95668115193886) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1441187619047702584) (lf 131954818023496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 15838576648) (lf 7852597349) (lf 7852597349)) (node (lf 141304358904033) (lf 134156257230956) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 116559507521576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772246155) (lf 138001863180296) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 7305577264003856629774) (lf 15906726059) (lf 15906726059))) (node (node (lf 918813498284261508) (lf 3449251) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93694038668630720082395158) (lf 136350985551916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 140748629696550) (lf 1744981) (lf 1744981)) (node (lf 1153054011731804368) (lf 1153030366190682132) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14429642899) (lf 105562780467216) (lf 14429642899) (lf 14429642899)) (node (lf 1548467) (lf 9371846809433940754486) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1044912086343319560) (lf 1663131) (lf 1663131)) (node (lf 9372063017957162926262) (lf 7231952430489609371686) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 30239724216359) (lf 109961766567966) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940565911115702276) (lf 116561923440716) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443547845) (lf 1062957271447273480) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 9002947957855609290808) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543626759) (lf 3227975) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664260774) (lf 9372062974519473537064) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724033677) (lf 10403020812) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 8560036925811680657422) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911367) (lf 6346436645261274316816) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505322647) (lf 109962840309806) (lf 135802505322647) (lf 135802505322647)) (node (lf 7986667603) (lf 16846323828) (lf 7986667603) (lf 7986667603)) (node (lf 13724918087124272316468) (lf 135249997512726) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1515669) (lf 1179664) (lf 1515669) (lf 1515669)) (node (lf 4362575925) (lf 9372062982216054931510) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 882786895388639240) (lf 8523604055) (lf 8523604055)) (node (lf 141303956300009) (lf 129754720993336) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1035923583082487942) (lf 9150593953745941037086) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1468220762355195910) (lf 136353133035596) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577798375) (lf 1071986461069115400) (lf 16577798375) (lf 16577798375)) (node (lf 3162383) (lf 1153049061109858372) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740061023700435124228) (lf 3375457) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 64325255864357) (lf 7527136367765052981292) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 140747891392526) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192058031) (lf 8781478919489890746382) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114358941237388) (lf 94567664025616) (lf 114358941237388) (lf 114358941237388)) (node (lf 66524816023605) (lf 7379517383576880857140) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108003719927611542) (lf 1130533261996294212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1117027413064843444) (lf 101166076067876) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12819095695) (lf 6715371534432717832222) (lf 12819095695) (lf 12819095695)) (node (lf 4228309023) (lf 1572928) (lf 4228309023) (lf 4228309023)) (node (lf 17248821469) (lf 1098968476816801800) (lf 17248821469) (lf 17248821469)) (node (lf 2056427) (lf 130855172161606) (lf 2056427) (lf 2056427))) (node (node (lf 128105521160359) (lf 95668786282536) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 2031736) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 9002749775282748817420) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359007) (lf 1153049061915164752) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 11068316684945203691532) (lf 7822320299542938452008) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035271) (lf 85221546491912) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 7674737324360576057356) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5167521805) (lf 3375473) (lf 5167521805) (lf 5167521805)) (node (lf 6936804533563976614036) (lf 131952938975276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080987069898653840) (lf 891802896575283236) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192107217) (lf 101165002326036) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295670933) (lf 7084369458605781860368) (lf 14295670933) (lf 14295670933)) (node (lf 16711622837) (lf 131953475846196) (lf 16711622837) (lf 16711622837)) (node (lf 1810643) (lf 140754334613612) (lf 1810643) (lf 1810643)) (node (lf 136905775308983) (lf 1153049058962374692) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 99517145063557) (lf 100066161770526) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028280) (lf 116561655005256) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693637) (lf 2097160) (lf 7315693637) (lf 7315693637)) (node (lf 141303956250817) (lf 135255903092846) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 136350717116456) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 127553751547912) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 7674521152677973508110) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101717107957927) (lf 7822230230848925761582) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 16845930564) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 1153055654958497812) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 9150485859658302554128) (lf 12282159239) (lf 12282159239)) (node (lf 1564851) (lf 112162400469046) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 738668406630367240) (lf 6510321741) (lf 6510321741)) (node (lf 8121147509) (lf 1153022670817132582) (lf 8121147509) (lf 8121147509))) (node (node (lf 10847144912192706764806) (lf 116558836432926) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 125908377215173) (lf 1671244) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1062958370958917640) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 8781695115361749106744) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 7084360466799689891884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 891797947766325260) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218401956012) (lf 101164599672846) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 783713206245908618) (lf 7084306408210998558736) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076653869361651925142) (lf 123156980039726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986667543) (lf 2097403) (lf 7986667543) (lf 7986667543)) (node (lf 136905641320661) (lf 7674737329858134196246) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269899) (lf 116557896908816) (lf 1269899) (lf 1269899)) (node (lf 499765) (lf 7822320312737077985344) (lf 499765) (lf 499765)) (node (lf 17114603743) (lf 10066509832) (lf 17114603743) (lf 17114603743)) (node (lf 141303956283577) (lf 17181376568) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31338833174565) (lf 139648580960286) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 1736788) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 140753863868424) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 1153056757691367492) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740205152083120300038) (lf 3514795) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 93091568025198314593337380) (lf 8855301941074556616748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192777) (lf 16845537300) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374758) (lf 9076680867865308987406) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013707411) (lf 9371720687753653223440) (lf 12013707411) (lf 12013707411)) (node (lf 11511308769138242404392) (lf 105565196386356) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120885333) (lf 936857584546742342) (lf 8120885333) (lf 8120885333)) (node (lf 69827109511223) (lf 127554355527716) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1581215) (lf 92369580261406) (lf 1581215) (lf 1581215)) (node (lf 8523341855) (lf 116561118134336) (lf 8523341855) (lf 8523341855)) (node (lf 942181) (lf 882796790993436680) (lf 942181) (lf 942181)) (node (lf 141304358953199) (lf 127557308317776) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 127554691580068) (lf 7379508369780556333096) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535120453641) (lf 117661971955796) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487591464) (lf 108861046964236) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490079) (lf 9076897076931306881104) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 80273610948740) (lf 3424567) (lf 80273610948740) (lf 80273610948740)) (node (lf 130303739125925) (lf 9150485872852442087464) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 137998775795720) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8855486620552901755048) (lf 9076734909961325903884) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95117487743115) (lf 3277173) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857884217955877012) (lf 8855392013067104190508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 1130538757407031332) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 127553281785876) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 30238650327059) (lf 7822239221555506102288) (lf 30238650327059) (lf 30238650327059)) (node (lf 16711622825) (lf 7822284278442500816950) (lf 16711622825) (lf 16711622825)) (node (lf 1827027) (lf 1130538762775740532) (lf 1827027) (lf 1827027)) (node (lf 140204310323415) (lf 108862791794726) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125905692565637) (lf 7527136360068471586846) (lf 125905692565637) (lf 125905692565637)) (node (lf 17248559293) (lf 117661166649416) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 1044936275599491080) (lf 6778560549) (lf 6778560549)) (node (lf 1157564758855778496) (lf 17181884534) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 116559507521576) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 138005084798984) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 6789140487533087719438) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107859607) (lf 7527091332868290822190) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 16846028880) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 101165136543766) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 9150503874056812068880) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 139650191573046) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 936826793187459080) (lf 15101305045) (lf 15101305045)) (node (lf 8121147449) (lf 1153035864956862502) (lf 8121147449) (lf 8121147449))) (node (node (lf 127005338443943) (lf 1294366) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289221) (lf 116561923440716) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 1071971067906097160) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 9076897063737167347768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3178841) (lf 13355835527) (lf 13355835527)) (node (lf 16308936883) (lf 98967589650476) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 1130538755796418572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574827) (lf 127552879132686) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9346855575561) (lf 7822176171160722800656) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 139649654702126) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 1130533261190987832) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205941) (lf 1153055655092715542) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 156136825651212) (lf 9150593946049359642640) (lf 156136825651212) (lf 156136825651212)) (node (lf 12685058221) (lf 9371846814931498893376) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 140747554865160) (lf 17114587295) (lf 17114587295)) (node (lf 1153058410315284664) (lf 129755526299716) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 57728185999399) (lf 7379472340983537303592) (lf 57728185999399) (lf 57728185999399)) (node (lf 126458200129735) (lf 139652339056726) (lf 126458200129735) (lf 126458200129735)) (node (lf 15503777959) (lf 8559928838321111941132) (lf 15503777959) (lf 15503777959)) (node (lf 3277079) (lf 9076734941847163109446) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597722763) (lf 3342691) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 9150485875051465343020) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396644407632368042000) (lf 1130537656821645332) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1144046262788341934) (lf 8560226076996030562318) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14161436819) (lf 7822203192758487072784) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 7896107282434980642868) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510256201) (lf 1130538759688732742) (lf 6510256201) (lf 6510256201)) (node (lf 113039213253971786519593046) (lf 135250937036836) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1843345) (lf 92369580261406) (lf 1843345) (lf 1843345)) (node (lf 12819292335) (lf 131954281152576) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1062940778772611080) (lf 1925349) (lf 1925349)) (node (lf 9445881521099734106334) (lf 135253889826896) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1400875) (lf 98967321215016) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 136353669906516) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404841) (lf 134149814779916) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260709) (lf 9076897090125446414440) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 2483101701) (lf 3309881) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 7822338313941447966760) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1007624) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1153049057351761932) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 3252619) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772698647) (lf 9371909854331165917228) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 1130512369261789222) (lf 16309215443) (lf 16309215443)) (node (lf 9445818464107210014928) (lf 135249863294996) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10256777031044682629126) (lf 7379562399781945344016) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516139) (lf 7896107283534492270646) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 828739301008310280) (lf 1728715) (lf 1728715)) (node (lf 9372063017957968363734) (lf 130853024677926) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1026915284316102788) (lf 109961766567966) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 46734412161093) (lf 131954818023496) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 140749836845064) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 9076689898154307928120) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1006706695) (lf 1006706695)) (node (lf 131404458746023) (lf 9150593959243499175976) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 698136016963354636) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 6789149494732342476814) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961448974183116652550) (lf 6715326490739862650896) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135801968418983) (lf 100067235512366) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364884) (lf 16846258284) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528306159669) (lf 127553416003606) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 7896026205551422750854) (lf 117657408552976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 9150593966940080570422) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 1098956382188716040) (lf 1826911) (lf 1826911)) (node (lf 8121032761) (lf 107764488110136) (lf 8121032761) (lf 8121032761))) (node (node (lf 127005875364007) (lf 116558836432926) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276696404100) (lf 9150593979034708475980) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7986798663) (lf 1062977062656868360) (lf 7986798663) (lf 7986798663)) (node (lf 3227913) (lf 8560226106682844512324) (lf 3227913) (lf 3227913)))) (node (node (node (lf 891803995751956615) (lf 3342681) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1089971177462849682) (lf 8855256905078282829868) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8707854109071898083468) (lf 1130494775464869902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666995246) (lf 17181032462) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1225023080250851340) (lf 6420241635954756255760) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953558569) (lf 117659421818926) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 140754334187576) (lf 135804116066455) (lf 135804116066455)) (node (lf 1117027414004498612) (lf 8560036937906308562980) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1288081174635470870) (lf 136349106503696) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592303) (lf 116561118134336) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490641) (lf 882795691481792520) (lf 141302345490641) (lf 141302345490641)) (node (lf 2056315) (lf 17181474884) (lf 2056315) (lf 2056315))) (node (node (lf 57727112224777) (lf 94569274638376) (lf 57727112224777) (lf 57727112224777)) (node (lf 126458200121478) (lf 139653010145376) (lf 126458200121478) (lf 126458200121478)) (node (lf 66528037642313) (lf 82472767504396) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 1153055658313941062) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 134702859493557) (lf 7822338316140471222316) (lf 134702859493557) (lf 134702859493557)) (node (lf 132506252353741) (lf 10403102742) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 1153049057485979662) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5704425491) (lf 9371729694952907980816) (lf 5704425491) (lf 5704425491)) (node (lf 12416639145) (lf 112162266251316) (lf 12416639145) (lf 12416639145)) (node (lf 12691900407449786155080) (lf 1130534362313244752) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 140204444672243) (lf 8707691955289546227748) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 29140078370853) (lf 94568603549726) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 7822338331533634011208) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 13153894408) (lf 1990891) (lf 1990891)) (node (lf 9408965512754617893054) (lf 134155988795496) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11611234443) (lf 9150404808059149271080) (lf 11611234443) (lf 11611234443)) (node (lf 4899512329) (lf 9372062999808240975958) (lf 4899512329) (lf 4899512329)) (node (lf 136905372803301) (lf 7674674273965792755724) (lf 136905372803301) (lf 136905372803301)) (lf 3211559))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3457325) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1053937981860438154) (lf 105564391079976) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7047028745) (lf 139654083887216) (lf 7047028745) (lf 7047028745)) (node (lf 128108474212521) (lf 7305793435686459179020) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3020005387) (lf 3162479) (lf 3020005387) (lf 3020005387)) (node (lf 134702859460773) (lf 9371864818334892130348) (lf 134702859460773) (lf 134702859460773)) (node (lf 1080987069898653896) (lf 11007123492) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792527921232) (lf 90169885884436) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 117110136283283) (lf 9150395787665754980368) (lf 117110136283283) (lf 117110136283283)) (node (lf 136902151184565) (lf 1474612) (lf 136902151184565) (lf 136902151184565)) (node (lf 1549304248956256328) (lf 1130534363923857512) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 140204444672183) (lf 1153030367264423972) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99517413531813) (lf 7084360459103108497438) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 136352864600136) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 15972810760) (lf 7047258181) (lf 7047258181)) (node (lf 141304358904001) (lf 135255768875116) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674252) (lf 117659019165736) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128656552321162) (lf 138001997414408) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040943819) (lf 6124994650483552600078) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407855654) (lf 9372062976718496792620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433477) (lf 12349300792) (lf 7852433477) (lf 7852433477)) (node (lf 1153054011597586640) (lf 9076734914359372414996) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10671546503) (lf 9371810759746200797200) (lf 10671546503) (lf 10671546503)) (node (lf 1548459) (lf 112162400469046) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1062926485121237000) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372058511608756486326) (lf 7674674288259443916838) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30239724199943) (lf 9371846796239801221150) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747322053) (lf 123158993305676) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 140750642249736) (lf 16443547813) (lf 16443547813)) (node (lf 3260675) (lf 9076734934150581715000) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 2617368583) (lf 2617368583)) (node (lf 1071952929991475342) (lf 139649252048936) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960662733) (lf 16845471756) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080994218402152652) (lf 8781397854696597929998) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 6420178585566483398790) (lf 6420223621556246741008) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135801968320663) (lf 112161863598126) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054807) (lf 16510050422) (lf 6376054807) (lf 6376054807)) (node (lf 13724918087124272185396) (lf 17181098006) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 12349259924) (lf 139647641436176) (lf 12349259924) (lf 12349259924)) (node (lf 4362575917) (lf 139650191573046) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 1044916484389896200) (lf 6376054815) (lf 6376054815)) (node (lf 141303956299961) (lf 130854232637496) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1035927981128999046) (lf 131951999451166) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1468229558448218118) (lf 139651667968076) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15638257863) (lf 1099008059235991560) (lf 15638257863) (lf 15638257863)) (node (lf 3244303) (lf 9003074065242245660740) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205138888510980100) (lf 3408225) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864341) (lf 105564659515436) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192781) (lf 1130493676355878932) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735727) (lf 9002839848374808018958) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 7822194185559232315408) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 100067638165556) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108007568553853078) (lf 1130534361507938372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 107763145932836) (lf 2023543) (lf 2023543))) (node (node (lf 14966579343) (lf 7084306415907579953182) (lf 14966579343) (lf 14966579343)) (node (lf 8523341879) (lf 139650862661696) (lf 8523341879) (lf 8523341879)) (node (lf 17248821457) (lf 140748494503944) (lf 17248821457) (lf 17248821457)) (node (lf 2089087) (lf 134153707094086) (lf 2089087) (lf 2089087))) (node (node (lf 128105521160357) (lf 9371729708147047514152) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 139654620758136) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820840) (lf 91268860657676) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408159) (lf 1153051260938453072) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059428) (lf 7896107275837910876200) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035269) (lf 137998104625160) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 1153030365653811212) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 42334217707533) (lf 3457393) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 1409068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1080987069898621072) (lf 1130512369127571492) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419363561) (lf 107762072190996) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117110136283269) (lf 7379517363785671557136) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526441) (lf 136351522422836) (lf 12953526441) (lf 12953526441)) (node (lf 1810635) (lf 1130537662861443182) (lf 1810635) (lf 1810635)) (node (lf 140204310421719) (lf 1153055656032239652) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229469349) (lf 100066161770526) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223011896) (lf 9371900862525073948744) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693605) (lf 882806686598234120) (lf 7315693605) (lf 7315693605)) (node (lf 141303419248833) (lf 17181818990) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 1376296) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 138004279394312) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 9076473702282449567758) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 9150395804158429397038) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319301) (lf 13288824902) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 90170020102166) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 109960827043856) (lf 14429642887) (lf 14429642887)) (node (lf 1564843) (lf 116560447045686) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 747675606019325960) (lf 794717) (lf 794717)) (node (lf 66528440393785) (lf 8707745999584586399782) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10847144912193109417990) (lf 117658348077086) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111478853765) (lf 139651667968076) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 140750776483848) (lf 7449944167) (lf 7449944167)) (node (lf 3416479) (lf 9003056044246666379320) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 4765048839) (lf 4765048839)) (node (lf 3691421747) (lf 7379508371979579588652) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 936833944040112140) (lf 121509793800333) (lf 121509793800333)) (node (lf 1067481769849749676) (lf 107761669537806) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783713206245908614) (lf 7379454313390888255504) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076626847213796245654) (lf 131953073193006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1130511270958104632) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320629) (lf 1153030366324899862) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 156134677839884) (lf 9371900831738748370960) (lf 156134677839884) (lf 156134677839884)) (node (lf 499757) (lf 7896107289032050409536) (lf 499757) (lf 499757)) (node (lf 15101321375) (lf 936831191234035720) (lf 15101321375) (lf 15101321375)) (node (lf 136905641238713) (lf 108864805060676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 22542605918217) (lf 6641602578033813061672) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 139652204838996) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 140753998102536) (lf 16040911015) (lf 16040911015)) (node (lf 3195157) (lf 8560226107782356140102) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205152083120300036) (lf 3539297) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 93091568025198314593337364) (lf 105564659515436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750363153) (lf 1130504671472320532) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372026984762366017710) (lf 1153029266276384782) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161191059) (lf 6715398548333900709904) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 105565196386356) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272585) (lf 1130517868967493702) (lf 6510272585) (lf 6510272585)) (node (lf 66528440148023) (lf 129753378816036) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1843359) (lf 7895963155152276619294) (lf 1843359) (lf 1843359)) (node (lf 12953575607) (lf 9371900858127027437632) (lf 12953575607) (lf 12953575607)) (node (lf 942183) (lf 891803990382395400) (lf 942183) (lf 942183)) (node (lf 141304358953151) (lf 129756331606096) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1044936279962468516) (lf 98967321215016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047028807) (lf 9371909876321398472788) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205353373736) (lf 114358605185036) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178789) (lf 1153055658985029712) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1089541) (lf 3178809) (lf 1089541) (lf 1089541)) (node (lf 130303739125901) (lf 109962437656616) (lf 130303739125901) (lf 130303739125901)) (node (lf 127556839325892) (lf 137999715434504) (lf 127556839325892) (lf 127556839325892)) (node (lf 9150634525732254580904) (lf 1153035863212032012) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112709673787531) (lf 3309941) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424645268) (lf 9150539918246993887276) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 11141341222) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856721) (lf 129752305074196) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47830836371475) (lf 9150404794865009737744) (lf 47830836371475) (lf 47830836371475)) (node (lf 9150449853405433594024) (lf 9150449851752004452406) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 1827019) (lf 140753864188020) (lf 1827019) (lf 1827019)) (node (lf 140204310323383) (lf 114360350015526) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125906229436549) (lf 105563719991326) (lf 125906229436549) (lf 125906229436549)) (node (lf 17248559289) (lf 8855446071655795523656) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 1062950674377408520) (lf 15906709733) (lf 15906709733)) (node (lf 1157564758318907584) (lf 7674728341350577111096) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 9371900844932887904296) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323595) (lf 138005219033096) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429720636300764741676) (lf 8560027918612425900046) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 25840603750411) (lf 3539327) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802102669479) (lf 100067235512366) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 15570526312) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 107762206408726) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532423) (lf 112159850332176) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466523) (lf 8855392018564662329398) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1044913185854963720) (lf 15101305037) (lf 15101305037)) (node (lf 8121131113) (lf 8707908129171172032550) (lf 8121131113) (lf 8121131113))) (node (node (lf 100616656707719) (lf 139648580960286) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276964864197) (lf 9371900864724097204300) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7986864231) (lf 1098992666072973320) (lf 7986864231) (lf 7986864231)) (node (lf 3383707) (lf 1153055657374416952) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3211609) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 9371756731943835041836) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 140747891376140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574767) (lf 129751902421006) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361898509) (lf 9150341744470226436112) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558581) (lf 9150539919346505515054) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 1130534360702631992) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641074869) (lf 91270471270436) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1302559) (lf 123154966773776) (lf 1302559) (lf 1302559)) (node (lf 105565801316524) (lf 112163071557696) (lf 105565801316524) (lf 105565801316524)) (node (lf 1843297) (lf 747687700647411720) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933496) (lf 130855037943876) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727112241161) (lf 7527046293573482151976) (lf 57727112241161) (lf 57727112241161)) (node (lf 117661167575174) (lf 131956428636256) (lf 117661167575174) (lf 117661167575174)) (node (lf 9076870068535266164902) (lf 9002650696090946486284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326231) (lf 1153035867104346182) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11476770955) (lf 3178857) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573477) (lf 109962706092076) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 1130538756333289492) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983726) (lf 9002947934765865107470) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 8855220860888101011472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719529) (lf 9150485879449511854132) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120967253) (lf 140754334302278) (lf 8120967253) (lf 8120967253)) (node (lf 113039213253971786519461942) (lf 17181212708) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1843393) (lf 9371702681051725103134) (lf 1843393) (lf 1843393)) (node (lf 12819292319) (lf 136352327729216) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 1098969576328445960) (lf 1990885) (lf 1990885)) (node (lf 9445881521099734106302) (lf 17181573200) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3154485291) (lf 7379517376979811090472) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 9372062998708729348180) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 135249326424076) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309861) (lf 1153055660595642472) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 4630585349) (lf 3326265) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884109) (lf 9150503887250951602216) (lf 130304812884109) (lf 130304812884109)) (node (lf 1486246156249423882) (lf 2056200) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 7449976939) (lf 1153055654421626892) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 3277175) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508519) (lf 9150593961442522431532) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 1130517866820010022) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837160) (lf 17181081620) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10256777044238822162438) (lf 7527136352371890192400) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 417835) (lf 8855337975369133785142) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 882782497342062600) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363702) (lf 134151559610406) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1026919682362613892) (lf 7896107270340352737310) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 11953868503918762827780) (lf 136352864600136) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16443613413) (lf 891820483057057800) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 8560226100085774745656) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 131952670539816) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 1130484879725854732) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 7231871352502177021966) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96216999387275) (lf 7526983229984559317008) (lf 96216999387275) (lf 96216999387275)) (node (lf 135801968418967) (lf 9371765740242601426990) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 15973179502) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528306044981) (lf 129752439291926) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1237141) (lf 123154966773776) (lf 1237141) (lf 1237141)) (node (lf 2056347) (lf 9150666024534118629430) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 1107963581577674760) (lf 6510338135) (lf 6510338135)) (node (lf 141303956300021) (lf 108863999754296) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 127005338427527) (lf 9371900839435329765406) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026937276964839556) (lf 9150666036628746534988) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986798631) (lf 1099005860212703240) (lf 7986798631) (lf 7986798631)) (node (lf 3260681) (lf 8707800059272789360708) (lf 3260681) (lf 3260681)))) (node (node (node (lf 22541129293831) (lf 3359067) (lf 22541129293831) (lf 22541129293831)) (node (lf 1482805) (lf 9150404810258172526636) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 10403037198) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 7231952417295469838350) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1225023080250851336) (lf 6641602564839673528336) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 66524816023607) (lf 9150593962542034059310) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951430) (lf 891820488761327684) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117027414004367540) (lf 8707610890496253411364) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1288081174635470862) (lf 9372062961325334003728) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362592287) (lf 123158187999296) (lf 4362592287) (lf 4362592287)) (node (lf 15101321425) (lf 891802890870751240) (lf 15101321425) (lf 15101321425)) (node (lf 1040507) (lf 114362497499206) (lf 1040507) (lf 1040507))) (node (node (lf 57728185999369) (lf 7379481348182792060968) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 136355548954736) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 7674521151578461880332) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473693) (lf 1153056757825585222) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13624500363) (lf 3342697) (lf 13624500363) (lf 13624500363)) (node (lf 101716973625493) (lf 8265060173910305767468) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579089) (lf 16845553686) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856913489) (lf 9076870019049658892302) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5704687637) (lf 6715425569931664982032) (lf 5704687637) (lf 5704687637)) (node (lf 136901614297257) (lf 112162266251316) (lf 136901614297257) (lf 136901614297257)) (node (lf 1549291054145634376) (lf 1130537660848177232) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905775538391) (lf 9002839860469435924516) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10773348927599370633253) (lf 94568603549726) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 17114325151) (lf 9150503904843137646664) (lf 17114325151) (lf 17114325151)) (node (lf 133056612319460) (lf 13288128520) (lf 133056612319460) (lf 133056612319460)) (node (lf 141304358969585) (lf 135255500439656) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15772000427) (lf 100066832859176) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 9150666047623862812768) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 8560117989505461846028) (lf 132506789388489) (lf 132506789388489)) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p39692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd4845c08d20bd0a6e1cd803f0082010c01d80011ebe3aec78b813f028617547498f4107b20f740e384a90836130c26e81e31eea3bac39a85950a0641741d141599516017c03080d3007e0104021803d0076056424490a50ace158c2af813f02863dac01d83d707b2171c4c9415981a6056401f829b02f2159c763507d90f640be4448858932b1ac412e429b8532010c09f81430536159c2b1855f1ed6017c03080d3008200f401d840d132604f41ee80130baa032471d499381a6130c26e84d3011a00ec4c3902f1326149c4ca906d80fa0322817ce951e863dfc254873520bd2a2e0ac80db007e0104021803d00762a2c8178b4b1d7540be01f8041008600f401d90a1085211e40b7805f00c200fc0208043007a00ec5a58eb91d6238a4206823f1d7a3b0484087290f363b1a5a5c161025639448448e3a9517022c06d808305360184069839b0082010c01e803b16962a2c7af90a31e2d2a2e01d8043008200fc01e839b169642944c385370ace157c539902f03f610dc545903ea05f0104021803b1ed60f641eb85d509a632642934a8b808600ec1918f6b07b229fe2e685d504890a6e0ac80d302f105660b680d30106018402f80db0536022c046815893270aac6644987a0a2317a3f2c3410a4e14e43c887570f6f09dc2d386b10dc51dc60c4801482b300f4021803f02ee0e6c14c804100761dc40ac835303f6088454587e520da12320acc17712f629fc0ac90ab0a5e26623b8c043007e05dc1b8839b0532010401d87b706a607ec1108a8b07321dc43f2cf5f1e2e175483e83d88ee340fc321839b007e0104021803d0076123c3b887e51d7238a475a840d047e3af44c98ec08fcb1f944c34771a07e10dc31e86450c8607ec64b8c991e2a09141a085cd0cda1dc42bf82552115261e0e385c90baa105a3f2d03f0c7a19144c387e5036a1d8c2bf4a8b861e050c84f47e5a07e10dc0fd8221205e261c0c481b503c6105c1ee812509b200540a6908a8f6f00fc01e817712fa05643f287b710ca42ac84c852f151542ae2a18a8aa153004c09e509f9d7241c4758509ba1361f9284cc55b151542563298248a0fb41f420d506d86e20d4c81f86990731266683687e4932b0aac72d49938e7a42024c3c1f1081a3c524c0c6210cd925e60fd814902c2030c75d8eb91d6231fc24680150baa0d0431d825b0afd0aae39885b120a90a6e06d805f00c200fc0208043007a00ec155909506ca0d8c1ad80d3010642644c989671302022c4bc81fb205a0a6c84f8987027e05e4046899508ee0e9c74980ff1331429e3b081c90b9e174c3be5099a132428685090a59d723ac4851c5d507b142860b0812b07ae394284ec5d3038d0a6e75b81430535426684e909f02c2426284fcebb08123ae284ece4f02c23ada84cce530812394214dcf4f1e263adc79e85d505360f7426e8f5a85570d941ad80db00c200f401d839b212a0aac0698083011a05bc4c98995169711dc8418e5308460322155d09506ca0d6c4cb835b06c642545608061212a022c06d805f010602341cd835b14022d2c5af8a6716ae14bc0fd902d15da0aac07c80ff16ba14e426084bb0d5e147422d863d0c8a15fc36e85f7036a0c540f842ab86360c6401f803d02a61f643db8811213200fc020804302c23aec75c8eb1081a08fc75e82ab1d81426e4578864a13338a409f8e22a12f04140858014a12b05b41b289b4a12715f436e42ab85564202848c1fb0491423e29c84baa11b17441ee508b83f640fc1a084470a4e03d635b80f504b942262ea83dca10f17540e45085907222a440c50838a6e11dc22a50818b5e415283fc83b0fa322243e84883913a220a83ec1e3038d41ee35686daa0f314dc22a5077a0ba13fa82dd05b0f9d41d6000850720ba0e7a839c8a9107141c62ea81c6a0df40c4433506d8f6e41ae432855aa0d300042ca83a120cf060c832c83d10c61fda831c353207d4186307841aa0bf00041cf850320bb20e482dc8a910ad1f6e40788a50fb91ebe3d787db02a5416618890578c1e1d623bbc7610eed41560008587074217ac829c839115221e2155c73d0e620aaa828c149029a0322827c6210c9141360fd8244a0971714308504983f619140c582228c3715cc38f46198c3215cc30d50478af615f433650458ae615d433648ad8b961c7a446c8ad115e2232447c10f076a13023d8c7b1111d410e1699041866a093281fc1fb044d40f63fd88a7106d40ee2118526a0730c9c12250378bbe1a1281ac0510191409e1ad902681bb1ec43e580dca06720ac818c8ab0fb540be1aa81fb030e40b42258222a05b061c1aa8220901b20ac455880ca0570944814c1fb06aa0d02559c35d06b62aca813c24f055140962d283bca0471fbc33ac8a70ff519ce33985790ce90336066800f019d0e1e4148386906722dc1c387b58f6a20ca810c79f10e215c280fc37d06e21e4a404c8af101103ae0758014a03b125c25e501b86be0e2c80cc15f202f20a480ac8af0fc9404e0af9011916a1fb643687eca01f22bc456500d86aa088a805c38b201322b44578828a00f150c4d9500586ba1ece1a4838b011620c40aa87b30fc12a0e04581550f9303743ed88ab0f910e3e1c78a83011a23a21c7c08b012624d21c6c38f06320e32801c52f0692054a800c54306be05727ffc42108a53ff6316833b0a4d) (ReplayFast.packedGroup 6 0x205c40d879f0f52226443d86f90ada17aa766c49d092e15fc76683be9d3b16643094e998026032274bc00121413a5612c83409d1714e422c4b3f8dae1d5a4bcc99902b5216612882ca8537050c09f829b01b6017c03080d3008200f401d8f171e223a2482d84a9213e3c6439e89791ce63c742618e208efb1df47cf87311f4d1df639e87351fc50aae72088188537175474582ab01b60a6c7a8803d1ca617540ac805f00c2034c01d9087038e08fc11a823b2162050c0f9803702863d047b6873d1ee216bc0b08cb3196a0f7483684c309b2137426985270efa19e435085ed216a1f9643d84a50f571ea442c85028efb32d465985270cb63ddc2b28f411eda1cf43be83250f2e00dc2d4838302ee0e6417687e5103a0efc3d584a510b6140a3becf411eda1cf47b88cb3196a0d048578f6f0cf62cfc3ac83950aca1e5a14dc0db007a0aac72980d3215a036c01e82ab1ca605846598cb50baa056402f806101a608d411d829b056a0b1c0d882bb1e823dd41a0839b007604fc0988e9307b612a439a841b0efa3bac2ce8e9504be066c10d835302f23dbc2ab843320e93a56002800120fa0baa14dc2ab05353a2e01d8986951717544c3c13107b91df62ca80010952098c1d1908505d5196e3b0877c8557034c01e803b0556318462f865b217a393a32dc03d05561754030803b213e0f7472a84c309ba396c398813f1ce6388a155c5d502b2017c03080d3007a00ec0b090ad20da261c1ec83dd047e102426c84dd09a60aac7ad8f57195a149c2b1909f1ea61cc42db816102863cf432d848d0cf217b443d87a91036264e1768871870605e232dc563088e3d540bc867b070617b4176887b1112206a155c03b0baa0f7406990ad047e058426e84d9098600ec84f805f00c200f409f81431326158c32d82ab1e8e3a647c687331ce5196e74a8f4321323dfa155c0d30cb60aac3988429086639cc2468e970d323a7a32dcf4b15163a720acc0db007e010c0ac865b1d7200fc75d803f00823ac401f803b0baa3a2c75b465b81b6010c4388f5f0082010c438865b1e29430601b8014a167103c2cd90b3077a42fe24b85268cb721c40698043007a196c8568e508cb721c4021803d0cb63942721c2631c85196e11f8235045a196a83ec1010f9e2062766c4430c59390e00085af0e7a1624766465b808621c40a18f3f027e3a440ac8f4f1eca32c40b0829900be0184069808300760324836800b002604f432d840f0b36172485983bb077a071c2218497097a078c7b1862d1dd208942bf826304161b44527465b8986010c0a18f3f196232bc14c803b1ec216bc39e8e4318ba157c26d8f690cb63d8c2d08443091a0efc33c84a50bda41f42814c5d98ba149a721c4d5092e3da432d8f630b42110c1df4c5d898614342b1844109be12342e98679038e17b40f9887b0b521ea41df8859094a140a438c1590532036c0698041007a00ec438908718ba42b47214c5d8532421c06990ad1c7e317462d90bd88120f641eb85730af2136426990b30a4e10d421390bb80160eea859c56308821222438c87102b2036c02090b31e2d42e62d0844d076d42de2059080a16b168422683bea167034c020803d0076416e7898c971c7632642048161019241b41ec83d7001615cc26c84d307760ef429c852690e3056406d805f00c2034c01e813f028621c4729803b0baa3d44749905b1eda42c620583d89ce300140008e708f9f22a43e7505b847e3dc47a08161053200ec2ea81c7045a17640f985a9006e416a857c0370b52113410d83bf034214d4845c35102f1416e39e8cb3196a00ec1ee906d0986136426e84d31eea149c32d8f6f089a0efc25284b30a063dcc42d82670b0a1aac36488978f56225a438c15900be018406988709d9b17ac0c18eb39c8221e2438c03b0baa00f44388e4f1d1710241ec48878b5200dc1dd4871828600ec2ea822d007a058411f8987213e41b41ec83dd0812136426e84d3195a3cf47ab8f531eb6149c39e85630cb63d54223848d0d323d7232dc5b70b0619ec30f85eb10ee1e7c43888870ae21bc432d4e2590c620f2710c5cd07b905660ac829901b600fc0208043007638847128ecd210e3aca712c0db008604fc0a18f5f01b601840698041007a00ec8438e431d163c9c0b080c7002604f426184dd1ce61cd47994e2182b20a6401f80431c423ae414c81591c4200fc020803b210e3ac2710c0d3027e050c71090ad1c4939ce254908a9ce3040482d85029cc3215c720c8a90fe1389602f80610082010c01e803b1c82389473081c90952173c2e48e7312f239c2710c03b210e017c03080d3008200f401d8001213e42b47108e3d1c8a12a42c3873d12f20e8c72388390b9a1e8c1ee88570986140a856c161019942ae3568722a13f1034840c5c707b12d2e07683408ff3161c00084a912f20e8c75a883d03c21eac75787f701160602047c5af0b0e000484085eb011e21fc0c087ad8f5a1fe2040c14d01012a2e25489798002161c2d7873d213d056614c8a8b05360564069816f091a19e4244837b01b6017c030803f0082010c01e803b00022d2c75c8eb11c52103411f8ebd1d82161c2d785e910f21e8c3f8883907420e8c219808f0952129c75f81811d0a3b0c75780330b3e0a2c0d0821b12f10a6e06d8061053542862c3909f8bd6414c1d150998952)) (q (ReplayFast.packedGroup 6 0x45ee2e3840b0b36185a870c4b705061b82037c04100db16fc870400180da00040375179881618428bbc2b7038d45d600f83a2a2e7188433851718d12170c338516f8d1226028b6d0310fcd433610183408df7433441c46f78df615bc37b516b803e450a8b4c5bf054606b28b3c5c103594596065916382d60342067c5c9019d45862e081ad07920a642618722a2bf21248aa81aaa2bb16f426483c8a2b700d40a3487f90fe20128acd0731085455e39087230b963b0a8aac8631005454e28b8452a2a3172c3b690f1229f15f4337514d8b0617aa8a5c57d0ced45262f59147a15621da8a2c6490afa1b6a8a1c591094e0e8a8a0c71f0cd215fa273c25f0dc11396272851509cd428e02d90a2a27f125c271513d8d5a16942bf513b89520e8a89cc02d21d144de151912690ff209c43f85e6a26b16f426783c8a2674454021913190fa1f0603582d190c61f02167c2cf065a0b42897c5990e9e185a896c6db04aa1942895c29f03aa06b486585ec8fff1ffc3e3c89d0f8d44a60e981ab21a601aa893c5b5009606b2892c6ad0e861c8a891c0e9053a06b408f91219002447e44487d4852f01541ec4293852e0c94149511d8ebe15041b68769223740440ae507180b641c26f9c12b0aa6138a6f8c40f0b361842372caef068a0d1c52a40618e0e018236fcdf11bde19fc6f946518dca15dc36f464d8ca215d4326511988ee14dc22e48079122201a88bc6c116d944562d985eaa22716a40d051118962149a887c07501453f8635686dc85671ab42d286dc855f0acc15783409f4b0ddc1bd81c89f3f0dd41644e039f4a3f847cf4dff9c3237fc39b8e02a21b15cc2ba866e9f3f3e947cf510b8b4211443284fe18e763f827d1cf9f1f4619ec7d04ba788e611ac5d35109904e21fa883c5a1209d386639e873b1c314416011820b03013e9639e87371f49440e35690f0814f01d405351018ec21e5287fc34121fb1ad412e47258d5a1b82390c7210af61c9287dcf6f1ee219ec7b650f98ba6072287bc371212143d606581fd00ea08a2879c5350a6e0efa412c8b7064220d44124815914a2052878c5cb0eda1c7a877c223045607f405250ed8e3e1c7416384e0a1d70ae427050e980ea0292873c14d0149439624c86b8912722a444950b380ea032244cd0b31ed9206e40d8898a1c707f400a50c980864322870c29f0359437e1168670a1bb17041e34fb58e6e1cf47da50db809e0f2286cc7f5112b222444a50d784a20d0286ac5cf0afd434e33a87b8a1a32424360894ca19f01a43f8c7f1219b22a43dd50cb8cea21da427d0ab109d43261e390c780d2210642088a70f7143160088e98a18710141f58c26a17b07ec1214c7599b2098c63a50b39ee61cac7ba50b18afe1d8c3598526a15f170c30950ab914e2102852c5130a4a11524fbc29f13ed42163b19084a143161c1fb83a0a13319c40fd8340a10b1abc293507d84c616240138182a0eb161c1fd85ea8ff70bac3fd88a7102d41a6095855302d102b62aa837f0ef502a6054800b0159417e29c83a708a9416e3b085510e321de282ac60908f21a9a7bfc55b1e3b0e2c766c86b10da20c2761c54d0ec21e24760c3730ef53af601a83b89d2f127c0088e9189c613842e883d88f47004c008855301911e8600387a30f413a1631384269ce701e421c80a6932701644c94e438ab61dac62ed00f10c9264e26e908c89b7137426d48999e861cd47bf481b8e7a1cc47a547f986fa196a0b3c59b076d05662ce81e30c29033e15a81e5038d023e2c4818080bf00fc021815900be3ae2030c3790eed017e0ac80db007e3aec0ac803f00823ac40ac803f007a00ec02f80611c523b0484f823f1d7a023c843406180be17540ac803f0082010c01e803b1c524294760909f07ba102411f8eb7210e071417e8159007e01842618e731d0a00f4714803b01a608fc065807b0026002c067816702ca07cc2618c7f18fa0a6c15e8719068219cc142868d02223afc252843320bd0a6e16684e304a2125c088405f8baa0564069803f0082010c01e803b1c52429484f83dd08123af42618eb70536421c06581c50016004c02f808f8e7a1cc475a82b71d89017e0ac803f00c2017c75e87f91d0a16bc74b808f094a129c7578ec30516044214dc159007e00f4714805f00c200ec11a823b05361cf43988eb51d8a0adc0e387f9028a3a1214dc5af18fe31f482a8e97011e39cc21984a71d5e3a1475f8ec300660a2c2cf819f034206c410d834101da26520acc0db00860a6c7af829b0082010c0ac8f148f5312bc25985268f3f155c0bc41598536010c01e81591ca1157e2e481c689b70b1c855415980860a6c0ac8cb1195e00ec069816109b642b4064823b002604f415d834101a6157c0bc85671ed5157e1ca8f6a82b30564394829b00be01840698043007604fc0a181311d223cfc39e873b1ec23dac7b385c90ace1a6c2cc81c70c22078c2078ee91e9e098c83484290919136e03d8235018d0566261829b02b2017c03080d3008604fc0a181311d2239cc7a790ad047608d411f8043196232bc0b0803b019241b400584db0b92103c85981c71642157c305848e89b7010c7b28f3f1d2232c4657803b1ec2390c77485a909b627f40e3819d033e174c81482770ead136e2d48f651ec216bc79f8cb1195e130c0da8ecd18ba157c26d8f691326) (q (ReplayFast.packedGroup 6 0xac1f281831d664452942c25106ea0b32941c50b09c54a062b983d8a4ff0d5481f527d824a03da93dc59d0339419e01585952276098c833521f8b86487a93cc595030241941d152778b92167493ac1c7038a067c411819ca4e716a40cf5271865e089a937c5a9033949b68eb84cb0f571eac4235201a402475a935ce4103051f463e887f4a4d31114874523f8b6a075c0d548138f761ee47208675030606040d581ad069609840fb83630642204c154445d8082075c8ec445788ae143c22e518d805248fa4aac5c1009e19d48c681aa92a325444aa84eb1295499e32186a0a4cb08fc2e781c8a25308fc894526386ee0b32930d0ab078d0f0e91c83c2a3af01348eb525f8cfe3bc292ec2510519496e2e981c4a4b309648725257840615fa92ac4cd0df1494e36b86d5077d494625b83bea49f15e4323524d8c52492e03b8206a493414c2f252478e8a3bda922c5c30b2e1a2430952438b2e184a920c42b214143762548502909f43744278474a47f12a41cf523d8b3217143a08612a4770de41a05239a05e211a919d15d099248ca91bd0470e4d48d62d083bea467211c8178504a3cb012c8f248399072216a918c535097548be356873f23c548b629b8452a457041c07b515f804a457a914c4cd1de9489e2cd83baa44b17143a48616a44700a48a1522180f2029290fc68f0c2146e62e2874123714846482894305ca24828fdc25701ed17be29c84bb0a3a11522f6c5ef0ad617b28eec4b72049229639988a4a3b715540b451c188460202646cc8d191e149a821c3752085468621683a0a33301e421e8e84a2c340540ae5155a2aa459a8afc42d214145063ad86ad0eb144ce2d083ba8fff170c34786190c2a1e0482240bd817a1ffc0d5512b8a2a12f2894c5cf038943b63e880068cbb187c32e50278baa0f6a7fec5c707b52a0e39f91fa915f013c8b048ab8b964502453c5d321d922962da912a913f0104894489d87e644ca448c34f1505223e2dc915e911301048e04845809e211243ac7651ff921b61f791da8e5f0a7c397486b80964682431c04f2331218629c888e90bf0b5c81347698ebe1da23b5c75f0ed5216e1fd9210906b1cfc8ee47e3906a1f8a3e6c8350f99209e436886a903f209c40f47c3904e1f0a428c86310b51f2e44887ca901f229440747a791561e9a190c8ab064114264578508902322bc408484d9112227a20fc89d083d208644e88508f3b229c3ce457190ea15c2284c85f0a111e9e4308508883f213420f432190420c82003c7a7000d1e963d280068f3b1e7400351458b3e451290ec5cd07a9462e024918aa2cf013c8b3518187e24602872c76321c944162c79104a1bb013c86e5069829241a283ec1db20f93b063b08ec082b317240ac40f7829603da35cc7630d711dd63b087748ef31d843bc477b8ec21dea316c7650c5905a60a48168a13b015c84e51c38ba2470a067c057019d416e1bc905a815b1d84056508780b6421a90dc4450775486619a832f0595485e46588db0dda235a8a4c5b322920f0a90ac49709bd484e0908014a40b19e4336422b87f64812112c225064e08aa890c04b2336448489351f987f647e2908c02923f1483e2e683d8a40716c49019136a05745641e348978b42225a411c37520551f863f0832110da208a402c827100947960ea91e4a41b108c22c42ad855a0d028f1c5cb23c5482e86585e8a41315443fc52078c4215fa902c02920ea414c8fc5203a19617aa84ec2c72139451e8a385e8a4031e8442147d78fae047a8ffc2b723fb174c0e151fb8b4a41ec25282b304be04028fcc587227547de00f806aa3eb40cc1c251f38ba60adc89251f1a10a149c8f7c0f3094547b60098110a3d703bc2935111896a44428f4c4cb1705479e11781aaa3cb16d48c9515fa31608bc8af51e38eda1c728f0c0d500d1477e02b82c721f147762cf907aa3b7161439b9114a3b3006c03551d789960f228eac2b720e1474e15a9070a3a301541ee50e18b4a43828bbc5d322ed473e310876d0cd947363118526a397016c84451c98b3e471e3108646a21344243e1518f89ae463a8e2c0552165470e02c84dd07b5448e0259122a36314e425e472f83a601042df872f2361390e2a08e42915346b430a4881915222028e0c1d30ff70a7c3fd806c8f8b229c3e2488b8026034232ec65d100a209c44547d58faa22243df51bf8c0a15fa8bcc5c722f146f607491bb895200a408051b98d5a1c723e3c7c7231521162658844a36f1aac42451b58c421a2432551b38afa19c2422c1d30b82211414e9166a36301b435588a18df2228440244c18e1a0b3a25fc4bf0a1a13023ebc7d7104e21728d7c70d09c921168aa83c88f8f02f43e38844a35b15d433851ab8b8a184a8d4c51d0a2e137a8d3c3350485469619382428fa7229c3e951a3805a04428d0c56b23270a740d648978062464a424c849112e1be241cc839095222a442b8506a33f187c31a519d8d6a0d028cdc0e9023d4666151913522ce45568aa8848a32f05848595195907222a43dd806aa32711441dd5191889e10f429351798b3645e28c7c4d10a4d463611680caa31716e41e35189805a02928c3c8a91072450a8c2c66d23071bf42bf5181808645728bfc2bd05860d028bec68922e5228e20586149143209c4514873915221cc2b8489790c6228241ec8971079) (ReplayFast.packedGroup 6 0x5340a483e7253a4eda529c9d5188a0cec1948037006a08846438c1b18d6294c84452fd9966306c1f68c4501b6039449452ef829a052406980d5018e317a8dac29f13d1422660d8017236a42242e485c70b8a325c6578cc709924bf28dacc1b0b2e0f7c1d5840f081632cc6579291236a32fa844cc1b006e321c844869708861932844c0170b2e32cc06d840300021eec7208ccb0d2a1844958875119864aac6534a938d2a332a529c51b0a42072c0ec81cf194e325c8bb80cf0b92071c6638c7d053200fc27184cd2336447c4239181195e102c7fe49d586760ca411393b1197631148448cab183627541ef83f1080e4f1a4eacc1b006a31ac01b8c870416005c28d852125de072c0ee81d9039e275465b8ca7192e45dc06785c9198e138c63e81c7099a2a4c07f82f314a54bbe977910493ab306c01b8c87006a144c29083af097a27540ee81d9039e32dc6538c970b9244ba844cc4519764ec400b85250a2614841cd858d0866116c9e0820b190e00cc60d8c6b09760ff489d84a9107e2df43e1808b2586019c0e58043008200fc6578c9718fa42241e68131038d4f1e9e38cb6a783144c292839b08b6311465d843327620ca419d8227279200cc635839b0a2614849e053c98a2614941cd845b188a32ec9d8801706520cec1138039028a306c64384330b1a329c0ec910513ae1fdc0f98e2507420f7c1f393c7a10232ba9e2c03f00c94f0e1ef8000a78312ec2548a7c99db0fc42018ceca77f0e8437d8068a77b00fc8cd53bb8b9207129dcc14d029203429dbc0d118bd4ed68698068a7670d7c1c453b18296053400a53af8e961de29d6c0d320a14eae0db81f08f5713243d5915ca5b7175402d92daa75306cc0da83dca74f024c0aa53a583624e8e17e81f0a74304341848146a73f13d427b892ca73b18e431f857ea73716842cf84b8854b0d6c1529399871220b640a882ca72f1d943138526826f11e41d5841a826704cc09b8014a72b15043af852f0f4d4e4e24b84baa6f30a2c9bc5391840209229c7c41b0826171c1ee538d8a5e4e0a989c36726254e2e2979383271341bc2ad47cd8f9a21ba9c3c5f3079a10429c2c51d0a2e138a9c1c34f011605529c0cfbd1b620f9c7e7537f9e7a0ff46bd537d8c46109a9bdd0d303593b7e6b18f0903ae3b7a9bcc5a703414dde1be93758e0a092e2a88778848f092c1978246a6e706c416753718f0a4dbe3339366a6c31c649b04af7a6de2bdc16f8ae4a6df0b9416b8b20a6db06c49b5d21904894da62a6878126cf0df43bd5365893e03da9b1c50d09c54d8609882cca6bf0db42a4876aa6bb1544760514f8af6453a412c75f0dda093c4128768a6b703bc9acc6b309454d5e35a92f0a12b02bc84a419b8b46066a9aac31f04d94c4e2a09312a6a7153432d535183763e7a9a7c6410c7615fa997c545265d4d1e1b087688137026c9a3534da2520b3a9a5c18705194d2632b876aa68f025400a534584a20a429a1c51708b14d062d083bca67f147422c533d821a12f299dc1a3054d1fa640a87e8a67316941dd53378b9e070a99ac66706fa09140298248a667126c07b5331839e3c62997c6eb0ed14cb6110932b8b46067a994c49709c14c9e0d282a6a64b014c00a53238aee4c12990c2830ca148de2e59236a63f0db48098768a63b17441ea531b866a088a98cc497097146ce1978222a2af455c2e591b2a62f0dc412453158de61da2989c6ed0ed14c4682285c30c294c3e2e481c2a61b109c293530b897a12e4984c03522654c1e2cf86dd260b15f4323419980660662981c1b104854c062ce819aa5ff01641eb47cb8f961faa97ec04107e2170403588410791228e2cd88a2a5f74aac13282aaa5db166497652f98b32166c7e352f780564aac8329142a5eb0c5430840eb80a203aa979c5c103554bc6076825ca4cb014c932488b82c20144445813ca5df1fdc16892c3a58601aa190c5b5008248fc0d6824f06c60c82405c07501c2032a190c321101608ca976c5c30d1e1d2c30952eb8a9a1de2974c055241d4b9e3488614a32b007c8ca9142a3f3006c8ec86fb23f144a60299128a5cb15ec8d952e38062113c1dd513b80360ff489d52e190520e2a960c5a925814b7e3488df0a5bb1fc40c152db8b5200dc93a52d9838a208c0e352d780ae0ad40e352d58066169c145819ea5a700c41dc52d189b20f72967c5a9006e0efa966c0791d094b2e4158388a59318a410352c7803a01aa8f0c019007a4782962c1e123a54b0e02f8000a58300dc1de52bf8016109a3e8c7d10305465e0709196a57b08bc91f52bb8812486a8a3c5af0cfe451a053c595074206042148209014d4ae62cd840f2435477601a91dca43700c490d527783c649da94bc59b252d4ade070910ea56b130c1ee52b384fe067a85bc05b216d4aae13292aaa56316643a58610a55f016484052ad8b8e4a6a94ec5bb0032035494e52ab8b26060a8d0c59523414aa62dc801901b64322953c10d05214a96210862ca547094416642ab85560baa3e8c7d102014a8602a9080a53f16ec02080d9253b08bc03490d303554a6e2068296a533015c93b529788160eea94ac5d503894a4e00c80d525194a462dc80430032036c947d28b078d4a3601e918b251721040335147a28e0f1a944c3a120a617a2014c02904c6060a8c9c04b23254a1e2d3819e9d67)))) (q (q (ReplayFast.packedGroup 6 0x4a6e3a8929aa783325c64381cf18354ee609884e2a76f168c10e819ca75f01148cd53ad8896439a8d5c74923554de62e58670a5df1cd43d547d18b2609ac3e85295a0460602946c031088a439a893c33b0652053405280a9005e088a867c14b029a016c00a4cdf8816487a3e2c5950056433c0c0479d8a4a144c0a680a9014600c422941a989c60f7205ec22f0b7602f208ac3df00cd02ee3e28675035202ec08a879c990715240af4c4b8416321a549c1d7224d28a62c181d70bd111fe02980d081c711fc977833b0662052423d8053048a038c23f847b18360154676814908fe0cec19892ef08f6014c12280550a36033460d80510a42312c5498c830d4a18240ba84e11452289c2788a2c99071a5420c4a9395264bf2631c1191905312e28d8331066e14846258597244a0b4c2748c6299071bcc6414c63829226745c18b1b023231f2625d2fd1415120e65b83f3195d11fe9bc847b00124bbc0428697029211fc0bc848108fa312a23fd37908f6002497780850d2e11fc2418c4b983644cc6258cb706760cc41248c5f080e282c6318c4f25f9318e66f8cbf251a32ba627c05b252930f6403882e982345dc2714c0d9822303406a80d71851303660680d9189d30466088c3d01b6318a9bcd2ef06760cc423d808504924de402b805b23fe039428d852109d231f46578cc7099e24f29bcc33b25de0cc4124808501ca317c65f8c97045e23ca977d2ef0d161a3428d8513029215a40728178a5df021423d86890d1a01540298c1b25fa106467692ef119d4bf664b81d7196d4bbe344868d08f6306c0728055083233b45054387a02a0e1a900c3ed255144ee2e1913a81c7038c06650eda1da0402422c5970c29021623d8c45010a317c06a8c1a810b00ec02a805300a2306c6578c9718fa00642e083f1108a329c0428145240203a463552c3860204c438682cca5371a5430951718c4245c2949c8d10126231286ec33b06624372945c30903d1481e0f18612a28704c40a3513b8b2e0cdc2908621248a15fc3a787490d71437612293b89897006400f8c4aa127424c3244cdf87e20ff466f4c41803a006462050c780664de2605c043218e460246ec09311b92a0e3dd806494a715f432749d58d16172c8e7483580324b0a409c04307911c9631090d488f72754622847b196e1c946538c1b0032077c20392c30f760b448398e4110fa1cf44098cab0b0e450c83a918d198616b42d78cc70b3e1ab49038cbe9027052c0a68a5300291c969d8847b196e31144ea851b0a42005c8528813192e1c94663883518fa138c54183df07de409c6574a83899a1cc45418c1b214a052c0a681dd190e43040198cab18d644ec82e90dc95074294949918c906b331c0a5851b0a42052415a813d1836137c20391d303964b0c884918c8e4b429400b85d31836101c3928cab1506050c63e4813a14a005c16a8c0b188a16d441a928b18fa050460d8c6b080e010496191f905a232ac43e8037231a204c6435203995632cc46ac5a111a920d641a8407183520d694585b5214a311419d83290a2614849018cc7252617a42f586790e521cdc6618ccb0b3e1ab441a86dd021e0a0425d8221076a1932949c01710fa0b449618c1aa4071cc4901528b83ae306a392d177039607849618c870f7641cc72091430746060c66184a504be167c3a18724950700fc20390a5002e146c1988037006a321c63581dd01d247643dd82d10f9e390443e818304d6330c8c68cc70e861ab415b8a83227a1c7c310877aa31b16c439885eaa14b161c2c48cab006e321a529c037006a321c83e8c6a943b010c020803f195e325c8e98c7c91ab110c1dd447b8296053423d80148b6f010c0ec806a8b23074c035447b93aa311419d8331002e294c65588d50396306c1fe859108f6170c2e485c70b8a325c1228caf198e0104977928b230111ee60d8cab07fa11ec34b85970c2a184c2068647195e188402185b7106e4eb4033483787fa1eec3dc9073215645ac8c08cc30e82331a2dbc04318be01c406a883688f71a5c2cb851b06620cdc29085b70c2a184c206847b195e41440218c5f00e2035441b86210cda15fc37e93af0d7120de62f833b066232fc12487c7038a08bc64b45b786760cc42e185c90b8e32fc64b8245195e010497793b918be01c411787c68b23294c6558c1b07fa23540e5801713aa165c8528a1d0b221a248e345919956165c19b8521197e2a4c3098ccb0e961d1466186b9198e16448a186ab0afe16dc41b861d2041287652985c7143a32bc20992fc943b0cec198814d0292170c2e4824501a1235660d88d50b8627542cb86210afe1a245298cab002e31141fe8a1d213e32bc961908980860ff43dd87b920e642ac8b5915d19861ab46634a1d9956311428985211966429421692930c9631ac01c84bb031212a450e48d594a632ac00b8c4518360ff446a8cb3085a4a4c635908923194a4e1fe80170066321c8d09089907e1f0c96148d594a632ac60d83fd002e2754622833b06521a5c46a80330442321c2ca92c30f7641cc1d084290c9923564ea869714a632ac60d83fd197e005c2cb8c4506760cc4289852118d600e425d84a925861eec839913b231a15ac21488d503ce078c0c48ca7192e0914325889f211215e41178caf2536317a46aca0d011a103446a8caf01c64a4c62f5089809e) (q (ReplayFast.packedGroup 6 0x49260948377059148fe19a8325030e088a905c245049201d4992520386aa4c6c14751f9865e0c8c8f0c643044d476e3828754a39f02340aa518586fa199c3bb51838e06460a8bec37f0aaa02b43bc86632305340e8808d02a2730dfc8ed50df805e08740d050dd8876113429350c98b3e1c9244ec01f0b0e16cc035889d0f761ee483990ab074613b440950a181c244e2844c16506fa0332833c041247d41962c3916b0e6e492265fc03524a132de0158595074531ae6988e5503ae38ea62fce331c76073c6984c5b829605343e24c418b9a19b2605c5b10e5617aa46ac26b030522be00483d8911f0e9c20d4863a41606aa41bc7370bd51f062218646814f029c60d47ad809e223a346c5c1009e19d486f81aa8ad700ac2ca8180814f1f0434680671976316c6578c6b0f5a32cc46a80a7197e15ac23d883710c515ae65d868d0b2e029c65f856b0d1223543e08c5b195e31ac0338897195622bc0698cb6915f019c65d814d014a028c2148209043a321c2ca88ae814f32ec46a856b0f5a32cc3e08c5b195e31ac0218067029a16e495490c9078e311406980d91086225c0518c5f20e63904655821d014e321a46ac01918823112457c3a120ca0602431ccc7115e036462f805300a2325c4318c7c915f302c663456b8f5a32cc65d87c118b632bc635868d00ce104c2b58085188a00649548c0b197e331c41bc6890b86473c665456b99761f0462d8caf18d6010c033814d1882114405590e7041208740698c8700d21eec72081810ad643223d6ccbb0f82316c6578c6b00861a342cb8067029a1a5c46a8cab0f5a007c65780430a36148423d808500d2302c3dc88372112331c33a90ab0b8a22bc3098c97036e015c2708722996f007c0218069181620dc8258cc691ab103c46a4c6b87be0f9c1f6920298b71f0465d8c5b08060ff4659928f1955316e62d805518be0cc43e090cf0676090c64b80410d1a171c0338cbb196e311494e8c6a996f316c19887c1219e0cec02a8243192e010434685c71976019c620806b0f7219d48c28c6ba2fa32fa62dd3b10f83002423d803119560ff4004847b005a31ac0178c87006232ac346806719761f048f09067194d1f063e08caf001211ec00b868d00ce32ec65b8c971966428465f929f18b6317a850c00908f6165c85047c1801211ec0168c6b005e321c0188cab002e32ec346859700ce010c3e08ca723c2428464b8cbf21ba223c62f51e18b9207949e547c180521f043fb50a581c242ca850c6210d1240ae32380a10c9100a62ca8028996f171c004847b005e165c34b840d108a184418a81e88d1b47843468cb68f8b00bc00a47ad88964eb405580d3041208743e28c868d1b1a343d68009006200b40338cab18d6316c62f803d23f1316e070814921651eb634690a50f5a40ac033926118b540ae65d814d01a6028c81590652141316e62d8068a4c332ec3dd90732141316e0a5814d007600523d6c7ad219e42943468067029a02ac873820901a6498404787f705a201a4020803d01c2316a930ccbb029a02ac10e8c86a14b1a346208cba8f5b1a340338cbb029a32bc02185b30f5a310403487bb05a241cc720887d2056428405590a50bd219e432650a18852112c2288cb3214232aa815c0671976082410e808f190d31060a68c408f5b010c65d814d01a61eb400b801f014a114465547ad81a6019c65d814d205602949d680a3085211446598209043a32ac8508c87107e1eb4047502b81a616cc033802f190e49840188cab214a16cc214902b074149860548209011e49843f7515f841202aa620c017003e00746558c8708a20874055468d8d1a32bc65b8c4100323112620c3f30b66021403390c8943b161c1d0468d943a11ec02d915f0662015419d824300ce32ec3468c41192d4a3e20488d4988332fc620847b007602148c2880305a201a48f0c407196d46162dd81ab045e317a8afc33108f6015419d805b048600ec0338cbb143a1a346768cbf1956325c62f8cb7188a0ffc94e4ced8812120a346c6210b9a1a343384a1d866211ec02a833b00b6090c02c80671976325c62f8cb7188a31f465985b50032101494f91e1197e1eec3dc82d10c421734839867510fa457c89b8cab198e44f466185850bd219e4337876d1995120e221888680cf32ec0e58ced18364bf424193b708f6016c0338c1a890732dc0ee8c8680cf33b489d81cb090632bc65b8a1d03ba16cc64383c7276e212c0428c450f860064033513b996e077c6534ced8396165c9e385c519da18843449185248933b665f81cb27824edc60d913b08f64f2402d8caf251e0f7c0ac869719d94a3e2dc81cb27824edc60d8c45003211ec01d8085251d44ee9e385c5279a072c2cb93c1276e11ec004819f0a360cc4290913b23561d24912929b01c61dec1778721079e13829e3d3c7279b072c9e093b7183611ec02b814327914f1e9e383310b92146c2e1865b279a306c9e48ccb279f1a541cb8792a79b306c2e493c90ea2332a9e3c1cb278e4f2e94d8ccaa78f072c2cb93c1276e11ec004819f18360cec19883370a420b349e393c900a6070c12486210afe1b3c35c53c9992e074c65353c7866e14849e081cb276e11ec004927b0b2e184c31d857f0d724b540a353b7805e4eda9e0cc1b27824f1c643529b8b2e4a6a9e3c5c90b2e072c0ec8ca71996) (ReplayFast.packedGroup 6 0x4e40b455258ba21c7aa91c5d30e3d548630586a6aa3f4c9c1064d7386e6547a6b5d40f0681355e6b58d5703b635caa8fc7870731530e32f94c2aa33147c28884ba9a67036c69954f58b8653d2a53c349294d4cc6a8c8eed2662360aa8cd51903ae077476b551d825a4d428d9d1b30731546e6c68f23039e3bdaa82c35504e25412a8ccd5903a235a2a8bc3bf259e00c411054e98b92184aa4ec6e70226527271ec5c529d21c7a713ce3d0542389aa8ac5f10eb1544e24e86ff0d9e515aa88c74b0f21543e056940b0e8e1e6a88dc36d0a92446c9af550d8a42146c270550b87ca36a2808c36d2021542612882c8aa0f105c2445505842a0d02a62d4c51b19540e6988dd101b6394a89dd13b1835540660f8ca903be32e2a7fc6ef1e9553f66988d1b01ae3602a7dc5f50afd53e66548c9903a6307aa7bd0af0c2653d62e2865aa9e705b406654cfa99e35e2632cc651872035462b54bda97a3812a78c5c50e3d53be2ee8684a9db128c29354eb8a8e0db498a8119223550961b49424a9d315dc30954e784ea0d02a72c0f9028d538e7968d7903b23b8a808c1fb0486413405786532022320aa70d44129bf172412254dda0620542a6dc3df0bd5509632b9425202340449af54b786fa52daa6cc70724c1535e2538f9aa9ab0dec81453c58c824f12a69c37b0cce519ca2054d18e1a04e416651fda3fa421c0e0805709c9533e6b381d11b85533686c86c8a4cb15541bf9264a9971c6432d54c98dce4f52a63c7af105553166fc80d51cb94ff61a493fca98718e495254c18dae52fe0868292a7c70d549f1828ca97b03546ce54bb8c121062a5cc66b0ff152de3358669289552d636a818f052545f6056865f22f952ce1a4835d296351d48e754af8a8e406aa56c18d0525519e1be866b048a174ca055265a8ce4994a0547c9811a1f229ecc34927b152ae084828ca9530d248e754a78a620552a52c13d028d528e85184e4a94341c4272549f825e0f3c272549da2364f52a4dd2c12933143428e845aa91304341299488a92f199c0565095a6be42546414f9788663e5a9a1c50b268552563b281ff0681524e1aa81930daa0a3aa12c549284952463048756a427049c909548f8bb207c2a46c6d50bfa1d6aa45c1930daa0a4a030c77f00c11fae06e87eaa913048499950178232151c1c28811a02e057218fc8111012069416e831ea90f0da40af54858296094c8145461818a5182a41c19102120a4aa00c0b506d25002a40c05301954c9e40387de863f4c9c18f8230a8ff0644874547d80ae0712a3dc53b0a4d51e636d8290a8ef0cd41225475a0660e2aa02c60d28094b8680a92e0a8e70e9c22b5471852651be93784bea8db044c0a3546b8c42088aa34c355066a09d41105467a3be429c0299138a35b15cc8d65265a4ca429c02b8168a8cb0ea420d5463866a0c9c147546181860052a2fc1030029517620c945b8886105aa2cc60f0eb5515e12a86b8a8ab0954a29c28f05225146019819ca89f183c59f52098e0a4822a26c2530029512e81482550afd512629c83a727e212e2a23c1a51c75511603e807508a9501e38b9406a88700241ee8418a8830914a168248a87f10842118206a87b1d843fc85270ba21acc2688722a877144c292879d08b150e6018841aa86f495c1a05435805e443aa19c35b27f950c69378416a85f014c8bb542d80a6071aa15d033071950a60a19138a84f09541a05425816a057aa11c5770ae61c8aa10ce7d0e6e3a0aa0fc341283b07fc2bf541b80ae429aa0cc031077d505e359857ea82b12347bb5413834a3c8aa08c3a708a5503e03d8206a81b09c41a0540b8aaa0dfc32d54098cd615faa03c7110afd50160d881f0a80707fc95254018a8e057a9ffc35f02bd4ff61c4882b2062473a9fdc37706814fe60ff862ca7ef18349ef53f582324fce2a3815ca7e3147422953ef874e4fb608684bea7d7063c0f953e984a204a416653e783f640329f2c3a7097d4f8e19a8228a7c31c04385857ea4c7094493153df830e07ca9e2c3550326451e0fd8222a0cb1984332857e9c871d7c721503986e240e244ec3e5113928a62039064817b011c05e47c78b6a28a22c8c0410b2116de1f885b6809301243e343eb87d6451a759c5951d654a660f1929890730fec41c534986d64d22605c585181523562c988d499bf166c66f536186f24d8298fc01b27894af62a4931e88bb101c22e529187da4a428d0c0412579008e01191a0a4f300ac93c53a7869e4e9a9eac54927a94c561b39314a5e7013c97952f98b2e4be2451c5c7114545ae1fe916aa26b1734968404d809a44d27dac7311f69437e2d190de997f169465f526f806e49ba813c05b204d444e01b9112a7bb0db480a900f0a924f540ae86e70226138a9edc52d08ce156a9aad35504194e9e29993a6a7b314cc1c49033274d4f5e0db81eca7ab0db43b45161822645829e9c1b11f3d4c562a29314a7a315341bc8778a79b14dc23e8568a79714c49c153c78a924054807815d05421da28e7c533239d4f062e884d107b54eb636b84bca69b199c99ec77f01594c961918222a6070b741c652a98aaa0dfc32d830102524d3489c47cb82be1f2c06f5039a0720e6294ec5430ebe156c72188650ca6405487b80af02bd317662e8768a51f0dd498152618aaa0dfc3bc52518dae4cf2766cecd0ab5))) (q (ReplayFast.packedGroup 6 0x25e62a18978acb3118449a5657831a00e25a7cb4f09f62dc204ec09d002948ae129922aa4fb094c93e56558db20a3a872c6d121c9594e9cd864e818f002c00480c6aca30a4c14883550339507e1aa941eac9f127438784e29f2f3e5c7d0545fa0620552a0cc02d28bd503681893a6a47716841db509b8b425062794c32d06460a5277dc3790e22573276ed12708f53b6684d815c9b2b0d7c80c4d6184f650326adc76104a248ea6abcd611b2a356c0e881dd1aad36566b081df03aa355a6adcd5b03ae3b626b0cd611b2a07340ec8d569b2b3ca40e78d949ac33bec76e81d31ac159360b08146ac9711bc23088d0ac670cd419382949e3358cc7888f1903be35a2b19d6331b0607546bd563383ae074c7a14b69ac662dc427b8b68ac93094c08180f6ac8f01440299508ac8b14b45e25643a89a0d02b20c8270ab54e7e9cf894b09f624aab1fc57b0ae61b6ab1ec051028d58ee4e4963989ee26f2945c18725152dae2ad909b02bd2d365a68b6b09ea2d425a6c4fb09ee2d32b1bc469141158d6296852b176958ce27884eb16d551e6a9c9478ac6300440048110aaf31b34abc483386c220cc997561f8292587c0b4562f80ae1382b16c17d1ded1f6e36087daac5704b40dd82ceac53165c82756278b4e1b72b12c5a30341588e02b81c8ac430a74763561f81e20d02a5ac345203543fe96490fe857f0c2ca5a40f1857e03c2a5ed4bd1cd5217e1ad885e9d33014474c813caa93002caa4561d8b46067cb0dc00b00120322a0bd4170a4d58662d286e2ac2f09741a05615882e123a74dc26504c63a6a9b3c55126cd584e17c839881e303c487e5611861206340f4560f849e0aa61b282a8ac1b167c37155a38246568ab05c6d7254d58261b895ceac0f075c7915605a3da4622b01d46d02b9503e312940e97bb0dbc5ee5601837a0b3aaffc22f1e4509be1a2826eabfb127429355fb8dfe127426f55f99b060fbc6bf55f78dfe1c249a755f5893e03dc19c8526abe71744858549d8af6452a9e9c37503620db42a493d3293a0b2a416d0850dc50a9e127835b2ace20b415355f18312574aaf7c1b105fa492242fc2d710bd576e29c845b2bb61162af6c5a50dc157ae0c581eaa9f71804a7d55e9862a182c0f855e78b46191a3edc34d0fb557962d286da8fb71f6cac055e3813208a2af0c0130022032aaefc705227d5776383865aabb70e9c24755d9856612f2aebc6b10db9575638c913eaba7028411055d18d6e127c12e55cf86260e62ae6c2590595572e0d883752099572625086b8854b093c15255c79b1a37e406d8f76854b0b5c15255c584ba1ad43ab55c38d621d5aae0c76304b60d02adfc25d2b7b004c00680a4a12b40548079094ab77183c447533b868a4ceaadcc349071552c61a494b0ab6f183434f426d849e0b5c13655b5831207caad9c18b0dc556c69f08758ab5f1c343ac55ad8ce63e3a5eec2fb07312b365668bdc8fb703fc3ed55ab831202841124acd959a195c5eb46bf8f1a1afaad4c2570599563eac78828a6770d84459c2e5071107d637681f4904b154c89f4815825244e20fac36705b6093c2a493d5257a209445980af03ea205499d8242ab4f1ab438f54cb86e20c3c1cc46bf86220e6235ec379299515c635e86bf0ae156962e3857eaa930024065552786ee549a9b5c1b1251e091c19a954885ef0dd40d882f72b4a1fb445a93d526be1b9c329936aab4b0bdc1b685491906057405781132b4a4a3aa3bc15b02264dcc9e9876d28ed569619a93d2a9b31dfca6c55a384ae4f4aad0c49b09320972acfc341259308e4964559d815e4a3a849c59f21254aa638392a8ab3706ec121559983f640fcacbc2232b2b00bcac9c59d033d564612c86cd21c9563e80a8c82ab1b07747a1558b8e1a04c42608c4f09c956262ce8224a8e711e4a395399aaba147482f485fa732217aac3c6d30d9a5022ac2c5990dc5560e369875aab030d3429880ff02a542561b69094a7eb0d949fa557f8ae61b72abec12104b920362e287268fd303c412e4385806e49ca154c1190a8e0aa43f4815c84db0e14406826caaf7166436e47db8fb609baabcc6d30afd55de11382232aeb00bc943532790ea15fa365c02f005a0a32363d327105115b6365856d0d8d398e6fe8d9301aa398a107c347041d50263349408882b42cc02a8414aae70a44019828ea9570634a5553c786ce4f1c3ec55718a920db40ae556f86e20e62641c36d190555b61da810f211d55ae2bd8612aad30f3420c556786b60e12ab2c59d0b320a4aab1c653015e091aab0c57d0af21c8aaafc4972abb0e9c847555b8b3e1922aacc1970525555e2e98722aa931db4aa4555584020322aa9c5510cb5404e9af836d0a92404aaa8c249048a014c859554f83ba35eaaa6c28d2a720672aa5c1b5048d43363b290ccaa9308dc1655547892e14e41d384b8aa8b15e43245543aa06015c12154278ec6509aa81c2490486173c0e350bf8a7242fa964c07b259153f6a7e950301aa03646f755418d5a186c36d553f893e149aa9ec347071554ee84286daa9a30ddca685539851a169c148553782c647c29fdc25127f554d614785a328a550fea1f8340aa67395c1058e32a64f403c9ea4211a64e0842a56c109295954c630681f0841b07dc106552f8aa605a2a96c707059954ae304875aaa5314e422955278aa6) (q (ReplayFast.packedGroup 6 0x43664ad8631126d3ede2e185cf03d93be626485bd0df13b2e2da85ea9d43170c34786149aab1d047f048638b6a218a680c6571c8521ae1af85431efd20f63b094b6830b009c2c9818490330a04aba4817a14635e22b7c7451df21d1441e856f102e3e6c20190b71af1205e79a90b71f3515be41e87451f3620f43a2856f1a02100c61c456f8e8a1d0441e8ecb1f6e20641ef91c31aaa3a840e587f505b21714394886b08063bac9608887094a15bc13388171d5121ae76587450e8220f47db881907be470c6aa8ea103961fd416c85c50e52359c9608887094a15bc1338d4b102f0f5437f84d721b215fa2b7c29d05d6205c2b7867510d53ede7f784031b9920663fa8745107a0f7c8e18d55053a3a840e582d90e5209942c98fb7077a1294175856f9032205c44986750add355676984031aa9436e19b83310591436621091109f6f005c97d4ecb85b21714665483d85b2171441e8ccb8ec61d942bf483d8e8a332c1ef8ecb107a3b2c1ef85c5115d20f677f82d90e8217141de83bb088210d4888883c9dff135c98e4ecb9d961d147db4ea18e8a3a8400483df1dfe36347dbc3f11ed53e6e7cd83f108063f5a7cdcdbb07d236ba782d4e303a607346b34ead84c609947564e259c4a3daa77fc5c507b13a863a28ea11df33b2c1fe8f5c9d430f7c16c83bb0e8a3a8476584031df2110c7bb4ef985b20ef41dd85390b8a18543a28f770d2210d47b582d90b8a4c7437f84d109ae4c9a765c7451b193a861f88d8c9c4b0f8c7ae48859c4a22126ccc42108b130060b780cc912b0a6433a9166907b40741ea47f58e921d147a646c98b82436a2b7c6c90ade464a362c22d25e50b6641e82d90c0a166c2ce86030b021d243a087450e521b143fa8dcd1ace367401584a704ca436495547f58e8a1d043a485810c0616742cd860505b220f46d386c587e20ff47828fcb1f361ca400e826503064bec3f787f5053219d444a86c50ade3eec8e190711e62464c7654b958b7240821e5d0ab07952c8e1328d88907b0b642cd874926fe16743a28ef703b236322b6c26b1d410b6616c860316a618143018a170e8a1d043a486030b3a166c3028d990ad91ebe77f84a71df115b62c0872915f215b450b82dd0f5e2c8a2b6cfb71f363c04600802b0ada20f41d147af8dce1c343838293172a2e8c07c94c10a8a0d245c693470a621ebc4584d9985c63d326c7d47520053006a6b8fb697f71504b20934692af05d44ad49539b1e129c6cc42d98bfa180c4a98b9d0b3a5aec4ab8c0117f61c345a082d9161a53040bb8bf309ea2f6a4abc5fd0c06254cb5d87490b3605cc4ab4c0189de05dc6004957973a256c0318d8f07ea5afc6c9495392a65af43a287410e92180c2ce85fd0b2e5aecb16817302ee255c23696ce92a75af43a287410e92180c2ce85972d7658b40b9895302ee255a4a9c4f509de25344a994c10e1a242416c89189ae307346b856d19afa0f8c6bf56cf891e3ea2b5ec7450e821d24301859d0b2e5aecb1680631b1958b68d996bd14ee58b457c56cd8a3a143c25c56cb8a1612e2b64c54b26515b1e28a85689c4b38941d24c5d8a823172b62c53909715b0e81396c18e1a41c2b5fc177091d46ce1a991b2ad7b0d44b408398a1b343642b656bb8c0a28bab5cd4dd10cd5ade29b91530ad15ad629a901cad670c4c3c6952aa39b4e6c32387652399563eac7838cad63094417992a6ad5f171c1ea4833868a0b9441956ad86da4cba459c34511655aae1a68152941f283c1ff83f31e9d5aa618a9458a80b0bf4a02489d808622722dbc01d0b6d5a6e1a4969aab470bf4ad151038e7e440aa56c3092959235601388d4ab93096cae4513580b244d2b53c33b014e18bc19482268643075c190529d86da4a729aac34b26a902ee02280baad4b0ebc9158014ad2b0d24b4a55c18296570255fc36106ba0d6c55f553b8a7654eab51c28f2d434774146569f869e0552b4ec131235d51be08686d728de5302b4dc34f14dd2fb65f68b952d3313ac5c64bed89de13d45f654c1861a5302b4bc00f001202aab4ad1f502a949f6081927cad2736040e78f16acd7166cb3556919afa3c4c0e98f3ca90f02d4a4343db80b20f6ab47c00f0012028a76cced90ab52b762ea857e95b32b642758adc96e72db42758b72ad1b270c27589bca137114484d568ba13a137a519c2050c59283e7a983e71ec128365198a0d09d6283a519c4f509de28cab44c3491efd5a1e6c18d7d07ca35fab42c51d0a1e12f2b20d6411169317662e855aad0715049a3472f9e82360478b8f750e5e3dcab40c32d06460a3ab3fc041114959f62a083611efd51fe1aa822328fe089ab3dd3311ac232e4b3ccc1f2cef075c64c5675a9d62582b39c33504a25102b38d08703e159be0068253020e553298dc0a503224c6c365522b893648aab36c49b0279439612a90e4a7f705249fd48918a5e2242b35c031077959a61a48154ac9718bc053527d893e49f2b1bc1312a112dfe237846916fa13dc5bf48cfac9658dc4675667910e0edc75e85a50525599691d86a0acc736040e98f16acc317d40e4565f8b3216741475659acb224b2b2ec59b07792dc637686f316e12ff65ad808d124d27061b78371210d26e64e084f109ee26e24e0c9bb09d627025f7cbfd09e213dc5f74bfd97fa13ac5fb4a538aee294ab2dc3492765) (ReplayFast.packedGroup 6 0x59040eb8c1eadb333045f58455195a5b64b6e8cbd2bcf1d94af356d997d6115465696d92dc232b413f93b72dbe5b8e2168c46adbf2fac22a83c118765b7ab70cbeb08aa32b4b6c86a0adbf10445bd56d98b3a1d94b6c8647197a5b76215867d17515b662ce8c3b0eca1d8c33c96dd085610b465e827f276e5b62b6ecba916f617cc2bf5641ac8232b2b6dc5f10afd59065f5964119695b5e5f58cb4ac835904215842d2dad5b6634a8c58adaf09fcb6acc47276e32f2b20c27f17d611545104bebac822fac1e08c3b04fe105c50b5641995a2fac13f87632a025904b5fc5a725aa0a04a8c86e2ac83147c28884b917d60f0420b8c3b198a129c5c64e71899239c4977552583aa32a29d6c04323b14ace3b187610ba60adc38f51e18ec20e5c2b3879693ef0b2c0e989f699ef00cc9594beba3c21674a928cf7275a2faab16c5c905952fae28f8511097214641e086e709be32b45f58cc499ef16743b2876319ed54962ce87650ec658b4664406f83a601ba9d6c27f0ec64b54a8c86daa3c34eb413f859d218630ec19e83330ec2478430c8159048a5494a7c87511999549650c8a130cae277a9d6c27f0b3a430c66052e79716195c5c251e18d3633325f5c4a70e5a13245f54cf78bee15fa61dc3df187633dc4439640a187170c9734cf798760f7c67b92c12c81115613f85230a2211549db845299ef33dc861827f00660434ac94cefad7e309c2018cee99ef430c1ef827f275a18648f08cf72572549267bd0c304fe0f7c9d6861923c24edc61d85230a22114c34d8cf6a3c309fc291851123c249bc22a869708b54eb661d827f275a0e14b2053ad8a22147c9d651e1867a0cac8f050c3a18630ec61783f119e1430e61d840707de309a615d0c318560fcc6775525aa4a5afe1f48cb4aa4b30ec65854b78d2e185261dcc3b080e49064458cb899db2b7464c4c3b987630941ef888b185e1004615827f24de16a419e832b19da462e90d822698770fec44583fd185d222e2ce95a484ff09fc44583df2146462a445c88b196230ec60f827f03c2078c0e585d515ba168c2d38cb92482468465e5241803e461e6548cc50e7217b48c38878a3431d943b086790cf619b46604c3b995a222c61d827ea317222c6585175803e490261dc5a9187534562d18cbc987732c456ec7650ec62b72589c66d0d2630ea445cc1f04fe078c65c827f03961d943b185b307e62c4c2d490d51a2a222c39e914d0bda19e468c8765197a1f0465a4d198cfe3302445c27f16264dfc2e981b9036a1d943b185a921aa0fcc2d988772156204c2618cc9198201348c58c7f1116318268ac27f03c232a267fc7630ec2174c1638726962732b40e5889c92ab1d8c3b085d30e3909fe64c827f183d20de3b187612a4918d62008c2a84ff346413f867510ee20dc0e58b130c6a0fcc656895519fd18d668c883704fe19d443b880305a22c4c0e5863519ff21b4662483784fe19d443b880305a21ff48398d190b6a2c4c0e5883719fe18d4685d37f1a2a342a41bc83719ff33fc656916b198933fe3b182810b4e1b8cb1384a50e9a33ac5b8c58707fe45d241bc45f106e18d467f48378c6a16d441b8b71081232c241bcced090633cc1ef883696e316a419e832b0a22147c960921b097a089c5b84d158b0a3312685ccb5080a52dc2f4427f9a32101c13f4cff8b0616146858cff19da33ca4aac01f12a909fe0e58b131a3209fc60547e38fc60542605c5b5008232b400f858712aa3314b5f883692ab161c3b182810b4e1b8cb1384a50e520e8c8298eca84ff346458981e703961d942918763067e146428885a904fe20d4af98cc91816331414096270e9a333241ac27f26fe419c11685b5008206b43b18cb110da331414096270c6a1d0c68a85d68c6b16a43b182810dc612dc22e8c6c84ff4dfc43b90ab04fe33042e685cb19624604664427fa0ce08b48d08c610c6a32d433f827e8c6b21f416888770b6a010431a80d312aa20d46234955a15616a495d80751962475c4aa805118fd18d603480190036311c6368445214109fe43e82d110f222042d480410b6a1d94291833f0a32144413f911304125b5403480190036311c63690df197a160c30f83eb0c6a21cc65884292be632fc66486ab19895b5606980db188e437c03a8cbd0b060fac6588055019509fe13f91d918d95aee3dc82d1215621f436485ed09861ca43904d158b6a1d8c3b087b905a242ac43e86c90ce619e42f685e90e521bbc2c28d150502589a68ccb1303ce32e25b8c27f22252d563b2833d06661d842e692e9048619da58ec30922252c4e0f88c1f1952146419983390a3e1674ad296bb0bf217d42e285fb05965b5426f832b06661d8458983992dae2d545928b1d0dd634625aac76105be2d545b88d18adaf1d845908ba117261bcc68c4b138ec22bde3c881770f252bae57b8b1315d60b6c5a856d58b3a56941f88cb0a2ab455436455a58eca1d8cad24c3f8032006c61f56d38b8e07c2b67c01901b601a2b5fc87d05a247dab5ec7650ec231028fbc3ff23ed33de67b8ceb07ce30eab5dc59d19955906b208c2507e23382b20c3e307fa309ab16c5c50afd55d6398873d19b5538e66094d78cfe32d2a5bc67f19621734660537f8eca1d8c2d4857ea64f4b0423b92cea5e7121423e80a90d2637e2955c5a52d69464e3c683072add))))) (q (q (q (ReplayFast.packedGroup 6 0x30ee2a8852698670f8c1f78da298170d446b94bff8a860d9476c4beb85321c7a5e8c3ff2a152e661fa83e31b512e5e1288355269528ee179963694230d448c948a586c20e2244ac51d2a510ac634b8224855b0ac4156488b8c421894124440581aa0192034c03d01b21014034484f8b1217a23e3ca0f2d0d1b1639f859f1fc1178e25d9339097915767b681db1e81121e221859f076e12cc2578699239a157424345df8bbe28f45ff85e11731177e2ef8a3b0bba28422efc5df0bc62e5a241c02b074511562e8913c84ff00dc01290cf25b5009622a8cb504fe00942d4926f067a0cac24180250b521b143b1884f0e521b6c13f838505024b549bf8c3b081e10241d3888b0f8e337434c95e691170094207884f0e7a32e2427c02511162254204884e912b00942218c58909f2254427827f004a0e1436292d526fe49bc61d833d065622949678445044d2c4e38484de914b097c25286d71486077c0ea8c13184e306473885d3186d2256012888b081e32e2445c0250b5209fc937833d0656120e241918a909f09fc3628025070a0a04654481983be290a3e3c76118de33546698c2119a255d42e585d319ae326c33d845d03ae2252362c27f004a49bc36285a919ee144428f84bd259e111422187c68d8b009413f926f067a0cac36292cf088a110c11346c584fe00941c2832b06724a9a2ebd5251931164665884c9199111562c886c50b2232c401285a915ba3264012937f0b9a346413f8385183e16a456e85d908aa2f4428c85110eca148c19f95f30bae0a042c8881908be16b461d8041111601a4168887d1a15175e60f8591004a4dfc2eb85d51961175e2c885d70d8b490465845d78b2232c4012937f0b5230ec3b28523067e146428895f30b9a34646548c990082229466445918782117c012937f04fe0e142d487650ec6144428f85d70b92435436284192582213ca8082810b21213e13f802524de117c44392671876213c68c8a12909f206413f8d051a0e4edc9008c528d8b0f0422f8765004a1d8c2d485d721aa4dfc2e4881904fe49bc61d8c31185e346436286430832221a362c4191709175e60f8bd10086175c33c8819004a4dfc13f838518761d8465e8c99276e579c62384290032213c65c8d1908aa01a43dc86750d8a19ca427cc990cf21d842e18cc1240253e4666884f0ea220d62ab87908baf2064012937f04fe175c60f8cbd19724edc2e18c47252233022ebc835183e17641e0802526fe175c40c827f070a30ec3b0804308aa2c4c44a8bd100d20064b6a4bd1903209fc06d96d4912b1ee444a96ba9627206413f8ca119464edc9008c42906b307c64c827f004a0e142ec845500864dfc2e583c1103230ec4458cbd19924edc4528c471952036c9da88349117176401285a9187609fc00d888b276e3e1c63988a519ee3352445c0250b5230ec13f8019187e33dc4454a0988d22efa431c4e10e41206631788631031222e6298c4318aa59fc624486388be00949bf8863111617343504863804a4dfc61d85190ec2147c43185c50be617c426f8b8717062e2c3758cc890c709fc012845f26fe0e1461d84190d42173c22a8a0a903318bc22f802526fe218c9208a091626106440c4b138a32147c2e284df196233242648bd0941319f465c85c3198127de39a888890c718bc22f85d90d02218c40cc0250b5230ec13f85230a22147c44392c114261164a80881919ee46c2431c6810bb2117c012827f070a16a420c8add08aa28aa3e3c33d0656089a2c8ccf70979115619e833f066659eca8040259a1a1154445802508be106c8514455995a009422a8c3b183e34344458cb90d0245d483988791a29115665e8455004a09fc9db96e319591156686888b004a117c20d802508be115461d827f141234344458c1f197232f40eb85a319d900960128d0c8353334419983390b8a172467a89f7193900964458cb9196a2fac2c8802519c2339cb5e869319d500962c88cb5004a2fac65887650ec230cc2e68b12804b34342c88cb5004a160c13f87c7225206a468788630cf24784689486390c6328c2da8a2890c741c415b8d110b6228a20d4c7650ec2173433b866d045a19e40d496771876326402088628f8f164465a802518761d943b187c70b5a15fc2d385d92a02007c8d091868f8f1764a8080250b0630ec3e3907310f217a48a691a10ba2206a3e3c7650ec633042e6916b0afe169c6624591996a00942c185d9187619ec2d78d0d181632b460f8ca92a02007c3e385e920e621f41688a2910b61644662827f0b4e4b5463447c78b5e19ec2c18c3b10f217a42f287c703be326c56e85a70e6e3362605cc0b1a1944a613f87632d7d302e61d8c1f035232640eb8c0a9a2b1f1c64c4d0d97d632c20d4c27f0a32147c2ea907100b64b1415b81a898d32b74634402597d632c44458cb90eca1d8c3b080250b9a15fc33685a30d2634325aad0a316a9009601296791a2a2b72012ccad004a161c61d87650a460cfc28c8511198232f42d785a30bd657cc50ec7311991009661d827f10f241cc65e93b7188e009450e842918b3579c34c8ccc97d75b5c3b287612db22fac2e1866d0d1e33325f5d6d9195a5b7c215842d17d609fc89493b70d163162894ccad2dbe10ac65e4beb97d61154af38d0522521d9419e83330ec219b433985cf048544a613f91291932) (q (ReplayFast.packedGroup 6 0x1d8c3ae86c90a2206a42cd84b90c321a6c6628cb50de232b460f84a708062bca0d4c0250eca1d8c0d4475d804a1d943b1832b06720a3cb2f874b035356942bf85c9035207a430c41a98b8a1a6c67785f52d7606a461346fb8eca165c32346f1804a32a4644826519891b263a5957a8d1b00943468c8b1926099c633468d98ea09941358c6e87d7165c1f5466f804a3224623820b19790fae34a864887c317e48df434b804a32541318c768047008c37d96ce80d301a450a41f980860fc4919406980d20f84666834b1932307c1f5832103f207746648407231a21dc85591810cb3428c65843eb8e8e4aca1a5c32103f200943b081a30b6a074460f81ed07d61ca43a68747198a33243558407143217ac43c887710e619d41a590670cb233021f5c3970ace44021a5d0ab0eca2d543498cb10d1a1b242e585908643009464441f9804a07e2034c025142a01a40fcc589191101a660f8ccd07d60f8433788d5142a59dc4278c9900820a64012806903f221dc43e90ab05a20c849638c948643010401287610e8e287439084c30d924b1c64741f98b6a538c2f44069942a0fac1f088d5183e59dc4278c99004a1d8403488791d961bb40fc4069864228541f58c990b6a3904034887286430fac46a8a15183e59dc42787610de22e8a034cccd07d60f8433788d5142a307cb3b884f193200943b0806903f307b450c40698b6a00943ae86ed0bd621dc43e867505a2419c32c81f919fa324400e8183011e01a41a58320909f33341f083eb0cde330460f8a1511aa00945c18a15183e23541f58c9f109e00fc0a18c7a909f0094642801d0b5e19fc898884e9707010464485af035a19d443b94d7109d28763a38836942b0f8465c48d587c22e0a337ccb9196a100465c8025191232640e8876311aa28543378cb1143a455426191e30b21287665c88d5142a1d8c3b08299115a2872337c025191232640e885b50eca0cf43b183330ec24ba42e6824318c219bc0238679109e21dc398867519922fac0d64a1591aa32e40128c89193207440f68a1491ab32e40128c890b1232640e885b50e521d343a385eb198a332443c88771c8219d446a913718da050463f4b838c6a33ec2018c2e8c6b101c31a43eb87c20fac65c8b830ec61d9486a85810b9e43ac65a84010a32147c6308c2b18224b5c6588c7f09c247a2615c401004a32240e58c1f003a01a4168887d0bda463439492b319912e0e2e787650ec248121f5c3e107d6538c65c4a2989922e0a1f5c3e11856009465c8cb5191233045148cb107d6282c0ee8c1e87d70094644858903960fac0218c1e9453330465c85af196a30ac56e8c110396307c5148cad0b421a845ce4a29804a32242c4802b251210ac65e859f14523312608c05b204e146428f91d3182130ae8518c2b19f630bc1f68cf0a1d71d943b085cf16fb08fc33b43e1999a2df42e481e525361d4430c869b0a22148c3b187650afe166c22990a3196a32c41f08cbd195a10ac5bd4b7d999a1d9419e83330ec243ac94f91e116f94a7e2e392e90d1e090c3374b7d8b8e1d4429185110a3e4a7c8bd929b225e12e42298cb5197a32b4662842b07ea129c5be529f8ea21d849e781cb004a326465a8c891982307c65e85bb0806007433e929f18c201547fe937b23863324b5f872d198a1664ad256bfad7e2e6a9bdc0251912007402085190a3e138ca78829926f601aab5fc6012b495af60128c991912073c60f51e18d364782875cccd21d632c43a896bb0ec25af41878792a5cf4b9c56256bd8eca1d8ca7d56bb8c321a6c28f851909be164465a83e917054f3e3a893cea1d71d4428c851f21d50f8665683e1196943aea7890eb0ec61d8438ec5c50e3953c63b1876129e127ae4f489eb05be27cab49c35f069214bca3ad47502a9591e2398f7e8ee3089c11180750ee1566e1ba81fb04a2208ca42814d2d4e1b2c00a96472b355a1e1b99552acff0cd4193828ca4e700dc937927f24e559ee30c85c5013b0b6430a404980e2012204bc097013959e62d18724ac83316c23d4efb9df65022b1bc0f920054a161799284abff0ba41c655e786ee04a417992a2ab3f1bac9a3552d8e1a44a2a94c54d0ee922961a488a4aa4b0bbc42c550b8a824d22a2fc4731a030dac680540d9cba57fc7c753ed86e241329f4c54119454ed6a6781cf03ba3cea9bfc3971dda360c0ec8f42a6e70e5c0f9536b8f1a18243ac534b8a5e156a835d09520d54ce61b98776a5b7182435252c584163dba953cdbb039e3cd28c5c33d23154a46b498eeaa4eb009411043e59b4e0f946d7524186be54f21f2c3e51b85480604180e4a343517c433518b804a088a8c3c025067a0cac11147eb8fd6057a8bac35f2b7144a617f93729a1f0d44687486b8a5e0d2443550bd87e6368266ec30119b933ae1be8cea9db350344334d1986ba0e2a68ac2df0719344e1bf93749a231f9c818938c9a1f0c1c1cc4d0d85de302a685c02524e9341e1bb93e899eb0974acf4ced85ca0e32675c6670491339e0ce829299b30d4466c4cdd84a20de4a9642a9849e0b6c37782a899b30944177829099af18243534cd58616061c1494cd385c60e32651c4690ab5328636b93ec993b0d2480d4c9b8a96137a639c6e30eb531a62a584e098b33d8c774820b1bd931561b890bc9893152c2b44c438e7e02b261fc37926d5) (ReplayFast.packedGroup 6 0x2faca814b9982ee2f6a0f5c10703f60d4493f8221173207ac0c885a306e249dc9f686210b86512a607c4f112851f3623989b081bf037c3e6855a96ff11a45d6466f86ca2d120f5c10706e20d440fd82210322521481688231732540ca309029289a02fc13b927f0b46509c0268399181e1c94a1690710ba61d5c60a866f083207ac3c786430776283c25f8bdb273e2dfc7018b86982b5a1ca52466f8d3219ba607c10706e20d440fd8221205209dc93f85a307324fb4345883d13aa07aa5ccc35103f60dc4a13804d0b7a58f4572466f8ace1234a2d848e8b7b43dc02993ec809b07ec083835106e20134a3496a7068101360838371290a07ec1a88399005a482c337900d0326061c13a828b0682316c6088b991d421a3c1ef90af0e521d1409f8ca7195e331c6618c7d0b7a1aac150804c97330dc40fd866f201a0d4408382750682316c6088b99013e00b4a42920b0732303c2b3928d0d265852608c05500b6090a607c1fb0cde40341a88371020e09d41a08513173214942298193005a106408683bc97330dc40fd866f201a0d440838275068205340b9931a8cdf041c31780a710460dc40fd866f0ae619148508243181e071c0b98bea941f283c5cc8c331b3d303e337859727bd23569bf88d503b6553a46acd5903be3b92337c371020e18bc053902904f207ec1a8802d290a482c1cc868b0c42512c41e85cb0b8607ae3ab88d4820f0dc41a8839906721d8c19e8765004a01a414781eb231608842cf81070db6426c8c9874b0c8e112c20d410786a20ce4012828d06e20cf40f582210d960a3c8c5859f073201a43b287630ec21b5c25b81072416303c3c88567082315fc40985c3082107ae0bb817306a20ce4012828d051e1d9419e85230ec614443b08371073207ac0d480a90492090c86a90c90b4a1b5422986930f2107ae19c8351004a0a3c3b2876106e20e6460887912a22556c36a866f182a00943b2876303d606d42bf4c15aa022772608c37106a20e643c68c10982751841244c1186a20ce4012828d051e1d8c08686db2cbe167c9f595010cde2772607c025067a462c110868b24152fae007800901492e4e650888729812e0e128935096ab0434b5a4b1f84a20bcc1484b1386be4b84a434afb86be0d248054af78b3241ea57ac7150e1e15fa579c543290d0846045821127192b960fd8243207e59e411047898a9a1e241b9877894530d24a6388a48eeb0e9c58f43f98aa21dd2011c3f90045287600e81cf00824a540d64215842a086c1a04a198b8a1ad42bf4a158a9a19ca4f8c2a1053a3c824f6cec5053e3ac24f4c5870082075c8fb91091d95273e00f83f900824efa075c075005a03aa453d42b270521e638393d090c707ec992904c909301541eb48138c4217342bf468da10a1ea43714405807a0064202465988ae444c77546358c121d4a2f5c3390656009414686e28baf152c90a45918a96125c58945038d5a1cfc39144878b2e52da241c7510d361862026c04d099e21221f0c62300f2109a1e1c3d90af2109a1a5d09f00124a5a114c5510e0a1dd20d4c02d256d01a611481a900d21764a8041c1a4b60b340e042298452428c24183e1045206a42ec8069004a1d9429187630a32144428f85d7069632342d984870b22097c1e185d30afe160488a88772156204c60b43c38a3e148c01285190a223234243876309be2e4c3ab85a50dc612941e185028b2308a41a5851f0a46009428c8511191a121c03481a90bae120c1f085d906560ce42c886e709be2e4c57a96a10ead1646114834b0a3e148c01285190a22323424381a900d2175c1f087650ec632542e9857f0b024522243c025098613242658c9519fe31e21a5c069035208a42eb848307c200943b28763065614643b083390a3e162424385a523ba15fc14685ad0ba617ac26f88791c820d2c4f68afb15ea060c0dc802715ca1bcc63b434b8352162403482290bae0f843b187650906121c2d2857f23ba174c1a58591099245222c8ccd104c631c21a5c34b19b5121e03481a90b1208a42eb83e1090e164434685b3222a21dc43e90ab05a2475c31a813f190118d613285b71869121e0128339065601a414783e115f1120e1f08229035201a46668487064216242eb8483199e33840ed911510fa0b442db8c248907120c65445d78ec614643b0851f0e52229caba44838e7a076c97b8483113a32c2241c5890a32147c6138c351d66445412f887920e6120c25286510e7e137c5148c36890f428c11443e1835208a41f78658845306a42ec8069199a009419e833f06560ce42eb81ef10c618d44f489f107c2101c60b8c3507f630942d291dd090e486c1468c131862303c11482630416273a4f8c407184127a62038c1887c3009419c832b0d760a3c2ec81ef0bae0ccc2038c1704ca0fbc1f08c2723860b2460a829d13d1218e03481a90bae176401281ef142d213e3da82d72acd20de28c87610a3e20dc431475d8ec6144428f86dd0ca2169425d46f18e7e194415984ba8b2333cc1328cd087c330dc0128c1718420ccc19c8c19059607348da41a999721d8c66680690eba1b24288851f03520f842cd84b9198a1bc460f8cad094e0ff457943e18ec61d941f087450eba1b2428c851f2b4a15fc26f85c90de21644a7c89f08353333403487610352213c3008af691ab05dc3c8484f8a3e))) (q (ReplayFast.packedGroup 6 0x33ac3bf9185214a1c0c37e934f044d39c6304847908352236342888d26bd32de02a8ffc93975a04a8449bf809e0f8c8ae9159196d21ce11f80752901212e34b904a9087110c91d47ab8ab615042a189cb09ee26fa37bc64320c51bd61ae8f7e8b5b14b49f4458b868e59f227ecd8d03a63c8a13ac3850dae4b020d7c27526c61d2c3a885c50b921ca40d78f211e3e3c4427e8e88835f1d4499285c5035e4dd47a541afa6c609d43a587510e5206bc0278e8d1e9212ac3d541afa6c61d2c2e185ad0e520a7c02784c922ba211c425884d100a3be437b81af0d56195c7c544fd8956099c7384275a6c61d2c99285ad0e524bbc027937b04ea074c14f91b71b1109d69bd936325de1d2c3a893250bee17e42f885c30ae616b43948d7b1e8e329c7a481cf230213243558ee51086211c9b8945120e640bc426827522d61bd479e87670caa4b0443984a50b1613f47a28557042a0e4c3cb537ba5de1d4499285c51e9617149bac1d31b154bbe2e285c91e424d8c3a58751264a17dc2e485730e523c446b4804326ea3c7c97784a5094e4b04b485375808607643d58ee1094a129c76d803507794dc60199592a6c7171c2e493250ea24d8c6bf5041865a41029b1cf3f03a63c529aac37d20994ce63c19338a6a31e04a9453258bf217dc505531b828613928dbc4c9236e457298cc47327154bde13592e0a4ab1aac3969254a5c353340c152df8b8a1d1430852dd8b3e188c2bf5169809645a296dc03722a94b2e08692c798da1474aae52c582fa4d5295bc4c91ed51f4625580270fa14ace34a879aa53f0d14b3e4f378a960f72796c70528153b7e76f8f2d1e6e073c6de4f2d83ba07446ba4f058662146c3bd4f019e0a3cb478081cf1b394a66695820b1b913b8e9da94cf1dc6075c78652958a963212946c54327154a2629a84810ad1356e1aa8d5aa4ef062c8a3525b892e44fcb6084e0a47f49bc01984bea0731e3481c5233a39e4e345425205a39e2f1a8fbd0712d1547a635286210d4d478e0c8944ca3c30b0415d8340a3af097c86f51bf8b9e08fc8b951b587ce4eb2014c1d90051468602d90d88b6f164c00e85b704ca076496e4cf78b5233da3e8c0e90fa146562e192dea3271c0412c82cca25715a40a2912aa31b0b64ac1518b80f210e4742456f8eaa15bc3ad517d8a9a14d430b861309021e142b4515585024a1a8a4c3fd232944de10c821322fd44c607482a1023d15762ae8eea945303fc51451018aa24402030c77f00c20c04383865f0cc655e43aa511586ea0cd412c8c1686c74b146f742a7868a0a9a136c34504d90c7e1b1831e98db14e46364c338f1630ca31ac78b0c6917ae3b185ea842b009410a51038a82567a5e8c14929a90fde1fb8bd0a20304c4aea50eb804a4a6286cc02524ed312629a8c48a1931a24b14507d86a655ba51cc37d1471419e1b795249aab14d498c48798b3235520c2c26b030910fe3c0887887c310fc1f0502d8c7a500a153c2d7054d09b61ad826ca0570cb4b39485f868a217a152c345054940a601295049ac300946b05019861a582a7c2c3012b5d3b2e18494aa9d671dfc8be4ea18aa22bd43bc4d9584b21ae2509c46f08e6284a67fc473145533f61b9878326e933ee12b81231f3d33ce1be8340991332249d949cf8b2a273a678c5332d2933be1a4835f0a8621ac1c580d7203133862978cdb869259f2668c34901fe363a667c3491b1d33160a284ba998714c407f82e5145133062a1901a997b0d348e74cb98f9252a2658c35f296132be180958a89830c042604c9fa6c615a264ac7db20620c6c9654c938f024dd2648c35f191f151c4089174907b0bc441e4c8d8cee1a72640c54d1901322e2a69370991320a480a900f18f532163c593cc99031e149e64c7fa5c2057263ecf232c423d3263bc34918ed31ee641956326bd31e63ec93a698ef150c29783892d2a20a44188083202a209c0af855b015e117c072414f8116053a633cc671f0927c636388a493db31dc4f889ed1d6927c615189f11e2131de7a589f11d8931d671d8e5b054638a2638c653281931be3ec958098db11e4a084c679bea082c7794c639bce346c0e78de298c33bcc78f81cf1b11316e7728d7b039e3c42625ce9b1e8130de2a58535092e40743a184e2986b0b5c1c64c3389024b6a617c7811a250bfe17f860f0ead30ae23b8568984f044cab844c182621302612c5512bbd0aae13182ab20f930663a28612982336541c64b9986460b22523c18903d128e6333865a944f171c8e8496f92522596237846d128120f60d888588b7b11cc54641eba1b223aa083cc4b014d01360f596a7020e0dc4a4281fb06a20cdc365920b07320134148828d030e4bb462d8c112b36440c663913b104616f43c18a3913fe1bbc51645bd8b7a291a411c51b0a42137a2ded1030a3614840a485bd12ca1bcc26f896e8b7b194c28d85212236044c2748a2718c627e20f5c10706e252140fd8351284e07ac0418b990b7a40340c9802f2416194c41e90651046027c60c852f17d21504721855b06324682610c543136d30665f08c1588e62512411c17303f6041c41181eb06e240a42de923f201a00bc60a45bd86e20d441cc804d03d6087414981fb284e167c0838c17183216f40b690a4983301d410e82930b3e07ec310868b205658f4b214c1784921c941214c15a1d2) (q (ReplayFast.packedGroup 6 0x199ca69862d2ec22bd206ec34919b604acbb38b0b2e6e5204bb980af2ede2bacbab8ab30a1a14741c48459105e020c06e57738e325d0266dccdb2ee311bc5c44e978256190c2a9837b20d25dbc74b949b01423c42bb5d631028d526ea4d822499b72d94bb38d1319b613d45e64d138efe344abb3d7672ed55dbe09585531be64ed4270576d8b3a1842bb5c9650aae5daa66dc52f19b62e8abb5c48f0f363ddabb3d76712cb25942398b84aecf155c24797670f2e3ddabb4c6e30ea55d9e382948128164ba4bb2c16109c95d8e7bb8e5d01b2363248ec92309f62472bb0c6010d412c2e2978b0b2ebf2e34baec4f7173d5d6e01790e8aeb343444ae4b0b88de2c2ababcaeb06922acc1c4882b15f340c457c5755834a0a9a57ccb81197a2be2b0cc12b1be64a0c3ab849d2c32114aba9c3af082d578e092812f12b2438caf14b0b969a13ec27a8b0b253e2fda938c32324e154fe0a5953eaea31274b934447888e149a4ddc4fb09ea2ce45ff89ba964b269c5ff8b24a96746240a34adb976e2dbca598adaae9f1c14ba0570dae1a026400a574d9282119c498574b868a1bd29fbc30927ed5cfe9bc91732e7d33ce3b081fb19e55d260a18758ae8f1b8c3ab57458d363c62ba1c70f0ec2426412e949515e942662b985770aea097484c4b6b8a862daa70ace151b72035473c5741ae7a1392b9fc1ff044d5cf6a0592e9227136d66d88db50cf636ca12dc25b26c958e62a19639200d28262398a08ae7704ec09a8014ae73061c806511796ee445c577573786fe18ec3208af51d425cd6345940aae67197c316573184ba15ec0e348f39282195c479572fad3a428c260537585ea4dd2b96c7570eaa18243cb572b92be13dc4a752838a1a4a0ab94c62d0afd5c9e322863d0afd5c36b868014ae4b19dc34f57238e365c86389857eae3f4e14316571d88e611a45d454e780aa13929c0c75305061d6285ec02529cd0fde9c083f7217a3ee2b8dc5f70c0615fab8cc469175d3c461bd8f10ae2f12742715715870a4a1c25c43f38786149a1f2c3f307c910de21b94fca97b52f4575846f2e2736ec73d80d51c2d5c469cb902cae1f125cabc94f907665b12b86d0e323812dee237846916f55c2e2a085ad0ab611cc5d45709a1464ba48265707893a1ae2b82cbe52e074c4c599570182624a124acc12f12b12eae5d584f717495bfe213857d0af21c7ab7ec1fb04415bee2348b56adf311a45d556f7892e14e49284959824a005249ac93508ce2562b7ac0550029584e1b79612ade741940de8246a673460c3319338ade310dc2464b9188e611bc5c855cd83620bf4ae656efa0ca1a8a64ac2e5192a4f2aa39c477074e104a977c1bd286d31b6a398c6d258e5a3c97756eda05a15fa003d11f000d5bae1b0852f0f651bf637e9408add31acc8f756e78a82582ab72c4730a5e2662137c6bb01f209ba363c6c71a29213e1a2884eadc7174c39356e1a08e0972b6fc2df27f95b7657d93d4ac5306ccaf455b3862a182cb14875b228256cc0f956d989121a82aabd17f0d6a555ab6bc34d02a9328e579901510ca150c2968ca2ab9f1e0cae756d597d642cab67d3072aed5b061da84bea58b50e487442e785ce4b12894c12925521c1c89456bf8f0e4dba73ec3130f1a55ba4d7c543135d39ae237938a9c9739ac72581d51cf926662a1899915e554863c59520ad7711dca244e958ec63a52b50c355044d5886b1083bcad270ebc25f568b890246dab40c5f1288156be1a995aeacf30dec0a4864306aa07ec9e2927f284e461c0509065290a304ab3bc53708ee46daa33c1fb06f605243b08555269a28e433394670682413435a917f0e4559ce3058b3e99df33bcb49547788e64a7261fc1b1187e02bca3b50558c864152925d24b0681532680794c88f8b4d3c3e256298c164f7ab10c00d094553be23694eea9170c34a45560b86c2402c9a4404d860e0132aefc30d0ead57568328248a7a7094417893d29db33b649ed53c7942205e2678c305009914ce299836d19e24f1cb3455af8f1a2f72acfc3ab271d562e1d7938eaa4b1744a925583853249944f655758aa20c8c194877b272e3a82ab1c5a5076d553e2ff86a6aa4b0f744c9951180aa44e2a82c30d1942530436b85a90eaa54ac3ad91831726182c32f902d24dd53e638486ff0afd405e1a49016a9c70de4388865aa9af0d7cb4a5457893a515a127c24f05b61f6aa6ac4970aaa138aa67c719147153360958c24a20f441c22c41338aa604cc0b4530d83fe07f49864e71874e39c2a63caf51d420fe41be85cd0ce152de89c918500aa01f4a3080caa95728e43cd54a58cc608a2a40c37f20d151a6189936aa2430a8c890545b884215faa25d68f07ad50ae2a5913ea823425c00a83b50975500e0189024a7d313349ea53d180d2149a9e7c3d507ae15cc00483baa77f0eec6aa53ad8f0a0f5498e93aca76b174414b53b387720edc0049280a75b198ca94537f8aea109a9bdc1390e3220929bac25129a14d8e12882f326c14cd607c8083273130ae29b8c2aa64b1c6427252ef8846425a8dbc54d0f0215a28c2c553265145761a890d6a2b32b3c05a89b0a0df0a8c50e4fbb831618040f94f458da215fa788d46102d11f160fd832504ae088c3e2903e87e70fcc7e283e71fb10fce1ff83f31f753be62d68e89a0de32f2381c1fb266a) (ReplayFast.packedGroup 6 0x31546809047208a433486a4d0186e207eca8190f700225b824b1c97712c634044b845a3844e168c1104f019e02565478c5585a10a5612ae8ce952e4d4db6ae09726a65707ec06490b300160884113932b0b46191c310936ca96f147cae88340a8ff02d4a3f548b8a86156c43290152ae22b52a0ad71d282a26c47b8947f8cae26daa0ac0b51ca546be62785c928fa46ba09ac13521c647829f8d0870e8a1724b1184e4a70f02d44d9537b879e10629bac60b062a57aa93bc6410aea15cc93b9724a677101c1fd8da0962355e458852a788ce340293cc55302563c4206ec0dd16c92b062398b60932f2b044cb52498aa24dba8e7c643205a5b6c34f50f58d4a1a8c2f8934e9d9b14349f8413b827604d4b864d8f821a557a477c35b06ba23ba681c30b2ce52b6e20c84170d324b3c112803121dd244678c88d2921f243c230891091e717442e2841881bb03744a247c997d6089a3ccc8f3128d037606e85570f922b6c3cc4baf95ea0fe2137c76d04dd2eae24b84df00b244fa56dc539092e2eac0bc47998aae05e406e87c90f32125c1aa81490aa62b6c0fd93c506f6509c8328249048a51fc9a785d30baa137a56dc7c90f322b6c06e84970aae04340958df3230a4e846278baf0f2a340c6c7825105e649226c7c5d106aa1c7cad3857d04aa0a5425f867703224a5c20486a49a0737cc2e8855709122decbb783d917d65c4a5d7c4971be604ac8c285d124fa0d54a4097370e1e552402a90f521c652dc0c997330afd1e663e487990aae05e406e8539092e2eae0a485532e22125c086812b1be6423c8d8845523091e662ab8adb0f921e640bc80dd0aae5c741bd848d1a0652142a98149092e1294104879b025637cc83491851e220314bb785d1274206441d792d907be3bac7e092a724f11e662ab817915b6155c5d587992e3a50525d5c55729022b6c06e83550f36498405687152a9243a4b9f4adb8aae2b6c0bc4b118e0a1dfc3a9860916212b6e3e480dd021a0c344c8c12b028d1f262ab87c902f11f6e1b0835b13211f2606e87c90fb60dec0fd83550292509c9e29065048a59e4124947f269e17542e997648fb71f6c55fcbcd113313dc5f247db8f920d2406e93751a262afc1c58d1326ea2afc3ed8643113220ac818852f2cd2020c414900f26ea2afc3ed845f17d25a0c373812b270a4a0c22c4899869214bcb3e8be88fb70d241c5882b206252a45d647c9869214bc3e48be117d211ccb3e47c995b622641a480dd29021f6cb8e80af17561f248e74adb91320c6c06e48a588e62f8244cc899114a0d2456d8bcf15965b9c5e44adb975e11cc56d4baf89ee301256dc3490a5e59f427b8c0895730d6c1ae8ab6914b037444c936306922ae42ab80dd113214bc41590312cd2020c1aa879b24c202b438a973e913303749ba88a5157e0d241c580dd114a22642ab87972a2620ac818900301f219cc816830d0256522ca7c857f0eb22aee2e384e4914b0374a4095492bc21c14a05812b2e9e1394a4f85cd0196438c8b980752d412266297889915762294433903129525c745d48ac71a022eba452c349114a0e2c1b0835d15b613dc57048a58a5e20ac81894a911492aee06e936311320d246c78ab987160d6c1ae8ab909ee2aea6c7c899105640c4a548baa91330d2406e937511322afc78e80dd26ea226455f852f29622296b858bae913303741aa94812a9243a4af08705281642b4bb2974f079e17348719173044d1f6e1bd81fb02920d543b0948119e6521406280c328c2478cae9431b86f649f4186812b20d25184084814684df40b457a40dd928a2d949c380dd114a226458387db17ca0b946c787dd2062203c4158c35267622cc18d8ecd2a8e09bcaaf4ecd88d22c9c9bd97189b1f11a480180f92abe2eb23edcbe505ca363c818882b11660c6c3ed8bcc9b1f56045e648998aae05e44528b07113214bc5f28be90a823b3499d48998aae2c1c45280dd11324dec5f282e516660d6c68a93fd10562eb481896372abd22662a9865117ca363c38c905b0d7a1e6c34786931131363e5e6824f1665229606e8d8f114a4e1e67789b4914b2c1c234847308be22945d6938717c122965e69581175a2f843ec90310c12344c321900f10562fa4b418c35114a1b9c59982d502724e14b0c53878c86154c0a4849728920e9c29c9711270e55e26c7c55702f22c1c297929f1b1e53345f44d8f97d20d145e680ff1b1e0d6c1ae8b3322522b4a06ec0dd1289533e2a894ce933b26cc27d899c984b58e42ad4b11892e15443828c250efe2c441fc40dd8aae03740bc4ac1816a2b02a4dd0b31d2f0284b864cdb89c62c4626f812f241d0376bb880dc96172bac41240dd81ba125c2a9814900d2155c585812b2ede37cc8c294812a4e17443ca83d92b4e003c0048b1119b52c2e06e84970aa60524095976f1be6461438483d9001e00245858cdb8aae122405294fc962314e4b628527232210d4b894b0b8a725c44575c7092e1d0376bb880dc95672c44ac08bf881bb336c5a68cdb0ca25d9c2ab80dd2ebe2c2c2448e970c8604aca4097412ee65dbcaf0954909a20444559949b088a3892559c6430d361a4ca4d902d0132111457a80150b5658f40c5831681bb037466d84f509f62f2a06ec12b0a5e5d9c06e837b20d25dbcb84851d09ca1b9c5598bfb17452ace0fd97372ee6)))) (q (q (ReplayFast.packedGroup 6 0x53f49698e4b17d61fa40988c7d09ca18bc10e8217014e45fc0f447e980d20e4c1a98edb0fd243e42e49373141e1df410e90fb17351fa62bd81f103d217140c39641042613943f483409db707246854e4b80d219cc5c585510eda173c27288230ce2015c0ff91e1214d390e02690a31b2b5b4c6854d938e263652685c1f12eda07a263ec3530262051c016918921de004c0c38110971707c40f4859d243d2c6e8718770942f1bc425e43118aa2429c843962e809b03741a9804d2c120c42439d0632eb6088a188c04d01ba155c1888a1710e62c6c2fe860b0c120d4c1cc832f0d2e1a4424491b3044e473ca899594963714bc06e804d06a6285c0b680cd17ba0c44439860b23fa18241cc8359065e0cb467e8b8b2bee1d048d986a3044e56543298291027e342c2378c7d16352e2e0268a170eaa14bc06e804d06a6285c0b680cd17ba0c44439860b23fa17c4304839906b20cbc1968cfd29fa2e2ca89927d0d964d3c87a91b30ca64b540a3812f2e1a2dec685cd6d12ed2e2eabb864329fa3ddc78088ce90e7013406e8353142e0e641ac832f065a05b41888bdd19fa1d64afb8709044e03345c5905517d6072468590192bd221ca685c52f0eb257dc34f86530d4e117cad98d0a9ae302d45694d0b92ee390c4f38e4a971703742ab804d06a6285c18887590eb657dc8d985a70d4e1a7c1cc832f044e462c329845f06b20ccc1988cfd0912486c224918f07c9279e4db80b515a90f961f2852f1c862e2a4bbc9771c86279a439c8730d3e089c1118677005e15d40cf495380260034af0813290e718ecafb95790ea50c4602680dd06a62f7467e8557142e05b433989531ae2342c8fe88731e3217dc1888d929a170d4c0b680cd19fa19cc5ee90590c1e57ac816848d29fa07c45f590f892a703740268353142e05b40668cfd0ce60e64197832d17ba35c468591fd10e63b6c81689530c065c6ca7c95132e0e55dc4528d6d089653124a9c9531aad3b6e2ab8d93ae3a12346b64d7192ca155c247804d1eed35b6b318f409a17183c9ef8d0a9abb3dcc7a88e531e2e360402391489a171d6c63985a703e5285e18980dc93ab1d8cb93918692a71d64ae9875a8f5f3bac3d78d93039e3c9a3d7c1d91ae1111e22387af12a607346b684a71aed254e6b284a71ab91ebe0ec81d31dc2129c76d44478f5e111c0e78952888f3cac2538f24813b1c2404e4311aa8e40b4abc42fba55e137a0acc3f7142d013606e878d19fa0d4c0ac844703f601341b886b905f6342c188961b20c25544859904500aa01440cf84e513aa088a830c1fb06a64cb4831431185f60dc40fd83530622183c824937303e2009411f81b500a640b4828857f29f2570c1a04d0b85f601340fd83531a165b54831961d0441342e17d860f25e200949b942fb86e201340fd878d19fa0d4c87b8c550b9e0bec6859047208a19b460b8ae50eca088c0508099033e25640d9814716965c32685cc5521ee173c17d8371009a07ec3c68cfd06a65ae45f59047208a19b460b8765224e088c01790d91a164a3cae242fb86220bea223c4471843033435cc16d01b9111e06e878d19fa19cc830815906a63084816816d062632bc43991fd1e3217643a587452e36527c24e86b92b9214bc19a970d014253f4113845f081a18bcafd84e50a7a044c2ad88690f621a1c8ac8979136110de1108225067a10dc2234c2181ba1e3467e86730aae14bc246971d29fa0e5c041816d18425054b1c898301f251b4a45524faa265c6a610c5411841482e285851708b521ce67f8872a0c3056406e855702da0334307831103e6062c0f893df2b6a1e3467e83530ce6482c1e7908713821c3409892c305fe464c0a382570dc612dcb86848d20c1482e20b8419091a1114816844329f2089c272949f024a438a680c573249d0566b97815894271484a5b415981ba1e3403481592d420d4c1b88d01062605b402681fb19fa284c862920b00a65cc48288340a4174fb49888f18942703743c6806902b25a841a983711a0202bc189816d009a07ec50990c52e12482c1a090fd132a09743ab85770af61852905c5210a361384297811312f225d2680d72f18aa0c4c1b8804d03f633f4a81812f028e58c4680851b24b50bee17d874725ae52824b1c59d0c29222e1cb80dc90e714bc4b1899913c9056603480dd0f1a0c44b508371111605b4978815901420264862895903f6482cb84887309ca1d140f8415986a641240b6837103f60c4483180852dfa18f41a094f9218a013467e972f04ba2654823875702b24fb2978c371009a07ec188878d06a64bc45f590e9001a56d452387710c0a06c43178647014e15f412e90cca5e30dc40fd835320c602142d18647068215f431095cb04ba4bc4b70c125028d222e1b881fb062201a41a990f718aa06cc445914701420264b8696db92b22d2c0a3514783f65bf457291c10312570400a488b83f64a3c62a8371009a0c44034878d06a65ae4ae2860502b2222c8a355c5ab6a439c052834100262654ae256b986e207ec1a990630b46222e4458646ad4303740b6878d12ca14bc5698999136959ce2979639ad72156a5a5c14b169558de84390f909c9588e1e6841692ef26644bb8c7186d631c2b0cc6a523d219da638cc711c8531ce8a08c72abd70c4482c94590c1e07ccae9c5a729f134061b8835321ee) (q (ReplayFast.packedGroup 6 0x25d611f82ce8f8b190c3c84085814e02140c4c62f224d04ee12c81bd0f8903b609d818901da013406e855712ea277c23c869b072e0d4cba288d5189e47f456d950702620e14086814693bf05b40668393072e0d4c3c889df1417313c8fe89e582624c924efc5510ec2123478c840d29ea184c322859d133a277c22480a12a7e5c34af1805c93c71d8461d49df891a5bc421c82248277308409d499d8b2e5622223c3cd0b8a13920a8c50b22a504ee0c480ed009a03741cb813b0f0e25d44ce8b7f29fa020c04c80a112b2051c07c89df0d1e17fc2f9902d0afe111c27287130a5e2fa40a887d9201e5c12223cc4f079e102ca0c90970ca256542238bcc93bf3c646278418933b03744ba813b07260e5c0c480ed133903de19a80f721c52676659835329fa3d046b684371eda17fc2f9869528fa070c8c38e4322ba565a4bac0ed145d04ee06e8397031203b402694fd010604ec4ba80a1013205b44ac814701f2267423987cd159e2bcc297916d02a126767a08d6d086e313c7b684130b3653a24bad4fd2e3a3d046b684371eda2fac9dd47ad8aa21af209dc0dd29fa0e5c0c480ed009a33fc7a0816d0a5e04ec39a873d1eda1eb462793bb29d2104c1d48bea8f5b0f7c4ba8613215e0f342e28fe91faa39e43d68f3292eb16642cd8d5c92d31064209859b215d186e24e90dc8a3715dc30d419389f626ca0c4c06901da03741a98557072e0e4c0c4845f0912123c321869b0d2640b40b6851b2e8a235489d8193014202644ac8c4f23fa44dc2724193844e0cd48fe8131059a07040a3972325aa064c2d4963129325b120c4c0dd072e03b4026816d03125dc43f4c7e91e8106260c4888b88de282a0c4c52f031213ec09d47e99ada10dc7b685c90c2e167477581d91b01146e297849193ca26644ba443783be36020c4c9df133225a209dc9e3133225ca076c0dd29e603b209ac71b059d04ce24e871e81db03b406e8393111601341a98557026a04cc79286431f7656ac09d8b250e261c6c721857f044e40b404c868f028e4eac84b413381da04d429c849711160374026855703123eec3f484370d3607c49ef90870266111404c895909723f842724133826a155c06e804d111603b40c484370d364f7c0f8845f0c861fa47dd839306a6089c0fe8133210e125c0268f272652139429e8fe1236203e4297855b0622219c81896ab156110de06e888b0aae0134076813503121fa41c994fd013204cc4ac8147212e03e421b860d26f510debb884370a86267221bd4fd010659ca188c55b1332219c8188f2a8313125c1c98353031253f42479547010a53f43c88551062210dc0f88187081a21e426f4189814202644ac8147212e06241e78a468313392c994413581da03741c9888b009a0d4c2ab849118fa1e1c7dd851b0c1a4dcc0f893df004a06240dc81b72c8204d450c86990d26390c74a917f2e3e15fa50cd641004a549c02694fd226e14bc5c5877d14322abc5648ef915c12e2e40d96f894331df44cc89b28a37146c24494fc8a3704c40348fbb143206e4851932909ca146c389941d22fd28667dd9509059e07c40f48b8b05923f8434a888704262864b66862c98fb44043c8449181da125c06e888b009a155c2488c7d0f0e3eec30681f127be421c20c845f1e4e4ca427291850a1614f43738fe1097a03e4297855b10ca219c80790311e5626646ca4f2bad562622793d087092e477c02b84df0392142c2bd813f0dba12f263ecc7d07260d4c24694fd21ce125c3c887610aa20c440f881e90c0e061c10983412bae26ec994913f22f24d5c25f49bb892e04fc07884bf22f2137a248c5570912222c2488fbb01ba1fa41dd806901da125c1c9835329fa439c4dd8beb014a1a5400981fd2e720d0487e9081132a5b2c26f47e9801206249b9966103d1124606e888b009a155c24887e929f93c963c885510d7a1c64792813b16493c960c495ab1f6e45ca3d5c7ab10ce40c4b6b8b0681db03b406e816d08be01342978c2510ca4054b1d8af315a531f6004818918f93b6eb6b898a9c870cd40ff97210599364e24e8d929b2b4f545714c7da6e607a42fd81c8964b0b3c1668257036e5c32523d0871b2926ee5f581f1063215ec0e447e997d601a476d857b063217142e18e4286330e4c1a995b526e64f7c87380a50426004cb0b4217879e0172076c88b01da085c06e86432b5653f404c8959230e0e4c1a9814706324fdc30681111e4a4dca18cd7710fd1085e06e80ed111653f410b8c7d0d2a08749b94217a9fa03b444589bb042e0c624ddcbeb2c6e051c523928b2c090c6606e816d2c6a1e1c026811316f61eac4dd8865164a4054ab8899c842f1834b388f0081db03741c9888b009a0d4c2ab8217063253f4050809912b23c9c07683cf036e0172076cf27013202844ac81472e1a03b49b087909e4f02640508959028e3c9c1e7949f2c62104c4799151030e426c816913d24053c9e050970d2c6e07a40128f2584262d2a18cd71d042e222c06e804d29fa020c780816d0a5e30944328867202a40c40aa815106320d3407c8147022604c4843928b1312150c0ae4f01882610640188607077d085e06e8393111625943f482169c9715443c84e43ad0e1e423f4c04d29fa020c0508099026614bc4ac8c25028e219c07c94dc842f222c721896500d203741c9804d06a6) (ReplayFast.packedGroup 6 0xf96b0d96d519e2418210bc0ed0aae123410b86b92c3643a4ae342178aae1234399419381ee037407683532995062e32f857e81ef1ae406680f70326190c35c818b01da013406e8353298a5d8c22484452c260f9410b8497198a12ecb6292d52365085e72e976308be14bc10b8d730d0613a44d943e583864cdc2e4869e842f5d8c22f852f184a219c8188865202a531404183051db62bccb6b8aaa83271ae406686b9031603b407b804d01ba0d4c2ab94c52ec6020c05080990872112422f961312b2123c8fe82172e1a052c24f927d13c60fdc082955e831703b407b804d01ba064c0b680cd03150c4643c841683170d4c1878399065e57c41b9816d298a5d8c04180990896117c4ac91b3028e062c0c383f72a8e425c7f0949e832703741a980ed01ee01340b6830f019a0e641978331066657c4248864323f246ccb9c809912b20f9481687390d3e10e422494fb093a149c29e9771028e14bc07c8311158a064c27d84e887ef14bc3d543e5aee2194c1b983592ec61a4422283f713820f92248c0cd0aae123cbb140f796fe03741a980ed2c26013407b935d02da12448fe80cd0a5e15b472e868393ce1504638855b10ca403c9898ab68923033418784910d061834adb94c5043a07ca248c0cd0aae123424847398d460874a7e469985664e4a341c55716f612247bb413382661392248d71d1cf63fac7d4915913ce51fc4c18ac715a20db4296873518b907fe9c38ad0832b111c30940f7984203b407b81950ce61a44bb1419581ee03741a980ed2c2605b42ab837307320c3c182868314161a4432f94fd0d3256542ff8b7b0a5e4a4424840f781ba0d4c07696130e724cdc0b686530aae1f2407b83991e3235cc1ac852f2ec6117c4bb40f78aae037407683532c261f24026808501ee19bc1c8949d060a0d4cb09814309ca173433b934f03fe5254adf822681ef0374182855701da0d4cb0987c90e724cdc042855106e61de4331865f028a050c3878af5269e1a9c24480f709c2017420b849f296e0ec487140f78aae03741a980ed2c261f242a883730ef21c3c331934f0d4e122422f865f15ea1d8439c933702da021426883cf01ee4b34ade918f21fa14a41a082132662124207bc5a3044a065407b47c986a6584c339837307320c14341473986a6584c1878399065e0dcc339949d24ee0fdc2e787250f920722399c0ed2ec51a661b98ea08d0702141a98673091a15441b9877929fa56f4ba1466f915a172c8a5456d93665914274c99915a1105678b81d11ed90c660ff946a84cb0dbc74a424b9afe03546f641bb827e00e44ac41598ce64de4125413b84ca15b2076c0dd01da07ec1b8816d063206ec37b95510632037407681bb0dee0264050895906a607ec3218223230e155c026813b19e205b41b8823f0d261a3c86290b300aa0fdc0cf83850aee054420a84e905f23c64445815889d307ec878825d09c614841a043f7861e07c20ddc55701ba01340768319027605b40fd835303764fb402990b320c6168c3e2826f2d0d06ee2ab804d0f2203b42ab80dd009a0c6409d823f19e205b41b881fb06a615443b6961b0376418404c895909c61484a5b82f9059d06ee2ab80dd009a03b418c813b02da43143b685510ec208fc32980af03f60d4c824830f28121274271812f20a241b43b890bf0c5e2294089948f0a5e30944bc88690f621a0c4e3413b99e20dc40fd835321ee31542e789d507ee1bdc32180a10132088c274819f0aee19bc0dd813b2c820d02337d50320e2004412e90f110460d02274c1fb209206cc274906487ef0fdc3c8464192b2051a1fbcc5521ee0dc41a983f705f206ec9b0825904ae3a5c57243f786a60dc487b8c550c82173c0fd866f2e4e1274a819071025e0fda320c1fb2be21902337d0f718aa173c4ea8cf106e207ec1a990630446028404c89590c82540c838819f00220fdc29090988c8307ec82481b3281213a6ae0970c863303740768cf102da0dc40fd804d06a6155c042831905f204c474a8a1909d221cc9a787910e3258ac99544e981da0c6406e82f9026228640fd835319e2013487b8c55251e06ec27486930d1e1a2c111838508362dec1ec87e902b113a602685570f225c742ab848d01da037487b8353010a07ec1b883191d2a2b9494782f919e20134b6784e9043a49142ae8e03148513a618c910101ba03b4042835319e6095c67881fb21ee0dc474a8ae505f204c4111802f0222051a1fbc5510eda13a218cc0dd06a603b40428cf103f60dc40b6804d072e265418c80af10e61ce432086950d3214bcb6a90c504420854aeb90fd1716380c803855b10ca26d484a866f16d50c664ca80dd072e03b40428cf102da0dc40fd804d06a6155c87b8c550b9e1ce433c86930d1e1a2c4ef9063230e088c5f5802f2a063eec18c81cb2bae1ad45c5852f09863d047b68733200e156c43383f707be106c2f687e52a2d0fde1ec83bb07ee2be239cc995009a20d2399c7330e723fb24cac0dd01da0214678816d03f60d4c3c38cf3132a21ccb6a90c50b464c1412e499581ba14bc076808506a633cc3c38551072e33c40fd8371296e05b4026855721ee5ae4246971d0eda4b344f1853b227e044c09289951376380c4d98bff166128660de813490e707ec1a9887293bf277c332879093bf0dc40fd8353219a0d04336868b230d))) (q (ReplayFast.packedGroup 6 0x246a58bc4f7162d0e0e0b68382a1f313ac49d50f791e61c9a1c1c38316c943d60b0922aa1df1bac3798916a1cf148ca1f438382d60e0a86cc3551019056685f842102b108361a3820c83fb07f48e04acf88e62b3a1c1c38315a529269c68a48a0df13ec27b8b8e870725141c1906f10e6435e2788be4a17b20ac8188ab1a71a2a3a553cbf727962a9a525d38d15491b9629f938a87071b94525838310e6242485e8ab087071b9452589090dca292c1c18ab09497292c439894506ee14fc85e8abd21ab0d6c85350bd8a7e4352853c52f0692591a525d0a721ae23ec5258473217a4e2a86bc945214e435485ed0bd0a7e2f4a86ac473069214bc37a50bd861a4d8c09587052b062cca853d0a711f6292cb758ae2a14f0d241ae838b105220ac80790312a16341e554938d12c11b963728ad286ef0d54186814906ee09446839493292a4f82372c6e5160d426638095908dcb429c372895a901b0c3436b90192d621d6c3aa825510191b9685386e5061a4264439835d12c20d2485e900b2d0542f637386f31a0e2462853c6e510e6429c84c8be0a14f42f4186835d180e429ca5886d7178213bc9f78b9ca17b0d7485e90d529622f1a86ac52f061a429c36b8b9329221b9c5bf8bfaa17b190c85e84ef09d62e8c9658bf8a17b0c3485386d727de13bc5c450a789d60d2468c8829201e5a0c98a86e71a0e2cea372d06f12890e0e1c186e51a3220ac818938d14a142661868eb30efe5232837c52f200a2a3a833c7170e2241869ce8d76a0b3495c12250578a72504282ac35f1ab9405e0cd93010d3d3ce68b98573209d38c60eb8e309e170de438383011dc3048cad44d7788ae3a2c1d9945a9acb35dc6b28f0b03ae3b82784c00d001204f277ed57905fd36fe056940b0e8a1e6a6d1c357068135de6d181d103ba35da6d1cf39039e36fa6cbcda31b2e07640ed8dbc9b2f365c0ee8faa9b473bf478481df1ac533ce6d1933b19e5368e1fa84010806368a6d8cdb107de36a2803c03507753fa697291ad0dc5034600580d09fab0514aec8cc4838307041644fbd8b9615fa7dbc7212b4e17448c24f33883e1e92795c62721a93c9e05f939097330c945cc425784ae04149994a298a6228a2177c2ef04a2597c30994e90b8a419a792d38f00b2104a385c70b2c013b6e22b8459076a108c00a4155a4020552107c1f70d7a30f410742d3a34e0b4a60bc32d066a095460b4a47a992291a0cac1950c3135761a48d5c9d63172420b497f86f2577242cc37910b24a8c4bf865a95071e845414e978206042400a4e79862a415a725caf528ad390e0a18eb093770b7c4dd4e03832200526cad16d290d2abe2a4875f155e4f726b9c535097931f663e83d49adb48ec0b386a69abb560417191f4941743dcaa8961b20c11c0e505870299ff024ca8f93a6800f001c08e46eda80e196a363c6ed0d8d33ce7de83fd1b6131f642485cd2146091a638c41b0b8e104a068c00901a130fe7ae8df9085a3dda61dc59d052930963c0937698431c149a84c13811a14ca5eec77f24c12f562c992f6950b2a149c1893697a3080400a4b8ba74e298a429c3531ae50aa64a182a912251f8e3f1885296d70bc4a844b25a74e239a588c373187e55ba3bbd56126f11c0e0fd835306e61d84333878726aa3c143bb87032aae33ca57cc78317b92bde1008a3295cb0d540fd927517a12b8619a832705212b6e9d388e2956b14fc5ea49ab86c20d7c4d54aaf8926142246fc347068a237a09cc1392a590c0e181956e95571994aa54a71836207ba523d00f202a55c463d8113294128ce1ba90d69177024c45d49e78cca279a060c0bf0182005250cc4672539282e2a896be941354fc00a446188c211a449749e988d225124f1c9e3084d25fe2e7947c821f1b6408795588c6318c44bf49e78be61a9246ec08d11b9278e315834093bf5bec49049d5a35e4fc24e7c14b2be924d6504893493770d9480b4703a69a1c0a4b7c1cf139d23561cb88d48a7b453c29e4193832647f204ec09d0c3125964b2896e93675c74ba64995850a42f24c1c579267125e61ba95cc92ef042cb6049758f1a4152456c78b2a55222e3bf950486df0dbc8ae484b8b2e212a155c73d05551f6e1af87da90e701345e9483d8efe529241ac74115ed208e86791a08fd30dd441e405180a2465a042c0d301091a362d2868c8823188420842ab83b60aaa3f2c37b182508461a782108f930d54acd47ab86ba0d6c55a4739ae32251a399c77f0452529432f8b108def4e9c53846bd86ba54f235cc3af00711a0ea8986d50afd15b62128a328a7b4434409452d869a1b9227ed69b02a913a63a384e487ff0ffc4f444918aa21af438c8974889752dc4f14189814e0624b5343f7ae8a35b21f2c5c709bd0ad627e8f4c809b01344a24217928624ec489824f1209064e62791ff056a139207bc1dd1ded03b629692a681bb16fc837404d81ba013407680f7042e064c1f286f7089605b4852805507ed0f960c9821701ba03b407b804d010a1ae41f2924920fa0dc40fd835321ee315433292d72c2641c42728837233a548a10bc0dd01da03dc02682170326112c35c8cf107ee0154b0d90a520c10fde83e814306a6584c678837103f6139441b90c507ed112e83e837103f60d4c87b8c550b9e4b5c4ea8cf12c26540c83884e500220fde87e950d0681) (q (ReplayFast.packedGroup 6 0x1f927c9c7970e8a11e46ab907129753ac60ce927b0e4e1d5a754c8611a2a0c3408492a706f6051cb2695428f6f06341bd8149004a0a1c3db828b1f51345643086d702da0c6c5e7cbd309d625345ae8a73979e5bac54449dd90ce40c4432900f24024e344ee4a37acfe550a430c861061205b41bd8a37295a2aa45e98721156a2da4a44810d27ca4394a5f90f5031e34542978ea9040229ccaea89650ab53aa600a81b303e134560f192c2955349f493c4a3790c20dec51b8bd3156a2aa408686d90da214bc68a90f51d52080453995d50ab6117c75889649d53484c9d04a73a35e020c5394d158a5e043455a8bd306120dec004818d076a595cb26967f01065754539855b08be567c4b24a738a5e29ca554c861146e05b45b44a7390ce40c455491f4946f0c245534861946e05b4539886116d12e8628a8f1094e7345451b816d162e3aa49cf8ba1169a11bcb758a729d530dec834927d24f22c5c062845f075631c40e3893324fa49e40b685570f2a3aa47c9927d24f2042474f84ab12993aa6ae3802f2a35345651b8d1510c352240868861236212fc28a926f1e22050ca5f4d1582da2da451b816d0aae1e541bd825f0aa604ac834927d24f2031408489d11a2a4e7c5d08b4d2dd6461268ac3df075634547f78ed31d523f048de907f244534568d9841720e24b2a4e8c52f1fe221bc3da8867206227449c688d2946f28dc22f8d15021a2c5c7589102a3b7050c9b0510397a613c42778b9e9d630e9c9cc968f271d345651b816d2a8258fc5b4845f06f605242a9812b20d249f493c8109028e09cc13e928309ca138c9c282970a3e12741d594370b3e114a51bc16d0aae1e5451b8b1717a61c8468a814326ad34560b68a37162e0434a448bd3156a2c942ab879509e213bc5cf837b074e557428a8b151e2251840938bd0962b2c5415a90711d612c962978d150ab52c5ea4491a124f128de0b68a3716d12c5600481c7056928de0b6963f2a82155c3ca837b0aa604ac83480c3018a50b474b81470502138c24e86db0b323b8c499ca2509ee290a487c2dd121d1bde29f852f0ab6219c81886f7164a24ca37bc53f0a5e156c432886710de403c81887b5162a4c5451b93030ded2a9e1bd8553025641a493e8f110212593252fc86f0f6a219c8188865201e14bc5948aa7262a2c5458b95ff0b16297a553caa72bfe1bde37b8b5a9653219c8188865201e274cb9593152206245a58acb2929522c5268ac86f0f6a219c8188865201e48049c689d096d32f4c2ab8bef16d213c427583610a5e25443d98a9695b711a43d98a7a93a72b6c48f4437886e3db24e8c9d313a234544ed4ff1a3b6156a79ac7210aae26cc2468ff11e6a472c2648fd69f530d041009213028d3cd63908ff11e6a3ea414f9354a6c34d5c5e9535d9da613347f853579d8e13347ca533ba6763a5a530c91923164e2c530535589e22cc23f4c7070fd14cfe9379632a67706fc02e49af8a7e26ba999d33725e2439499953398ba61392978c37d0eda1c3c97853378cd61c54b43503d9ffe19b25b8d03d16e14ccea049686a6571db481591fca64b3cfc6bf81df1ec128ce1288a33004a0a3a989c5392d8a5b34229849927392ad62a08ab4a1eb43d4a3051df8daa477ca0480aca60b06d42fc81f096a31b3c1438b50a5ef143499f52f1a4ae510207bc0f71b194b2e6c696071f014b0e12382430b86495a95bc335064e4a72953c335064e55ca94ed65f28a54a3e91b8754a3bf1b54367873f23bd4a2ea818bd1066a55ca5a8c7b7286d279e23c89e7273a2d44b774bd197a2540a886c335221a495a93bc3510d1e4c5c123833504061724b2f857ea4eb0d3c2978152a4b74adc7ca4f458bf6181c2bf410faae6043c7a25249829254da915d0310a5e47d2554c86720622194807852f2706298498a8aa8a4070cd412a940904894806465931511b547fe3b08790a3fb597ca7b51f5ad3e23aa8efd4092815473e06280c306f605240f991cf03e10126b898048a3b7150451851cf846a0634b2151b3888e427c099c13309c10c0e1a88302954f2a9c4af4e1780b244da024cfd71cf6385c0248feaa35f08048e048858b1a187c4428632a343125cab6519d97c611cc4a347278aee15cc393519797f253ac59d518b968211cc48c4d958c1e07ca236cb5308da2dd2558c02117a523064ae84f712990086010817315a623040268543128a365455851898a5e517a837c60b0eb52fde4e388c328be27325d0d06f17ee13d45d05187816a25128c2ca9909ee2a928b6c075002945762fe87528d071dfc3415153a2b22502010c02115a60e0c5b289b506ba2e2e18680b986920e2c41490152002044ca728cce816f11cc4cc402195a623045b283690a8614bc1a48ccf071620a441590152062057c8009669016e02e40748021113243b25a4cb8b169106960d28a0091830e0c4da47cd8f9a2302687c25120311afe1a894c11942406435f926e8f071e0c1b98d0e907b57a48ef93a08d070c3441e91db0452197c3414bff8ada15fa233c46717fd454617981310e360b3c2ea84e48d7f0cb435f4bff82322ffa8a7c57b2afd452e2398b02a2773b1c7b584cf1f2944dea928e212815449e0b68b648eef17fca3241598aaa0dfc3b08149015a49840ac8776a21b063cb2a4b5188f2553a5a7cb4f09e213bc5a846ef8dde) (ReplayFast.packedGroup 6 0x1240b182770ec21184554870f0e2a065c1388835091109c6024876104fa1184554855702da058c3878715032e14bc06280c31d2e0c2416a827704e24e7c5a688a7230909c62ab81630e2a525c09b80a900720ec4978419786f6052413d8271032e50da230c049292e03140618e9704fa0c242ab816d02c609dca11907b08c2489434d938f267e534a230c55702da01240b18277284641ec13e80c501863a5c1848461091358cca6944618aae05b4024816317a609f4a92830924de1f1c20b84f1170d0c6e32796d884fb155c0b6804902c609dc553942304f244e409f827d063611843cd80ad28121b4435994ad15c246c4b42921301520202230caab292e33ac2818ae08637072c13c9139027e049c2ab816304ee2a9ca11837b029241eca56829315c2484c675879b015a388418d90eb04850c6e2ab831b077a25942478fe51f823f5c44e8dba8637105c20c92cf088a46ba13ec04904f244e409f816d154e155c0b1827728460dec84e954315c21ab4a04824684f3030c0628e972c9909de128812905e6547489c964d01863a5a0dfcb49125e52a45c041638aaa52ac930405da71a235a024c04904a20bccaf7816d00ba5344a378bce80bb0124179812902da2a9c4c881468093017418481cb0ade155c02494ad1552058c0df875b0eaa5aa4305931d17261224b3389b31fae3fbc7e08dbb008645220dfd4ad15520c240b6837b0292155c3cb95e92c52182c9d481f31d522aa45e980a906f6593457081470492484c3498081083253f4b4296670f8e13ac495416382da0174a568aa917a60c242b7837b0aae1e543908b691e6a0434a5f90e521ea2b840c795d480930174184856f0152155c0b1831b0daa1b3c36b8bd30a7609dc13c81f30c1e46e42fc857f0092182c244813f037d0126184966706f608b42ab964d028e17ac924967f2baa4abc4d9848d1c4a189c024427986121eda13bc6d70daa0dec0a4874b260a07cc0128b5082c70174184816d154e264402e83090ade2a9c0b685570f2a2f4c79a80a92c9a051c55594c5024e0f740b1860d09123e6c278892c82c70174184856f154e05b42ab879517a63cd4b268aab028e049c1ee80a9298a2ad429781630ab613c422f84192cb1058e0b685570f2a0174184856f01520dec0a481f327d607c4012828704ee06d48e79437298a1b44594405d82c615bc02e831b02da2f4ca37830d015209e43ad87550b6e18243fa86f713be233c5bd890e84f3058c2b7805d063651bc18680a902da0dec2ab879704fa040c084813f28c23c44758851728c6020474b82790d1e5a0213cc5570f2e2f4c1bd87570e4e0efc28c82790f8e118437b45198836105c34983d1288109f6186837b2c9a051c570954284f30dec1eb907107aa1734062824c837f26cc9ae41638ade0174a37831b0daa1b3c2ab853b061a02a41bd8149037e16dc0b18103021204fc144827928c23c4486685190afe0d042f882010eb2174499d41638daa1b3c832946f061a0dec0a4964d028e17ac093816323e209f4b3f824d2dc654540e341bf80ba1b3c36a856f06362ad45e9830d0a5e0dec0a4874b0fca040c084813f051209e414594611e22433428c857f0682080474b933b037e0f446ab89dd119e156a3f2c05d0daa155c2b7946f063614ec186837b029259340a385eb02c647c413e8a368def13ac37b427d86f605241438277033a433495f427396f6251202ec16d0aae1e542b787e50286051402e827317a61c845b49489097e09f478885150a1612f213ec5570012283a139c16d0152155c3ca85b706f641a45548273007209f424b83af2edd09f655480a90aae05b43ca85b706f641a4139803904fa12246b6427d955202a42ab816d0f2a16dc1bd906904e600e4062852f04fa218439c89df06c22b6c460486182da155c3ca8f7684fb155c3ca845f081e10244e884e522ee3b8a139c0c50aa60dec0a48d61032e080c964864f0d461a7c8d9848880bb1f940a281430ade05b41bd814904e60a0413e90cd10c22aa45b494890db21b4487a8f110afe14542858519198a0d041dd8201002a06fc1e8805c90c305b405485570f2a002c0048039084e16944308bd30e422da4507c3af09120f5c9ae8f9b08c311845c048618292154ca9d8fb7227d1f960b687e510c22aa45b4810d28e121860848293247e051c0958b688b6f19342db47e582da1f945548861132304345b448618ade1f94554816d0aae1e545e98f3506f621845b486d90da243d40ce90652cfe093483881472206106409385f3038d21862b787e5155205b42ab879517a63cd455a852f06f6117c2ad8b2514be1b6436890f5033a4194b3f82488fcb05b42b7810913222f4c55a87e516d20024ac591028fcb05b42ab87950a5e117c244855b164a297c1d78b148b6f155c4d9848d1fce571c0f5456f90c205b468a87e5295a0c6c5e9830d0e5205242ab8a0f2d5215bc3ad87550c161fd498e923712ca123c7f58fef1b763f5c2dc84eb24da16dc7698eeb02c243ac1234a0fa95a0c6c186837b0292155c3cb95e92c52182c9d4875703e65b8c01286b3141e3aa64ca82011d2d283e2ab879717a60dec0a481472c9a46c40b19213272246bc34991912976283cb4c47e590c251bc0b68d1506362f4c18685571d5213ac7588a2528c60a4c0818bed1d625cb47c9952b251e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c1064239841a097c0248ab105de08e4181d46f107a340a177c2ef04be083418680491562155c3cb82390dae51bc27793a10eaa5aa408986e7223a29e2177c25f0092083455882ef0d7e08e2177c25f00922ac4569817305de53ac470942514b90bbe47680b7154509f65d99349176d08e6261877d0e4d083612f804921ae2ac20dac6bd187a08320d9cd112801063e12f8049070625f20c6c4f113910126024827c82bf117c5ba846d1db256ec5ac4057978a13c45dd40498092097c29d84a5151e14bc1af85432a7a20a44159015206240040af90032cd201140748091010e43b2024c6f700ae01242ab93c70a76015c2a1818d021a1b5c9a589b327ca25920c6c0490aae21c429d805728de1b5c086818d0fd24f4c66c8b78831b155c024853b00ae51bc0c68bd310ca40549fa854314c10636186810d2dee2e4c3078179167e051c50884dd091a106202bc0490aae05e40c68519036a2f4c02b85430a7613c40c787d90471063e184810d202a06cc0c793f5168906d6024855702f22a3c0c6851900ae0c6c29d8309021a06d43ec8d0705de1fb445a970304710bbea369570836b063428c8057061214ec08681b305de25820c7c309031d06ce1b88351201e405484a8c7b036a22720c7c25106ea06c4ad1951d0592584400a8113040256740ad418d8092155c43886d900ae0c2429d810d0092155c0d9830323fe1e443cd8351031e2f4c2db925d057e0944ad1951d031916de29785430ab613c48c593f50fce40c49c6895c860701242ab88a483671b6402b85430a7601242ab852f0ab606cc2788bd302f2063c18141b3954211cc474418f831e06cc32643038092155c3c883030b6e238a36cc0490aae21c4432901500ae0c242a180490aae23049e988cf0db205e2467c5570f220c0c5bc48c190ca405402b83090a8614ec0868a6106ca580a452c30302f11b661a88b1083671d8408684970aa2063c847862f014e43720c7c309021a0d4499b889d036652fc1489685031e0954a04972883670df436c86d1281215fc12293170c5a06cc836489da21a1b445704861931e273498a89c28fcb1dfc9b747b7868e591c4a6446794da2964532846714d51df627594eb14b51c9e54d84eb15391c3e53484eb14d50c6e1ba831a8def05cc5b2453b8a7609f20c6c18d002914661a883050a3114ee29d8abf16ca0d7c5c5453b8a7605cc4a2430382e60c0c02b453b957e14ec54746b989d62a222dbc0d30f3d14ee13e853b142215be2a188a5271514ee6778b6489131f6c1c544378e1a5c0218dc1b114750bbe2a1938b08de4e2c5c484691b1e2eb213ec049136909ee27584f1179509e62ab8bd309e225420cbc08d011625ea02bc057060a09e2087d071038e172420c40578aae0124845819704f20dc4177827906e2043c2ab80492116065cab78a2f00ae043409f827d09123c64ba2868f086e091caa094e704f509f60cb8bd3009226e4275919684f70dc474b90510402265446a868f29c1015e845956f06e2051c02b812f24fa09eca3886d90da2419413e954317a2091c93b8203234241c4ba9831a84fb0dc4b0d80c92a9a0674100902b29be235213dc27d1e321a3c13d9555048d122683884e52a82548c2bb9454886f091419a92b72a6a1a821ccceeb0efa0d8c4ed433fa0e24ce40e340579e125534196825300ad09f613e81c7066a199413d410f8aae01248458279021e0dd42ab819705df1e441cc410f84f2155c024908b2ade043c086813f03524a1419f833d146620d4a808a2e821f0944a8e837500922c7c92e81472a72553493796410262586c86682ef0da25bcc08742efac7e0f74177841717d90bbe34d84130c2d06a6128951d057e3a5a0cbc049032e09e4244810d145e04fc084810305de155c845837d073214ec2a89337086e41c478c861924f647f4a7b840d11460f3c815944d0b2e1ebc5e8876d00fa26cc0d4928308b510de13c8049032e1224086813f06fa155c84583990a764cdc2a88a2f086e4cac272453b8aae2f4c4d784eb09e2254454b931917e110de21b943111a912260a3827905de155c024908b06fa28bc244966f00ae4cdc097853b038e559478c40579e1204f4aa6963d00ae469a244c2ef032e09e451785570092422c1be839909123c6446a843720e250c229dc37d26660e6228cc7872add0bbe2ab804904a254748458761057e3a5c28c953924ba2c7c3cf82ef0da20324a04837d0ec25904977824685df0bbc9b182512a3a1d8415f8e9724ba49bc58f963f07ba105c21b8a0c8a3334340bc44378aae10da02ec05d13b510de2478965086e3d02244d5650c2653a42bd920328f109f6aa6827d05211186b2f8616857f053457b427dac7e00240e3427ba88209242b9963f2c36339a13cc557009205e20cbc0490aae302c0bc404982d6065c186804904f209dc894830d06f644e4093813f05262b84a8182bf0492090c33481e323061d5a13bc6cf23bd08e6525895c832f012413e942904fa0c242ab816d0092058c13b837b0186031474b81972912518411c827b162e125c05486b92edd09ee16a85552846549413894f5244a4494b49427197a65d4c27884ef0a5e2d3c49688a714e908e6140923e832f09f4184855702da01240b1942f06f605240cb879b2a1e08e46b0951b1265065e06280c31d2e09f4184855702da) (ReplayFast.packedGroup 6 0x4840788211219a0d0428e8201212e484c1da84bf10f2556cb0a845286a305ac0438bd30a7e001c024855724c2502c29581b904bb1dfc3458c6d01fd06e6a05926106ae0dfc3b081490f363ce4972858b0b6e44e41a895e12a92097488792a906020b3caed81b908423bf22dbc1292af9162e1a090e7249a576a295c08728160124296816b0a5e001c29c85550aae058c51c95870ab6219c818922b0106054c07c93e5097e5a14247910689ef049c9c744cf827e042c0828f10892333b42954351ae7a123c18ecf5f1eea133c75d42338092237c4778f7e842314e4293842320ad021e0b6800704222f4c2a9812b227e021c5f48233063a11a4b7d96eb14f50c7629786e70a822fec9c58a6e810f05b4003816b04220c7429c81490092155c5e985530256125c89f8795010e03eca9795271faa0ccc7db90bf2a8e5b148c88435297903ee07d84970aa604ac270976f00aa032c1a89547084601d484995da810f001c0b5821117a603ec1c18553025644fc373831d17d215042ab808706a254bca9383591f6e1da4aa388b7123a213c489435181f6125c2a9812b09c214e4bb7805501960e9c23c944481f7125c2a9812b09c20dec834976f00aa030c07d431d97a614e40a485530256125c270913f16161d94210918e84f74e746364211842209ec18e849108d229ea18ec27b04220c741a884692dd605b45ab435184f605ac10889e902d624c218ec27b02d6084439c427b82da09ec108853f02d60c74297816b009229541a688eb2cfa0d4218ec52f009223b45438a571d12156a13dc16d0a7e4e2c297821102d6156c433903113a64e9c2c5893884232a3c0b6823304225bac5b2421184f608cc27b846f16f214bc0b580070f660c74108862f18da2e8a27bc6e5046512460b588e488db250c419892086a301245328ef9149909ee29f816d046609ec1a88b610a5e5bac1b085bd2d110d4698c8a6f068f11cc670427b82d646749c58a90846705ac4a242318216051a0d3c5d123a104e68a5890481ff13c4277892c81f7425caae409189de2e6a043c6730f2e1e647c7400782720d1c13d813901fe05ac2368351000e2a241c1852f200a229c1728ad6800f520405784c30706055c29788e7129623d4172835d0d7a07dcb4a8ccf1052024404380fb101208cc118865328161eb4373891510be069c003446d84f603fc024835108da52021a8c27b027205ac5e98a8921f214bc8028aca84f704e41a3813901fe05ac024827b29020d4449d8a890a5e229c58082e5179509ee5e9853f04f604e407f816b22524d3424884f714b6435454a44f78a5e1ecc98c835b166d12469a6852f11ce24544a4835b0f6d04e607f8049027205b4a40849109ee16dc2368b628b6f05b4a40804906a22d8a248c13901fe5204024834909220e0c2369581206220ac27b8d1915a114ae47c851986ba1af445988e8892304e4095816b01fe520402483510a3216dc8c29581206220ac61a83490a56229c64a82d509222cc22dbc52b009216dca678a510f660d6c57345b7815e01248a588910092294228cc12b0a325604818882b186a0e3416a82e50922245a1a8c16d06ae0d4229dc34510ce21bc81887b5071a34641728a4888db04ac0b6837f0e0a344c796974f06ae37cc9648fe914260bfc954435186fe44a490487052592284c6f9413989d62f4a07fc13901fe0d1e0b68b5c827303fc53980ff02d624ea07fd12702720e0c07f834706c2333a1a3c3832b0240c441583491a322b5209cc16b08da14ec1a48049068e0d44818882b09d62f4c2db8a9119a63254518813917cd16de2758bd319a65cac09c88da88db11b429dc36119a20d8429580490a321ecc528451980922412236c049068e40c4415835108cf30d459a435180922c221a3d58112164f2c52b431ba62a402461a4303a5ca33d2177cf092d2e42a40554239a4ae18b2107d1d3019e105a106c42728f506d60189342831f30544ad415f85c253fa024c52f02be097c0248ab1070613ac4de825f00922ac411c8ad3031e057c106853f0706043436b94c12d0a05ec4cd835d068e3dfc10781b508be18bc041842f1d1626a211cc17306a208340d9825f00922b4c0af820d070608e435f8bf68473097c0248ab109d6057c1c189bc83670dccae7418f831e057e297823903660bbc12f804915622b4c1b4820d061a14fc261830328de222c9d0811302ba405441488650d7a057c2ad430386d20c0c5b942ef85de06ce11c81b304be01245588ad306d20834186853f16ca0c0e35e8ccf105203e480a9602836708e412f820d00922ac4569830309d605cc1a88251203206cc4a643038472083412f804915622b4c27583030d7e05cc0d9894f29d62452181c25f00922ac411c8ad302e614fc0d9967514c108e612f804915a60da41068ab10a7e130c11c830319ba1c1c089815d09de4054414831b2b720c343878a63289e51ba18dc35115f10c0e11c825f00922b4c1068ab10a7e130c18d84ef09d6119c1818a9888cf0c342ab879708ce0d2423686d728de516453b446d8e4e582c54a44678e1e298c36b96a928dd0c6e128825f041a0124558835120321ae211cc25f0092083455882390636222c35c431b8472097c0248ad306d20834558853f09860bbc27786b9021a1b5ca37831b06924e840898c7e8637119c9f28a6285df)) (q (ReplayFast.packedGroup 6 0x4e22003cbcd1132099c139812b2d661e3402483130c1231cc2cf936b0dce098c00382af136a150c353845f27150abe46189092b0213ac3ec893d201e33f49ea896084e703142b7827184c62512133c26709ea5d72133c00709ea13ac095831304c6099c5e98cfd174624bc4d2827118de4054807957115e64f549af81130dce194c27290a320722b12138c04915e1099e27a84eb125209c467e827304ce2e12139c9a71342150498c427197224a344cf42678a864c62131c17302550976029810e84af167c36e4233a0e24cc2103c4eb09e22fc2095cb65069204ac0578cc1018907ae09182568257001c2ab812b02f106fe1728b0882572d940958a8e83330534108409189e202420aad015201e4fa4ab8412b818a0d242979241105621ac818845f02a903ee1b089b681e30d7466840c5800e26d2043c0832dad0186088814b23d50176180962b06ea3b8400a400782da0314043837f0aaa1d840b580070292012402e94810256440424b84e112a6535402a90fd019601ec6d1405d818a03c4043816b000e01245e9835700ba26cc0cc95e100c203ea0ccc0f102d6017422f80a9031f53f44a2405d81e205ac0438bd30a5e01241ab852d0a7e03141c18007031e0174af080610ab606fc4339031246501860308bdc80bb05ac0438bd3031e03c4297853f015203141c1837f0aaa001c89c81290286506c2ad8867206206640df94fd298a13c41fb869b03e201720dfc53f0a5e156c43787b510ce40c449b89d30a32237427e41998efe1244930418f80920d5c078816b01520314043837f0ec205242ab848d0c9a3dbc7bb8def03d653f405795e1031e06643b683031eea04a40dcc4cd1d7506666df90fa831f02344488a8081f7251427896f8818b03ec00380c50186425c0b5964d05aa25145b290bd0719056612e9587281503ee078804906ae021c1bf85550ec205ac003948122722f4c094813f01f628e49a6961f28463f8410084bf24260ebc139853f0a5e156c433903109de06fa07dc16b010e155ca408bd30a7e44e470b813f025203c4297804906ae02a41bf8761000e052424689b30ab6219c43787b509de03ec0ac83af075a10649098dbf0402502404083410d625a1207dd031009203ec5a48c3514c10566a4084f7227103ee481938d149d03c60b6800702d6021c024855701e2533407d948081e305ac043837f0aaa001c024818f01e2117c237815903322e241d38c6d0c7e06e420d8fe129ea4c4a0dcd73524c10566024800702d6021c078818f0aae0abc2de8ac1159e156480240f180920d5c0c7816b010e2f4c29f837f0aaa1d840038149046605640cc81b901e244e4af09549221e17bc38b8711273a081c35c9499028a5b141088879218e014c9eb86be840f021c003816b2a92443c83383830092444c1d994072986197c10280ad01961a6c02993d72662098a078c049000e05ac0438357046605640dc81990706063c5e9853f0a720dfc2aa8761029204a4078941b2ac2508c8738341282e081c0a194f5001606846ab81ef04c714bc500853b0ab506e60cc853906fe15543b0814924c2502c34986630cbe1a2c347826322725784aa4910f25923b6c6bb84571d1619641a080530d62444cb42841503da05141cc41999d661dfc36985fd076618fc2d59261231a12fc18a819882b308cc0b5808717a6001c024855703725494133879b02b23dac09484cb1d8d099e0b585570092001c04381b907060d5c1bf876102921c1c133827122725784aa4910f21fa439c1a0940f2bb509c61d3813f06224f92133c557091e3ddc7af873f0e8e132c7b98f411d76099c09f8e92846701241ab808706fe15543b0816b000e155c1199525055e1f94a4b858b2272030c06290970b6e21e415986c50d72443cb2682d504e10abe119952506ae0dfc2aa8761029214ac89c80c3018a425c2db825d0f360acc7f09093015a508c96486b9055e08c4887425dab0e310a119c5390aaa502c0b1958712ee08cc25f84bd07661264a044233820a04fc788418f810e0dfc3b0816b000e052402483570466117c0c7825d06a21b6489c95e12a92018435e46d9800e021c1bf85550ec2052409481270242506c10884990286124439194f503e21afe78c8a2e8d7b17bc887906686a30124003816b010e08cc0c7825d08be0d5c29c837f0aaa1d843f294970b1644e406180c5212e16dc15986c5112a1bc212ec45f0aae25941d3841b1b7e21e48649448831f08cc0b5808717a6001c930940b04ba063a131c539029204a4093812104223b6cad0924a831f05ac0c742338a5e2f4c29f835104c608ca35cd499211d01861bf87610292018487f933c89233acc3bf918c84670e0c043816b0ab621bc3da892104661c1c24845efaac243f46b54263810e0d44a92804906ae14bc5e9853f000e14e41bf85550ec2098c3f294970b1644e406180c5212e156c433903109fa020c2db86f105661b14a4c45b78a7212f425f849b076a3c422c5c1490252049c078942306823f8410090972d82484a131c04906ae14b40b5852f0a7e021c1bf85550ec2001c2ab852b2272030c06290970ab6219c437903124561ed4041815304c6123c1d393e52aba526443c945c84c701240b58909010e44e406280070186425c2aa85ef22260ed47758f1104c6095c492956714c114ae29c8149024e) (q (ReplayFast.packedGroup 6 0x2dbc54d804d12ea2fba06fc93b010f001c2758872804300844d880ed01be021a076c0910042273206fd18915a502de1a28d18810f230c010c543010e01241aa8ad304e20da401080b715e6328c3f688b509d613bc07694eb265e037c0938c0520323284128877481bf01241aa8091165609f46878bbe816f256c010c08715a65b94569825f004209c405b810d0172195c88d811301be0c140a340df80920d5404885570f2e203460740b7a1f209c2043cad30a5e251457980df016a4af4a1287e7016e266423781390ebe150c0038873098a1e9c20e8b0d08be40c45ce808720bd04e6a12800710e6049e2758bc881bf037c076c09117c5037eb728944817302444a340b7816e2b4c65180b9284a2f0205ccca301225b945e140b7836624f42a18091016e23f447b88f127b6055443240b7812225844ad80ed126d024606f80b70122049c02483550172013415494670705049e05b8b0681e35cec27140df81221d842ab80f106fa037c024948506aa07ec05c804d01fe0aa40a48555284e04e41868277290651847888127027e335494541398f36058c0569423115503fe1aa82f3057e06a4128925d2a3a380a06fc0b7161a0d440038279016e14bc439853f01e203fc09c855b10de1ed443487b110ce40c411680910aae24248539669071a0d6c0448ae908d220548948653015e08fc3cd8b0f0d0a53bc06f8f230bb6227a090c90929522bfa07fc0b701222bb2078c351016e0e0c13c40b7855203fc00380f10efe3acca6c934d24c249949ba80b70dce024400380ff069a1dfc05c88730a7e04842978159231a0b5455c82e32d2a0e242ad80d710522ccc569831f145d05662758bcc824323ec48c975511b103c615480b717c203c407f91290a5e024405c800710e614fc2aa8c150ab6219c43790310f6a5604b558c3501f2246459d81210ab103c65f0852f01fe001c04880b9068a21cc29f804d06fe155c60a80f10dea156c47d886710de429c81887b506b65aac1c68abd01f20b54954870708d204a440a8f0b059e58f411882cd237e0c9458d40f182b211cc47d80f1129905661a286f515b104860ac85b712ee049c09094612e1913d646184f513090dce6b884f685530d4413cc0910f3d06ce026800681ff001c5f28091017201342788bd2816f2d94048c351000e02dc6788b0702da024429782a9000e0d4c43981b301fe219c13c9031197a13c45e24279800e21cc1a981b3181d03fe29f84f1126a156a048c25f0552001c1a988730a7e06cc048852f0f9a156c4339031139213b427d89bd018a2692048c0b7000e0d4c0d988730a7e097c1548be109de13c4275852f0122412418780ff181e11cc2ad886510ce405481893f51642031459c40ffab9606c477d4091800e0d4c0d988730a5e0aa45f0853f181e11cc2ad886510d240543d893f5016e001c04883530366097c1b980ff0ca619ac3b68279168611cc81b89fe84f30be4b158ee12936081e0fd835320c65a9cae840ff83f6282a048c00706a606cc439853f009a097c15480910a5e1f342ad8867206213bc27889b9018a268a048c007016e41f40a282d506a6584c1b981b310e6013404884f109d614bc07f87791d821b9c2e587232c1e449435991b1167103fe003887309d613c427781450a7e145407f84730ab6219480a93f51642557459c40ff8a161454003804d04f203fc1d38cc4812302dc83e82d510e60aa41b980910ef21b9cb078b4081231454048955d040d02de0b680b68ab332f459640b795a60d442ac89450a5e02dc4da455985522f8229dcad309eb02d44da42a98552001c189885285530aa4024830510a50aa60b682a90e06001a154c3510552001c43984f116090aa61a880cd0f0e001c02684f517a626bc29782a9298a5d8c041845f0ab6219c81896d685530aa446145398b920b3a295d5432ed51466377895e89fb0c04ad844f7a30e23ea173c451238107de0fb82e702fa234a27ac3532c25124623c8776891f27a45d6448da39607c2234c555015a25fc3cd435182e602e65b2835106be02e41af82d518ed0b8e1a4886f0f6a30d41c482e313fd0fde9b386691d410e663b684e286a305ac4da43118a8214bc83542298e0a336c114430385e61f220ccc19920ad0bde2fb962283530bcc0d442e7869e33fa13dc535225509ce2bb8e4a84e3097c55841fd813207f2131c993274108462c992e08257009c5ea40c5874e5aacb6b80f901060c449f2859f0d71001e5478007018a150c1a88270800f03141a7852f0092001c1818273025609ec1318c6d0c7e0c4407c81530fba203c3ef88070fb2403c80a8105021611e45f284f117a6125caa386bb1fc21b74a4f87632762415c10884230aa2417c041894515e62c1c5f48ad305ce5c1417b8a2e86234f94aae84990db909ee5f08303000e0e9c13180c50a5e09cc2a18049263230542ad8867206248ac93a808301f21ae484993e484e7001c181812b04e65acc36686d302e603142a18311130609ec4a2835196fe4e2a188c12b06260c0c139936b0dce001cb5986cd0f1a03142a18311271a4e2c3ec8469202a403c57993d515c6279c5e3431182560c4c181827326d61b9c0b980c50a5e001c4b0836d27aa3174458900f08be40c463c92752d3e4cd45424303971203142a18e6b04e10abe1b18eea800f001c547426788d2) (ReplayFast.packedGroup 6 0x141a18fc00716790c6e0038bb88627001c4e24311800e2a7a182c00713f50b8e0038a3c859b001c56f42bf800e300a0a7c34f029d0aa62b3841a84fb1d5c3c942798ca25c1a118c78520b503c638c80f083ef1c54a5c41c3a0ca06f692b824882e305c421f85f70c1e180c0de81c302ea07dc469843f0f02504c48941f7837a23ea0d2c8c911a223140fb88c682e308c40d2817116c906960d282310c0606f40bb8ac2834b09e4118843f0bee183c30181bd038606940bb80d3019a259c4cb9446834b09e4118843f0bee183c30181bd0386034c0668177016a069471d4279887e2cca133c08b011a275a118c0d30c0606f46008603037a18243c082311cba05bc8ac4231887e17dc3078603037a070c3c086092cee1ca4133823104f2001c2068d8d056a3dac8d581f91f2909e621f8781236e3ddc294846b06921eaca3a427789c209c67638f6b09962f4a133c08301a6180c0de878118025312118c603037a183c21f967714422ae4a5841bd8f0206f41034215a9622882103c37d25d506f637e93688367167490341af800e05d45ed41a9800e2f5a0c6c00717b105b63b6856d15e9058e7a487351f21056e0ad8fb51f5e1cd47fa415b8d761cb47da873b1f61056622292d2827335ec7a080db1bd104a606c8e4c81db3d0c79e83fb01d9049e00384a908562ec2076c0071e863cf4746885b095241da06fc5510731031651a86c113e902e6003893e815f001c5af4091862a41ba043c00717b5015e1ef806a809b43bc28c404986ba0e1ca0040218a8e2c4a003c021000e01241aa81fb06a2021c29f805702920deca138091278a59e4832904d0492014c061852f009a02bc0419669091e4e22057c1fb06aa2b948f18220809b037c003805700420124048967903f60d441bd852f009a02bc043853f19e2277c2ad8865201e4c5458c4091812202e41b08087069203b404880b9018a0d1c0038049004207ec1a8804d00ae0dec0578b40818b02e41a4809106c2021c06280eda0164c52062c007009200840fd8351009a015c1bd80af122502e60488007009200840fd8351009a015c1bd80af010e33c429780b916ea04e458c40b9800e0124010835119e22492048c0870a7e0d44048852f01720d24076835b018903b60038049004207ec1a8804d00ae0dec0578091168d03164b09647180d02e60038049004233c407640af86aa0ddc9fd812905e6579c4aa950880af001c1a88049004233c43cf4007960e0d4402b8021000e021c05780b9128a031418983531cfa05b4010907d06e214bc277853f03f601340488127138e2694239855b10ca219c807903110c25b5c041820720c606bc53f945c824f00841b8852f03f653ac0aa831120221f648c581bd2dae020c10340c580ae02bc05c8945000e013404384ef09d600840628159063633bc0938007171a2cecb46860908f20dd4180812924ce12448c9906482b32dcc7388b52818b03141a38be0818b14bc04384ef0a7e00845b98b5316ea11cc2ad886510ce403c0aa9031262a266cb558b1901f20c040f581292aba08c45d040b9815e015c2978007004202e41a98e7d02da031477c8bc128ee26a2062c021126e256c50c88c2817314bc4a28ef916b2123c94f40af818a0d34297808709de13ac29f8021000e07ec02b809117f22e8c4b083a71ce2301c239855b10ca219c437901520621ed4b6b96ab010603e49f2955d0d72546436986cd0a4218f4b8d80b906e20c4c1a9816d068202bc07a40b98122155c3cb84fd017103161a6852f010e14fc0488bc712c2099c902405782b6021c27884ef0a5e056455f8057173e03143ec815502da272202bc00702b2015c0434159810e13c40ac415b957e021c278815b02b2058c4ae80070c86021c27784f100422ddc5cf8cef074e11e4963818d02a2133a0b1c087000e015e0268c0f1df2015a0adc08709e22ddc0ac846d068e30120acc091181104e61b386f308e6317205cc09108ce2de2057c02120c60d4c0fd85a306ea0884b538215222a02bc83e80910aae27344b0920502b6081c3e281130e1502de1e984e4810f001c1a8887280432b4c05c813916ca034c003887300420e0c05b8831104e13bc04385ad0a820dac414900f0ed21dac4159031012205645d6852f2d12333cb6b84c508be03e404193952732107497386431d150566069815910e504e60b180210706021c09c8351000e21cc4198541068a582c4ad81a909de250c738892e835343e4439413986a214bc2a08139091e156a0b1c351124104e61a2836b1e39021e043802107060244003835110e614fc09c835d068a058c68c882b206213bc5d1852f2d12333cb6b845f2669058e1a2825f012234644159031156504e6010816d01db02445b3408780420e0c04883510a5e001c439853f010e03b4b8c974a81db02441a88960817305b4010408781220d4400388730a7e00841c1808702da02441a88bfd16b614bc13396d6810f05b4493402186a226d456980b9000e21cc043802115e6328c3f688b509de037ca7596ad000e03b45f281279ce22e22076cbc5165a56bc6778b5881bf02445f440b9804202e4003887309e253ac2ab895d123256bc0bc408795a6037c0108087194614bc4cc846f15e61f9c81880ed016a4af4373800710e613c45c68bf519de51a45b640ed81222edc5c78cef271a)))) (q (q (ReplayFast.packedGroup 6 0x53f413f81e100b6005403b816502c2030c1ee908709a24a8a03bc037219e1754851840900d653f402d801500f601d4889827f03c2034c03b899504760332080cd811b0619fc6c34077a9fa051c26991d080eb009401b90cf21460e9c2d485d5081209fc0f0806b29fa208c0c38077002601ec03e811100ea143428a92f70c8618f4b93821b2be61abc24e86b7068216ac4e0823b010e421c36b94e304f901d620494fd01a6175402d8075020213640a34101a1ba149c3b8853706a659340bc4077881253f4069805b0dfa032203ac40923a253f2035c0d3006e433c2ea805b0b5200940358075002a01dca1a810123221e8c1ee4101893e12842d596ec80ef034c874406b81a6009401b90cf214610241ef827f03c2072c2d485d500b6208c094806b0f061cf4285807702020a141df40778a1601ac0698025006e433c851827f03c201dc1d38285828e52cc03c911080ef009401b90cf21461024729806b1d7601146c0850b04fe078409488230f061cf41ef81cb259e464403b85ed10f621f481782d1069e476426184cd1d264d6c7ba4077806e428c204827f00d6192c411878303c219e43c397630a2e4f7c043882301a6433c01280a300ee051c0b78177050a0a2c4ca823d0ee60bd48bf90868a2f00dc41180252146102413f85a900d6192c3c187870cf21de2285c27f03c200dc86780250baa428c204812910461e0c39e806b0c960f7c0e5805b0a16145c3bb92cf07ba130c8c7834f10a221f40808f6f1eea16c48a64101820203643ba4787a1f619fc3408f828f0739546c180d91ed91dfe2ea805b1e6d1df635081a907ba152ca9f4779a59e10f422780d303c2016c0d0970d0432084c2ea805b028e2d2c03089c11f4a08f450a81788eef09fc0128037219e17540f0805b028e425c25884b500f2149c1ee876b8a96021a325d0df2742426a035c27f03c200dc2d485d52146102409483df0396016c411806b1b02360c39e8101077e12941a3885110fa17b433c867f0d02361c6c28621043a192a080c4510ed63612035c27f03c200dc86780252146102409483df0396208c0358f6d1ca61cf401e813f1d2647643df82d1205e21f4237834f0bda129425584c3259e426c7b9844f087a43ec89a91f080d709fc0f080370b521754851840902520f7c0e5805b1046036472a813f0e7a388c00d8775077e12941a3885710ba21443e787c310fa01ac2f680050d0204048eb8e568eeb114472b876b8d0217b443d902f256a0d3a094cf41025235ea37bce630dee34cc6e94769892e46a429341ff83fe250a32bcad10cae2f9a297c52f0ec733cc20d8b8888c7118c5c447279e861c9c7a04739885e3e5a393c67f1e8d1c46012888725821c3e21a90be886f10dc657470ba3964744121404d809a24f2383c695279918fe31f939d199657f2381c60d0831186e30d939c8dfb05bc04346f781b2035c68e4501883214045c446f589f637ec2158dfc8de71f1c5c4439d873a2e221cac07d2de90e4e1c9839506811bc624b91cc88cf190c23346ef8dde3fdc3988ffa8ddf1cdc3968ff88ddb1d54ac287588dcb15241b69015201e55c43b496ad02261b9c36cd42b17a506d61db83bd036a4f3236bc50d2d8d1b2e2a58c9e8d831b0470583fd1a491b061b884071a3d065e0cb88bb117d1afe35f840707fa3a8a35fcd4707f635120d2ca1b011a069235ec0f51b451ae696096a28d671d242714663877e4394331469387764aac1dc465f875a197a335c37d26a519a681285a5227a1ea421083ba83ab47940ea887e8cc72aac0e145b786a6566492285970b6d197e3b690e5281116ae02a8e2084f32c0c2d58c0484b304c43898259227e09e232cc2a31c5518c619182488bdf01fc1a045df86fa502482c45db9e7e132c75a45bd84024e440408243208a411c79545b7a9d24fb2062c0c5148516b692f8eec8b571b045f945a39efa19fc7c545939ef219f47bd458ba5964c04a8d42d386ea0b4a2b7c1672cc9156e2ab93be8ab316ec8f345579aaa00d4b5a45559b9219ec6e545438d9606449f1437189520dc22a0cebd028d14fe33c80078f2e001cad642f185e22e5a297c61318e2186228ccfa30a323ecc3408fac8a333e8c28c867f1f550bd63c9838105ea1d5a28cc67d1f451416322850483a3074469b8e45039e38da0e8c5191a5e0744696451983ba38c2283c62708b114161d49118882b105477545018a02100c20083e91b5514066d8840707e23f3a27fd397298d13f61bc86ec870f4b3c14a85a1070d13ee7cc8fa1085a380227bc0070ce63fca278c15b1aae2812277c2f322850cee19d930c845308a428691b689d70f5498e85cd26a1133e36b96b4898b4ab489c91c300b2483ca05449186161d62247d6d107fa0fc47a7447babf20fc42038f6088f31354b7f852688eb3b0c8ab878888e715ccaa2446f8e7a0d1a236c981207911a631889a888cf11f4353405380a6032220ec47b2c82088e19d8329014e18bc111879c820f041c6224399a5fa306a19cc339004a0a321c4cba703510e1e01a83be87074c7c3ea93bc86ff3404422437babee5c5c9a743778e9245e20c2c4ab030a39841a8437187f6216c82e835a800f001c56641f9800e07e21b5c0070bbd0da6003883886cf001c23a435d800e2ef21adc00709fd0d460038500869f001c2824347800e) (q (ReplayFast.packedGroup 6 0x15b2055cd930e2642149c284232e7501f603d85d5015619c42ea85a9015601ac05c877f006e43cc85184090ad201ec03e40ab815601ac05c877f0b5200dc8798025219e428c204807b210e000413f81e10baa016c41184210c424e5c1ee849f231e134cb86911325460de40a38673218e54840ad895c815701ac05c877f0b5200dc87990cf214610242b4807b0baa016c1df80ab272e02be24b83dc815719c403ec7850ced01ee000806b004a00dc86790a3081216a403e807b077e02ac3108813093202bc05c90f30efe15a434591cc815f16a4072821d0c9d02ae2d48037004a428c204806b000201f403d83bf04fe078405780e521be087460b80ab081203940b583bf03620bbc9d040ab8812039486783e101563c9c19180c122221ea414840c189b24e82057c025006e428c204806b000201f403d80af043a02a2057c06b0b5200dc01290a30812000403e807b077e09fc0d881e10baa016c0d180af0402020431183dd0afe030413190e48183080498b80370b5202e41df80c1027e50ac373890912320a9c49240c181ea051a057c06b01721dfc2d4803721e6009486790a30812000403e807b077e016c00a849b012b4df4293407b8baa016c228843b089a03948d780b900f6005203ec0c10cf200942d480371046428c13f81e100d6000403e823d046e10242ea805b015e068404a90f30efe15a40fa814702f64b3c088806101de108471080df0cd905ee0a3840921e61dfc2b4823d00b6425c258817b1c42037c2de41f58b5200dc41190a304fe01ac0d8807d046e08f405781a1012a05dc0ba81a301eb044c4828921054a246204ac00100d6009401b90a3081209fc0f085d500b602e4072809501360f7410c96da815f00942d48037219e09fc0f090a300d6030433c8823000206c403e823d046e102402d93df132a051c07a816b01ca05cc0ba8e21010644d426984dd2332464429383bf015e12cc8728b3f02b6502418f835d057e14cc18940f5a26a08f411b840900b602e4879856901ea38844ac85bd2382197c1df40f582de016c051817b0026134c09e40c1818200942d480371046433c851827f03c201ac000807d047a08dc20485d500b603d44ca814703ea05ec26983dc83eb02e40d481730d4e575433387952a260f7207ac23d046e09fc0d8800100d6009401b90cf00b616a40d08219068203d40bd80b90352026cae095d482f7433c879877f02ea46449108526818300942d480371046433c851827f03c201ac00081b100fa08f411b86530812175402d81a302f6039405c894121e61dfc0b7817719165754a9083dd093a149c0fa8113027e03044c983bf0cc65a1446186bb22362424493826d123507d624e8025028e138c4ca86e70d6a0d041a188c303ea242c47f89070d8e24020fac1f512460a9c48b41f592320a9c0fa8926818300dc85183a70b52208c13f806b000201f411e82370812016c07291c10172250400a95d52a42264cae095c9050e194203ec4090d42086c4ab81a880eb086c21e877c800301ac01b90a30812208c000823f00ea1a8410d81a91282030402d806b02ea01f210dd0fb0f0e164a03ec013017205bc06440758baa474403a92cf089a09fc0008235047601ac0128037219e07842d485d50186099428a807d04a6068410d936c84a7094c4ca936484cb113421d80250a4e1274b939113132a051a03dc3dd0efe54fa000c075259e01ac13f81e1004a00dc86790a30baa208c2d49087050a0e4c25a843b0a16463c000855324c6149cba881a08003009401b90cf2146142c03a92cf096a10ec2d4882304fe078403582850726421c2ea80cd08fe01ec000818704365c9c3218e9504ca12746c983790a4e19443bf879718e5000613f8025006e433c85192cf0876463c843806b08120f7c0f081cb1046444c12f836f25460de400085d5273a18fcb0c95130efe1e52000c5d522e600040ba81a88003421c14c853f0efe15a43c987270e520bac40e82d100020402285c5d523a112d601285a9006e208c86790a300d601d49678285072610242ea91d1210e175402d880b09434bdc9a1845909c61084b904393a10e10242ea805b0a6e113405c91d125061c6438982bd0e1a15fc25086730c521a9c1c98794894315b48b14285a10e032e2ea805b130d030e26984d921b901d603a84b1050a009401b806b0186041403ed0cf00b60054060807d01721dfc29340c380b6009401b90cf050a01d425884b704fe078441191650baa016c1ee807d0a4e463c3bf875702b6063203ac27f03c2051c0128037219e1754142805b02c201d406580c280eb09fc0f080370baa016c03a9087018204941ee4285806e01ac13f81e10baa016c29a84b501720a1406096e107b90a1613f81e10baa12d48438075828e04c48e8406b804a00dc851840904fe07842d480d300d653f403a8285077d0d4e10d91e0850b433c2ea805b01960a140a3909700fa444417ac77f010d0a1609f81610186059629a8086818712f496880c28197125c8e840c3a0da1ea203bc23b0582421a03ac0250b5200dc86785d52146102403594fd01a6016c03a9113010e43cc3bf80770a4e0f74210842320da15fc00a80cb02ca058412d8235132901de0128037214610242d485d500d6021c879877f29fa147403b953f23a101de03a9113006e1754851840900d6) (ReplayFast.packedGroup 6 0x264c77442b989e60ae40e5847b09963abc84e8ed703a612ea163c5b30e6e13d215cc2b91d5e132c23d42b989fe04fc0218e870036015c3df902f058e0ae477984ab068e1cec25d42c780863a1c00d80570f7242ac1e242b989e623cc15c8ee7227a0f0428087410f7219d41639561098611ea25dc1431dc90b1e14c82c7097513163568741098a0d1a27fc2b91dce103c27f85671ded0f1675784cb0789142e36b8c6889ff11ec2658eaf09e63bb427f8ee503e61cf40ef909d05c63b5c285853390fa0b4422e8517827e3a1a285c86d1de61cfc77b44ff88f6132c0a18eae88f713cc15c8ee7008611ec772850b081e3bb439e84fe8a173bdc1e085010b361d141e28847205e0d3c1ad873b094a41ec779447b88f63bda27fc5b309eb0d3c91c83c888f7010c15c8ee709e611ec77984f5095613e60a28e8689eb0d6c42a90ab078911ee3a383c10b4a41ec252835b10aa42ac1e485b30b7217047768ef11dae103c23d92ec89e70f0477a84c903f21cd4772931b17a50ae61e082b91dea13248c081f9108e1cd48178ee517a60d6c27284a902823a1a15cc3c10736105c15c87290e823bcc26cc4a722d641741a342b987820e6c20b85c50826021c240801f00860ae40e5914900ae3bcc3df86ad205e1364275c35b094a20d226cc4c309961c8c75782fd058e07a215cc3c10736105c2e2923d0c263bcc253916b107640bc1a3835b0e76130c2658ee528460ae475744cfa05e0d6c262c4a50db512ee8b38ed6896b18841fe44b3a2d20a8c450449f8d363bda248c2bf07263bb40f58ee6891f00e400a447f8f2a503223dc1e50a0111c6937922d276e41e2237c0d701b634b2200c75b0eb210043524469801a004c24f80f088cb41c4771445ba1e646da227c59b243d101e0a2918c8807198433290652af24572200c6ad1f790ff62e5913c87f71aecb5a80c486e70dcc15288d687eb2fa46458ad287e323344f888da87df14d49c943ed8a6a178a157c2af05f631621f4d64923f60c5a0f0c54b03c24ca21efc3df0bc90f9e1ef85e886cf0f7c1b3435b87be0d6a1a7c3df069d0e8e1ef83a2873f0f7c1cf43a187be0e821a3c3df068d0f261ef83c8878f0f7c1e343c587be0f121f1c3df0bd90e4e1fe8b8886e717845c4436f87f62e22031c06317110d762328b8886a713e45c4433d88e22e2219dc40317110ce62798b88863f0fc45c4431387de2e22185c3ed17110bee1f48b8885df0f9c5c442e787c62e2215fc40717110a9e2008b88854b17745c4429f94fe1c2a0eac5b503a90a461aa8542850f0cf419d40f18aa203c2142c06d09d50a06203846e84ff011c2ac4273881a13120d9c5c9036509b62be827284cb1354b74425386560ce20fbc55103ed08ee8a3909084530024acf42199996507a0fad6af0ec507ae2cd900683c314d42a5942b092e5ad42e884bb07b2002433441b19712123c0b3847a834b0dcc27a406d810e324c1988c2518421e0403685510e0a06c40f08569034a05c42e186910ce246b431390c3062a1bb20d2c0870f021c143ac814303d62e2403681b1010e1c143c08759028a1d4c2a881e10ad2324c198832f06463094610843f09861d8407784e5270a3fa434697692c1a421c9079295090a57a42d386bf17d655dc99881a50d8107ae04387810e0a1d4c0f081b1184a3084036968b1fd107860438c210f021544382850d2506137c02c920f02e25d220d8c08719260cc46128c210f02154438287330a6a175c24b91ad09fd06661fa8b8882f744fc24b82fa80db021c2a887050f0205ec9c0817104521c143c0817b27021a0c0b88c210b86324c191832d0332597c30a8c2f184a10fc0ba848b0a6e01b20ccc7050f0205ec9c081711842170c3418c25061622a2036cb89235a10a4a89825f0e52072c18584910bf21d548b8857f0516477430e862708b604fc27290a3210200ecb478209033201b20d1c1a3036238bc14e8e6883630a7c32c406d819a263c27a806d0347389c7244199819a2b4c8c3806d1a5e0ff471f406d834601b471a87fb1c7101b62b581990fde38ac717867500d9068e72f87fb1cd906662ca856b0fde1fcc33a888322d218dc7c3417b99260cc4191832d0d06309461087812a261544382817b0a6e59dc2b491ad1712066418584910bf20a342bf8711272e123c0d0c4d3028d06663c087050d06324c1968323184206641868758833305c42e186150daa30ea0bdcc9306460cb40bd830d051905ee267868318421e0438292cf02f61d640b88b89091e4abc0a3417b8f020c2c140875302e2170c4b1416b892e2eac89f8125033103d61808315038d03be37f9716815f132c2648ec48137171460c40979d7213347b4407f93c6149a03ec4170a0211dc65f407b92da02d44f04075887242fa035c469138d000601b85a900b6428c204800100f6421c03580e500ea0efc03e81eb013501f603d9087222616a401b8075077e175413f805b130e4e8203ac025006e433c85184090002175403580e500b6208c04f809708a2113c889807500fa127c1ee407da32244d4b24406b8baa16a401b8823219e0094851840900d601f406f805b000202e4879877f00f6421c06083bf015e188c2bf83dd084e364c389807f0da24e141a981a0815f02bc29340df8d42086c4a040c1a1e60f74055857f084254fc00a820505ce))) (q (ReplayFast.packedGroup 6 0xafc0028eaf007e000c00c801f1bc63b9c05d84c309963ba42048eeb01c20a04252909b1dde160c34081d523963b5a070c03f057e02ec26381df10aa21743e987c3103e046c9e182ed05d60364a5a40bb8fae0d3a037c0771dca35640028eaf007e02ec77a922903f20a8477480e1069e102c206885510ba3b9c77586750fa61f0c00f806f2262047c08a8ed71d0e039c06d80d900b6378c719802d22d903866ac80051d5e02ec77a81f91dd201dc77282a106760e4c7758ee725724ab46f18e3301aa428c76b81e9059e074c4518305090a232a05dc0771dca356405d81cb03a63b5c070831f07263ba477396c322f503866ac80771dca02ec0e98ed70396171400292470196102c2069071189e3b9c77582c3003e136477985990d5a48f40e186db094a0e7c214842d1bc642840a340cb8456356205dcd590456001475780cb0176356401f840b1dce007c26c80571de61efc2cc902f098902ee6ac833b063e0e4cb3d8eeb1dd23b9c34892b9255a45ec7788de31c665b0c00c807101aa101476b87b9045e02ea065c0771ab207a40708e8701d6032c24840eb80ee36543038d59000a3abc01f82b91dd2102c773801f09b2015c77987bf205e0d1c252907a81c301dc00294e4819735641908c8706760c7c1c98eeb1dd23b9c2208435231e409a03bcd59000a3abc01f84f31dd20514743801b01d201dc15f833b07263bb47758ee725724ab42cd8de31c6601c406a80cb244a072c54140cb9ab201dc15f8eed07263b9c19d8eeb2572378c2798ee9255a38cc06a81451d0e00147578ef52452032c0e581e507060a8c76b40cb9ab201dc15f8eed06763bac2418ef680ef001475781451d0e356400d84f31dd200fc03b85c7081610347738eeb09520d1c1cf885d08561f0c777805703964a6c77b40779ab20514743801b09e63ba40028eaf007e3bb41b48ee708123bac03b9229017e015c3df82d1205e21f41a383e309561a042d68ef3096a3bba03bcd59028a3a1c00d84f31dd20014757803f069e215442e87d30f864ef403b8056817f072c1a240778532072c11940059ab208ac6ac820f1dce0e4c0658eed081a3bac02c801f000a378c06d807708ba045203bc32109fe072c6ac803d1c66032c77685c700823b5ca168c8700b24eec11a91e10686083c7738393081a3bac0028de301b610b403b80bf0376472a03bc16100b202e403b906d20f101de05c88bf026205dc49e94af123d001627f81cb1ab2083c773839301963bb42068eeb003e140c23d834710ae41cc3e783a30b1a3bbc1e285c700b2356400f83930642321c08a8005007a01047198ed700ee03aca1693bb1d0e038415d8235237602e41a0825f02ee087c1ab45039ab2083c77383930f7e40bc23d834689ff35641078ee700b20e4c0658eed081a3bac27f8de3271e130c1a7885d0f864f0c1e2c0d9078913fe1c980db278611763df902f069e130c9c7420f81963bb46ac820f1ab2032c776844d881608ae15c8ee8841f0c7c9578ee8819735642ec80cb03964cc40ef909d1dca3bd48e981f91dd1032e065887d08ba08aa065c20f09fe356415f80cb074e17641908c8729b60f8c2c285831de63bbca2e8443018610ec2268eeb23e244d42d644ff8bb216d42d88ed71dea050c0f9909c88bb356400d8516845721441688d59057e08ac76b834f00ae130c8e580431dd108ae6ac82bf0082015a107c0cb0852356415f8ee709fe083c00f858720ea414c1d040cb9ab20afc2ec845d1dce105c27f820f04563a1c06583ff1dad032e2ec814103e6032c838420f9ab20afc2ec81cb2662077c1078ee489ff17646ac82bf082e16c427ac9931de911766ac82bf0bb213fc65f8e8705723ba42048eeb0a063b5c998845d09ea0b442c1887d1dde0f8c33c91c90b59140e6ac82bf09fe0ae477484091dd616942ec81431dca07cc0ef909d1dea16c428194db07c6160c33c85ad23923bba281cd5903be0afc15c8ee908123bac43d887d205e0b4414093c3094a036c1df80311bc513fe6ac82bf0bb23bcc2c284f31dd2102402c81431dca07cc0ef84f51dae2a2c08744f59ab20afc2da853329b513ce15c8d5888f712a428b43e789520d6a1e2c0511c650e7e1a3905d073d012e394804a85c7152c85f404b80960ce426182e31ab211ec0a28ee50e763bcc41a810d10f10b8e77a92290e6a12ec757404b86723bb43988ef50096130c6ac8eed078a0ae47578ee90ba20b8c39b8ef70e7a13b47798ee50a0647cc14c82f31dae0acc5498b711dcd0b8e7768d5905c63b940f9881885c7356415c8ee909860b8c8e581ec85c7356415c8ee9078a3bb41718345a3aa4cc2171ceaf098e0ae477482bf068a0adc76b83ff05c63b9c2048eea868b27f408c816f12e50b8e14c82f905e605bc5498a0513e625cc401834505a24f0c06c901a80970f1475784cb1dd2174477684c305c61cdc77b873d1de648bc772850323e63bc414c82f31dae16bc362804b26623bbc0d685830cf619d443b83e685c70f1475784cb1dd2130c8e581ed26620b8a1e2c3c51ab111ee1e28eaf007e0ae4774840b1dce007c2068eeb0b8e3a1c0a384a908f613cc779916b107e1f0c08a80d91dee38cc94d85ab1dde3bc4215867d110913ce89282f310f111ee0e582fd2292449477943c585723ba41e291c285730ae418f43c58572) (q (ReplayFast.packedGroup 6 0x109c6c382470aea08bc0ff904b090a0b32070c749092e5b1485f912f0b321ab421094fb2095033e387834a817750ac05d818c809702b400f80d1019e0cec6c280bf0b36171c3a886110c2e113c33c81cb03ca361c6b4804b052e34c2067c01f2d5e000c056801f0032033c1b18225017e1d4455240cf898632cc068859b2b4a00c497190b7077a0eec9488f17094a10f4957918f1d763dd405cc35122d2201442e40ad803e171c3178597014e569406780ad0c221a54b5780d1112e02e2068c0d1067606646be40d19b020e4c7a840ad803e033c2e387490ea203446c08d8b033235f405688970b2e569431780a70b8e0382068c5972b4a18bc05385c706760e4c7ba8f51112e0344070c0e10173039414b80b881cb312436b854b21ba48ea070ccb729fa039449e40d1898613341ed8eba819f165c2e3869725ea121a056c4c3099a0f6c6a6401f8196007c18f82e71afa166c05686970886033c6808610819f0c7c05d40ad803e0c7c06582e71afa4ae400c80031b0a089405680bb8ea23632056c31f05ce35f495c8d1b0416166c8ca8d870b7202b482586110c32362c2e481cb099235a4882804f07961fba056c311257202b468d401f8196007c6bf40ad88fa12141c7401f87263d3c2cd8019003e1a5c7b587510c2215e43e0401f87263d3c95c822518b23dac3a885670621006600187290032007c0e581e5019602b4067831f07263da405d8f151e9e16642df92b9232a3dac6f68f650d364ac42bc87c11ec631642c791050c3e28743f786e92041033e06583530e5235a46bf8d8b137e1cb46be8d8d1b12166c95c91950d364ac468d8d870af2033c3e08d84819f1704027858f220a187c3f78675172a1ba40d640ad81961ca400185c51096033c6b48d7f1b0a013c2e082e70b1e35f42cd92b9232a37c468d8d870cf21a6c10591050c3e1fbc3f98675172a220c13f81ab035a1aa48cf8d31045a0a6438f8429015a03441dd40cf8e52171418f83931e9e37c434d8f6a8197032c6c0831f1ebd032e17d833b1afd02fe6c6833b1eed02e6a7e80e50171007e00f833b063e3d7c2418f6a803f35fc17d801e81773d9c3968f6880331ca400c917b01760cec1c98f5109063d7205dcd7d0332007e6c084831b1900662e387290006072c0f280191ad2007c6be8199005616546c092ad1a6202fc30885750b2e16646c28d890e5a362c6c680cb0176361a065c5bb04fe187c3fe88050ae249aa05fc69b1b19007e39491790cf2007c44b8d85254234c40258d87089e3632025c5bb04fe08bc32e401f8e52007c8bc85c706720a5c68d859b1a6253f40728071017224f405e8d87089e1a2462481b4803f45e495c92ad232a1a5c68d8d311b0e3614882902304fd00660f281cb0e520cec1c98019003e3c4c78b869b22f1007e0e581e500320e4c19d801f00963d4205dc76d1881012e2e3869b25623d643968f5b0e5218442cb8f550aee4ab40f283530096393c0e5872906120bf48788f57048e16ec13f822f0c3e20142b88aac8097171c34d86110aee4ac418782fd0e4635543cd401f8006171c39491790b36113c33c869b0d2a3dc47b7861f0b1e007c01883bb08524a84729827f0ffa2204319401f800637bc00282971ca500661c9833b0e52000c7ae8f771e4645e495c92ad232a1a5c6fc8e5d000b10143dd87b91c8219d4882827f1f05000e6ac80030e52001415f833b063e0e4c7768eeb1dd23b9c2e3849f1be1001600280031ab200fc02080431d5e3b5c77480191dca033c776873109e900666ac80411dae010c77485d5007e3abc00187290e761cd477984db1de900166ac80051dda00642268ee680330e6c00f80bf0006006477a8ef70e6a3b940028eed00961ca46ac82b91dd22f4c20680bb270a4a0c22983972565007e05f800300323bd43968ef31dee1cd477280051dda356415c8ee9081610347738eeb0176032c1e7801f0172036c06c83891bc638cc34a90b3028a3bbc41281271d0d007e0028eed1ab20ae4774840b1dce007c00180191dea1cb477987351dca012c39480d3022a1efc817835b07ce12949908e868197356415c8ee90b8e000c0258729063610ac777929b0d2a0c2498340bf8006006402580bf01761b6205fc0051dda000c00c8ef50e5a3bcc2cc87351dca13cc774840b1dce02ec0a28eaf00063bd43968ef31dee012c3948c871d0e0f9c2b2856110ae2f4c3e79385237a421427340bb8006006477a8735097500666ac822b003200147768003009635642058ee7003e452402b8ef30f7e40bc2754019800a3bb42e280030e52356464381cb00323b9439d81d31de63b5c2cc86ad0afe032c2059071189e021c16182bd24ae433436d829f10f20a241f740199ab208ac0028eed0006012c6ac840b1dce0064779916b094e01be41d902f06b500660028eed0816000c3948087106a16642e2917d0a6a46e49c9828310f1001600185d90e7a1cc47728ef5019602fc001873d1dca032c025800508123b9c1b884f8800b000c39b8ef30e623bd439e8ee50d5a176402587291ab21d8c87085a51d0e006c02b84cf0f7d000e6ac80051d5e01dc772806f03e6000c14c829d1dae41c411540039ab201dc772806f1dda077c15f80051d5e00fc00180570f721efc33a902f23ca0d3c76b84c30996472c77440039ab201dc772806f1dda) (ReplayFast.packedGroup 6 0x1d4004965d01a101d609884bd1aaa05140f5859b21b6464425040658262019403480870a96159c03a942b040a4ca4389871b07b20024364828f8ec619a40f7c1ef19f20afc61441ef86760a9c6164075ae5e19441798065010e159c098814723ba0a3c3b14065810e5cbc098854b00ca14d40ba8c49227e4ca4389871b276a428c1ec800f0516051c08686dd2c4e15d486d957b03de355c0348075231e11f4213407580d2416c245904505620b247cf833100e90ac619b904100eb01d4a6282b08517125c2a58131227e14d41798fd480cb5cbc03282f30ca101962a5972f0262051c0ba91dd051e1bcc3b190a30ac60b3c38d93b507b2003cb18828b2a1207bc6ab83310666463c83d8575084e01949e68a3f1f0253141b9428f851e428c41a82ce851f20d42724205821a13ba0dbc2f304a204c40db8b6b06620ccc102828f021a0782147c6b90ace0342102c2f32a6106de389870d05e6094409881b7023e051c306810d0552140400095e5051d06de93e82511d9606dc00a814d05861c4c2a582f300d208348bf8235040a125c26894fb0d721bca1a5cecf099a3f7a1a2c8d70dd6236a1a1c22511c90c868f4840085df02340458a7a856350344634049809202d6645808680930c44113834317a6151c043811f275a0c6c0ab80cd08fa117c5b2835f06422b1c1a480b500921fac3e582d50116018c53d8a1b05620bba190c31106362d94569845f06410d0e18d8311010e11f422f806d04622d941af8bad06422adcb6f8ad0864302d465c431b844e2512188c177010d089e242808684330d54b5382270d3e0cd42f8821885633eec08f888724360ac40f9417f8b1205fa187c54506c2402c9a34219a9260862107c20f0572487a03fc23500fd02be60f8cb501b6311a04bc0af012d00a601487f123690c2e348848a860b14dc90642078b86186430a93110ffe0b6410342cd867a0d745d442b98572166c3038305059a428c15d4305810e181c16690a30b36159c0e142cd859a180430386050ae6342a176c2ed1b990bbe6988e4f05de3942176c3931f950bae2df84b285770aec6d0831f1f710b362ce860700090af68c7931c857736041778f5e840f54a410391ac8573180415c81a90b36166430386050ae62f7c15d83d51aaa0d4c5e442bb8576166c30382fb1e9d0aee30381988573021c303833d02ea2512150d00722220a7e2b98289845a003c1ec427f8ec609fc22b428389be1d142804281acf605ea13fd0790c460faa139c5670ec509a62a5907123ee31a2130c811091108d62f7852684673e9c6cd830b1f3908be27d87390de908b62ba83b3084d05e6116850d0a6a087c0bc422d82ce08ae1158fc10676369a115c199072636ea10fd76f2a4d083e3478618841b021c29a81310ac614dc179854101a1080630c836b1f01075670b9511226d070e7ae8f6b05de36320dac5010ace02ee05d831f036906eeb25943a836b36bc15f8fd8835b363418f8f6a83570a947f24183863e0b9c6be4181864646920becec709963daa0b0c17d0005049e8848056823f1204043411d9b16046e06c8f74820f1ea4af240eb8a6a1a64b5a40e9a13a0cfa073d2ad0d22091a072c75b203a07ac6aa40e19a460afc70840cf9b860dbc6d340bb9b860c4c6d740b9825e5b22056c0ad0e6a1cb473340ad9d021cec73440a59c120dbc7084073ad6a59b46b9406580f202ea025c03124d100ae10081fb0145007e4ca8110803314d424b9329072a149a002c01f2d5e130c00f804b255a02b42e3801900060f64957800900760194b2e80051afa30746c28d311a9a00ac2ca80a51a8612a4074835110ae215483987cf0f421f4c1d291bd00e201cc8cd811d0862098413496d706ca1f82052c0050b8e0f64004965d1afa16548518d69255e353400892ad014a02e46c580cf1b120a0c08840b99ad234c43a4904b0d22361c123822f059a2b5c23e839d1591029600285c707b20024b2e8d7d0b2a428c6b492af1a9a307c60d85750b32362425380b9019e02946c540cf894e0a8c2df86ab24aa226c44986c2817336146be899d1a3610cc1058a7d152e482ca4c86b2800b171c1ec80092cba428c95784c3255a0e4c7aa8eb7195a32ac7278f130172073c00285750b323d643e88e8f014a37ac88287f1080902962688eff0e92171c1ec80090022003c05d918f23461124052820d0612121430c40bb8872109a002c7491e26073c727904b0d22091c7ab8005045e37ac166847d090a2faa05cc01d1eaa3adc7898f5b0b1e073c15185bf22d21ff44008e41109a060c92a86f904be3d6435485990e9e1b82032c01f0b8e0f6401d90a3255e012c95680ad0032125c05d80cf250650ac03292b909721d3c0c64065a8564a0c25284c3044a02e403283110e9e051480e40658006007410595331e363e1c75f80d5039e019486991688173318c6f38df701723772067c019003e02b402580bb0b8e0f64004800f2146000c3a48eff01c2166c95c834b06ee5694112869b279a033c083831081c30e4c00e84a509863d546568cab1e26163c07081cf06a2215c72091050302457c6f540bb8b8e0f64004801121464abc9568c1b183e02ec3a48eff019e0384072952704e605a478895a70cde0e446aa847f059903969568c1f1836171c1ec800f214603948c78535031903966b48d311d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x4a540434507a0f2021a282d22d010d140e6b9808689ff30ac043446788ce021a27dc6d7010d13e62ab808689ef1a4c04344f58ab6021a279c6cb010d0a16142808689d71414043447588ea021a0b8c171010d139e456808689b759dc04344d7aa52021a267d42b010d1316944808684f709ec04344bb990a021a25acc33010d12ce640808689533124043449f986e021a248c635010d121e5aa8086887f10fc04344858bae021a240c591010d11fe6aa808688fb4bcc043447bad6a021a23bd6b7010d11a6993808688c74f340434461a1e6021a22ed119010d114e8418086889b1e1404344498a9a021a220c54f010d10e63c78086886711f4043443188ee021a216c781010d10ae2b48086882f159c04344158aca021a200c563010d0fde2b0808687e314dc04343ef810e159c06743eb857e0dbc6be43e78cd6021a1f1c0870b9e14dc39285070afd0f6e0e58334879701d415f8100878b1bac18743a5a3a2472c12343a3810e152c624874502f50e7e04385370b8645c47ff8670873b021c29a9714872b326c043421f9da23a9c10f8fec859b25ac235897083530b340d489308723105c3794243848a16ac1214389810e09cc3a9438383f64cb481f41b5836a021a1bbd473010d0066043854b00310dce30c82b90c210dc616c85990ea90d860ec800283070d840c18f4e85ff0bfc9e1436b86fa0fda1b3d51b06cb1d441aec00306ba316a1b1c7512d220d860c183931afd0d760e681d91ad10cde3b08af502d50cd63b1926f26610cce1c293710ec50c9e004922685ff1ef4410836685f33c4c0e78d7c856f4c3c84385008553047c66b42a59cb203647b9429b80aa41b2145ce2301b23a4a116c0d91c66395472c8e231c5207743e842038fe2015a0e0c6cd1025064e2d091c682ef05dc11881930f1607020c9c065280a064a0e0c131059e139462797010ca205d60ad8be482df152c03281310bfe183422386950d1e05bc2729385059e138c627849d24ae5ca20b7c68f0d2a019409884470c1a17fc0b78713106a15fc0ba8c690a3a18b49fc8335065e0c9c1018147253a58c40e041758d2a1a3c2b6811f0c1a05d43c583cf081603240a385651d2e3ffc9b894b3044a53f4472975918cd089e24b939d269e4e6cb298ccb0c46463a100c065023e089c35081310402456c139420182620b3c389871b273a48d41004227800e04c416790db044e001c032811f0831089e38d82310a96134433b8565272d00ce019814684030aa40324193800e019430681f100ca001c0608795023e1834139850102e700040f940c18f16021a003c0650262001c043816f0a9605cc0c981770f265a743868caf079a0f3c33982ff09c6051c307851f0a4209cc0ba915b197e169406680c083270be4180879282e7021c003843f26c6440438c87ad02e60bf40c991ad215e19442b3852f070a4cc40628f911efa1cc451641738e32021c21f9363220219441bc8469000e152c0b78131028e05d42b380cd053600b4a7e895d2eb2058a003d05b040205cc0ba80068403021c0b780cd034a39720dbcf5d072636320d4c463059a25020c6d4fd01bd061e15f82a71b0101d66c1833b1ed9019604380650ace01d209ac65717bd0196032817502625cbc03a8065044e04d430c82fd057206da09ac07500ca089c0d4972f026a0a940c6413580ea0194113972f20b613dc9d2820080cb04d4043807500ca5cbc098942b2d92355438d90a305160f6486d800f02f210d403482e282f33554b5a85570a9601a41164135810e04c40c38179026a06d40e1820da2b659720bcc18702de01d4032972f02620bcc17e820d056e033c0da932702f2483c1ec8ee32c361c6c06290430dde07fc74142b7a13e13940e1859b2449083615b94a2826b428c09a83d8830f01d40b780652e5e04c4004820d028a58c48a88b830ac6061c06781b5264e428c4e5418780d20334128965d0386428c16790db1732272c102918f08c2061c3488e73281a531447d420d801201d4032972f026213bc0a382fd02f2083430c959308fa1a5c5f5822503860bb4851858b07f508360048179019f033c15f83931f8905e6993965d036a428c77180c51b9a0afc7fb4075826201d418880870a963124365850b0ad21c6c0ba8537041a0f640bc80092c621a4c3b141b7840a14e43084075836e04c403a82c9ad92021a0dbd72f026201d42728501040a1a5410789e500d201946c98333028a0b24a7d83110f2a152c63485650a3a18b419381b700c2456c06842c9ae5e04c403a84e50a021c6c1648616866704c403a84e50a02051c17e92250593166c06842b186760bec0cc8d9e843f1f447754075810e04c48518075059e0bcc17e821f0ec60e14032972f02de05d4a1582b1145e359420a9759067a09e2158d42b070a428c3c282c90ae617341de961b0062410c1588d6505a753f446942c9a856428c14b83d900120ef49a085750d420b4c33b421f8262428c03a82cf05fa5cbc8bd80d080eb428c38d84d709a20a5c1ec8075043d08b675e83bb045a444210fc1ef0ec601a40438175043e46445f5421f8e32087c043817702ea1d8c37394fd27460b2416a82f305860e1499842c9a7462442161c3f111710ac6bac80c50a76074203ac4d10e360f6426b90a32e5e081403a8086840b186415c904a80eb159403480650d2a) (q (ReplayFast.packedGroup 6 0x13ec0f9826900ef355c51740678ec61a5403386090455019e3b587630d2a118c37e81af00ce571cb6a976280cf1d8c34a80670c1a08aa033c1af0ed61d8c34a846312621a242cb80070dfa0c4411585f30826019c9a7863b175e038c8388077056a152a071c1310e2613ca03bd071056a232c46b82df1199019e0548c3e800f0c440d7876b028a050c00380670aa201dc07186950b2e183426284ff09e6142c83d917b02424d3c05480eb0152571a090c4f30ed613fc6c98a530d6a0c5c1aa8295043a571c075cc3f1261038e0a180670aa2001c3b587630a0216841e78ccb01c604dc9d8861a81c7050c03385510ec61684665850100ee001c0a282d50dfa0c440d7876b01d60c241799071024202a4529864f01c6188c083847b077e586c1ed91e929fa11342a541218ed64d3c1aa849d042e095427195a708f60e1a075c7630b42019c03b81430aa2001c0a282d50dfa0c440d7876b02420bf40ca934f093a138c075909b077e586c12741958ec61684280876b14a6193c40982570c4a11ec1df961b033611341b5877b06b2065429d942117c9066e1ab8a5301521dac38f84e314260d64a7e8195926223949ec89248243050c03385510ec616846658077000e051437e8311035e1dac18b8259269e15fc12b80a906ae189423d80e3055a0efcb0d94fd07b6234a03bc14300ce154400381450dfa0c440d7876b018212eca5d849f06020c3418a80ef0c120dec21584f306ae066c83887630a22144c85a85a1001a15fc87e862506820d643b5842b0a5201b416a84651dc6099cb4a8a0680cf001c0a1814505aa1bf418881af0ed60194033876300ee12ec24f923a80ef07bc28087630ed601dc0b284cf092e11ec2548837142e174436892dd0f5101de3b1889703de14043b59341258248ec85c8643096610ec31f85d503da586ca7e83350a95019e003876b0d2a1a2425484630ade08aa003c1430ed6001c1f8842b00ee019c3a8818880cf01dc3b181af00ce01a400381ef0b4214043b590dd093a204c1e5894080ef06bc033876b000e0fc42158143028a0b5437e83110aa201dc3b185010876168422883ab079e273c6658015029a43748c7849d0afe204cb938625010203343fc8793061a03d4492852d018f258464488c280ef050c2a880670ed6001c1f8842b028a0c440d7862f0ea2165c0ca81e503ce332c17e8309014e01dc29c84e502661dbc1378af50c4a1af203bc62f014e165c665955f085245e41e780770d925d647b98f591b123c7c4b78ef280ef0fc43b5849d04b6149c21183e1091d019e03b876b000e0fc42158143028a1bf418881af0c5e1e4c3b0821704c6031c0e58067024209e417987630a02087c21d85a1020e204c960918f0a89098e3b5800707e210ac0a181450592133c24b908f08f64e6caaf8a1704c617448d583b5051d031e0a1831100ee1dac00383f108561e4c10b8761028a1bf40d780c706120bcc13c87630a02087c21d85a110264b040f7918f0db6151213cc5970329031e0a1831100ee1dac00383f108561e4c10b81450dfa06bc317865102420bf4063859703ca079c05382790ede09bc57a83570842189422542798b2e1dac1f8842b0f26085c27285c722f25c9c1b985df04fe0f3c85280030a76388c71487d11cb1085e3b5964e818f1d8c22885a108761404328876b07e210ac3c98813043e4d040f7943d018e14ec10b8279067a0e3673a82bf1a69087e28087630b42204c1f8876b0ec210eca9f84510aa20f3c1d5857f002a4ec43128081287a0332090c3110ed60c5c03289e504b21eb49229465102501de3b5800707e210ac0a181450e520c04186831501de1d343a884e90ec641c42d0838510264cc43b18451145601dc080821f0dbe036c2a740078286051416a86fd062206bc003806d093e0c0418683150aa62d943ed838d105640c49fe8bc7024228a45da4553924a23644a688c320aa2422232c2d50dce1d243a382c308ca1402237ceeb08de37922a8c4472ad1153e74987d11d7515366fa8f7301b636220c4c373040a2aea003c76b1a02001c1b981ef0ec648ec0b286f0800f34040a181890ec614042d083cf1996191c31180070a9a059426783af2762463a2a6c64d06aa168432386252a2d001e0c487630b42191c31291c70c9a051437e81af260e11ec1df961b000e18c4a8b421f8b463dca003c1890ec60514983847b259e14041888007210e07b418b42179bae39dc06d8d3c831334043268143028a1bf418881af0b2e1bec921864705fa0c240f381e50afa188c983818908f6087c279871f0bbe0334bb18216843f11ec0e584150f26177c066821f231e3c04127d4fd042d087e066847b043e07fc63a8b30843f087c57e8ba5049e2c9a10fc0cd042e14ec2a6821f0e5a39da2a6c46b17c1152e90b82c28a8b3ca4aa94543806a42d215dc76b0f510ac615882ba82ef1744b1f815a810f05dc043416f82de021a100c201010d05e60bc808684e709cc043453fad76021a182c305010d081e103808684ff09fc043426984d2021a118c231010d142e285808688e311c4043445b88b6021a05cc0b9010d14e6634808687db0fb404340e581ca021a29bd231010d0b8e171808680e701cc04343fb87f6021a075c0eb010d0fd61fa80868a6b1c1c043407d80fa021a0f0c1e1010d14ce37280868a2f) (ReplayFast.packedGroup 6 0xa5c4a28129010203a44c58aef15d21b1c58740798ed601cc23f813f021a21e489f40198ec6006428084a900ce113403c876b028644fc2e895a705e60aca03cc0190b4a12dc24b850102ca1dac0a3812f024a137403c8025218200dc0b5814d07da149c1e684250afe1b440b9819e80f3125c2808019096e051c26e812f0b4a0594003876b00f2094c368816b01da0ebc1e689590afe053407cd3970ad903b60b283ed03de002c1f94079892e006425b81470ed604c428081f323ee355c097914f00f20ebc1ec4079896e051c098876b035e059437e88d90eba04bc4ac93b10d1a41b403c807e8033125c280876b035e001c23f847b090e13e40a2813f227e174400c853f00ca01a40f790a3052e05cc8c8839d016f355c46c807f8dee03a44f5401988f6140400c9097079e07bc0bc401988f604fc24b85010ed644fc2e88105028a13e4243847f02ca06bc007814d07b20eb46658019231e109403c857f04b253f40b9839d067e0482033c49702ca1dac033807f027e042c89f82c90ba202dc034819b03de0a3c8c78763051213d205bc07f027e0b243b5913f0216043403384a9000e0f3c84b80b70ec60eb40b68792816f4a5c43c847e80ff019c2548497000e11ec29b85a5016e0ebc03f9297090a0b242e2813112b205b4ad3407f892e14dc05b83af08f616940b2876b0a020f341e78ccb00fe115426e93b1028e1ea421296a51fa901fe23d84970a6e169405b8501079a332c1e783af00ce059437e84a90ed606bc00384cf028625640a687a9084a41b403c857f0da21ac4a7e894100fe4b94908851880ff1dac80f807f06ae07dc11240b7892e14dc23d80670ed601a40cd83ed0a0207bc005800907861ea2033c4970ed6019caaf847b0a6e01a40cd83b502d614042e8828e80cf1dac09f810d227e019caa383a710f21d8a033c13f05921dac89f85d1092e06bc0038069033607bc14b876305c60ecc8c884210afe0cdc823818c800f1dac03380fd03ce064400384972a8e5b14034819b03de4372040cbe7037e2d9a003c0070b2e16843b1400783ce0c443b583f1085603f40338793000e09bc0408773016e028407691a90a0e0eac227850081db1bf40d7961b03ce0284004863d032203f403385cd10260f64338970707560c9411d852e816f079c3b583f1085609bc3b08191016e204c24e95c9045502de0f3876b07e210ac13787610dfa06bc8d484df09ca54fc24e819512b102060f383110ed60fc421580fd00ce1e4c003826f0ec2064437e81af07ce554c066832d03fa5c1cb9380ed2a7e0204b868959016d03b60f3843b2352171c3b14081800e079c05083110ed60fc421580fd00ce1e4c1379553065e0c8c28380370441001e07c81e700ce192482784210c4a02040f3876b07e210ac08e8009062203f403387930f5a0d5c00381af01da1dbc20e844a81db11cc1f381c901d9047686f911304fd03b623981e92486206c04a408186221dac0f383f1085603f403387930ec21084a9f87ad0c4a0d5c0c88007035e0184127962514260df43b790890c82000c23984c3001e02040e4910b03d2490c40d80ed1aae3a6c4f940f986221dac0f383f1085603f403387930ec206440a980070dfa06bc93e826d046a093c0a7800f032a11cc8278257023a03343fc84d501f1047603386490c4a413c239800f0a3a0c443b581e707e210ac07e879326c6097c00386fd035e0204885825b0392104c26884d313da04746988e4d1c7627dc72d411d83fe244c08e87350251096e3b581e707e210ac07e8067203e092212bc0fd00ce0dcc1ec8500832b003cb9381952e19053e003806703ce064411a83110ed60fc421580fd0f2609b493e8959002a053cb93826f016d053e003806703ce064411a89590622054c0d780f9828e03e44a28b6522ea20ac818814f151d093e0f3876b0457087c1154235821252b4a4182930c921084238422b81fa019c3b58959002a13841e7819b26821d8a10fc3f1029a40ea0c8c76b03ce0fc421580fd00ce001c18881af0b3e1e4c3b0821f228a194489686db24fa0d5424e8217027e04bc14681912e1a00549d890890469087e188876b03ce0fc421580fd00ce1e4c3b0859f092e05ac38a8fe11b1e46840cd828e83cf0c440f38b64843b2d5c490846b16c107de1c2800103e1079e0a981e581d632c45d6419b8ed60dcc10283e4832b07dc06641538dfa26d207ec6fd136a01b45f4836d01d61dac033831116ca0d24a589175105220ac80a900f27ba40c4641935f092e2f845e680b3016219542989669155e054c044841f01fa1e92075c1af128903a60748b4305ca2c62074c2db05ae2dda061c15b148502566ab8a4280e7125c29b4067800e1dac033807301d214040f780c302ca125c03490dd012a44ca061d23b2682456c03480c281d31dac34a84a908c635b2039c0670b42001c37e81af0ed601cc34a840b0a6a183425484fb0a72137c84d92cf077e04bc09880e92c360d74169407380ce168400386fd035e18bc3b585012ad20f3c66580eb082a029c30d8095077e125c293906d0c460f84a7e857f02e601cc0a384e3021a1c4c0748333024101ce24b86fd035e1dac09f8131132601cc8fb90e5250e04820b9c17303e104866ab88d8812b1dac005915b09a60252075c067000e1dac254842b08c6150c96781470262))) (q (ReplayFast.packedGroup 6 0x5d2043c76b023e0c4423083bf0856030400c403f823e140426995690ec61dac09b83a912b2332c10f401b823e14041e795690ec61bf40d780070ed60c4409f803f0032006c28e851f0a4213ec24e84d1089a021c083815b016e0ea497b8163214a421c0ff81a3166102de0ad811f0ec64b3c0f9810f1aae13c450f8a4512e627f460988d6807f145c65f84e68037047c3b18035027e14041e795690dfa06bc003876b0622006c1f883a91996087c00a80c91d2e052c8c884a102e60ccc08780b6803704fc3b584e3023e1d8c1888019007e00d428083cf2ad206bc00392cf077e15d49d88115046205b41338677046e2df453882db145a006c05495bd201a044200dc11f0ec64b3c0d78007044a080400d42db823e001c35384150ec60c4400c92cf007e14040d78d970aba54048c792cd29fa24c44ae842f0035099e08f80070d410806133929282db08c4003816d0402323208ac11f000e146c22686a6807f169483d401b9bea1cdc08f8dff0a0238641888c5318a23494708872d1c3a386c22681af0dfa10540a181451bc2376c01f84ab003626b416d84c3231e0f3c1ad906d10ba37543e180d902290b6e394872117a60bcc26390d1222e036460842d99c2a035c06d8d3e85af1f6ca5842d38866065c23e421d975a0c4416986fd13622504658821c85a711ac4a242bd867a03aa15dc4990d5a140a156c5b10bce432c8b442a19b0207747b6429f8b8645ba14ac295057e0e4c6714295985a0dbc611428f8842108c2bf83d300290a063b5828085131dac215426f87e217342364053a41a014ca7e4257868a24f20e7d21d0d4902f605e831f039d02f605e812b039e0cec7e841cf817a04ac6d682fb1b6504ae05e812b082e0c7c7ed412b882e372205ec071017a06641c98db2817b105c03883931b9101c60958f7900e2095c09580bd1976171cb579081255e0024b2e82e3086a09e4254917908720062038c12b1f86171c9578ec92d5e130c03890a31e5e095c1f880bd197609bc21983730e5209e48c78f87039e18540e582eb0d563f1c3a58fc8839f167497c8f030d56073c17542798ed603bc210938505b215fa137c26f00e1095e09580bd00e232ec11d8fc304ae09be19d8fbe84af06bc245869b1f9108ee9e7876b047613dc005800907b20f0c2b983b70f5213d205ecd0519ca166cad24071825636946de859b0b8e01c445783ba80e30fc42e3859b186232ecb57908121460a5c3b580091aea34e41de82e3086a10f46d9842b0746349c06b8cdf22f601c46e281cb017904ae65d85d9057e369461882a71b6604ac6e391dd1a9209b41f8843504b6428c7c38d7504ae130c3b587110a4e3b7c26991211aa509b62d295630776002c00493cf07860aea095c2a71b6630c465d812b1f0e09a677f825b04c7174498e823b07b2002427b425b87e210d415e412b854e36cc61885d919761aac09583f1086a428c6ba825709861dac38885271dbe134c1278d5284af2f4c97f84cd1aa504ae39b8c310bb232ec4438d63276612948518edf025635249e7876b0475093e395821084770a8475e4239846a3f8c15f8db8846b0a9c19d8dc0846708cc19d831f1fad08ce6d782fb1b7508ae22c84210cd9084635582ea83ef38341738e0883cf06fc7c441c9a14607b20dfcf810cf63e3a0d9c5c306e506a68c184d6833f0fac7a983931b0504ee20b8007037e06d40d981bf082e0ac48998017247612949848887036a165c0cf86950e521d443a5837f039606bc0d48eeb028e1bf4784829902763f4c18f8db6827704ec97d82110d5608ca0dfc417037e03b43b141bf882e001cb5741b38d2a34041b9419f8d2a4b7a076c0ed064e4202076c19b279e01a424b876b02ca07bc293829f0776401c00480ec8337059c1db83b90ae622bc2804195812e2f4a0c8c2e905ba2cc20bcc76b12b2135410f4047808e1fea0b6c37519f628ec08841638afe419411c414fa4de4b3c04c8304824b381439e8e1c823b06bc245410593da27e2074c76b01d2041408e85730b3655940a184130a1604cc2268372823b0414074927d00321dac09280ad029e1714a7882051c7a04cc184811c829f02b4092876b09be1e4c27d414d9e7e35fc78a89f71ed102b609286fd035e041493e8019000e1dac0a784e509be050c097849d0db60a4c0a681b30ed6137c24e86db08264b3c86092f7214a026493785fb0bbe054c4ae81a50159054e09481530e76058a0a9c1ff1ca2396c0fc8d30829f1d8493e85c5040a184c1848147023b04bc08e8412824b041400c80070ed60494226842b09f6142c28784df028620d457a8ae12e65049608280e924fa00643b58125029e1714a788133028604bc08e8182829f041400c876b09ca137c0a1849d0db60a4c0a6d2c10305049693e80070ed617cc0998ccb028604bc209811d09be46a429084fb093a041c347857f15c218b208ec76b09aa20d414992cf043e4302082c0e900320424003876b035e04fc29c850b09ca143428e8521093a17148788133089a0624209859b02da42c41df8e9727f25a3c97b40e9803204c417989e50a1605bc3c940818a621f8c25640198952019c226801900f2020423d80e9090a0b242e281312b4d03a63b585c708160194ad3817a8103006403380790952113437e876b035e051409f810d227e0b242e8840b00ca) (q (ReplayFast.packedGroup 6 0x8c00d80450036031406180b9009201a417780908093031406184a90dfa008c00d8887000a06bc3b5876100920b4c782877b016a0fe411d832d06460acc16481432d4502e6062831b0951024600d81af018a030c05484a9092e0244011800500ca1dac23e80b5017244fc0bd8143024903160028439082e0062048c1af000a02444ae40b78d424ba4a7e40918036008c04880b7082e066a05bc01b00d21134011800500ca1dac0b2808504760b24242851b217611e2048c005035e0244061838f016d030e0b284970046006c443800500ca06bc3b582870186140c27a813f0ae6138489f883707b2098c5f583290441030e3b5849702ca0a1c254888723ba16941f6921b00160884194832b2aea09b43b4847903c102de04884a90dfa00140d780a908fa02d405b80c300922722061c0230036477424b800500ca1dac06180b9106e050c12940c3892e006c01191dd07da0024005876b227e48540a183c304a6315c3d440b78046006c8ee8497000a01943b5875d016e02e490a8c5704d902e68ee83ed0016569c2bc85d10b8a109c3d48c4d0626314205bc023000a0acc1fc40b5892e0594011801b0a064c2c0f5869e8123006c0118045876e15cc1dc800907b20112011c023000a006c5f2807f86a62f32028c3110031008e039810d02ca125c25c801b0ed6008c43c817a80470e44039810d000a059424b84b9229e006c032876b07b20a543b1800f025e2eac21988371fc24dfc8c7400580361dac060851700a205945c984970046001425c8cc507220a5436686d30eb253e43849397044e1a7a011c5170ed617f40bd887909e9001600d80c10a2e014401188870ed600141ec87092e9244fa011c4970ed600245d583ed080e0eea002c051000a145c00d8065035e0b2424080b90286008c0e3812080a3145c00d805102ce06d400d85172766014203dc94d11b235744844051803603040db403f86ba234a002c0c10a2e006c002813f007e4abc02881651726125c24288790979014628b8045803606c201fc14300731d644c981b480470304305875913260e4444381f2800b00140a380c10036008c048860b23ba067a011c517007e008c01c403f800a051c3b580c10a2e006c0b28b93227e03948ee8879019d00e600283110dfa051c3b580ef0182145c036801b00ca06bc2a0819f06e203440d886910be203048409071052e2facb1880e700720e0410c4039a8a20d7403d82011ba1001628b8145093e008c37e80048047006c003923b0d2e067a002c01b062a0c343b580ef0182145c0d780230e9217c42fe84f3270a15fc18593f9202e0012011c01b0182145c0678069035e05140da849f09ee08ec969961b18c9006e1888b650036050c188811f028a00e45e6811f0dfa006c011803f016a26d416a835f000e1dac5f485312cb6535c9fe882901062eb497b93dc807f1bf44da86fd003606bc0668023023e0b5429d803f051214a473d8d4101b6535a01fc2d5089a563c5f440238046047c00d8143000e154410b844d023e1a9c35185ff0315008e188811f0036050c0a28039035e008c18082f312c224944ae894d1986242201cc49f0031008e00d81430dfa06bc08f83110046030428b860908360c5427992cf08c9008e0d783110dfa00fa00dc6fd035e047c3b58311003618242f9860d0032008c259846302de00e401fc8c31242250c4a386c7122500e60d786fd00662d940c8876b025204e48528051079e04ca019c039140200be4da9175105228c480a8549148e01ec9ff40238622006c304860d0dfa06bc0198023144200bc01c82d7140100e646b88b91196233436388da805f183408f844d016a00ba011c11f0036183401f8413079e00cc0878023089a0ad2011c11f0036183401f8413079e00cc0878023035e001c01c82b50d1e0d74123959324f643a493f4039823e006c306803f08260f3c019810f004617cc2ff86fd035e001c1888381056a1a3c1ae8edd2b2649ec93e8355002a438ca138bfe8067047c01f8413079e0c4400d8609003218342f985ff000e05bc14480e30a1e058c0e282b50036183408f85f3000e0c44304801902de038c2ff82890a1e058c37e81af005f0334bb188d28047047c01f8413079e0c4400d8609003218342f985ff0dfa06bc003876b0016586c0178147006652cc0848651007209640b782890a1e058c0e2835d018a3a0c7878ed51c3e3fbc6e68fcb008a008a01cc6090c1a047c087835d00fe02da017c1af0dfa047c01f961b08260f3c188801b0c12006430685ff000e04c409f810f0072030c017835c818753f4498822f01860ba416e89168187248c170890c8073586c01c802f29fa02de49888d71196233416f822e8073586c01c80a9016e19448968290816f0a4c1fd88d9010f0a946c4403f803617cc2ff8ccb023e0c4430480190c1a1bf40d7800708160efc96780e9001200c401a915b0ca204c4087803f0016586c1ae865107f6021c46c86f708de3ab44f540878ed6113420a88d9010a11e201fc60d0be617fc304811f0ed6137c8d4849d02c60d74856815311b1006e0d7811f000e1dac28087630036051c09884d309ba00fc05b8087075e00dc0f991f71aae030c0608758818700dc018800b0186194489686db05220a342be82010652109c8428415024a28b205bc11f0a0213743b185a509ce) (ReplayFast.packedGroup 6 0xe142d48bd3007a075c0ef8bd309961324025804f012e050c7a5404f821a0aec84e85d3028e15fc18682f32ac1012e7218f18807b132c2648d4d1b16050c84e8f18804f2f4c2ec8003004e4cc40ee8d7f099613246a6909d1b15009e00181af0bb206d41c88501026608240138d7f003a023c3fb82d12786015c02f803d1bda012c728402797a617640da84cb099204d46a68d8b213a35a4027817f011e009c6a1814100fa2c8c6bd404f809e16cc3f790ab078d04d600e80430406023a099c1af0bb206d4280843101520804063c4171bf102be8ba9033294d01ee0d78005043900be3b183850a0241c4002807b000e04cc03d8007082a1bf42168501035e00142e68135005e4714115402f885a01ec09a85010b9a1bf420a83f70ec60e1483881af062200140578223087a04dc1de8ccb105a0f3c8c7953f0ce61d5cb8682d50a5a031c998802e826f10b40029044818f06bc06341358ec6001482283be815f14043b1838520e206bca7e933111b101ee20a83f70dfa10b43b18501000a01ec822800520e216ac05785cd070a0efc11585ab0b9a06bc0028e210ce619b4b478181063102be2d0909b0a7a413c0c0838280f71f6c3b183850a0241c409a80af035e01ea057c62f014e1d8c2d083bf087620b484d83850a0241c400280af29fa153499880030032018402a8a3f0dbe040406d854f01e604f209ac0050267086c094d331147d042e02c86fd0279039e9e0801126b10396073810b0ed60392090c31112e6281446b8cb1143d047e188800512e22904b6e8a02823b085446c4115989e41c402e928523d9040e37181031d2e128c10f4111840a06cc26b41098b8e0dca035c64d032e01ac70941078aee55aa076c1a518bd039e3b58073076a03960bc816a81c70d7c07d40d3886232fc0a340c38ce607fc09a8d3b1cca39fc4fb8e468183001408e40b98ec603b42804053882e033c024d6af038500fe95781c28047141415885c72d5e4abc13c4019a1ba0efa002c0190092182408f841b007e0064024860901820c44075811f00a60b54180830d297641c41c2800507523b8c01140058092014c00c811f2976001405c845b018639c4069857b23a2012406080eb0032047c154845129f9034e024830d0602006408f80050dc643dc24840c38172006408f804900a652ec06083bf04f60aa40e084b481730124029830d0032182408f800528860ebc2bd88f30dc61242011c0d30045014e02480c10032047c27385a50c120c8201fc019007e012637e89b5016e014c3b3804901d60fd41a4802080a7014c05bc31116c902366ae89ac80a701245f48be506920f12024c00517a500fe306811f0ec600fc18a8172807f006408f8702803300145e98339016e00640298433011a489c00581af02ce1bf400480c9110e00340f580052d5e250c30580b9027a4264180803f213a012205cc1470e92025a05bc01900a610cc0469227001606bc37e80090192221c34b92b9044a0014b5780b70496394205bc31f05de346a046c053000a0064b57869b0385014e0028019086606d49e783ee804728044f78a1b11a627e41a6943280330064060800500465abc11940498bfa17c430580c128fa0b0420181bc804700640608005039e140200dc33b046a0a9c2668d508033001402481430196409cb57876300320f5c1ea921d279e002434e8643268202dc13d914f27423b8c517401980920014011831101965abc3b186fd05aa1134029808d003602dc813884918fa006205bcb1d24dd00660d78bd303da006200dd6af0c86487435040198032006a046c00501965abc04682a700e9023600280230092032cb57805307ee10540f7876302862f4c05b85a1087618e4af981b90471014e5e9813b035e02dc19c895c8093030c05c8049000a5abc0b940498a02030c2fa80b90046001402992c1110e12cc830808d0412444c086804921c9023601180c30172014c96088870dfa078c0d780e7060a4d0c231820f011a47e482680cd031d0236472911329fa40d49d0405381c6030c0d7802303d2039c157822501ca023437e8a7b07e2014a073c695046503960d782af0685038e01180e31c1a0c7c69140e386760bec69040c583ee0bec0cc8e06814b029415381991c15030e00280c303ea0ac4061c0cb000a409c8bd80c51aae4b041c2810d0185031698e917b145a056c8ee80c3a5fe051a05cc00503ea0ac205ac0591ff902561f8845881230ce45e9404985761c72011c023019501161fb919080670bec19d8d911ade07346af4023800a008c0d7944a8047001401181af17d60f5a011c643000a4874b5786a08037095c1614019835e074419c81fe800b1dac00d8065000a008c02283f1086612cc23186fd087201a400c92c100920244a018031087a0264b2e83bd2a7e06d400a805500b6072428d81af006607446b28d5704720c5c39693c503fd00ce0d7803281230124011801b008a10cc002876b08c610e400c92c1000e0892024c0230036011421980050ed6118c21c801925820fc400384b30092483497b8091001202d40a180b921020f6485181f302ee025205cc01b035e01141f884330dfa001c00280230ed6118c21c8019009212cc90692f70122586c96094fd055e239205ac76b1d210246032876b077a256428d84e2809306bc018968f2cba0ef494081b4808b)))) (q (q (ReplayFast.packedGroup 6 0x4e3c037c1af2d1d005e21886030b32165c2ff840b02a21414766847700e2108c2c0802b098610a400b800318c20be4253806f074101c60e591cb20e21e4c38c93b8805706bc05140158002018c21883f10396028404c8071014e171cb9385051d9a3ffc23b85250a465c6c2bf85ff002a472c02d9071189e4b6407885b70f25005621884771d9a0264050802b079e005404f839706b9027e2ff80990142072c3c980f106ba49f418b402b8bfe10c423b809f01420c443c980ab0ee60e7c01582428157289c3c981d510c603b2053c0710096018a038c00100c6102c1f88431014202641d4843d00e2472c99840718ed655a41e78ccb1411000603183f10396009405e83ab24de032421e809900021dac1e78a088003072c05e926f0192114403180ab014e4b6c1c28cf707560ea41d38001004a037c04983dd23a200442518071000a0c3406d844907324642038c07119b20c1c62a84750ce5037e04f84310b9a0f4406f86fd2166091c29d8c6a8193072c05e926f00c60ea421880d3079a0f4406440d387e215fcb938d988193072c05e926f00c602ac0538cf7070a0eac00084311c424ec40028311035e0c3437e814301a640a406481fd2112036e3c992ca819306bc0648247034a31aa069c31107e24bdc90683e9002902f60e5806308621d8c055c43107e2171c205859d0afe10847ff93b70a0d029e03184310ec6000478c40938afe40b40ce40718872119a031c01b033e428c0e596af0b8e1dac038859d00c60d74047c4832a3501c630b84bb0c29018e00d80d080830014084401b8396006cb57876b0081006e0d7801b088600f200dd0a3011e01c406f80631b024cc485181cb1e3200dc960915519ee11ec98e92ff00362f4a038c09303960e6c03890a31e32001495d80a708d200dc0ce915519ee49cc938850308f6145442492ff18d605a48a98417037d029e85193308127428c049408fa146023c049c5a92661023e9078009002248743b590a32d7a0ef41478399217d01f63408d8480eb06e47ba4041a2f612ec451403d830e01d201dc03b000607640ed8d828077000cac68d7a805f104c15840278516350a00ec7290bb206bc013802f007600f403e8763014e024c00193310b12007404780410155023e49893c30f760b44720887d011d024e1c2803724de16a4967830d24a60d54230810d090e494424d93450216051a047c589003a536c04785b50412024c0548de6814f029c2ec807d0ec606bc01e802f004e0014838805b0baa000407a82990dfa10fc00181dd003a02f433f88d901b211ac1669013144502f63948f4125f60aac7b98cbf1d25029e2ec807d0ec606bc01e803b005e009c0028941014e02ac000800303ba28fa053c005014e00f2055cf1701b2036c71d92c51bcd029e0eb8a2a80fb105c2ec802700761024027803d0e523c8c1ff8f5c80bf18bc99192dd014e149a027d071239609cc7c2403d800a009c017803b009e017c2ec803d0ec5017e2ec84091b02040434081931b09013e01781af000a013c10e8d80809f001401d80270e5217642048d7d0b0e0da46a1804f07be16c42da8d8b1ad241c438691ca809f21ec817834f068e130c25391cb1b124b54094403b805e06bc002848b030d00be017803b057e306a01dc02f009e061c22180bd004e428c22285d90076307c68d825b00be0e1413a95de80bf000c11293310416276201dc2bf005f013c1f88027035e176421883ab075200bc186803b0ed60f341e784372a2649f4665841d20e20a3c78c918f0a4e134c082403b8bb2009c02783a9005e0c3421886fd035e223c26d8429000a472c78c805f0dce174484681a7023e00449ac807d00760fdc6c68f772ec60bfa01dcccb07e200ec293904700ad01f605386811965017e8e5830d04be10c444787290eb21d5c367807d07ee017c6538cc71836222464b405f88621bf41d481af00760f442e6805700bd01f660f8cc919322224654405f87e2040c8f8814680af10ec21e829b031900ee1f88ccb07ba15fc008842129d900be02783a907561764218888f004e00ec017907100b6175417a90cf07ba0fc4055870d2e8d00be78c84310622223c02f8a07005e130402b8757059e1b8c02c857b07b9017e218888f07e21d64144805793265dac846403b809e009c39485d9061a0c04838838500064cc42c4803b1b1a3c8c15f801d008316d4020812729b5013e2ec83eb009710c43b14043899a093a01dc74d0e8e009c1809071061a0c442ec8145082e0e241c29331030e4f941d5802f140d009e2ec81af0a0206d4218803b004e1bf420b8d8d1e9a1cf40ef8120804f009c26185d9036a14042188391082e050c16492cf000603dc025801d1ed616cc02183c91082015a025c5d90a0200f620b8d8c807717642808417007a050c2ec8391007a0c341c28003036a1ca4013858909860d3c428887d009607746bf93312d3a13943a1833f1b1200ec163404ba9b616cc7b5403d804e5a7403685d9036a1404218839106221bf43ac875b01a6427478c8a010fb606bc188811d1401009e2ec81b50a0210c41c88027006e0e1420b803d061a494c3ad403d807a176428084170dfa06bc5e981b5086205f409081430e7a3d3201ec5d90722009c1c2850108d216a45e9803d264a35fc0a181d7012e013c78a403d8bb20e44280802708d2) (q (ReplayFast.packedGroup 6 0x6bc24580b8804b1d440a18008803f0fbc01f8009817e007c00480bb0036033c0348268803730e415f8d088013007c0678ec7006a13345e9876b09ca138c89f849d08d2210c0ac812b004a558c812801b0012428c90780271b8635e42aa85830e620ab2013c2bf1e1a387479d858f04160372012c035099a033c3778025004d00d66e782bf1ff1009e01382bf1b9a359c6a592990309009e7fb8f0d1c3a3aac1058184804b3af400d90a3004a0afc79d82111fed00966e18dcd008635e200fc01f0782070c0028ec709962f4c0c484e505921d24106401f800a3b1c00f8025038600d401b8ea51e0e01145e9834b040a009cb3d40459d8e0624272809d004f1d040e587d11fb9009600f8009213d007e012801f072601243b584c303864ab46a080050212171c0348ec7004e16643a787410c2a44fc9c292830396205c6e78d9d0e52011c2df825f224601846a54027872601243b580050386042407784c318721ca42e381af00d23b1c17684a706a2215433a848b21460fc413c80011af2463c8b48dce804b00140128109031208141a58bd2804b3b1c7b592270b361184b2e8443086a4ae42ec800508be06bc03492ad216e5abc142876b02f6125c1718aeb0fea1c340a48c65194a21d414e89410ca6246c44688bc803f00140d7848b000a070c0848729255a39bc7638da70b8e33a403483f121465abc79884c30ed609e48c780ef0a4e3f34000849322d20a8c175880110061aac88f902f05a24ebc1a88405010100668c7908c802f1dac27f4015a10a169429387a92c41004e6dc84c91b51004624283952cd64bda000c001002610c40178013086200042808013086200442d481cb24de005c0698015070a00dc01285c50b920064181825105e60b2c90c8331004d00660008005062206bc00880250b5200dc0e5926f00260e9c00a80170862034c1c285f701d200642e485c50b86007c96194fd0f3201347c6401f80020c4400984310dfa00442d48025006e072c93783a7002e034c1c285f701d2006400f83808077385416c8dd901b234a200ccbd30b8a1124a7a833124e2025c8f78018802f005400983a70022072c9378385006e16a41f884310dfa00941888005000210f4109803b0a02005c19880270702112426d80ad0856149c5e9809b094603cc04b4027886200146ad82f30ce6024c47985c9059e048c096970c802f004c2188001039600442d48005007614041c28037004e19cc00b809304a20bcc479962c804f112426d94f6802f00ec0e5801308620adc00080110b5206bc002850124de00540fe838504be0e9c01b83f10dfa005c339895901262f4c47985f70286053406180270992057c2768e5b0236245201dc011039649bc10985a9002a0e141f88013086200940028001060600ecaa182490a02502400b403b802610c40008501003f0df41988011004a072c1c2926f060600540fe825f006e16a41f8801308620014000801721d625641238bd312d248dc394830d029a009c0fc8f4b03a63c8200bc01717a643dc04b40178512026c272401580260e9c00881cb24de0e1401b85a908621bf401281af0002431406680ff03f6140412e8015029e40d400b8241012623cc2238194802f00140e5824512d20c340a3801f2792306a00ac013035e10c437e80cd002200940e5926f070a431407f825d000214040029727000e170c47985f717a6413480f925a8027004c00080ca8027004400081cb002616a41c292c124de105c0da8005040e1864140902d03524362009c0010305004600a800107e2005c008828917a6004c01d874906ba1d240e5909d0006176c0ec8d7f0996353201dc001002e00441f882890067496c5e940279afe13246c54013839600bc2cd800529d2546a008c001004e005400b802f0b3600140e5809b00220014017859b039653a4309835d0066004c5e940338286111a009c143012d004600a81cb000a000400b802f0b36026c01383ab06ee06bc26d85f72e361d44019801324ae004414f83e3047e08f4022968f0abe5a7401d4045a7ce026402e852b021d00ee0d78bd3002e072c00a80272e3600cc000802f0b360ddc1d585f7000a026c009801107c6088c11e823f24ae332c04b95430246128c022401383962754a3e8194802306bc0e5902d03760004017859b1996001404d9257254a001c1fb80190946004c008805d0abd00ce1b28014804f00540008017005e166c00281cb0c3218542e482330ea200cc3d74017802a00040e58431002e009c01d8bd300ca04bc2af8005039610c430c8363038500ee00a8431002e130c02940278396001421880172cf613942188052802f00140e584310b3618542e4835d000a072c218859b0c2a172404740158002140421881b48003009c00085d50396018c00a8005002e4cc2013c063004e0ea40e58015000a005c000843107e215fc210933100e21162013c063002a072c002804b002f171c205845308ba1084b8d9242802b00140d780630862005c00080150ec6114421e83a9074e50e40e5803b07e24cc417a91cb00b617548388c4f15ba4b5ca9f8f11214a051427780f52bda000c150802700fa23940b0890480fb08b403e8782804f2504581802704d6021a00bc31100c6102c2e38015000210c41f881cb002e15fc7ff86390c260d9c038c0072395005e2058431002e) (ReplayFast.packedGroup 6 0x4ea4f85f701fa183c09881c70026016c22b924f2b2a0d7451740138c1e102c0588034801701ec001800d000a002c00a80130816016400c8131271d0066001800d000a002c00a801300b2102c3a2874b0c1e1d449c7907109861cba009c003001a00140058015027e1d2c2fb860f0ea200bc009969d025e033424b81c7259e1ebc7758293189627d2009cbd300060034002874500263d7c0fc8f74802b1d2c3a2875100f6005418e84e517a5005600d8019293e015400a8bd28033102c307938f098601e400c80c30159006600c81468037102c2fb860f017e0f740a3802d098601e400cc1150e5d005601d84cd1a9e38b402f8dde801700fc001800d000a1d443a580d1057a221c0b381eb1dd62e4c6258b06800b0034001803f000a01a405c801b085a10540da81ef0ec6002c00a875700c2470c2588146802b14748ee81a10029002e3b181ef057a011405480bd084201ac070838d00be36d42e6806c800b00342168415000602dc00c8143027e106c20c8059000a002c00e80710752009c9d880290a461d942f580b30ead00a60278e2100ad009e0798026803b10540a1813f000a10b45e981130039002e002841900b2106c216800b075e00c41d583b107ba15e42e884270186012405385eb0141009e13284a30d5e012200ec01d192203ec049401d9356323c4d440058832016420d842d01fa134cab484dd009216946658029003a00142be86cd077e002c0188427014e027a002c5a51996007403d81310fb6044c2bf8027075e00c401b86e327c60d2400280810a922fa2013c9592762035a00ec3ab01b2256200cc00d000602dc01f80270836106400c81730132051c8ad842d003a2f4c02180710072011c024811525aa01da023c6e70e021f6c0428349008d02162a38349193a0e2c040809b1056046481894a7165d010e65f83490eae1b9c1878bc680732f4c2168071000200965128a3112da1524021401d819200d403d401980060094013841902e6106a006c00300663ddc1f8807a8007000c20b8431010e003495781ac801b006c20b8038800703040018019081e102420b8401010a007400683152d5236541fe92cf095e028a00cc0c10006103c2048417007e0214666801d001a079c18a96a91b2a07c48a092cf0ba64b7405d4003882e000c00c801d07220c542464043808603aa022c04527a101ae0d7829a802b011400a4005800a06bc0354057835e015a06cc045043d035e02280f881ab001413740d3800a0442067c2ef01d5033602282828193011407740c7808a13fa010c02101d500ee01d80ea818706bcb0d4085810a03aa05fc1af17d502f60229190817701143d440b3808a57ca058c0452bf502b6a7e80ea8157509407540a9808a4372053cc0d01d5028e0229396814301148f8409f808a421204ec04509c5022e04580ea8137035c075409988d603aa047c1af015101b6002866c80cb0014326405f81aa03aa027c0450a4d00f60028792806701142154019816e00fc00180330182105c2008391007a03ac00280452d520f3c26882f700da0214666805f0032023c0f3403d8006105c00e4033808a030420b8e790eb21d4c0a2814306020c341c8804f006601b403980ef0fb606bc08e86e30b4e3b8a019d1db0eb1000e0608417081a000c01984e522762f4a019c045035e000c06085f70c0610340b8860f0bb2105c200845f016e00fc3a087f50e9200cc0a3803d216209c4b4e80650152026ca288d8d06c20802032c349091220bc3d886850d0e194c31793f8807b011428e8276800706bc06085f702e2183c20b80b70286000c098812f0fb6071c15a811c806730e467480651a2d00a60d7804520a200f2006cd8d1ed607e47ca4003827e050c060840d082e10045e98003013e12fa001c0eb010a01140d780eb018217dc3018ccb081a183c001800d2c363c24019935927c242741628527272e18ac126853b1cb9000e04e8bd301821034307809901423d346c68e9f00063dac0148f5c814349ecac98355268a027e3a0925a813303ac0d7813d013256f4a62409d81d606bc5f5963d2989026e0638dee80cf001403380e5082e021a04cc1af1d31024ea5880ea811f0014313866c811306d4043899300b2483c26b405d808a0e9c27f84db086202243b6808f00ba024c2cc841a8127011436e9409021a0bc4179885880bb00142bd92e512f2017420d408f874e10c429f92590c8a1042044c04506f20e9c218902d0cb6538c27e871708365c9c2cc853e810f011427f8008802f005c004408182ae0982024c311009101f6218822880cf0c44033402983b200a2038c431111d019626c839280c70594662406189a2039a02ec0051d39016e1f88ffe80a70014546404d800a041a025c16509710126002827c808b0c440224047861e26da022c045088226d2022c04508922fa2022c76b17a62d948ba81551051010e24a836d0ebe45d4a5883490a6220a4415901b15f640542849031016602c49af815d294e195408b80891e6500fe0028be0807b41b4293401d803a3e02013c301062a1404838830d0ec60e149988a2e804b00747b6401b803600940da401b8036009c97f84170011009e012803c80370c5400d84170ed6009c0a180ef006b00045174027804a02e200dc025000a009c3b583f1085601a400480cf09a610d400d8526804f))) (q (ReplayFast.packedGroup 4 0x545e989bb004200043b1938f18e24e8415c80270932018c0258b3315a63f84b15402788623d14b93805a80030e9c2188027000227e402e8a30804f006c026841a804b2f3400d800d22ea20ac8188311004610c4a53808309d600945e9800708ba025418292f7075610844ac809d15ea00f2012c4ed0005008e006801d8036000c20b801d17a6014403f401d8672000a006c01d0036031c00640118006006c00880d3057a06aa00ecbe900060c445b2834922ea0f144148bd3202a309c00b401b8e52000a00cc08b14cd0056089813f27e601cc5e940038dfa000a009c02f21021d8a008c41708620032001c00317c900360698088801720a42a49160800b1d8401e4003816e00fc001800d085a00143a887450e96002c0098015098603f400c8131025e004430785f7038e1cba008c023255e004200cc0fd09ca02742678ecd0816083200ac0b7007e000c006842d000a1d443a2874b0016004c5e98075016e00fc001800d085a00143a8874b001604fc00a80b5019500560898bd30c1e180c00c4013857a183c301801317a60054089813f00334f9479283ab01c60094000801904aa594200ccc8f011a262200acbd3057a17dc00a809701aa472c16783a513da2adc59a80ab1319005615e840b012d004e2fb80fd002609e4272840b0a09) (q (ReplayFast.packedGroup 3 0x6c0008003001a031c0028009000e2d92004c01b018e10c403383a700fa4e3c13f800f0055001e000800701162a3a003c0af1799000e00380c10006111420b801e8007001c0608001082e000c045801900a60d7c008800922ea002c54840038006105c06080910006004c0928143002d004e00d80411c1e0c7c6954007800e000400a801d08ae01bc009401d811e033c00d80c50082029200ac015003a00ca00ac3f102ca066a003c003002a001c04840158002105c00a80330182110c00f401587e20192000c001001b079405b4001816e000c00d834906be0c440118431001a00148ba8829202a00941d380670a66) (ReplayFast.packedGroup 0 0x37e89b50622)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39692 : (runProg 6 (evenMask 217) (s39692,get4 s39692 0) p39692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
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
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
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
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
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
  have good : Claims4 f s39692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),(R (R Z5365 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1835 44),(R (R Z5864 u62 62) u126 126),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2667,Z6987,Z2667,Z2667⟩⟩,⟨⟨Z244,Z3811,Z244,Z244⟩,⟨Z1348,Z5477,Z1348,Z1348⟩,⟨Z2073,Z6252,Z2073,Z2073⟩,⟨Z2852,Z7170,Z2852,Z2852⟩⟩,⟨⟨(R Z483 u12 12),Z4827,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1449 76),(R (R Z5625 u39 39) u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6626 u64 64),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3029,(R Z7521 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R Z906 u17 17),Z5224,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1604,(R (R Z5759 u62 62) u126 126),Z1604,Z1604⟩,⟨Z2522,(R (R (R Z6821 u24 24) u68 68) u88 88),Z2522,Z2522⟩,⟨Z3296,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1142 u88 88),(R (R Z5388 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5988 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z7040,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,Z3856,Z292,Z292⟩,⟨Z1370,Z5503,Z1370,Z1370⟩,⟨(R u109 Z2128 109),Z6432,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2889 u88 88),Z7240,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4851 u39 39) u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5669,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2324 109),(R Z6722 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3048,(R (R Z7576 u24 24) u88 88),Z3048,Z3048⟩⟩,⟨⟨(R Z934 u81 81),Z5273,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1735 u33 33),Z5787,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2554 113),(R Z6840 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3319,Z7707,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1194,Z5414,Z1194,Z1194⟩,⟨Z1961,Z6046,Z1961,Z1961⟩,⟨Z2773,Z7098,Z2773,Z2773⟩⟩,⟨⟨Z332,(R (R Z4776 u39 39) u103 103),Z332,Z332⟩,⟨Z1403,(R (R Z5534 u39 39) u103 103),Z1403,Z1403⟩,⟨(R Z2188 u108 108),(R (R Z6480 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2962,(R (R Z7339 u24 24) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4879 u39 39) u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1499 93),(R (R Z5703 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2385 45),(R (R Z6747 u64 64) u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3080,(R (R Z7635 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R Z983 u81 81),Z5300,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1765,(R (R Z5812 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R Z6872 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3357,(R Z7747 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z148,Z3735,Z148,Z148⟩,⟨Z1315,(R (R Z5452 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2041,(R (R Z6124 u24 24) u88 88),Z2041,Z2041⟩,⟨Z2817,Z7119,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z381 80),Z4801,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1422,Z5585,Z1422,Z1422⟩,⟨(R Z2237 u108 108),Z6536,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2996,Z7498,Z2996,Z2996⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4903 u62 62) u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1557 29),(R (R Z5728 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2471 80),(R Z6800 u68 68),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7654 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1017,(R (R Z5332 u39 39) u103 103),Z1017,Z1017⟩,⟨Z1819,(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),Z1819,Z1819⟩,⟨Z2647,Z6926,Z2647,Z2647⟩,⟨Z3456,Z7805,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,Z5373,Z1095,Z1095⟩,⟨Z1845,(R (R Z5872 u62 62) u126 126),Z1845,Z1845⟩,⟨Z2671,Z6993,Z2671,Z2671⟩⟩,⟨⟨(R u14 Z258 14),Z3823,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1352,(R (R Z5481 u39 39) u103 103),Z1352,Z1352⟩,⟨(R Z2078 u103 103),(R (R Z6356 u24 24) u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2867,(R (R Z7215 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4836 u62 62) u126 126),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1453 76),(R (R Z5631 u39 39) u103 103),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6670 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3033,Z7552,Z3033,Z3033⟩⟩,⟨⟨Z921,(R (R Z5239 u39 39) u103 103),Z921,Z921⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R (R (R Z6826 u24 24) u68 68) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3300,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1146,(R (R Z5392 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1924,(R Z5998 u68 68),Z1924,Z1924⟩,⟨(R u113 Z2720 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3868,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1383,(R (R Z5508 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u44 Z2151 44),(R (R Z6452 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2893,(R Z7271 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4860 u39 39) u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1487 93),Z5673,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R Z6729 u68 68),Z2329,Z2329⟩,⟨Z3052,Z7582,Z3052,Z3052⟩⟩,⟨⟨(R Z957 u17 17),(R (R Z5283 u62 62) u126 126),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1750,(R (R Z5792 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2558 113),(R Z6848 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3324,(R Z7711 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1198 u88 88),Z5428,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1965,Z6060,Z1965,Z1965⟩,⟨(R Z2782 u126 126),Z7105,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z348 u103 103),Z4786,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1407,Z5556,Z1407,Z1407⟩,⟨(R u44 Z2197 44),(R (R Z6488 u24 24) u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2970,Z7357,Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4885,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5708,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2398 45),(R Z6759 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3087,(R (R Z7640 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z5310 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1789 u33 33),(R (R Z5819 u39 39) u103 103),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2605 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3393,(R Z7762 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z164,Z3761,Z164,Z164⟩,⟨Z1324,Z5457,Z1324,Z1324⟩,⟨Z2045,Z6184,Z2045,Z2045⟩,⟨Z2828,Z7126,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z408 1),Z4810,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1431,(R (R Z5596 u62 62) u126 126),Z1431,Z1431⟩,⟨Z2241,(R Z6566 u64 64),Z2241,Z2241⟩,⟨Z3003,(R (R Z7503 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨Z776,Z5198,Z776,Z776⟩,⟨(R u29 Z1567 29),Z5732,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u108 108),(R (R (R Z6806 u24 24) u68 68) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3234 u64 64),(R (R Z7658 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5340,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u44 Z1823 44),(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2651,(R (R Z6971 u24 24) u88 88),Z2651,Z2651⟩,⟨Z3463,Z7813,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1119 u24 24),Z5377,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1865 u108 108),(R Z5958 u68 68),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2675,Z7010,Z2675,Z2675⟩⟩,⟨⟨(R u14 Z264 14),Z3830,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1356,(R (R Z5487 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2082,Z6388,Z2082,Z2082⟩,⟨Z2872,(R (R Z7229 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R Z510 u78 78),Z4840,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1457,(R (R Z5652 u62 62) u126 126),Z1457,Z1457⟩,⟨(R u109 Z2316 109),Z6696,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3038,(R (R Z7567 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨Z926,Z5257,Z926,Z926⟩,⟨(R u80 Z1638 80),Z5775,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2530 49),(R Z6830 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3311 u126 126),(R (R Z7685 u24 24) u88 88),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1169 u24 24),(R (R Z5396 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1941,(R Z6012 u68 68),Z1941,Z1941⟩,⟨Z2750,Z7082,Z2750,Z2750⟩⟩,⟨⟨Z302,Z3882,Z302,Z302⟩,⟨Z1391,(R (R Z5519 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2171,(R (R Z6460 u24 24) u88 88),Z2171,Z2171⟩,⟨(R u113 Z2928 113),(R (R Z7320 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4868 u39 39) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1491 93),(R (R Z5684 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z6736 u24 24) u68 68) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u44 Z3060 44),(R Z7596 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z967,(R (R Z5288 u39 39) u103 103),Z967,Z967⟩,⟨Z1754,Z5797,Z1754,Z1754⟩,⟨(R u49 Z2577 49),(R Z6857 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3335,Z7721,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3691,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z6078,Z1969,Z1969⟩,⟨(R Z2786 u126 126),(R (R Z7109 u24 24) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z352 u103 103),Z4790,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1411,(R (R Z5563 u39 39) u103 103),Z1411,Z1411⟩,⟨Z2229,Z6500,Z2229,Z2229⟩,⟨Z2982,Z7375,Z2982,Z2982⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4891,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),Z5714,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),(R Z6773 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3096,(R (R Z7644 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z993,Z5315,Z993,Z993⟩,⟨Z1801,(R (R Z5824 u39 39) u103 103),Z1801,Z1801⟩,⟨(R u113 Z2615 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3417,Z7771,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3765,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1335,Z5463,Z1335,Z1335⟩,⟨Z2049,Z6200,Z2049,Z2049⟩,⟨(R Z2836 u103 103),Z7139,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4817,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1441,(R (R Z5609 u39 39) u103 103),Z1441,Z1441⟩,⟨(R u44 Z2248 44),Z6580,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3012,(R (R Z7508 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u80 Z813 80),Z5204,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1581 93),Z5740,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6810 u68 68),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3245,(R (R Z7663 u24 24) u88 88),Z3245,Z3245⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z5346,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u44 Z1827 44),Z5847,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2659,(R (R Z6976 u24 24) u88 88),Z2659,Z2659⟩,⟨Z3489,(R Z7817 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3582,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,Z5381,Z1138,Z1138⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5980 u68 68),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2679,Z7024,Z2679,Z2679⟩⟩,⟨⟨Z283,Z3850,Z283,Z283⟩,⟨Z1360,(R (R Z5492 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u109 Z2115 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2880,(R (R Z7234 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z531,(R (R Z4847 u62 62) u126 126),Z531,Z531⟩,⟨(R u29 Z1468 29),(R (R Z5661 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R Z6712 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,(R (R Z7572 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨(R Z930 u81 81),Z5261,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1654 u88 88),Z5780,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2550 113),(R Z6836 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3315,Z7692,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3633,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1190,(R (R Z5406 u62 62) u126 126),Z1190,Z1190⟩,⟨Z1954,(R (R Z6026 u64 64) u68 68),Z1954,Z1954⟩,⟨Z2763,Z7093,Z2763,Z2763⟩⟩,⟨⟨Z317,Z4768,Z317,Z317⟩,⟨Z1396,Z5525,Z1396,Z1396⟩,⟨(R Z2183 u108 108),(R (R Z6472 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2942,(R (R Z7334 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z557,Z4875,Z557,Z557⟩,⟨(R u93 Z1495 93),Z5690,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),(R Z6743 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3067,Z7620,Z3067,Z3067⟩⟩,⟨⟨Z971,Z5292,Z971,Z971⟩,⟨(R Z1760 u97 97),Z5802,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2587 49),(R Z6861 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3351,Z7733,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3729,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),Z5443,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,(R Z6100 u64 64),Z1974,Z1974⟩,⟨Z2802,(R (R Z7115 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨Z360,(R (R Z4797 u62 62) u126 126),Z360,Z360⟩,⟨Z1415,(R (R Z5570 u62 62) u126 126),Z1415,Z1415⟩,⟨Z2233,Z6524,Z2233,Z2233⟩,⟨Z2992,Z7490,Z2992,Z2992⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4898,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1553,(R (R Z5723 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u44 Z2446 44),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R Z3103 u108 108),(R (R Z7649 u24 24) u88 88),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z1003,(R (R Z5319 u39 39) u103 103),Z1003,Z1003⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5829 u39 39) u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2628,Z6899,Z2628,Z2628⟩,⟨Z3451,(R Z7786 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3794,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,Z5472,Z1343,Z1343⟩,⟨Z2068,Z6240,Z2068,Z2068⟩,⟨Z2840,Z7150,Z2840,Z2840⟩⟩,⟨⟨Z459,Z4823,Z459,Z459⟩,⟨(R u76 Z1445 76),(R (R Z5615 u62 62) u126 126),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 Z2256 44),Z6606,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3023,Z7512,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5211,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3260,(R (R Z7673 u24 24) u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5355 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1831,(R (R Z5852 u62 62) u126 126),Z1831,Z1831⟩,⟨Z2663,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2663,Z2663⟩,⟨Z3496,(R Z7842 u64 64),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),Z5369,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1836 44),Z5867,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2668,Z6989,Z2668,Z2668⟩⟩,⟨⟨Z247,Z3813,Z247,Z247⟩,⟨Z1349,Z5478,Z1349,Z1349⟩,⟨Z2075,Z6286,Z2075,Z2075⟩,⟨(R Z2861 u64 64),(R Z7171 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u76 Z488 76),Z4828,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1450,(R (R Z5628 u39 39) u103 103),Z1450,Z1450⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6628 u64 64),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3030,Z7526,Z3030,Z3030⟩⟩,⟨⟨(R Z907 u17 17),(R (R Z5227 u39 39) u103 103),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1606,(R (R Z5762 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2523 49),(R (R (R Z6823 u24 24) u68 68) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3297,(R (R Z7678 u24 24) u88 88),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),Z5389,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5990 u68 68),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R (R Z7041 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3857,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1380,Z5505,Z1380,Z1380⟩,⟨(R Z2133 u97 97),Z6436,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2890 u88 88),Z7251,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u76 Z541 76),Z4856,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1484 93),(R (R Z5670 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R Z6723 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3049,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3049,Z3049⟩⟩,⟨⟨Z936,Z5274,Z936,Z936⟩,⟨(R Z1736 u33 33),(R (R Z5788 u62 62) u126 126),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2555 113),(R Z6842 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3320,Z7708,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1195 u88 88),(R (R Z5415 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1962,Z6052,Z1962,Z1962⟩,⟨Z2776,Z7099,Z2776,Z2776⟩⟩,⟨⟨Z340,(R (R Z4782 u62 62) u126 126),Z340,Z340⟩,⟨Z1404,(R (R Z5540 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2189,(R (R Z6482 u24 24) u88 88),Z2189,Z2189⟩,⟨(R Z2967 u62 62),(R (R Z7340 u24 24) u88 88),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4880 u39 39) u103 103),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1500,(R (R Z5705 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u45 Z2386 45),(R (R (R Z6752 u24 24) u68 68) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3082,(R (R Z7637 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R Z984 u81 81),(R (R Z5301 u62 62) u126 126),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5813,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2602 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3359,Z7754,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z160,Z3756,Z160,Z160⟩,⟨Z1321,Z5454,Z1321,Z1321⟩,⟨Z2042,Z6138,Z2042,Z2042⟩,⟨Z2818,Z7120,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z388 80),Z4802,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1424,(R (R Z5586 u62 62) u126 126),Z1424,Z1424⟩,⟨(R Z2238 u108 108),Z6546,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2997 u126 126),(R Z7500 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u80 Z757 80),Z5194,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1564 29),(R (R Z5729 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2476 80),(R Z6801 u68 68),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7655 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1019,Z5337,Z1019,Z1019⟩,⟨(R u44 Z1820 44),(R (R Z5834 u39 39) u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2648,(R (R Z6947 u24 24) u88 88),Z2648,Z2648⟩,⟨Z3458,Z7806,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R (R Z5374 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1847,(R (R Z5907 u24 24) u88 88),Z1847,Z1847⟩,⟨Z2672,Z6995,Z2672,Z2672⟩⟩,⟨⟨(R u14 Z261 14),Z3825,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1353,(R (R Z5483 u39 39) u103 103),Z1353,Z1353⟩,⟨(R Z2079 u103 103),Z6360,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2868,Z7219,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z500 76),Z4837,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1454,Z5635,Z1454,Z1454⟩,⟨(R u109 Z2313 109),Z6680,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3034,Z7554,Z3034,Z3034⟩⟩,⟨⟨Z922,(R (R Z5245 u62 62) u126 126),Z922,Z922⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5767 u39 39) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R (R (R Z6827 u24 24) u68 68) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3307,(R (R Z7682 u24 24) u88 88),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1147 u88 88),(R (R Z5393 u39 39) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,(R Z6000 u68 68),Z1936,Z1936⟩,⟨(R u113 Z2726 113),Z7057,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3875,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1384,(R (R Z5513 u39 39) u103 103),Z1384,Z1384⟩,⟨(R u44 Z2152 44),(R (R Z6454 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u49 Z2895 49),(R Z7282 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z545 76),Z4861,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1488 93),Z5676,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),(R (R Z6730 u64 64) u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3054,Z7585,Z3054,Z3054⟩⟩,⟨⟨(R Z959 u17 17),Z5284,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1751,(R (R Z5793 u39 39) u103 103),Z1751,Z1751⟩,⟨Z2574,(R Z6850 u68 68),Z2574,Z2574⟩,⟨Z3326,Z7718,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1199 u88 88),(R (R Z5429 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1966,Z6062,Z1966,Z1966⟩,⟨Z2783,(R Z7106 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R Z349 u103 103),Z4787,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1408,(R (R Z5559 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u44 Z2198 44),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2972 u62 62),(R Z7361 u64 64),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4886,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5709 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),(R (R Z6763 u64 64) u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3089,(R (R Z7641 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨Z989,Z5311,Z989,Z989⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z5820 u39 39) u103 103),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2612 113),(R (R Z6880 u64 64) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3395,(R Z7767 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3762,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1327,Z5458,Z1327,Z1327⟩,⟨Z2046,(R (R Z6186 u24 24) u88 88),Z2046,Z2046⟩,⟨Z2831,(R Z7127 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4811 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1437 u12 12),Z5598,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u44 Z2243 44),(R Z6568 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3005,(R (R Z7504 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5199,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1568 29),Z5735,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R Z6807 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3235 u64 64),(R (R (R Z7659 u24 24) u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z1037 u88 88),Z5341,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1824,Z5840,Z1824,Z1824⟩,⟨Z2652,(R (R Z6972 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3464,(R Z7814 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,Z5378,Z1127,Z1127⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5964 u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2676,Z7011,Z2676,Z2676⟩⟩,⟨⟨(R u14 Z267 14),Z3843,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1357,Z5488,Z1357,Z1357⟩,⟨Z2083,Z6392,Z2083,Z2083⟩,⟨Z2874,(R (R Z7230 u24 24) u88 88),Z2874,Z2874⟩⟩,⟨⟨Z512,(R (R Z4841 u39 39) u103 103),Z512,Z512⟩,⟨(R u76 Z1458 76),Z5653,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2317 109),(R Z6700 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3041,(R (R Z7568 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z927,Z5258,Z927,Z927⟩,⟨(R u80 Z1642 80),Z5776,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2531 49),(R Z6831 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3312 u126 126),(R (R (R Z7686 u24 24) u64 64) u88 88),(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),Z5397,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,(R Z6016 u68 68),Z1943,Z1943⟩,⟨(R Z2755 u62 62),(R (R Z7083 u24 24) u88 88),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z305,Z3883,Z305,Z305⟩,⟨Z1393,Z5522,Z1393,Z1393⟩,⟨Z2179,(R (R Z6462 u24 24) u88 88),Z2179,Z2179⟩,⟨(R u113 Z2933 113),Z7324,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,Z4869,Z551,Z551⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6737 u68 68),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3061,Z7610,Z3061,Z3061⟩⟩,⟨⟨Z968,(R (R Z5289 u39 39) u103 103),Z968,Z968⟩,⟨Z1755,Z5798,Z1755,Z1755⟩,⟨(R u49 Z2578 49),(R Z6858 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3337,Z7723,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),Z5437,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,Z6080,Z1971,Z1971⟩,⟨Z2787,(R (R Z7110 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z353,(R (R Z4791 u39 39) u103 103),Z353,Z353⟩,⟨Z1412,(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),Z1412,Z1412⟩,⟨Z2230,Z6512,Z2230,Z2230⟩,⟨Z2986,(R Z7376 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4892 u62 62) u126 126),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5715 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),(R Z6774 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3099 u108 108),(R (R Z7646 u24 24) u88 88),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z997,Z5316,Z997,Z997⟩,⟨Z1811,(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z6890,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3422,Z7773,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3767,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1337,(R (R Z5465 u39 39) u103 103),Z1337,Z1337⟩,⟨Z2050,Z6216,Z2050,Z2050⟩,⟨(R Z2837 u103 103),Z7141,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4818 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1442 76),Z5610,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2250 44),Z6592,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3018,(R (R Z7509 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5205,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1583 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),(R Z6812 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3246,(R (R Z7664 u24 24) u88 88),Z3246,Z3246⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z5349,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1828,(R (R Z5848 u62 62) u126 126),Z1828,Z1828⟩,⟨Z2660,(R (R Z6978 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3491,(R Z7839 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3585,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1139,(R (R Z5382 u39 39) u103 103),Z1139,Z1139⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R (R Z5982 u24 24) u68 68) u88 88),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2680,Z7025,Z2680,Z2680⟩⟩,⟨⟨Z285,Z3852,Z285,Z285⟩,⟨Z1367,Z5493,Z1367,Z1367⟩,⟨(R u109 Z2116 109),Z6408,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2883,(R (R Z7235 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R Z533 u12 12),Z4848,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1473 29),(R (R Z5664 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z6719 u24 24) u68 68) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3045,(R (R Z7573 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z5266 u62 62) u126 126),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1712,Z5783,Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R Z6837 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3316 u126 126),(R Z7696 u64 64),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z88,Z88⟩,⟨Z1191,Z5408,Z1191,Z1191⟩,⟨Z1956,(R (R Z6028 u64 64) u68 68),Z1956,Z1956⟩,⟨Z2764,(R (R Z7095 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z321,Z4769,Z321,Z321⟩,⟨Z1400,Z5529,Z1400,Z1400⟩,⟨(R Z2184 u108 108),(R (R Z6474 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2946,(R (R Z7335 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z558,(R (R Z4876 u39 39) u103 103),Z558,Z558⟩,⟨(R u93 Z1496 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6744 u68 68),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨(R u44 Z3068 44),(R Z7622 u64 64),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z979,Z5295,Z979,Z979⟩,⟨(R Z1761 u97 97),(R (R Z5805 u62 62) u126 126),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2588 49),(R (R Z6862 u64 64) u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3352,(R Z7740 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3730,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),Z5447,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1975,Z6118,Z1975,Z1975⟩,⟨Z2809,(R (R Z7116 u24 24) u88 88),Z2809,Z2809⟩⟩,⟨⟨Z366,Z4798,Z366,Z366⟩,⟨Z1417,Z5571,Z1417,Z1417⟩,⟨Z2234,Z6528,Z2234,Z2234⟩,⟨(R Z2993 u126 126),Z7491,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4899 u62 62) u126 126),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5724,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6795 u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3104 u108 108),(R (R Z7650 u24 24) u88 88),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z1004,Z5324,Z1004,Z1004⟩,⟨(R Z1815 u97 97),(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2633,Z6911,Z2633,Z2633⟩,⟨Z3452,(R Z7790 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3797,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,(R (R Z5473 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2069,Z6244,Z2069,Z2069⟩,⟨Z2841,(R Z7151 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4824 u62 62) u126 126),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1446,Z5616,Z1446,Z1446⟩,⟨(R u44 Z2259 44),Z6608,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3024,Z7516,Z3024,Z3024⟩⟩,⟨⟨Z883,Z5213,Z883,Z883⟩,⟨(R u93 Z1593 93),(R (R Z5753 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z6818 u24 24) u68 68) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3261,(R (R Z7674 u24 24) u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u93 Z1070 93),Z5358,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1832 44),(R (R Z5858 u62 62) u126 126),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2664,Z6982,Z2664,Z2664⟩,⟨Z3498,(R Z7852 u64 64),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1088 93),Z5370,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1837,(R (R Z5869 u62 62) u126 126),Z1837,Z1837⟩,⟨Z2669,(R Z6991 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u14 Z249 14),Z3816,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1350,(R (R Z5479 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2076,Z6352,Z2076,Z2076⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7176 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4830 u39 39) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1451 76),(R (R Z5629 u39 39) u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6656,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3031,(R Z7530 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z5233 u62 62) u126 126),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5764 u39 39) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2524 49),(R (R (R Z6824 u24 24) u68 68) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3298,(R (R Z7679 u24 24) u88 88),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),(R (R Z5390 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5992 u68 68),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),Z7044,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3861,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1381,(R (R Z5506 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2136,(R Z6446 u64 64),Z2136,Z2136⟩,⟨(R Z2891 u88 88),(R Z7264 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4857 u62 62) u126 126),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1485 93),Z5671,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R Z6725 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3050,Z7578,Z3050,Z3050⟩⟩,⟨⟨Z941,(R (R Z5275 u62 62) u126 126),Z941,Z941⟩,⟨(R Z1737 u33 33),(R (R Z5789 u39 39) u103 103),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2556 113),(R Z6843 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3321,Z7709,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1196 u88 88),Z5416,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1963,(R (R Z6054 u24 24) u88 88),Z1963,Z1963⟩,⟨Z2779,Z7101,Z2779,Z2779⟩⟩,⟨⟨Z343,Z4784,Z343,Z343⟩,⟨Z1405,(R (R Z5543 u39 39) u103 103),Z1405,Z1405⟩,⟨(R u44 Z2192 44),(R (R Z6484 u24 24) u88 88),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z2968 u62 62),(R (R Z7341 u24 24) u88 88),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1501 29),Z5706,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),(R Z6754 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3083,(R (R Z7638 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R Z985 u81 81),Z5304,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z5814 u62 62) u126 126),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2603 113),(R Z6874 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3382,(R Z7758 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3758,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1322,Z5455,Z1322,Z1322⟩,⟨Z2043,(R Z6166 u64 64),Z2043,Z2043⟩,⟨Z2820,Z7124,Z2820,Z2820⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z4805 u39 39) u103 103),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1426,Z5588,Z1426,Z1426⟩,⟨(R Z2239 u108 108),Z6552,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2998 u126 126),(R (R Z7501 u24 24) u88 88),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u80 Z758 80),Z5196,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1565 29),(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2477 80),(R Z6803 u68 68),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7656 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1024,(R (R Z5338 u62 62) u126 126),Z1024,Z1024⟩,⟨Z1821,(R (R (R (R Z5835 u39 39) u62 62) u103 103) u126 126),Z1821,Z1821⟩,⟨Z2649,Z6956,Z2649,Z2649⟩,⟨Z3460,(R Z7807 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1116 u24 24),Z5375,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1850,(R Z5954 u68 68),Z1850,Z1850⟩,⟨Z2673,Z7001,Z2673,Z2673⟩⟩,⟨⟨(R u14 Z262 14),Z3826,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1354,(R (R Z5484 u39 39) u103 103),Z1354,Z1354⟩,⟨(R Z2080 u103 103),Z6366,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2869,(R (R Z7227 u24 24) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z501 76),Z4838,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1455 76),(R (R Z5648 u62 62) u126 126),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2314 109),(R Z6688 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3035,(R Z7556 u64 64),Z3035,Z3035⟩⟩,⟨⟨Z923,(R (R Z5250 u39 39) u103 103),Z923,Z923⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5772 u62 62) u126 126),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3308,(R (R Z7683 u24 24) u88 88),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,(R (R Z5394 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1937,(R Z6006 u68 68),Z1937,Z1937⟩,⟨Z2731,Z7060,Z2731,Z2731⟩⟩,⟨⟨(R Z299 u78 78),Z3880,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1388,Z5514,Z1388,Z1388⟩,⟨Z2161,(R (R Z6456 u24 24) u88 88),Z2161,Z2161⟩,⟨(R u113 Z2921 113),(R Z7291 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z546 76),Z4865,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1489 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R Z6734 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u44 Z3055 44),(R Z7587 u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z960 u17 17),(R (R Z5285 u39 39) u103 103),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1752,(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),Z1752,Z1752⟩,⟨Z2575,(R Z6851 u68 68),Z2575,Z2575⟩,⟨Z3328,Z7719,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1200,Z5432,Z1200,Z1200⟩,⟨Z1967,Z6066,Z1967,Z1967⟩,⟨(R Z2784 u126 126),(R (R Z7107 u24 24) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z350 u103 103),Z4788,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1409,(R (R Z5561 u39 39) u103 103),Z1409,Z1409⟩,⟨(R u44 Z2199 44),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2975,Z7362,Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4887 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5710,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2411 109),(R (R (R Z6767 u24 24) u68 68) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3091,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z991,(R (R Z5312 u62 62) u126 126),Z991,Z991⟩,⟨Z1799,(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),Z1799,Z1799⟩,⟨(R u113 Z2613 113),(R (R Z6882 u64 64) u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3399,(R Z7768 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3763,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1329,Z5460,Z1329,Z1329⟩,⟨Z2047,(R (R Z6188 u24 24) u88 88),Z2047,Z2047⟩,⟨(R Z2834 u103 103),Z7135,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4812,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1438 u12 12),(R (R Z5600 u39 39) u103 103),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u44 Z2245 44),Z6570,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3006,(R (R Z7506 u24 24) u88 88),Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5200 u39 39) u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1569 29),(R (R Z5736 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2492 49),(R Z6808 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3242,(R (R Z7661 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5342,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1825,(R (R Z5841 u62 62) u126 126),Z1825,Z1825⟩,⟨Z2653,(R (R Z6973 u24 24) u88 88),Z2653,Z2653⟩,⟨Z3465,Z7815,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3575,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1128,Z5379,Z1128,Z1128⟩,⟨(R Z1867 u68 68),(R Z5968 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2677,Z7014,Z2677,Z2677⟩⟩,⟨⟨Z276,Z3847,Z276,Z276⟩,⟨Z1358,Z5490,Z1358,Z1358⟩,⟨(R u45 Z2084 45),Z6396,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2877,(R (R Z7232 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z524,Z4842,Z524,Z524⟩,⟨(R u76 Z1459 76),Z5656,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2318 109),Z6704,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3042,(R (R Z7569 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨Z928,Z5259,Z928,Z928⟩,⟨(R u80 Z1648 80),(R (R Z5777 u62 62) u126 126),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2532 49),(R Z6833 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3313 u126 126),(R (R (R Z7687 u24 24) u64 64) u88 88),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1186,(R (R Z5401 u62 62) u126 126),Z1186,Z1186⟩,⟨Z1951,(R Z6020 u68 68),Z1951,Z1951⟩,⟨Z2757,Z7084,Z2757,Z2757⟩⟩,⟨⟨Z308,Z3885,Z308,Z308⟩,⟨Z1394,Z5523,Z1394,Z1394⟩,⟨Z2180,(R (R Z6464 u24 24) u88 88),Z2180,Z2180⟩,⟨(R u113 Z2934 113),(R (R Z7332 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,Z4873,Z554,Z554⟩,⟨(R u93 Z1493 93),(R (R Z5686 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R Z6740 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u44 Z3062 44),(R Z7611 u64 64),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z969,(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),Z969,Z969⟩,⟨Z1756,(R (R Z5800 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R Z6859 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3339,Z7730,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3725,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,Z6096,Z1972,Z1972⟩,⟨Z2789,(R (R Z7112 u24 24) u88 88),Z2789,Z2789⟩⟩,⟨⟨Z354,Z4792,Z354,Z354⟩,⟨Z1413,(R (R Z5565 u39 39) u103 103),Z1413,Z1413⟩,⟨Z2231,Z6516,Z2231,Z2231⟩,⟨Z2987,(R Z7396 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4895,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z5716,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),(R (R Z6778 u64 64) u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3101 u108 108),(R (R Z7647 u24 24) u88 88),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z998,Z5317,Z998,Z998⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5827 u39 39) u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),Z6895,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3427,Z7774,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3774,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z5470,Z1341,Z1341⟩,⟨(R Z2052 u39 39),Z6224,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2838 u103 103),Z7146,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z452 65),Z4819,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1443,Z5611,Z1443,Z1443⟩,⟨(R u44 Z2253 44),Z6596,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3020,(R (R Z7510 u24 24) u88 88),Z3020,Z3020⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5206 u62 62) u126 126),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5748 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R Z6813 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3258,(R (R Z7665 u24 24) u88 88),Z3258,Z3258⟩⟩,⟨⟨Z1042,(R (R Z5350 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u44 Z1829 44),(R (R Z5850 u62 62) u126 126),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2661,(R (R Z6979 u24 24) u88 88),Z2661,Z2661⟩,⟨Z3493,Z7840,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3586,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,Z5383,Z1140,Z1140⟩,⟨Z1871,(R (R (R Z5983 u24 24) u68 68) u88 88),Z1871,Z1871⟩,⟨Z2681,(R Z7026 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z286,Z3854,Z286,Z286⟩,⟨Z1368,Z5498,Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z6416,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2887,(R (R Z7236 u24 24) u88 88),Z2887,Z2887⟩⟩,⟨⟨(R Z534 u12 12),Z4849,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1474 29),Z5666,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R Z6720 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3046,(R (R Z7574 u24 24) u88 88),Z3046,Z3046⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z5269 u39 39) u103 103),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1723,(R (R Z5784 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2552 113),(R (R Z6838 u64 64) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3317,Z7703,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1192,Z5409,Z1192,Z1192⟩,⟨Z1957,Z6030,Z1957,Z1957⟩,⟨Z2770,Z7096,Z2770,Z2770⟩⟩,⟨⟨(R Z323 u39 39),Z4772,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1401,(R (R Z5530 u62 62) u126 126),Z1401,Z1401⟩,⟨(R Z2185 u108 108),(R (R Z6476 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2950,(R (R Z7337 u24 24) u88 88),Z2950,Z2950⟩⟩,⟨⟨Z564,(R (R Z4877 u39 39) u103 103),Z564,Z564⟩,⟨(R u93 Z1497 93),Z5699,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,(R Z6745 u68 68),Z2382,Z2382⟩,⟨(R u44 Z3072 44),(R (R Z7633 u24 24) u88 88),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z980,(R (R Z5296 u62 62) u126 126),Z980,Z980⟩,⟨(R Z1762 u97 97),Z5808,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2589 49),(R Z6869 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3353,Z7742,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3732,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1304 u81 81),Z5450,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1976,Z6120,Z1976,Z1976⟩,⟨(R Z2810 u39 39),(R (R (R Z7117 u24 24) u64 64) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4799,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1418,(R (R Z5575 u62 62) u126 126),Z1418,Z1418⟩,⟨Z2235,(R Z6532 u64 64),Z2235,Z2235⟩,⟨(R Z2994 u126 126),Z7495,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4901 u62 62) u126 126),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5725 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2469,(R Z6796 u68 68),Z2469,Z2469⟩,⟨Z3105,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z1005,(R (R Z5325 u62 62) u126 126),Z1005,Z1005⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5831 u39 39) u103 103),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2645,(R (R Z6920 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3454,(R Z7795 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3799,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1346,Z5474,Z1346,Z1346⟩,⟨Z2070,(R (R Z6246 u24 24) u88 88),Z2070,Z2070⟩,⟨Z2843,(R Z7162 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u14 Z466 14),Z4825,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u76 Z1447 76),(R (R Z5617 u39 39) u103 103),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u44 Z2263 44),Z6616,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3026,Z7517,Z3026,Z3026⟩⟩,⟨⟨Z894,(R (R Z5214 u39 39) u103 103),Z894,Z894⟩,⟨(R u93 Z1594 93),Z5754,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z6819 u24 24) u68 68) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3263,(R (R Z7675 u24 24) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u93 Z1076 93),Z5360,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1833 44),Z5861,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2665,Z6984,Z2665,Z2665⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3531,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1091 u81 81),(R (R Z5371 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u44 Z1838 44),(R (R Z5871 u62 62) u126 126),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2670,Z6992,Z2670,Z2670⟩⟩,⟨⟨(R u14 Z255 14),Z3818,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1351,Z5480,Z1351,Z1351⟩,⟨(R Z2077 u103 103),(R (R Z6354 u24 24) u88 88),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7203 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z495,Z4835,Z495,Z495⟩,⟨Z1452,(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),Z1452,Z1452⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6660,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3032,(R Z7538 u64 64),Z3032,Z3032⟩⟩,⟨⟨Z920,Z5236,Z920,Z920⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5765 u39 39) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R (R (R Z6825 u24 24) u68 68) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3299,(R (R Z7680 u24 24) u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1145 u88 88),(R (R Z5391 u39 39) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z5996 u68 68),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2719 113),Z7055,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z296,Z3866,Z296,Z296⟩,⟨Z1382,Z5507,Z1382,Z1382⟩,⟨(R u44 Z2150 44),(R (R Z6450 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2892 u88 88),Z7270,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u76 Z543 76),Z4858,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1486 93),(R (R Z5672 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),(R Z6726 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3051,Z7580,Z3051,Z3051⟩⟩,⟨⟨Z953,Z5276,Z953,Z953⟩,⟨Z1749,(R (R Z5791 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2557 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3323,Z7710,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),(R (R Z5417 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1964,(R (R Z6056 u24 24) u88 88),Z1964,Z1964⟩,⟨(R Z2781 u126 126),Z7103,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z347,Z4785,Z347,Z347⟩,⟨Z1406,(R (R Z5551 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u44 Z2196 44),(R (R Z6486 u24 24) u88 88),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z2969 u62 62),(R (R (R Z7342 u24 24) u64 64) u88 88),(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z4882 u39 39) u103 103),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u29 Z1502 29),(R (R Z5707 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R Z6758 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3085,(R (R Z7639 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R Z986 u81 81),(R (R Z5308 u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5816 u62 62) u126 126),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2604 113),(R Z6875 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3385,Z7760,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3759,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1323,(R (R Z5456 u39 39) u103 103),Z1323,Z1323⟩,⟨Z2044,Z6180,Z2044,Z2044⟩,⟨Z2822,Z7125,Z2822,Z2822⟩⟩,⟨⟨Z406,Z4806,Z406,Z406⟩,⟨Z1428,(R (R Z5590 u39 39) u103 103),Z1428,Z1428⟩,⟨(R Z2240 u108 108),Z6556,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2999,(R (R Z7502 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z759 80),Z5197,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1566 29),(R (R Z5731 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2481 80),(R (R Z6805 u64 64) u68 68),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3211,(R (R Z7657 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z1030,Z5339,Z1030,Z1030⟩,⟨Z1822,(R (R Z5836 u39 39) u103 103),Z1822,Z1822⟩,⟨Z2650,(R (R Z6959 u24 24) u88 88),Z2650,Z2650⟩,⟨Z3462,(R Z7811 u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1117 u24 24),Z5376,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1856,(R Z5956 u68 68),Z1856,Z1856⟩,⟨Z2674,(R Z7008 u64 64),Z2674,Z2674⟩⟩,⟨⟨Z263,Z3829,Z263,Z263⟩,⟨Z1355,(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),Z1355,Z1355⟩,⟨(R Z2081 u103 103),Z6368,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2871,(R (R Z7228 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z505,Z4839,Z505,Z505⟩,⟨(R u76 Z1456 76),(R (R Z5650 u62 62) u126 126),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2315 109),Z6692,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3037,(R Z7565 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z924,(R (R Z5256 u62 62) u126 126),Z924,Z924⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5773,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6829 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3310,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R (R (R (R Z5395 u39 39) u62 62) u103 103) u126 126),Z1167,Z1167⟩,⟨Z1940,(R Z6008 u68 68),Z1940,Z1940⟩,⟨Z2734,Z7066,Z2734,Z2734⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1390,Z5518,Z1390,Z1390⟩,⟨Z2170,(R (R Z6458 u24 24) u88 88),Z2170,Z2170⟩,⟨(R u113 Z2927 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4866 u62 62) u126 126),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1490 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6735 u68 68),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3056,Z7592,Z3056,Z3056⟩⟩,⟨⟨(R Z962 u17 17),(R (R Z5286 u39 39) u103 103),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1753,(R (R Z5795 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u49 Z2576 49),(R (R Z6855 u64 64) u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3331,Z7720,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),Z5433,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,Z6070,Z1968,Z1968⟩,⟨(R Z2785 u126 126),(R (R Z7108 u24 24) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z351 u103 103),Z4789,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1410,(R (R Z5562 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2209,Z6496,Z2209,Z2209⟩,⟨Z2976,(R Z7369 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4888,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5711,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2412 109),(R Z6771 u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3093,(R (R Z7643 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z992,Z5314,Z992,Z992⟩,⟨Z1800,(R (R Z5822 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R (R Z6883 u64 64) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3413,Z7770,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3764,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1330,(R (R Z5462 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2048,Z6192,Z2048,Z2048⟩,⟨Z2835,(R Z7136 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z441 65),Z4814,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,(R (R Z5606 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u44 Z2247 44),Z6572,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3009,(R (R Z7507 u24 24) u88 88),Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5202,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1580 93),Z5737,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2496 49),(R Z6809 u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3244,(R (R Z7662 u24 24) u88 88),Z3244,Z3244⟩⟩,⟨⟨(R Z1039 u68 68),(R (R Z5344 u39 39) u103 103),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u44 Z1826 44),Z5842,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2654,(R (R Z6974 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3488,(R Z7816 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3581,Z35,Z35⟩,⟨Z1131,(R (R Z5380 u62 62) u126 126),Z1131,Z1131⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5976 u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2678,(R Z7015 u64 64),Z2678,Z2678⟩⟩,⟨⟨Z277,Z3848,Z277,Z277⟩,⟨Z1359,Z5491,Z1359,Z1359⟩,⟨(R u109 Z2110 109),(R (R Z6402 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2878,(R (R Z7233 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z525,Z4846,Z525,Z525⟩,⟨Z1461,Z5660,Z1461,Z1461⟩,⟨(R u109 Z2319 109),(R Z6706 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3043,(R (R Z7570 u24 24) u88 88),Z3043,Z3043⟩⟩,⟨⟨Z929,(R (R Z5260 u39 39) u103 103),Z929,Z929⟩,⟨(R u80 Z1651 80),Z5779,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2549 113),(R Z6834 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3314 u126 126),Z7689,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1187,Z5402,Z1187,Z1187⟩,⟨Z1953,(R Z6024 u68 68),Z1953,Z1953⟩,⟨(R Z2759 u62 62),Z7089,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z314,Z3886,Z314,Z314⟩,⟨Z1395,(R (R Z5524 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2182,(R (R Z6470 u24 24) u88 88),Z2182,Z2182⟩,⟨(R u113 Z2939 113),(R (R Z7333 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z556,(R (R Z4874 u62 62) u126 126),Z556,Z556⟩,⟨(R u93 Z1494 93),Z5689,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),(R Z6742 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u44 Z3066 44),Z7618,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z970,(R (R Z5291 u39 39) u103 103),Z970,Z970⟩,⟨(R Z1759 u97 97),Z5801,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2586 49),(R Z6860 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3341,(R Z7731 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3726,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),Z5442,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,(R Z6098 u64 64),Z1973,Z1973⟩,⟨Z2796,(R (R Z7113 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨Z357,Z4796,Z357,Z357⟩,⟨Z1414,Z5569,Z1414,Z1414⟩,⟨Z2232,Z6520,Z2232,Z2232⟩,⟨Z2988,(R (R Z7489 u24 24) u88 88),Z2988,Z2988⟩⟩,⟨⟨Z724,(R (R Z4896 u62 62) u126 126),Z724,Z724⟩,⟨(R (R Z1552 u78 78) u126 126),(R (R Z5717 u39 39) u103 103),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨Z2435,(R Z6793 u68 68),Z2435,Z2435⟩,⟨(R Z3102 u108 108),(R (R Z7648 u24 24) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z999,Z5318,Z999,Z999⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5828 u39 39) u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2626,Z6898,Z2626,Z2626⟩,⟨Z3430,(R Z7775 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3793,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1342,(R (R Z5471 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2067,Z6228,Z2067,Z2067⟩,⟨(R Z2839 u103 103),Z7149,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z455,Z4822,Z455,Z455⟩,⟨Z1444,Z5614,Z1444,Z1444⟩,⟨(R u44 Z2254 44),(R Z6600 u64 64),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3022,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3022,Z3022⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5207,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5750 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),(R Z6815 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3259,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u29 Z1044 29),Z5353,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,Z5851,Z1830,Z1830⟩,⟨Z2662,(R (R Z6980 u24 24) u88 88),Z2662,Z2662⟩,⟨Z3495,(R Z7841 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3587,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1141,Z5387,Z1141,Z1141⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R (R Z5984 u24 24) u68 68) u88 88),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u49 Z2682 49),(R Z7035 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z289,Z3855,Z289,Z289⟩,⟨Z1369,Z5500,Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z6420,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2888 u88 88),(R (R (R Z7237 u24 24) u64 64) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z536 u12 12),Z4850,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1477 29),Z5668,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z6721 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3047,(R (R Z7575 u24 24) u88 88),Z3047,Z3047⟩⟩,⟨⟨(R Z933 u81 81),Z5271,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1734 u33 33),(R (R Z5786 u62 62) u126 126),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2553 113),(R Z6839 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3318,Z7706,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1193,(R (R Z5413 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1960,Z6036,Z1960,Z1960⟩,⟨Z2772,Z7097,Z2772,Z2772⟩⟩,⟨⟨Z329,Z4775,Z329,Z329⟩,⟨Z1402,Z5531,Z1402,Z1402⟩,⟨(R Z2186 u108 108),(R (R Z6478 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2961,(R (R Z7338 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4878 u39 39) u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1498 93),Z5702,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),(R Z6746 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3079,(R (R Z7634 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨Z981,Z5297,Z981,Z981⟩,⟨(R Z1763 u97 97),Z5811,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2590 49),(R Z6871 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3355,Z7743,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z147,Z3733,Z147,Z147⟩,⟨Z1307,Z5451,Z1307,Z1307⟩,⟨Z2030,(R (R Z6122 u24 24) u88 88),Z2030,Z2030⟩,⟨Z2815,Z7118,Z2815,Z2815⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4800,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1420,Z5578,Z1420,Z1420⟩,⟨(R Z2236 u108 108),Z6534,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2995 u126 126),Z7496,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4902,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5727 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2470 80),(R Z6797 u68 68),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7652 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1009,Z5330,Z1009,Z1009⟩,⟨Z1818,(R (R Z5832 u39 39) u103 103),Z1818,Z1818⟩,⟨Z2646,Z6924,Z2646,Z2646⟩,⟨Z3455,(R Z7796 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3800,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1347,Z5476,Z1347,Z1347⟩,⟨Z2072,(R (R Z6248 u24 24) u88 88),Z2072,Z2072⟩,⟨Z2846,Z7168,Z2846,Z2846⟩⟩,⟨⟨(R u14 Z478 14),Z4826,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1448,(R (R Z5623 u62 62) u126 126),Z1448,Z1448⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6620,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3028,Z7519,Z3028,Z3028⟩⟩,⟨⟨(R Z905 u17 17),(R (R Z5220 u62 62) u126 126),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1595 93),Z5758,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z6820 u24 24) u68 68) u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3295,(R (R Z7676 u24 24) u88 88),Z3295,Z3295⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5361 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z5863,Z1834,Z1834⟩,⟨Z2666,Z6986,Z2666,Z2666⟩,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39692 ok39692)
