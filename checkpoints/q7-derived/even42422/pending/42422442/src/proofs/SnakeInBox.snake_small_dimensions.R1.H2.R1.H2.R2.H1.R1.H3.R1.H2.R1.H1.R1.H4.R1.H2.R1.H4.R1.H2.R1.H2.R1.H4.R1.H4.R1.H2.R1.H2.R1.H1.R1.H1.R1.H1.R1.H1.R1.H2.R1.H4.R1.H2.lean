import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s31572 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 9445705844422462865464) (lf 77978150488493595035746308)) (node (lf 990895282651873428) (lf 100065759117336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548445) (lf 8855401031261475225664) (lf 1548445) (lf 1548445)) (node (lf 794719) (lf 7969732107153134878732) (lf 794719) (lf 794719))) (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 7046897673) (lf 963856087936237596) (lf 7046897673) (lf 7046897673)) (node (lf 963880284776317062) (lf 10403020812) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 108861583835156) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175837705) (lf 12885450816) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288702993) (lf 8264925065921484406828) (lf 3288702993) (lf 3288702993)) (node (lf 598033) (lf 828753601303609382) (lf 598033) (lf 598033)) (node (lf 7584211049) (lf 11140464678) (lf 7584211049) (lf 7584211049))) (node (node (lf 100615582834823) (lf 774698305845559312) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669479) (lf 1008901982499110958) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 101164197019656) (lf 135804116066455) (lf 135804116066455)) (node (lf 70927023611969) (lf 972867685371478052) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 872488965) (lf 3195205) (lf 9445705852119044259910) (lf 872488965)) (node (lf 319523) (lf 117657945423896) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 1008916276150272072) (lf 12819292319) (lf 12819292319)) (node (lf 141302345490649) (lf 8707908114877520871436) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1155085) (lf 83567984533528) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 6420241643651337650206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 828747553117241358) (lf 7047028805) (lf 7047028805)) (node (lf 7584161865) (lf 7969822183543728963604) (lf 7584161865) (lf 7584161865))) (node (node (lf 14161207443) (lf 1080980466318344259) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 105564659515436) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 135250333057072) (lf 14430150867) (lf 14430150867)) (node (lf 140753663541484) (lf 16375513136) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1253401) (lf 8264961079325340647440) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 12080218164) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287234073) (lf 7305658325498614562824) (lf 53332287234073) (lf 53332287234073)) (node (lf 3547567) (lf 1107976775717486630) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 774704902915325980) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140750441922748) (lf 8855446078252865290324) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876131) (lf 127552879132686) (lf 1876131) (lf 1876131))) (node (node (lf 6346382602072256233604) (lf 107212987531294) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 7084369466302363254814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 10403102742) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071986469458493610) (lf 130851950936086) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108257235091) (lf 1597566) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740181) (lf 98967723868206) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530437) (lf 1062958374113345606) (lf 119311307530437) (lf 119311307530437)) (node (lf 134706483601589) (lf 134153572876356) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101715094462613) (lf 8265105194513416765456) (lf 101715094462613) (lf 101715094462613)) (node (lf 516157) (lf 8265042165009354391606) (lf 516157) (lf 516157)) (node (lf 1008925627771322520) (lf 7969876220142187741192) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3391773) (lf 1098979471933243440) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 7046750245) (lf 810733703289798684) (lf 7046750245) (lf 7046750245)) (node (lf 97926681115941660810297348) (lf 698134917183275016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1062927584633159694) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387271) (lf 95668450983982) (lf 96216999387271) (lf 96216999387271)) (node (lf 855780147877691534) (lf 1008893184392658974) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7315496973) (lf 15570526312) (lf 7315496973) (lf 7315496973)) (node (lf 8523751535) (lf 8560181045397803286550) (lf 8523751535) (lf 8523751535))) (node (node (lf 7822230218758660702340) (lf 8264843985735028801552) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772796967) (lf 109962840309806) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 6789041405042750504968) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985325) (lf 130857453863016) (lf 17248985325) (lf 17248985325))) (node (node (lf 237595) (lf 86871619387416) (lf 237595) (lf 237595)) (node (lf 855787295240175770) (lf 131953610063926) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 999920077649821850) (lf 6789068428839538032652) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3391789) (lf 1153049056546455600) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 8560181070686570725444) (lf 1335429)) (node (lf 10551816850382935736334) (lf 105563317338136) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 123158187999296) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 882782497342357516) (lf 8523604055) (lf 8523604055))) (node (node (lf 900803497552822404) (lf 3408255) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11611234443) (lf 85770363306012) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 828747552983023628) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 130851816718356) (lf 6912794663) (lf 6912794663))) (node (node (lf 79724190736521) (lf 109964249628744) (lf 79724190736521) (lf 79724190736521)) (node (lf 62125695672337) (lf 8264952087519248678956) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510190665) (lf 1044926383417786406) (lf 6510190665) (lf 6510190665)) (node (lf 8657969261) (lf 118758396592166) (lf 8657969261) (lf 8657969261))) (node (node (lf 118208171532435) (lf 7084333429808762830864) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 8264961099116549947444) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 127552476479496) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248821441) (lf 8560118002699601379364) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 9076870049835984470086) (lf 2483134469)) (node (lf 1368227) (lf 131951596797976) (lf 1368227) (lf 1368227)) (node (lf 70922862534705) (lf 963886874261880908) (lf 70922862534705) (lf 70922862534705)) (node (lf 1153045214564942040) (lf 6789068429939049660430) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217707533) (lf 10939990040) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307602444) (lf 8264916051025648255006) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259970569) (lf 1044920335231418382) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 8560181044298291658772) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 15944596496403) (lf 14362001475) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929043885775664726162) (lf 11543347244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 972878684984377400) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 108863999754296) (lf 7986896979) (lf 7986896979))) (node (node (lf 31337759301641) (lf 8265006115321614434320) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639449) (lf 117659824472116) (lf 3825639449) (lf 3825639449)) (node (lf 119311441764505) (lf 882780298319101960) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326217) (lf 9445561719338782097446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3178841) (lf 2617319431) (lf 2617319431)) (node (lf 3691372583) (lf 7084333436405832597532) (lf 3691372583) (lf 3691372583)) (node (lf 581699) (lf 14228111444) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 140747018862606) (lf 1892515) (lf 1892515))) (node (node (lf 774704907278172292) (lf 783720904101576748) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060967) (lf 100066161770526) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044945627757707400) (lf 828747553654112278) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 59930162339885) (lf 7231871356900223533078) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 86321931657349) (lf 6641512492847125954576) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447589) (lf 7896026214343152943150) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 1107994370387132486) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 127556637229126) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 119309428007063) (lf 131951059927056) (lf 119309428007063) (lf 119309428007063)) (node (lf 417835) (lf 12214435894) (lf 417835) (lf 417835)) (node (lf 680011) (lf 8560181037701221892104) (lf 680011) (lf 680011)) (node (lf 3522845) (lf 1044942872669356080) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825524745) (lf 100066027552796) (lf 3825524745) (lf 3825524745)) (node (lf 954873085387358340) (lf 738675560167014408) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906709733) (lf 8781478919489890746382) (lf 15906709733) (lf 15906709733))) (node (node (lf 6420178585566483398790) (lf 11678277678) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071961176664227982) (lf 8265096195010743402526) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 909383) (lf 747687708499165220) (lf 909383) (lf 909383)) (node (lf 132507192090799) (lf 9076870023447705403414) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238650343447) (lf 6420178585559972954128) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 1008901980485681198) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 666607514862911496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753864851644) (lf 130857722298476) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1269907) (lf 7895981166252251250712) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 109964048269376) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 91268860657676) (lf 6510321693) (lf 6510321693)) (node (lf 3359023) (lf 1153052355081388080) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 8560262135479863541828) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 954846689524023320) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 12885934144) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 1062926485121531916) (lf 8523603999) (lf 8523603999))) (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 8633859947400709554314) (lf 8855401011470265925660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 1062934733606715404) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 6789140490831622602772) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731948684) (lf 116559171977292) (lf 9731948684) (lf 9731948684)) (node (lf 62126769446929) (lf 7084369473998944649260) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510190609) (lf 101165472088112) (lf 6510190609) (lf 6510190609)) (node (lf 7584161841) (lf 135251071254566) (lf 7584161841) (lf 7584161841))) (node (node (lf 118209782210711) (lf 783705508455759888) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 8265006135112823734324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 140746616209416) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 8707755005684329529380) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 9445795942803289505896) (lf 4630814725)) (node (lf 3557138469) (lf 711654508132024348) (lf 3557138469) (lf 3557138469)) (node (lf 11806492703664705601584) (lf 14362001484) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 843877) (lf 9445408583757311688718) (lf 843877) (lf 843877))) (node (node (lf 81000834017453136398098436) (lf 900805692213452828) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915460010125) (lf 783713201681711134) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745161) (lf 10403086356) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957033566408) (lf 91269531746326) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 954857687458938924) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 891820488761327684) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 130854232637496) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945329673) (lf 8265042144118633463824) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 1080962875072053300) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622493385) (lf 1152996279987863560) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293461) (lf 9445777892120896274470) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 4764917767) (lf 4764917767)) (node (lf 819750800901554310) (lf 8855220867485170778140) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 1080981566769725526) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 9445471634152094990350) (lf 1990851) (lf 1990851))) (node (node (lf 2080514063) (lf 107213927055404) (lf 2080514063) (lf 2080514063)) (node (lf 91277957943850287122169894) (lf 8855301933377975222302) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 630859) (lf 11007123492) (lf 630859) (lf 630859)) (node (lf 132507057873069) (lf 1071939182068629526) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108257235077) (lf 684626316653428752) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 864786791067549742) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 1099009161364930670) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805995245751) (lf 135253218738246) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119309428007049) (lf 7084252369413516525592) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548459) (lf 954863185017077814) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 9445777875628221857800) (lf 1810635) (lf 1810635)) (node (lf 3473695) (lf 1107994367903711280) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899151881) (lf 3482023) (lf 4899151881) (lf 4899151881)) (node (lf 3288637449) (lf 7896071240443822080028) (lf 3288637449) (lf 3288637449)) (node (lf 1630279) (lf 882790748243132424) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 82473304375316) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206245908614) (lf 98966986276916) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 26941189365777) (lf 963857190132301854) (lf 26941189365777) (lf 26941189365777)) (node (lf 7449665551) (lf 891802896575283236) (lf 7449665551) (lf 7449665551)) (node (lf 1080995317913796782) (lf 107763145932836) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84022336846697872777953286) (lf 7379409277394614468624) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855654) (lf 8265096203806836424750) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415315) (lf 7969660047360073564168) (lf 135804250415315) (lf 135804250415315)) (node (lf 70927023792239) (lf 135256305746036) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 10478020865789331144716) (lf 783709903146827800) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 1080969471202000960) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 108861046964236) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 8707746009480191049784) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 9076843027138708570180) (lf 1597579)) (node (lf 999903581552459926) (lf 10201169944) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 7896161336625625464904) (lf 12953575607) (lf 12953575607)) (node (lf 123160269340830) (lf 8560172032700990390284) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 13624254603) (lf 1080953530431176720) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 123155772080156) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745223) (lf 10403037198) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 1071938082557001748) (lf 16577781959) (lf 16577781959))) (node (node (lf 10134659219) (lf 131948912148515) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 819749698637578284) (lf 3557187603) (lf 3557187603)) (node (lf 7584096273) (lf 127553751547952) (lf 7584096273) (lf 7584096273)) (node (lf 141303419363561) (lf 14496235568) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7896026205551489900690) (lf 8264952072126085890064) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558581) (lf 109963242962996) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 8560027915313891016712) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326211) (lf 9076870031144286797860) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 86871887822876) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728441) (lf 16107044940) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 101164599672846) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720901) (lf 10469531676) (lf 86321394720901) (lf 86321394720901)) (node (lf 846771849111306380) (lf 783713205037154334) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502125705) (lf 828747553519894548) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 108861718052886) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 16107724912) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 123156845821996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 1071964473856475204) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675403390463148084) (lf 118760409858116) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 10330573028832560988180) (lf 1008885487811264528) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 864792845495992472) (lf 7896071254737473241142) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1008925627905638600) (lf 8560117987306438590472) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3408153) (lf 891813885987192880) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 7822230220953321111580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 15033417824) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 882783596853985294) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154370575) (lf 11543273516) (lf 3154370575) (lf 3154370575)) (node (lf 105015105872015) (lf 8265042151815214858270) (lf 105015105872015) (lf 105015105872015)) (node (lf 5167996941) (lf 12349300792) (lf 5167996941) (lf 5167996941)) (node (lf 16175177901) (lf 7969822184643240591382) (lf 16175177901) (lf 16175177901))) (node (node (lf 117110136348821) (lf 6641530507245635469328) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 8855301942174068244526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834291348) (lf 78074452492296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805928128694) (lf 130856380121176) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7969822186296669536392) (lf 85772107743256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564827) (lf 963870384271835190) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 6789041407241773760524) (lf 1826971) (lf 1826971)) (node (lf 3227941) (lf 1153040260453302320) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110511187370119) (lf 3211639) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046733833) (lf 864776898818342940) (lf 7046733833) (lf 7046733833)) (node (lf 118210990497927) (lf 1071941932593037320) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 91269397528596) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854093) (lf 13087719478) (lf 26939175854093) (lf 26939175854093)) (node (lf 7583703087) (lf 131951999451166) (lf 7583703087) (lf 7583703087)) (node (lf 925773) (lf 1071946881670430756) (lf 925773) (lf 925773)) (node (lf 1974385) (lf 129753378816036) (lf 1974385) (lf 1974385))) (node (node (lf 118207768879251) (lf 711647914417700880) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669491) (lf 117659421818926) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881943) (lf 7969669054559328321544) (lf 122610110881943) (lf 122610110881943)) (node (lf 115457101795695841518534718) (lf 8781397866791225835556) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 85837127663780156267462668) (lf 98966247473176) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 8265096213702441074752) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 135249326424076) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 8781541992974418231352) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1106053) (lf 3424567) (lf 8781695115361749106744) (lf 1106053)) (node (lf 990895282651873420) (lf 864774696439644184) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 117660629778496) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 8781388846397831544844) (lf 8523620447) (lf 8523620447))) (node (node (lf 684626317392527492) (lf 3416479) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 1008892084881031196) (lf 1400875) (lf 1400875)) (node (lf 1035937878814244998) (lf 738675560435449868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 118757188632596) (lf 7986864231) (lf 7986864231))) (node (node (lf 1140957193) (lf 13087801408) (lf 1140957193) (lf 1140957193)) (node (lf 7583703085) (lf 95669054717996) (lf 7583703085) (lf 7583703085)) (node (lf 925793) (lf 882796796832153638) (lf 925793) (lf 925793)) (node (lf 8657969263) (lf 101166210285606) (lf 8657969263) (lf 8657969263))) (node (node (lf 118207768879239) (lf 7822194185559232315408) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669463) (lf 131953073193006) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 107761266884616) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926084087873) (lf 1044925280483147812) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 9003056051943247773766) (lf 1409359877)) (node (lf 352291) (lf 963853891597418520) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 131954818023496) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474265) (lf 8781713105571002810380) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 24740957888523) (lf 107212584878104) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421184014633310388236) (lf 6715389548831227346974) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 4899512329) (lf 882790748645785614) (lf 4899512329) (lf 4899512329)) (node (lf 13282160193960349040712) (lf 8560117993903508357140) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14161436819) (lf 14227767363) (lf 14161436819) (lf 14161436819)) (node (lf 16308936883) (lf 900814488574951468) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 140747891277872) (lf 16309199059) (lf 16309199059)) (node (lf 140753663541480) (lf 16509747248) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13745439023113) (lf 100065222246416) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655833) (lf 98964502839348) (lf 3825655833) (lf 3825655833)) (node (lf 12691760790363645214744) (lf 8560036922513145774088) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178761) (lf 1153012772662280230) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682161262724) (lf 7822194192156302082076) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 140750441922744) (lf 123159530176596) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925351) (lf 129751902421006) (lf 1925351) (lf 1925351))) (node (node (lf 702640716170477700) (lf 1080953531370700830) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062952877763625100) (lf 819741998700740638) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906121) (lf 738675561106538518) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 135249997512726) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626131) (lf 5756068777307456864272) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 7084369475098456277038) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 1071965573368102982) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443547861) (lf 135253084520516) (lf 16443547861) (lf 16443547861))) (node (node (lf 119307280507029) (lf 117657408552976) (lf 119307280507029) (lf 119307280507029)) (node (lf 499755) (lf 109963377180726) (lf 499755) (lf 499755)) (node (lf 761939) (lf 8560172030501967134728) (lf 761939) (lf 761939)) (node (lf 3440925) (lf 1107986671322202160) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 3825606695) (lf 7084369465202851627036) (lf 3825606695) (lf 3825606695)) (node (lf 97926681115943859833552900) (lf 698139315229851656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1107963581577953294) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938927759) (lf 107214061273134) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664260774) (lf 1080950779504328734) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551661581) (lf 15838961772) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574767) (lf 9076689879462610255894) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230220957683957892) (lf 85771570872336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 900815591442022446) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 9445372551661757775880) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248919773) (lf 134155988795496) (lf 17248919773) (lf 17248919773))) (node (node (lf 253979) (lf 6420241640352802766872) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 12214845494) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 6124994649384040972300) (lf 1810525) (lf 1810525)) (node (lf 3440941) (lf 1071986461069115440) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 9002902928456405270596) (lf 1597573)) (node (lf 10551960965571011592206) (lf 864774699795087384) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523358271) (lf 1008911878103760960) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 891789696731316236) (lf 6376054815) (lf 6376054815))) (node (node (lf 900803498022609030) (lf 3441023) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15772000427) (lf 8265096193911231774748) (lf 15772000427) (lf 15772000427)) (node (lf 4899528773) (lf 882790748511567884) (lf 4899528773) (lf 4899528773)) (node (lf 16040927463) (lf 134150351650836) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724123619464) (lf 13422362691) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362477585) (lf 8855247897879028072492) (lf 4362477585) (lf 4362477585)) (node (lf 7583932489) (lf 1062940781927301158) (lf 7583932489) (lf 7583932489)) (node (lf 7584194609) (lf 127554489745446) (lf 7584194609) (lf 7584194609))) (node (node (lf 118209782145171) (lf 783705505100316688) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 100067638165556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 129751499767816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303419248833) (lf 7305793448880598712356) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 9445777919608686968920) (lf 4630618117)) (node (lf 1400995) (lf 10201579544) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 1008922871206674508) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589668572) (lf 675618012652552206) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 24740957888517) (lf 10201096216) (lf 24740957888517) (lf 24740957888517)) (node (lf 95119232770189) (lf 94568603549726) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047159881) (lf 1062934733740933134) (lf 7047159881) (lf 7047159881)) (node (lf 131957033582820) (lf 9445705824631253565460) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 29139004465171) (lf 14362894422) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 94566456328236) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 1044936279022436408) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 118759604551736) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945346057) (lf 105562780467216) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543129) (lf 123157382692916) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509769) (lf 891787497708060680) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195149) (lf 9445615762534310641702) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3342681) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 783712102170083356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 8855446079352376918102) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 6125057700878335901710) (lf 1990891) (lf 1990891))) (node (node (lf 774704907479523460) (lf 810742501865848876) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 61026184060943) (lf 819742002056183838) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262138234951729288) (lf 891797948437413910) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429734148749317144620) (lf 828744798566744086) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 99516339658901) (lf 7084234350616960499728) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 8264961095818015064110) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 1044953871208480856) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 129755660517446) (lf 2023543) (lf 2023543))) (node (node (lf 101715094446217) (lf 9664708624) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558540946620442) (lf 7896161326730020814902) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 9445624753240890982408) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3359007) (lf 1153029265336860720) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 7046897703) (lf 819740902544556060) (lf 7046897703) (lf 7046897703)) (node (lf 1026930679425286276) (lf 747682759421771784) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443580645) (lf 8781623034677966864398) (lf 16443580645) (lf 16443580645))) (node (node (lf 711647915559436422) (lf 95668451393582) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8781505959233624260750) (lf 116558836432926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 581647) (lf 90170355744804) (lf 581647) (lf 581647)) (node (lf 132507192058031) (lf 91270471270436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830836387863) (lf 6641539514444890226704) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633258007) (lf 11677564974) (lf 65424633258007) (lf 65424633258007)) (node (lf 103366625961301253300994070) (lf 6789068426640514777096) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753864720572) (lf 135255768875116) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1269899) (lf 8264916047727113371672) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 954868679756578880) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 9395634188) (lf 6241820749) (lf 6241820749)) (node (lf 3457327) (lf 1153056753127964720) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 9445705851019532632132) (lf 1597575)) (node (lf 105014031999119) (lf 963853888912982040) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 954873077803089992) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 1071933684510490636) (lf 15101321431) (lf 15101321431))) (node (node (lf 5033271307) (lf 774708755769425936) (lf 5033271307) (lf 5033271307)) (node (lf 1417261) (lf 117658213859356) (lf 1417261) (lf 1417261)) (node (lf 5973286983) (lf 1071941932861472780) (lf 5973286983) (lf 5973286983)) (node (lf 16577847527) (lf 828743699055116308) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731948680) (lf 116553870311491) (lf 9731948680) (lf 9731948680)) (node (lf 91882494649641645491191824) (lf 7822239236948668891180) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7584096329) (lf 107762541953072) (lf 7584096329) (lf 7584096329)) (node (lf 8657969201) (lf 12348489776) (lf 8657969201) (lf 8657969201))) (node (node (lf 118209782145159) (lf 6715425569931664982032) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 105565196386356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 6125057697579801018376) (lf 48934106603593) (lf 48934106603593)) (node (lf 3219847) (lf 8707836070477622345764) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338053) (lf 7822131141761518780444) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806492703664705568816) (lf 117656200593484) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 942181) (lf 90169483231246) (lf 942181) (lf 942181))) (node (node (lf 86321394720907) (lf 85767007789084) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884133) (lf 8264925058224903012382) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 9933119508) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 10066722838) (lf 1925227) (lf 1925227))) (node (node (lf 46730922074117) (lf 15033983072) (lf 46730922074117) (lf 46730922074117)) (node (lf 64325255864341) (lf 8855401020266358947884) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 972885282054144068) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 135252279214136) (lf 16309182643) (lf 16309182643))) (node (node (lf 48932092846101) (lf 8855337954478412857360) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288703129) (lf 12080627764) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622493337) (lf 7231952413996934955016) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162391) (lf 9076870032243798425638) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652258) (lf 95667980976156) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 14362329174) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 747675606690611214) (lf 1990819) (lf 1990819))) (node (node (lf 3154255887) (lf 1008900885470511148) (lf 3154255887) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 105563719991326) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772246155) (lf 11141341222) (lf 15772246155) (lf 15772246155)) (node (lf 15906726061) (lf 1107967979624464406) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136316053) (lf 5829873768000938803216) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 7822284274044454305838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406036) (lf 76974940848136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805189939383) (lf 140750776959046) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 828746454143238280) (lf 702645109854011416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 8265105215404137693238) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 9445804897225986129928) (lf 1810587) (lf 1810587)) (node (lf 3490079) (lf 1153030364848504880) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760533807327459983364) (lf 3195253) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046832165) (lf 8265006121918684200988) (lf 7046832165) (lf 7046832165)) (node (lf 5839069255) (lf 891797947497889800) (lf 5839069255) (lf 5839069255)) (node (lf 15906676933) (lf 6789077440436839301140) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206178758790) (lf 1080963977066709046) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62125695688749) (lf 8855446048566051340318) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322920488879004368910) (lf 972867689868099620) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 131957436268718) (lf 108862657576996) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 84023517546404981246148614) (lf 711647911062257680) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 116559910174766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 8559955857719852957704) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457138711704186634747998) (lf 747687701318516772) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10478164980977407000588) (lf 8264925054926368129048) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 12885524544) (lf 12953559197) (lf 12953559197)) (node (lf 1843421) (lf 127552744914956) (lf 1843421) (lf 1843421)) (node (lf 3162419) (lf 8781532985775163473976) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335443) (lf 3522881) (lf 9445777908613570691140) (lf 1335443)) (node (lf 999903581552459918) (lf 83571340050456) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 116561655005256) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 9076680866765797359628) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 10939924496) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 1008892086894460956) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964745) (lf 738675560569667598) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 1153002877057630228) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 622659) (lf 12013707411) (lf 12013707411)) (node (lf 7717953587) (lf 864785691555921964) (lf 7717953587) (lf 7717953587)) (node (lf 12396716473472743178256) (lf 129752774836272) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 141303419347177) (lf 15570108464) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7896026202252887867526) (lf 98965710602256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655861) (lf 900818889976905780) (lf 3825655861) (lf 3825655861)) (node (lf 48934106505241) (lf 9445471630853560107016) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 828753594659766310) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 711654511487467548) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115624304824) (lf 1032268) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925349) (lf 107761669537806) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743109) (lf 13087506460) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763674276) (lf 810734799445983262) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147913) (lf 891797948303196180) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 118757322850326) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840614172431630340) (lf 131952335110256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 131952938975276) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 1107993268392067099) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1675403389523623988) (lf 127556503011396) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 10330573028832560988168) (lf 1080943082922934288) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717040857240) (lf 8265006136212335362102) (lf 101717040857240) (lf 101717040857240)) (node (lf 1008925627905638552) (lf 9076626821371245559816) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3424537) (lf 1044936275599491120) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 3288653861) (lf 7896017197248293535772) (lf 3288653861) (lf 3288653861)) (node (lf 97926681115943860034904130) (lf 16107159664) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 891790796242944014) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365067) (lf 13087637548) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458746023) (lf 109961766567966) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710789) (lf 13154607172) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676909) (lf 9076626829067826954262) (lf 15906676909) (lf 15906676909))) (node (node (lf 6641530511650192507012) (lf 7084252365015470014480) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 105564793733166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 6051171642093026263048) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 135254426697816) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850667656) (lf 6346391613663047041048) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466539) (lf 8855446061760190873654) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 7305550241306580729868) (lf 1728715) (lf 1728715)) (node (lf 3309861) (lf 1062977062656868400) (lf 3309861) (lf 3309861)))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (node (lf 3825606665) (lf 900805692481929244) (lf 3825606665) (lf 3825606665)) (node (lf 127007083520135) (lf 1107970729612066824) (lf 127007083520135) (lf 127007083520135)) (node (lf 15369543845) (lf 9932505108) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140973581) (lf 100066497904694) (lf 1140973581) (lf 1140973581)) (node (lf 35737416622097) (lf 1080950780444147742) (lf 35737416622097) (lf 35737416622097)) (node (lf 630801) (lf 1107975678689460260) (lf 630801) (lf 630801)) (node (lf 7584211053) (lf 130852890460196) (lf 7584211053) (lf 7584211053))) (node (node (lf 87421443301511) (lf 6420241635954756255760) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091751) (lf 963865986225324078) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 90169080578056) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105473) (lf 9445480653445977653284) (lf 2105473) (lf 2105473))) (node (node (lf 103914386137229) (lf 819738700165857304) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548469) (lf 8855392024062220468288) (lf 1548469) (lf 1548469)) (node (lf 1810589) (lf 140746884644876) (lf 1810589) (lf 1810589)) (node (lf 3473717) (lf 9076689898154307928120) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 1138821) (lf 3359035) (lf 9445777902016500924472) (lf 1138821)) (node (lf 8117414155484147122316) (lf 7822284261949826400280) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 963875881829974080) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 747674507178983436) (lf 6510338079) (lf 6510338079))) (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154485291) (lf 1080949679992700956) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 747682759690207244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 127553281785876) (lf 7986798663) (lf 7986798663))) (node (node (lf 3288473613) (lf 105564056043584) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 783720901618548780) (lf 35737416605713) (lf 35737416605713)) (node (lf 794641) (lf 891803996086911014) (lf 794641) (lf 794641)) (node (lf 7584210993) (lf 107763280150566) (lf 7584210993) (lf 7584210993))) (node (node (lf 118209782161559) (lf 8264916043329066860560) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 1080959576537169966) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 108860778528776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248952545) (lf 1071946878650023972) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 9076843028238220197958) (lf 4630585349)) (node (lf 417827) (lf 8855446045267516456984) (lf 417827) (lf 417827)) (node (lf 864796144030826654) (lf 1080973870188331080) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564942040) (lf 81373390077966) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 24740957921293) (lf 954852741401444376) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238059478307651596) (lf 7084324430306089467934) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745221) (lf 891797947900542990) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 7305793440084505690132) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 14228676692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 109962706092076) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 882806692436803640) (lf 14295916691) (lf 14295916691)) (node (lf 140753663525096) (lf 17180917808) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 31337759301653) (lf 819734305474789392) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543157) (lf 8265096207105371308084) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509781) (lf 9445480638052814864392) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211529) (lf 7305739406784581795878) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 94568469331996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441906360) (lf 1008922873220038740) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990887) (lf 130851414065166) (lf 1990887) (lf 1990887))) (node (node (lf 774698310208405636) (lf 10940039198) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 8264961087021922041886) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258756) (lf 747682760361295894) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 59930564993069) (lf 140747555733526) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117108525670547) (lf 5829855753602429288464) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322573477) (lf 819750794793762862) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510599237781) (lf 1071965571220619334) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443547829) (lf 140750642741316) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094462601) (lf 123154966773776) (lf 101715094462601) (lf 101715094462601)) (node (lf 516147) (lf 963870381587398710) (lf 516147) (lf 516147)) (node (lf 761931) (lf 9445615746041636225032) (lf 761931) (lf 761931)) (node (lf 3473693) (lf 1153022668266995760) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (node (lf 3288653833) (lf 7822239228152575868956) (lf 3288653833) (lf 3288653833)) (node (lf 117111478853765) (lf 698140414741495816) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 1152999578522746894) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911371) (lf 1080959579020197934) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071952929991475342) (lf 10603823134) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 614471) (lf 15973179502) (lf 614471) (lf 614471)) (node (lf 7584210991) (lf 9076770944255903072278) (lf 7584210991) (lf 7584210991))) (node (node (lf 7822230220957885309060) (lf 702640715162943504) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508519) (lf 954858784151928878) (lf 65424767508519) (lf 65424767508519)) (node (lf 47834326425623) (lf 5534689829625983565832) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248919741) (lf 135255500439656) (lf 17248919741) (lf 17248919741))) (node (node (lf 1286299) (lf 7084324427007554584600) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 900825483691229248) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 675616913140924428) (lf 6510321749) (lf 6510321749)) (node (lf 3457325) (lf 1153051255569743920) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 9076689904751377694788) (lf 1138823)) (node (lf 10551960982613777399830) (lf 8265042148516679974936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 131954281152576) (lf 4228309039) (lf 4228309039)) (node (lf 1040479) (lf 972854491231944716) (lf 1040479) (lf 1040479))) (node (node (lf 900803498022609028) (lf 3473791) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11745452171) (lf 8855392004271011168284) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964805) (lf 891797947766325260) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 135249863294996) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724123619464) (lf 13423370312) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583834161) (lf 98967589650476) (lf 7583834161) (lf 7583834161)) (node (lf 5167980561) (lf 1071947981182058534) (lf 5167980561) (lf 5167980561)) (node (lf 8657969257) (lf 129753513033766) (lf 8657969257) (lf 8657969257))) (node (node (lf 100615985488007) (lf 8264925050528321617936) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925158) (lf 864790089602433076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 130851011411976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303352131776) (lf 8560172045895129923620) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 9445840970003470270552) (lf 2483200005)) (node (lf 1466531) (lf 6346391615862070296604) (lf 1466531) (lf 1466531)) (node (lf 96718788228421268288241712) (lf 14227767372) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140752589668568) (lf 6789077437138304417806) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 42334217805837) (lf 783715955829489692) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 774706005782396958) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973286921) (lf 1071941932995690510) (lf 5973286921) (lf 5973286921)) (node (lf 128108541542600) (lf 9445777882225291624468) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46731190509587) (lf 117660831432790) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638579237) (lf 7896161321232462676012) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 1071957876786708536) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 127555697705016) (lf 16443662547) (lf 16443662547))) (node (node (lf 48932092846103) (lf 864770301748576272) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288719541) (lf 1008905281033994292) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509721) (lf 1044909887320358920) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244301) (lf 7969885243834116915238) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3359067) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 7895990175650529263644) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 123159664394326) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 738668407435853838) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 864785697394393132) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 864777994974527518) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258696) (lf 1044920335768289302) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110016382146554406048989228) (lf 882787994900496406) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108525703317) (lf 7822104113566684741648) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025317) (lf 100067235512366) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 1062977065811017832) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 130855172161606) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119307280490633) (lf 5829873772398985314328) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564861) (lf 8265096208204882935862) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 8560262102494514708488) (lf 1827037) (lf 1827037)) (node (lf 3408159) (lf 972886377069330480) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1677860873) (lf 3309933) (lf 1677860873) (lf 1677860873)) (node (lf 7046750217) (lf 864776895462899740) (lf 7046750217) (lf 7046750217)) (node (lf 8412670170696942895236) (lf 85221278351368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 9076870019049658892302) (lf 15638241477) (lf 15638241477))) (node (node (lf 783705509597364358) (lf 12080930868) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3288719405) (lf 8855401012569777553438) (lf 3288719405) (lf 3288719405)) (node (lf 909327) (lf 828752501791981604) (lf 909327) (lf 909327)) (node (lf 131957436268774) (lf 11006246948) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 47832447000599) (lf 6715326490739862650896) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 95665967956014) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 7231790284410349322248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753327849660) (lf 135255903092846) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 1286173) (lf 94568200896536) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 963875879145537600) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 101164465455116) (lf 6241820701) (lf 6241820701)) (node (lf 3506479) (lf 7305793459875714990136) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 8707908145663846449220) (lf 1204363)) (node (lf 855771350710796430) (lf 1008889885857775640) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 1080973869248512072) (lf 8523341871) (lf 8523341871)) (node (lf 15101321375) (lf 7231952416195958210572) (lf 15101321375) (lf 15101321375))) (node (node (lf 9597722763) (lf 864780748316999696) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131685) (lf 963856090620674076) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047028807) (lf 698139315632504846) (lf 7047028807) (lf 7047028807)) (node (lf 16040911047) (lf 882786895388868628) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731932296) (lf 116561319460940) (lf 9731932296) (lf 9731932296)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 6510157841) (lf 108862053597232) (lf 6510157841) (lf 6510157841)) (node (lf 132507192107241) (lf 13153894448) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6715326495144419672198) (lf 7084360451406527102992) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 900818886621462580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 6789140484234552836104) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260675) (lf 9445777891021384646692) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000343173) (lf 3293521) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 8264852999531353325596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806492703664571351088) (lf 15033172044) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 827427) (lf 91268994875406) (lf 827427) (lf 827427))) (node (node (lf 95117487743115) (lf 954848888547205148) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 8855220868584682405918) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 747682760227078164) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 101165136543766) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801155093) (lf 16107462768) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 117659287601196) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 1044942876092203076) (lf 64327403610133) (lf 64327403610133)) (node (lf 1108019665060905138) (lf 140749837434936) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 48932092846089) (lf 109960827043856) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845495992472) (lf 864791189114060854) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311307448473) (lf 7305739390291907379208) (lf 119311307448473) (lf 119311307448473)) (node (lf 3277079) (lf 9445804913718660546598) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583015338118) (lf 6715425576528734748700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 131956428636256) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 9445480641351349747726) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603750411) (lf 1008913530458210348) (lf 25840603750411) (lf 25840603750411)) (node (lf 96218744414351) (lf 864777998329970718) (lf 96218744414351) (lf 96218744414351)) (node (lf 128656485138570) (lf 1269808) (lf 128656485138570) (lf 128656485138570)) (node (lf 16175177957) (lf 1153003976569258006) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516339626117) (lf 6346382602065745772560) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 7896071250339426730030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9002984002601856041108) (lf 630578717843881992) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805928259798) (lf 127557845188696) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 972861642219094152) (lf 7895909108658213191704) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 8855401025763917086774) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 5534662810227242549260) (lf 1827027) (lf 1827027)) (node (lf 3522847) (lf 1062968266563715120) (lf 3522847) (lf 3522847)))) (node (node (node (lf 84122371432583) (lf 3277173) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825508361) (lf 8855301932278463594524) (lf 3825508361) (lf 3825508361)) (node (lf 98531217821732469624815622) (lf 972862740790706184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 7969669061156398088212) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 12215148598) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 123155906297886) (lf 4362477615) (lf 4362477615)) (node (lf 630857) (lf 1044925283906158628) (lf 630857) (lf 630857)) (node (lf 131957436235950) (lf 118758262374436) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 87421443301523) (lf 8264852992934283558928) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957927) (lf 954858786970566702) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 82472499068936) (lf 122610110881991) (lf 122610110881991)) (node (lf 115457138711704186634616894) (lf 6789149506826970382372) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10478164998020038606868) (lf 95667712540696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581245) (lf 105561572606016) (lf 1581245) (lf 1581245)) (node (lf 15101304989) (lf 129751768203276) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 9445615772429915291704) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 8560262136579375169606) (lf 1597587)) (node (lf 8191210140077751713934) (lf 7896161310237346398232) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 117661166649416) (lf 12953575583) (lf 12953575583)) (node (lf 8657838169) (lf 8707754992490189996044) (lf 8657838169) (lf 8657838169))) (node (node (lf 13624270987) (lf 13087408144) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 131951865233436) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 747682759824424974) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 7231952420594004721684) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161191059) (lf 1597516) (lf 14161191059) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 7822284272944942678060) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167571) (lf 130852286480432) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837160) (lf 15838576688) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7896026205551489900678) (lf 810727106220032016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772813337) (lf 1008905279020564532) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332425) (lf 747672308155727880) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 1044926379994775590) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 810742502000967812) (lf 6420241642551826022428) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1153027620231151800) (lf 117661971955796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 108861181181966) (lf 1990885) (lf 1990885))) (node (node (lf 95118293082253) (lf 819741998096760862) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 8264952079822667284510) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906181) (lf 1044920335634071572) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 127553416003606) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321931657363) (lf 1335422) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593222676) (lf 11543756844) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 972886381565771846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662549) (lf 129755526299716) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573028832560971784) (lf 9664299024) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565532897432) (lf 105565330604086) (lf 105565532897432) (lf 105565532897432)) (node (lf 977398781112287384) (lf 9445561702846107680776) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3490073) (lf 1062950674377408560) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134610055) (lf 3490145) (lf 10134610055) (lf 10134610055)) (node (lf 3825524773) (lf 8264952078723155656732) (lf 3825524773) (lf 3825524773)) (node (lf 97926090784102505085681668) (lf 108862054031430) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 972855590743572494) (lf 7852630117) (lf 7852630117))) (node (node (lf 96216999387275) (lf 94568939765804) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 954849988058906654) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315497029) (lf 13288824902) (lf 7315497029) (lf 7315497029)) (node (lf 1080994218402152620) (lf 7305793441184017317910) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7822122132367603810436) (lf 702640711807500304) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424645268) (lf 864786794422992942) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254355) (lf 6124958618387998687240) (lf 65426915254355) (lf 65426915254355)) (node (lf 135805122822326) (lf 140751984918616) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 972878684850651272) (lf 711652309108768792) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466523) (lf 123157516910646) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 7969633027961332547596) (lf 1728667) (lf 1728667)) (node (lf 3326247) (lf 1071984262045827120) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 110510650499205) (lf 110510650499205)) (node (lf 7046897713) (lf 109961632350236) (lf 7046897713) (lf 7046897713)) (node (lf 127008023044231) (lf 1153006725885853704) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 101165002326036) (lf 1892455) (lf 1892455))) (node (node (lf 1140973577) (lf 105564055633984) (lf 1140973577) (lf 1140973577)) (node (lf 62126769446959) (lf 10604232734) (lf 62126769446959) (lf 62126769446959)) (node (lf 794697) (lf 1153011674963247140) (lf 794697) (lf 794697)) (node (lf 62129856946225) (lf 135250937036836) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615985504407) (lf 6715389541134645952528) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505339063) (lf 8855446057362144362542) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441649815) (lf 91268592222216) (lf 119311441649815) (lf 119311441649815)) (node (lf 70927023743073) (lf 828752495148138532) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 846763051944411276) (lf 7896026202248525037592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 116561118134336) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 738667307924226060) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 9445624779629170049080) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 1204357) (lf 3391803) (lf 7969885260326791331908) (lf 1204357)) (node (lf 1302559) (lf 8265006119719660945432) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 8855446067257749012544) (lf 4362592303) (lf 4362592303)) (node (lf 778327) (lf 828739301008605196) (lf 778327) (lf 778327))) (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 10469605404) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 85221546786828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 129752305074196) (lf 7986798631) (lf 7986798631))) (node (node (lf 3288473609) (lf 109956263641123) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 7084360466799689891884) (lf 62126769446957) (lf 62126769446957)) (node (lf 925713) (lf 972868789379727398) (lf 925713) (lf 925713)) (node (lf 7584194665) (lf 108862791794726) (lf 7584194665) (lf 7584194665))) (node (node (lf 100615985488019) (lf 94567664025616) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 11677974574) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 118756383326216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248952513) (lf 1153011673150652452) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 9445777909713082318918) (lf 1409392645)) (node (lf 1351843) (lf 123155503644696) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 13422805064) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 666610813397794830) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 42333143965709) (lf 954870333587488792) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238057828838834188) (lf 774706002426953758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933166948361) (lf 972862741193359374) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388489) (lf 8560172037099036901396) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220629) (lf 14362001443) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 1008900880974053420) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 891813891691561016) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 107764488110136) (lf 7986913395) (lf 7986913395))) (node (node (lf 48929945346069) (lf 7379562399781945344016) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953542169) (lf 116560312827956) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441764553) (lf 828737101985349640) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227913) (lf 8560118003799113007142) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 6715398554930970476572) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 131955623329876) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 135249460641806) (lf 1892547) (lf 1892547))) (node (node (lf 774704907479523466) (lf 10603749406) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941189316623) (lf 8855256897381701435422) (lf 26941189316623) (lf 26941189316623)) (node (lf 972888033719779464) (lf 85222217875478) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722466349) (lf 747680004737122326) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283283) (lf 6346364587667236257808) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 7822239238048180518958) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771141) (lf 1098987171132375110) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443416757) (lf 118760544075846) (lf 16443416757) (lf 16443416757))) (node (node (lf 119307280507017) (lf 1008885489824694288) (lf 119307280507017) (lf 119307280507017)) (node (lf 516139) (lf 1008906378532192310) (lf 516139) (lf 516139)) (node (lf 1007711) (lf 7969885227341442498568) (lf 1007711) (lf 1007711)) (node (lf 3490077) (lf 891820483057057840) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (node (lf 7046832167) (lf 8264961085922410414108) (lf 7046832167) (lf 7046832167)) (node (lf 1026937276696404162) (lf 10402988040) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6778560549) (lf 7305739393590442262542) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938911367) (lf 11677319203) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664260750) (lf 86869874933790) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 909387) (lf 16510050422) (lf 909387) (lf 909387)) (node (lf 8523735087) (lf 9445777883324803252246) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 6346391609265000529936) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 963865983540887598) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 81372987424776) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753864851676) (lf 140753058660456) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 1302683) (lf 774702703892070424) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 8265042170506912530496) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 90169349013516) (lf 6510321741) (lf 6510321741)) (node (lf 3522861) (lf 1108016358136594480) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 9445624786226239815748) (lf 1204359)) (node (lf 10551960982613777399822) (lf 109961363914776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 1080969472141819968) (lf 4228309023) (lf 4228309023)) (node (lf 778271) (lf 1044912086343614476) (lf 778271) (lf 778271))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 116558702215196) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 1044920335097200652) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 140747421515796) (lf 15638257863) (lf 15638257863))) (node (node (lf 79724123619464) (lf 116553870311459) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583703057) (lf 810742499382820908) (lf 7583703057) (lf 7583703057)) (node (lf 7584096333) (lf 1153012774474874918) (lf 7584096333) (lf 7584096333)) (node (lf 70926084153393) (lf 130853024677926) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 118208171532423) (lf 95667175669776) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 7822284277342989189172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 135249057988616) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 8560181053094384680996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 8781713156148537688168) (lf 4630683653)) (node (lf 1351717) (lf 7084261378811794538524) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601592) (lf 1080981565829988428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 140752589652184) (lf 9076473702282449567758) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 81000834017446539126980612) (lf 864780749122306076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 6715398556030482104350) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047028745) (lf 1107970730014720014) (lf 7047028745) (lf 7047028745)) (node (lf 131957033582792) (lf 90170020102166) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 29139004497941) (lf 15033720928) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 116559775957036) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 1153022670079524920) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 129754720993336) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759285257) (lf 900799095412162576) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974297) (lf 131953475846196) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441666201) (lf 1071931485487235080) (lf 119311441666201) (lf 119311441666201)) (node (lf 3277077) (lf 9076689888258703278118) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 2617434119) (lf 2617434119)) (node (lf 127005875364007) (lf 8264925057125391384604) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 131955757547606) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 8781388847497343172622) (lf 1925283) (lf 1925283))) (node (node (lf 25840603766799) (lf 94568939356204) (lf 25840603766799) (lf 25840603766799)) (node (lf 91276186993368266130636814) (lf 8265006123018195828766) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044953874296242312) (lf 1071941933532561430) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175177963) (lf 972859988790083606) (lf 16175177963) (lf 16175177963))) (node (node (lf 99516071190661) (lf 83572547584016) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 819750798149206062) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 1099005862830047336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13798732086116386390102) (lf 134153707094086) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 119309428007061) (lf 6420169582758764707864) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548467) (lf 116560447045686) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 9445705818034183798792) (lf 1810643) (lf 1810643)) (node (lf 3440927) (lf 1062958370958917680) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4899086345) (lf 3285391) (lf 4899086345) (lf 4899086345)) (node (lf 3825606693) (lf 7822284264148849655836) (lf 3825606693) (lf 3825606693)) (node (lf 1026937276495052932) (lf 828747552714588168) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 9445804900524521013262) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206245908618) (lf 12080144436) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 35737416622125) (lf 117658348077086) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449698319) (lf 882795697320525860) (lf 7449698319) (lf 7449698319)) (node (lf 1080995317913796782) (lf 101166076067876) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832447049751) (lf 7084261372214724771856) (lf 47832447049751) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 7896161322331974303790) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 7305577260705321746440) (lf 119311441748167) (lf 119311441748167)) (node (lf 134156258083004) (lf 140753461313646) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 33537050976269) (lf 7084333434206809341976) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559221) (lf 1008911876090331200) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 107761535320076) (lf 6241755165) (lf 6241755165)) (node (lf 3522863) (lf 8560172056890246201400) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 9003056050843736145988) (lf 1335435)) (node (lf 999886538786652302) (lf 1080947480969445400) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 13422395464) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 8707691942095406694412) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476770955) (lf 107212048007184) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 8855446047466539712540) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528713) (lf 698140415144149006) (lf 4899528713) (lf 4899528713)) (node (lf 16040911015) (lf 1044916484390125588) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 117660831105100) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 7583899665) (lf 118757658394672) (lf 7583899665) (lf 7583899665)) (node (lf 141303419363565) (lf 13288128560) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7895918115861830975622) (lf 7822230214356251344912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 8265042163909842763828) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 7305649318299359805448) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 8781713118765142343716) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3162451) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 8855148809891132719132) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744825) (lf 123153758814284) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 9529851918) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049483) (lf 10940022812) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812884109) (lf 95668115193886) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107668906183) (lf 85222083657748) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 107762206408726) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509573) (lf 16107044931) (lf 46731190509573) (lf 46731190509573)) (node (lf 93089501971846011145191444) (lf 8855446056262632734764) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 51132995510293) (lf 1062957274601717828) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 108864805060676) (lf 2007157) (lf 2007157))) (node (node (lf 10330428896601853558792) (lf 954842291477512208) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105565532897460) (lf 7822284278442500816950) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622395033) (lf 7969822176946659196936) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326231) (lf 882806686598234160) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 7084360458003596869660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 1080987064327864416) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 828740400520232974) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603750407) (lf 11544059948) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384971431) (lf 900806791993557022) (lf 131403384971431) (lf 131403384971431)) (node (lf 5167996997) (lf 1007664) (lf 5167996997) (lf 5167996997)) (node (lf 132507057823917) (lf 7305739397988488773654) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525670533) (lf 6420169578360718196752) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 8265006131814288850990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 6789032397843495747592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259766) (lf 129756868477016) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 972878684850667668) (lf 8264843990133075312664) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564843) (lf 117659958689846) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 78074720927756) (lf 1827019) (lf 1827019)) (node (lf 3178789) (lf 1108004263508508720) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110510650499207) (lf 3309941) (lf 110510650499207) (lf 110510650499207)) (node (lf 7046897701) (lf 105563585773596) (lf 7046897701) (lf 7046897701)) (node (lf 127008023060679) (lf 1044920334828765192) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 90169885884436) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 12214362166) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719377) (lf 1008893186406088734) (lf 3288719377) (lf 3288719377)) (node (lf 794701) (lf 1062939682415673380) (lf 794701) (lf 794701)) (node (lf 131407344877742) (lf 127554355527716) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834835) (lf 86871082516496) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 8855401021365870575662) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653084887) (lf 6789077433839769534472) (lf 135804653084887) (lf 135804653084887)) (node (lf 115457138711704186097745982) (lf 8560036937906308562980) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10478164998020038606860) (lf 7084360455804573614104) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 7896161332227578953792) (lf 12685058221) (lf 12685058221)) (node (lf 1810645) (lf 130851279847436) (lf 1810645) (lf 1810645)) (node (lf 3391797) (lf 7969885253729721565240) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 8781623065464292442182) (lf 7158066364012550996100)) (node (lf 303139) (lf 116558433779736) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 123158724870216) (lf 12819292335) (lf 12819292335)) (node (lf 12987084341976450695256) (lf 8707836057283482812428) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 7453250302387237781643) (lf 864774695634100248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 10470015004) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973286981) (lf 85221681004558) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 7305739396888977145876) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 8456339523) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 8265006130714777223212) (lf 12282405043) (lf 12282405043)) (node (lf 102158438002440724053245970) (lf 134150821412912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507124990184) (lf 15972810800) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7896026205551422750854) (lf 7084369458605781860368) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 1080962874132234292) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332377) (lf 6789149491433807593480) (lf 53332287332377) (lf 53332287332377)) (node (lf 3514795) (lf 1071947978161651750) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631049378) (lf 7084324429206577840156) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620231151800) (lf 963886876946251860) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 118756785979406) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 864780749256523806) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 98966650126366) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502109321) (lf 1071941933398343700) (lf 119310502109321) (lf 119310502109321)) (node (lf 15772246187) (lf 129752439291926) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190675) (lf 1032259) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 8264952088618760306734) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 1044943975603830854) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662517) (lf 130855037943876) (lf 16443662517) (lf 16443662517))) (node (node (lf 84122774184073) (lf 116557896908816) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532881048) (lf 864791192469504054) (lf 105565532881048) (lf 105565532881048)) (node (lf 1008925627905540248) (lf 7305793433487435923464) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3375389) (lf 1071957873766367280) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 2617548809) (lf 98966515908636) (lf 2617548809) (lf 2617548809)) (node (lf 97926681079912863791333380) (lf 130852286586990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1044913185855242254) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365063) (lf 900815593925050414) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458745999) (lf 963857187447865374) (lf 131404458745999) (lf 131404458745999)) (node (lf 5167947789) (lf 14496784472) (lf 5167947789) (lf 5167947789)) (node (lf 1957999) (lf 8560172038198548529174) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309074) (lf 7822122127965194256400) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1499191) (lf 8855337970971087274030) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 639585917098639368) (lf 65426915254343) (lf 65426915254343)) (node (lf 1040507) (lf 129757942218856) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 7895918115857467949080) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 1008906380545622070) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 81373255860236) (lf 1663131) (lf 1663131)) (node (lf 3375405) (lf 1099005860212703280) (lf 3375405) (lf 3375405)))) (node (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046832137) (lf 954848888547278876) (lf 7046832137) (lf 7046832137)) (node (lf 1035945575462789314) (lf 698136016963354636) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 107762072190996) (lf 7449944167) (lf 7449944167))) (node (node (lf 3288473615) (lf 12886237248) (lf 3288473615) (lf 3288473615)) (node (lf 4362477613) (lf 7084333445201925619756) (lf 4362477613) (lf 4362477613)) (node (lf 925769) (lf 91269867372582) (lf 925769) (lf 925769)) (node (lf 70926084202601) (lf 140748495257636) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118208171548823) (lf 7084324422609508073488) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 123156980039726) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 9127198728) (lf 135804116164759) (lf 135804116164759)) (node (lf 70927023743041) (lf 891802890870849572) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 990878240020267148) (lf 8264961083723387158552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548461) (lf 954868682575216704) (lf 1548461) (lf 1548461)) (node (lf 6510338135) (lf 7305649320498383061004) (lf 6510338135) (lf 6510338135)) (node (lf 3359031) (lf 9076770962947600744504) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p31572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19b48c351918e5e0f828c7c6e518b546361148256a3171a3c25991898cda1ab28c3c4b30d5146161c08256a3071c5434586f0a3031c54867517f814204528bbc44f22ed45f638a86f0a2f71f043e64857851e0f82410c857104145de0219176a2f31a4487b5177897a11b2342c4490d0a157c23a458b8a9205722bcc54b069e05822b9c5790ae617822c4c5890baa162a866c067219945d633b854722351bd622786f4a2e71a142b38474a2e3015c04443938d32016c242439187220f541c9516f806604243ae516d8cd61ab28b5c00700060652437c003032d11fe228847e8f6b21bc3da51698986022a1aec06109050d661ae83cf06b1459e2f891658c26189a855c067215521e60bf86170b0d218e2bd847e8e9f18dc3a78863110221e28b1c03301060034062419d833a39f40d88f2a833b06bc0da8e82833306740078198a2c30e948ac515fa2be458477b82751e59458613c82811ddd457e6c48d8104ee35ea8aec227007a08f28adc4090c0a44028acc9f907562e4a8abc11902b545562f885b10c4d21c62f987850c551f9643887e4a2a707fc08c90648fcf20743f35151812a030210dc3d3079a185410d514f883e0e2a8a6c119032d417e169875f20bd452e0548a82a29304640b0475d812a03123acc7590c8a1d7283bc1e720ee17828a0c1452281451e20d90be8c5f113c2f8846e8c5b18bc2e6862c901b22441e5881d101945161b991439116200e43e8802a28317e4219513f85760b0c14480c2a27b0e0c2c2420383ca080a89dc6150c4d44e604a80c2a26f07ac0f280c2a26b148c39a4873910221ca899c09501d544c61a0815aa25f08ac144801ea25b106c21d512b80221952894c6970de121d64378874a24f0c7c1f0512580860572891c2290d2e1952890c69700b2095288fc5412235215e44087a48fe321ec3f8483590ae20d288ec00f002a03aa41ec87d1079446e22784bf007211b288cc68b0d55445e203842c88bf111c22f511590fe20a2889d113222a3c2c12d8ef6a22b09cc1338eeaa2273bb478d82611e01021602b8084a2231a2c354510f84521a5c32a801304ad4436223865b0942117a885c72d0bc1026e143809b01d1442608280ff1bad441e3a3876a819704640ae40c7818e0014065504f8842413a880d1010c3d44160f1840f02d20832881c1e3082603641075101886243fe42e885f103108660f38218a1fb15b4222c79b0f9d05963b5876d0e5619c432a415f82be001c0b24443844e00dc33c834d0485023622283cd0885022e046800301151e4e02184688f2300043c98790a1f70264062448780ca121a3ddc88510b1160643e87ba890f11442c08699090d43e63368466a1ef08a41bf82568f63152c2dd47978f2e1ec287ac66b0d5543ce19383e0a1e300540cb50ef87f60ffc12250eda07a2a1c0548a44a08b1dfc82250eb889e089c022801ea1d319cc23350e78966437a872c67308dd438e14382b8995b32b42f050e18cf60114235482790ae209a86fc68f21b1437608d83e0813f07ac04f50db813a03aa240c451090143662288482a1af1a5434e82e2a1ab08a486a50cd88a2433286ac2570d221a7426550c3802a067a3e5d0c30f95434e36f82e6a1a300540ca50cf8d6e1bb2866c69d0905432e34d825684b308a412c50c9823e0652863c119032940fe2fa903ea18b0ff410050c3910e2162860c157028a007a0a8c14102a2007a85fc28705cd08062fc8200a17b1a6485dc451090d42e6228869d090d42de114869d04b142d61f98440a167208c3d6c87b0f5942c61fa8440a14f079485347af904a21bc3d7486b90f621aa857c5f307f61db2856c881104142ae34e8256a153216441fc887107d426684c883e905f1f0442d479d8f3a20ba3f0c8830fc1211642f88448f371e6c421509b83ca426a853c3f3040542961f89080a1471fe443e87c2a14305fc0ed509b8bf6426a84fc8211102219a84ec1e703d603aa84dc4010405426644387f4a12f0a1c17150958d1a1aa2358c6390ead1abe35786390d61424e322864b0dd9424631c863b0dd9423e3498756a11b01b46bf508b87e210ea844c3b32095421e1ca908587b60baa841c22b045a0f82840c287057d41163af86e1208941fe02a8087000a03aa83ec05d01d541ee40987c191061f0283cc3b91e2541de0908218a0eb204c3fbc8830fed41ce22984550bc141c628e853ea0df14742b6506d867e41a2835c31f20d30a1c1fb83e082970fe40a58432a0cf0fdc15f5065840607fc1fc8160a0c70924780506182a60772827c1e702fa086237ac67708d91bce37986430de903c6068904e81df03bc00680f09037224421687a18f42206a3f7c7a10fdd417e3bb888d0fd721c43f5505d97860e645cc47e9910e1fa282dc119003d41660f3821aa0af14842a9504f8ebe413a82ac1e306221024218820f20a72044828c8870f95413e30781e30dc2105c3bb820f209b223c3e9c85f0fa522164438884a0970fbc21d5049850e411e1fb82baa08b102c3068777208710c4820c885110e204281fc3fd04051e7e3cf87c6a07b40f459480a7130d40f605280ad137910d6325863b080217ec21982010ede052c3a4420183ca0534100443383ca08021e0c435078210ca81dc1e10bd20f9c0fa503983c61814204820ca06f140c81ac4f7187140ce1d084050865) (ReplayFast.packedGroup 6 0xc12152718e5e0ca2937c03b0a9949b633d8045244d49ae12a906b231943de03190f6a4d3010433c83510485499e27b8a24a4cb21042b45263807e11a2930c67b008a11ba92fc29107c14976325863b0e91496e022846c8aeb15d42b785e0a4b315243c95257808a48a28eec04323b9495633792538696090a928c06721cd493e333845e9f1b199c7c6524d863e0e3a925c68f06b9492634784b70d590d2634e825485630d241584085838e0212923c83d106d491633c8242a4870c7c20f838ea48317342c3523f8c72436291ec639048148ee1fb9080a473054c82b523782f2049291ac057038a0222919c03700b248a2918c66f048148be2f88551245b1754313522b8a661182158c2b1047948a6348866f244f463412a824320d60902912c67b0485488e1eb82bea44319ec120521f80ae0714041521d806e08f290dc05b0976021a8ddc05b235946de01c84c1010d427e2a5816085870464161914c90cb0b7443245458a8a46da32dc65b213e443285cc051237538ce85c8e32a4330ec421d5217855e458635d9160a42b106421e42a7854e1fce3f287f2a427187c403885aa4230c7c1a9520f8d360952906c28f0ca942e627590b88a9b15342375161812e0a4285cd0b91de5427e84f86a2a173458402c90b8a413107422051619c6613ac8b050b38cbe023c015829b015e42cc22f5161a2c24824889520ba12244628c0c68b2301482625d8ef2a40f19a435552058a1e2722901d06b077948061e88202a3ff195c38386a2a3fb0d3c2a751fb8d2a42ea8fcc14702494436015910ca3ef198c23051f5879a0e528f9c68d0d5947c61f98432a3df107410a51ed864204928b0d1611c6547ae02c8086a3d31a348d751e7934205bc4e05161a3b645828f2c325024921ee43d8f891eea099c7be51e39066208a8f0c3072089477e30a8216a3bb153437a51db80b612028eccc1d02de2f0a8ebc05b10bd470601c919d8cda11aa843ccf10bc13e3e20f90869f1b137c22f4f8b9f1a3e3c2508f8aa2e719a4354516189d63bca886c4df22193e3624a848b1f19454e339846aa263221c35750658e321aba7c1c0b3003d393e84991c8910f1e2c04648838842220630a905890ff17d40ff487d89d613a4727487b90f63e0c1318f7690f709ac13e8f7290cb1a5c12a44858d3a121242fc68f090921760d3919c90ab41cc8e047b7834e1eda429c05521b121460f291528dfb07948324579839e15e2366c6fd0d99213e2249172909b109c8b0481d823644c20fac1e103e908260f18208841f078c1074235843e08d20fbc1e103ed07e60f081f883e307840f841f383c207ca22dc44708b51176223845c88c7111c231421183c60842106c1e30419082e0f1820a849708841254475889211d23bcc75f0ef11dd63af87748ee71d7c3b947778ebe1dda3eac81d0fa91f2640e87c89013217c404480f90be21723dec85f0f791e6640787988f53203c3d447f990fa1fe2403c883100d1e5644187949017221c40547ff910e1ffa419c87b10651eae44087aa8a3f21fc28f431d90fe0c723c7c87f0f1d18de43286368b9721542e5483790a2172a405c84d0b95202642985ca900f213c2e5451f906e147a1e5c80b07951fce40483ca8f2b201c1e5431d8fe60c72000c79500011e3e3c780008f331e6400051a983ca46a28b3c5a522cd47560e89168872711441c9435d88a20d72881c60f22051e4e2278792a117106c84550ef844e43ba874c44f21d1439622790e4a1f3113c87c503f83ca40fa092c1e902490a46115829084ab08a412a42538452094a26ac45309a907f60f281fc83ff07940ff420583ca0812122c2270489090e1138242847f089c11f4241844e0902128c22904a111a6227846888df113c237448588a21212194c22d065114ae22a852a847b089c11e421783ce085a10ec1e7043908560f3821488d7113c2354467889e119a1c4c063071145e60319178a16f019c85b50e1889e43828e9c3db07ae0e328e8c5210b05473e0ba801e8587036c00f42bd857a0f4416151cd80b642ea16dc5cb07960b6c42951998d2a43622bdc4b908a215ec1c951218ce64662835c41f20d51f1e3e383cb05b7217c405425780b208a4890869705ae0b6c12b51cb80b246123eec80f0fb9095e12b837586ea0f828e4c6930ea9432e041800501d90e2611483892195471e2b38a20a38b08a41c0869b04a54616114918490c71a64431483b910620ea8e1d07b085546ee22491baa383442c2f081210a5546fe03390b8a37b04742f04461888e1182855c229215546ee2b084749087172c421887d10a142ae1bf90aaa373018485d51858d3646128d8c1cb236146de2a185e0a36b1a3c241c45100b6120a366c29b0cbe138c36651b3802a03ca8d8c035011145de336854922ed201644388050795461e3479186a35f1cac3aa48498cd21adc38a86dc86670ccc29c813a905320a443f85a39092168a8d6c4510d1e12ec241484b845242aa2acc035010515562aa85cf0ab11ede08b853302e6168c3db880f109546ae3358719223111b6227846ca35317e40ff51a78cd6469634686aaa3470f6c17051a187a20b828cfc4c1231146760178533022e11840b9881f0f6721fc3d9519b8706066a8ccc44f007e11aa8cbc34f0a961d228cac34f077d1b3635a86cca327191c324801ea30f)) (q (ReplayFast.packedGroup 6 0x229e1308cea914b163c0f485d30bba07ac68991fd196e154429981a7114e229400f51fd83d207942e985dd02ba47f40ad53ad83d2079c2be8196a75708dc15c519383d207ac8c953a38c3a30d2609c5d30bba304c5ca87470aad322e6458cd4a743041426f89809917322c6714d0b811e03e40574c8b87a60f7c15f8d0b2746319c645803919b60a6c9d053a999ba123c6704c8b98c200e401b8c9119162ca29d1d3a319014e9e0f581e701e60b741328c84a74b040424890b2a7471384080829b00d60f4c1ef82bf022a26029d0c4e3165142ce27190b2a73f0f4c1ef82bf021e13844c0486d90da209c22f539d89d233c29cdc4e918e54e661bf916aa72f18143e5539598d24e1c13f82550d2233d29c9c0f319594e0e348825499234e449c18c90a7230a5c14d8cf6a71f4e3c16582c71a194e3e2ef85d90ba6177464e82c919594e360f581e701e5342e1e983df057e342c68d8c87271a33ac14e84e1119d4e361e983df057e4e2e0f481eb271534de642825b04ce320c9188c8e9a17342c1e983df057e07a40f58d3705320a6c9c58c829a6f342c1e983df057e34dc64588cea7170904113863f003d4e061f388d1881210ba467c1e903d6233c468801e9a6f0f4c1ef82bf1a6e07a40f590eb27024e269c284c1270f4e1c12d827118d54e1e674826518d14e169c2827304ce33a29c2ccf504b634229c0c1eb03d2113c00f864108d5342e1e983df057e34dc0f481eb1a164e0400f822727094e061e983df057e34dc6859381270b096c67b4d3783d207ac114801f0c7e4e146488d37048233da69bc44f1a6e0a5c26f88d0a70b4e14227829911a2322e27084dd19154e1631f844f270a0a6c46884e3048233ba9c2c24119054e0e14c8c82a70318fc12051078bee0fec88348298abe20a4342537f869a08fa9bec0ad03ed4dee115822905c14de62f492bea6ef426c01d9344831f06240c7801ea6eb14842d38550a6e70d442e45371851a0b9a9b7c6d50d9e19529b6c73f0e8a19529afc28501a64d7a9b5c4210c2e064410c53698c8a18e43a45367899e131c34790baa6cb10840be8214a6c7185c0bf8216a6c3185c0bf8218a6bf0bc420a86e720bd4d76210818d04294d6e2f4935726b320bc30f47cb841e0aa63e5861e85470aa41e182a2a69316a49a4535787da02940fb4ad58c06181456a53558c8a191c32487492282007a6dac48b094636d29a9c6b909a94d46200876a8a7f14742ca853ea58317ec96053458bf64d129a6c3e505de4d322e4c6790489135e2fd814a85d3172426b853c85cb0ba41eb82e4829b05348d4534f85da4d3614282a4821b0284086534b8a3a202a9a4c14d0aa1474e8e982e2a68f17d40a55345880210ca9a1c0d905a71b9c16953418c2616b431353238be64c8a99fc69b04a54cf6176930ea6771dec0465339827a4cde2948124a66b0fcc90c533387ea1e24942533187ea1db294ac3f525294c7630884170e9a4c72997c3ef076610fa996c05f04a10bce17982850d8e02b4152532b882e18443bb53298cea0902736c74d1cd94c9e20d9088a64b1e243b5876d24f319c493c86dca6471e243b64295852a0cda990c73124f94c7e1f792b2a63b05bc3bc904d0421434e06690d28fdb1fb4169530f87d20c5c1cd8231066e4c3c154531b8cea08fa3f6c7d30fd94c6612482cea54b17c495253178f0e023298ac23f0cf219d43b752c188021db287dc6d521f64b02989c40104014c46152833b261f1fe43f1530d8b7a4c2e309862aa61309348a753078dae4c163688654a607102c3ba5301874a445a970c60d25c1486620c92188adb21142b652e587fe4b9297ec0bb25f94bfe3718776a5fb02d400f52fb863e0d5a97cc67308d94bde3a5816707214bd62fa903f086600ec05b813d003d200e40187cea5cb17cc97252f38cee11aa978c69704a54bbe2fa8432a5db017c17352df87fa4b7a975c8850eed4ba62928124a5cf093407082e0a5cb1e1496652e38f0a18b2970c6e10eed4b7e2fa9292a5bb183c06c8210a5b70ae433a8242a5b30fc495952d78a42161296ac0bd21350dc61248370a5a7184c2d68628a5a3054c1ab52cf80be007a966c6d90ed94b2e30a904ea5931fac16852b78ebe1d3418b92b6a58f0fd495952a788464a9a962c4170eea4b0e826820ea583442c3a451b38dce1dda774c74d189d39b637380d91dd246cc73652bf825e07d295ec35b07b60aea95dc12703e94ae60ac84329013202444752b7901a1de295ac6e708e640a2959c41b0881164e30684730e9a164c28e8568a56317d48f852af8e9a1dd2956c5d50a9d4aae18b8804a54b184c95252a987d217ac056813903f14a9e0718880a54b169431452a381c60b9a950c69104a54a7e01b8088908b2114447529d8d32120a94dc679047d4a6626a85e0a52f1e2404652958f121102949c0bd04051ee63e087b8a5231e24948504b88320eb48255291883242c2947c04104794a360b3874b071d4a2e337823ea14f17d4853528981b22e0a943c5f504054a1620c83b1087d4a0e0df914ca50319bc93fc0370481475e25d91d6a13f04640e1803b213d416e02e905aa4fb046c19451b380ba46cc0cf527b80c246628fbc53923ed219602f8864a4f3192c3a45277900a1f7c152522b8046129c9155275807a090292dc67b24b549560209254a4e7) (ReplayFast.packedGroup 6 0x2c61ef80b119aa322c1ec82e102524e3c9c281df8d6e460a094c1df07b20f7c17083d301620ae40f28129119222b405688e08253335409480b10042152429b8489270a177c2ec85d30bba437c16d454983d207ac2278039003d14de66a81df07be04a41e980b1057200842ef85d90ba617749c2853709760b6e16d8d048a6f4e142ef85d90ba6177486f93c305b7096c84341df81623354642825b190504a622e812907b20f7c22e82e105b60f4c05882b90042335464585370a92077c26f86310b4e0a5c591807d274118c631888ce8a930f641ef82e10a6e07a40f580392326007c3278549271e45f49c24631852e169e2758c9a8a934e2446f453783d207ac24581df0072464c00f864f0a6e45f49c788c9052e21f229bc3d307ba122424a849325f233d46a585470a920a5c6a78cbd06b60cd446542db85b611761e983df01620ae46458cd507b24e3422e82e285b70f4c1ef80b10572322c2278cd507b20b8409482db271e1176424938485b7238c26f81df89d6328a094c4eb18fd02c60f581e9044e008401b801f0162335464081eb03d2089c01b801f21d604a466d417189861ab2094c5d30bba137c245890919a6099c1318ce119b2130c92a855119be32c429989148163114466e40af844e00dc00f4049806e4e2a010c129004233549d889b7015e322c058817109be3234024809082e334c427484eb1a72328c35b87150d161bc416e82651a0502c60948cd5276226dc0578c8b0bbe0f7c0f483d30bb2174c2ee81eb21d60ae442480b109d209c467c409181223232094c02119aa4ec44db80af19160f7c0f483d303d6318463984df18e243ac15c8849025100866458cd5276226dc0578021230231cc094c4e918f1012e334804a804333544db85df03d217642e985dd03d6008424b84a31a6243ac058c271210d012e38a9110804326dc010804b191902462748c92809733542748c93009313ac9d38c7e804333541388cd5276226dc0578c8b0bbe0f7c1e985d90ba6177401082b9210e13a416d4021809233540838c8b276226dc0578669009607ac0f490eb1a62317401081df04ca09ec6828d270d2209548c6917924aa4ed4162835f199632ec37c8090809707ac0f490eb0092008466a8107276226dc057804b025220ac41690ad0f561ea468580b100e6099413d81a109d20c7422e852d0262344c0b8431d9a720c74651417182e232d44328c948253012466a8107276226dc0578c8b04f604a218ec8651a0504a6094831d09d213ac8c085df07be17641ec85d30bba07ac0f382e327250c760f581e921d6008433481df0d2209548c69179276a0b141af86f90e2a0c4c2748171199e317c048431389d234e2094c04b0042099468083130f4a01cc18e88230f5a04a218ec1a103d607a48758d2503ce117c22e86310a5a4ebc689855b1972065c0d18cc886271eac094cd0b194221942748d2c8093008466a8c8b276226dc057866905260a5c02487a50f4642b488a8129062621240f581e921d64e2c020831d09d2349c6988cbb26fe47dc6a3431d9a7205c469691f726fe3542189c5df0bb2174c2ee908719da012c9c39179230a330c4278cfa85b7212467c412984f63352024ccd5276226dc0578129009601240238d05199645e40f7c27b1a4d04a666a82970042041c9d889b7015e01cc132827b025234146788d2722f2495466581a3197504a62248cd506060bfc176827b04ca0a5c0f481eb09d213ac09490eb19d233e49ca82dd193504a666a829705264ec44db80af1916212469c812902e333e46969255197d04a601083df07a607941ec81a302e2131c0948a4b14da2a1438d8715087a0b8c8bc8cce825306840f481e7014604c4094845d103e1e3c48789190b4e1c540cb8cce82e3049c0f28a7b026204bc60940af83d207940f581e7191e31dc69f8021020e125c224804b015e05c414b8cf5044e43ac2648d3514f6241c48480a3003e010465e81ef0f4a01cc132827b0342068c68493bf1a5507be8568791025a11720b8cc8f18ee34fc08380af0096125c01081e903ca07ac1388cf5044e43ac2648d3514f62c8c484801f008208dc65e8b95025e04e4039882108b902be0f481eb09be34d4875809384e233d2048c047022e068c03987a50f461e9c85687ab0f661fc422f845d015e02c40b98171062618cc31a85370a5e04e4049809103de182c204831d05b526de9d88ce1191646046458669136e17642ee90e718c642ac92491850b0e4d9c42f4c63a1ce335464590df096e318c635871b1a5209ec6444d2984f6174c2ec86251a4a34bc69484df274531ae4db869d240e322a631d0e7191633546308c7918e21c1426f8c3918de0f4c1ec871b18fa10f42148bf296cb47cc2c349b7936e31ac63093c1191619a466a83df03d20f642e985dd03d6098c9c38c6f21d649549248c7118c6154463a84df0a6646041718c7905922d924dbcc8b278219a466a81e90ba617740f5810704ca09ec9c38c851a0243ac92a92491a06154465a8d0709be14cc08a89b6a787340c67484df052e2c8a9e0d3b119aa31dc1328d08a77f4e6466653bd9a1a34142788c9c905314cc41453bb8cd21b749dcc6430d554ede138827b19d94ed634886aaa6e701049b953b381e6042a9d8ccd504fe319a9d7c04b08e9344e0f481e50082057265bc6b72245))) (q (q (ReplayFast.packedGroup 6 0x348c68e9179198e087c34882290cd20f742ee8d21112e152434187711a2a163468f87350892159c39386650e9e24b435986548a9334848bc8cc70d2219a42ec85dd0d5645b438a8d1d105a12dc68b85870707158c1c1445da70e33fc675825f18d90e0e3b88c5285b7010c2c540af837e020a048c675056a0902024c0af19a601640488cd50042012422e40af812233641318cd4812317642ee83830342072c0e881c5114a02bc11491850a92161c16d8635090a02446608cdd19be32c466d8ce700a220a231ac2290a9207140e881cb03d207ac244807f2326007c8c6845106be330466e8cb100a2336c66f85610f6d0b6e1ef83d903ce19a4348918d04aa0ec435591810d5a0b6c040913305cd02be1c181c503a217642ee8635015e19a425d8b6523ad02be452863508a202bc4534635914a18d484e86f18212008231ac8a5070618d4378808100fe44dc01046f18cd207142ec85dd03a216141ef83d907ba47cc1ca87ab00f6464c8b9871505c21bc23d5c7ab010d22961c181c503a201e402a805900b618d42ec85dd0b0a0f7c1ec83dd0cd246048f982eb072a1bc63788cd3114a32946a48d431a7a0b341b685631691229667284f1194e32bc2b0836d16921b9c5ec46f1992e229466543838de20e0c02a805900b6015c6628cc7192e332c1338ccd230222962788cce87071bc40f481e7004200cc0449193009223846608197032a0e0c45248e1914e43dc6618cc704e63332024c2b5009122962ec85dd0976130c2c146f18de2000c3d5c033004102c60f481eb01611bc6378816707a60f641ee8907114a015402c805b114e19a43d588e1098647cc35783950e3611041de48e182ce17642ee858523fa238412d8e328f57460402d80550f55229648386f102ce17642ee808901060084084890f114e12ec261858523fa2384719825b114a345a487d19302ce0f7c0f485d907b217740f58229230a095400f82e708a216347198cd504e6460467049078de2243c04485490452241a487c67302ce17642ee805500b2016c48388a7230247cc2c68e330f56096c9de47ab8f56327a453d385114d241e2609389114f34644538cfe8de319d4378824091c713048e046f1856a008402a805b0de246042ef46f18de20082470c5dd0ba615442ec81670b0a341c6828d03196a158429981a71439237e0e29399243d235601d80c0919f00cc04348cb80760322057c1e903d602ba44bd1790d2217642ee8067230a436485d84b70b0d0b6e44b81110042000c2d383d307be0afc080889707b20b6c02c805b05c20c7469b88cb1956138414d8980919713ac6a08d0509c20b1c4c5431d863a327a16dc0210202079c16d8c87193e346c46584e1131603644b948cb993e0f7c1ec82e100ce0c762758d1485b7319c010800307a60f7c15f831d05b648c464848978b4e0f7c1e98021057e015402f88969193184410748ad800603ca44bc0210006225c69b8c86912f319c0108003112e22b49c89231063922b668d829d1159225e63380210006225c67f825f115b33ac9188630912f319c16d831c905b20b468e487da3c6117a429c05f01e51fc64e2878f93961e044d545a78b4e1e3c3f8484f905a09942748d04905b13a468a482b9a46099468748219a3a09946864817a0a610ba3f8c3df07b2008402f82e300aa079c3d9c11501dd177e2ef87ab89da13ac6a1434980ce0d223d4c81308551e9e3f288168f4740f44b145df8bbe17642e985dd195a13a465245a78f1e0f7c1ec802102020b9c2d38059021e1e9c3d1898905fe1b644bd47a38bbe17642e985dd03ce0bd44b789ad01b21b9c65645a78f1e169c63387a30f4f327c2768d1c8f47099464e84ed1a191e464ba898d134227044e391e71cd9169e010805b0b4e1e3e38a80210de2319c66a827f19c11bc602c863599aa33841338cd28b1707a40f2858a8c6318c467f827f1a1118c6132826d1a310c76010800304ca09c413f8cf51a12323c6a6922100be019c18e8ca9274a34fa16dcc6702020084001827105b648c46418cf700be4e7a18ec27f1a690c4e13d8d0085b748c49c341018042335464080f90202326402a8c6681230b6c048848f094a34f216dcd311a6a12646994091812234fa058c63f0c82007a048c48d1a95008618980b101221b7c01082290a92091c16d8d3109d60c7216dc1eb03d202c411482db003e335404888651902041426f8111112d0b6e1898cd505b602c4010809110ca00dc1398c9b09d633c2189ccd505b602c4010822903d207ac228801f006e09cc66842db991602c401082290a9202448c0886519aa32041ef81e907a607ac69a84df0252114400f8037057233d414b8b28825332a42758d3e81230084058822903d207ac0488037003e11442d3409199aa008405882db025208a42a48c8b07be0f4c15c863101221a7431a8313274201f486c43139a6a09cc677409181220c4c26f93a100fa4ea45914313862634c2318c1e903d6007c467863f0c9a1b7439184f70f0a2352094c293009217642ee863102521a7431a829719ea09f467690ab230a42ec86c84b90b0d18d66418273191d18c62388091052e13a467c42db87be0f6405886910042095417382db0b4f33742748ce48a6f1c6c355445d99a209bc66c42db8976214a058c45d016104a62ef85d90ba617746468297210d) (ReplayFast.packedGroup 6 0x39b67978eef053a37b2643c3e7186e321c7294e57880a394e8e186f09c9b23846214d5d96e209245e6431383ce05f43a7842107c20e3c34d828b062609526adc0c7153230d40538dea9aa318348d94d4f807e15426a6c05500ba07526a4c1c90431351e8288d43881232626a0c28d07c1323e64788909a7f060c23c85889a7b41341064d39925a4a341064d378f820c1469ac813086134ce1168cec9a63093c84b4d2fa656434c4644d2d819a0b9a695ccd520d534a614583e0859f078c82887e9059e201265fc611197d349e0bd91ce9a4b01540434af395e62df2691c2fb1a3d34860ba92e89a3f03bc71b4d1d8826083a68dc1e9064241a267ac5af03b5039e0738cf49a3308dc0a783589a2f395c9968f9a991b033c2098c8c9a2b4d34689c7e50f8934461cf8bdc9a1f416404a8caa9a1b0bec71b4d09989a16546214d078286055400f4d0597ba0e845134d03a0f610c2680d053086133fe1ac8b950aa933f6829820e99f714743c74af3819e2bca67cc249073e3e6a67bc3db07a20f7c6724cf581ca007a679c13f003d33c61aa835719df010412047bd8f7a2062676c321003d08e611c82ba8fdb09247294369a206104c3f642cf859e0da4104484f80b2213a675c09106b533461718cd105cd33a601f84ce99cb420c90683e099c310242028ac499bf0bec1828b00998f101c6634cd399962dfa668c05f2319333e101843300761d72666d07b0781332e12482f71e0133268848deb01f638da663c405169533160818dea99870c8c1f04cbf819e083a65eca8b0de230aa65dc63d0c721d6a65cc0ef1971324e1fb8c92997338dc65ac0d301a22aca657c06d144d32b640b91049957086482c805d01d932a6829842a994f00fc2374ca5802a066a651cd7f193e3c02650c4cf239a131264fc05904a1327614383f7020241b415c4c9b87920b4264cc0d10c1e083a64bc311060a2cda64ac2370579324e15d833f07c132460ac8204928717e44a145238a46153a647c7a1085d3236305820e991710841f046c185161b02644c7d50f1d321e2038405170241ac5ef4c5d87f23172642c16f0c160832160c3db0581320e1fc843299030fdc11c8c7f850e0aea63ec6e90dd619522e2c67724dd0ba62e282e898f719dc2334c79882a4bfa3c8c5ff0f2131ce290934898e318349af40f981f242ca637c611258931b61f592be805300a47c6451f889a147a50ec3ed143924b6308892c921f10444874c6b8062493a634c0652759319633c937e98c700bc8fb4c6180ae4a0a62fc3fd252531762fc92b8982719bc12142b1807a0ac2431c45110c52f6620e88808d670fcc10046838cea1aca1a3c3470d05153633b854c972b01149104b6587ea4c8a5a4c5fb26a11216033848494f710749b04a1d8bde4df24e0c5ef23864df24dbc6150b6618a24c5c5ef085e41ec9be4975a1c2448415c494984064ddc06249438866080c04a90c082af055c102492d882e1dd248cc3fb02a61d1c1ab490f8c124aba483c3e5060a10aa470c5ed26ad229e3089051110a08341b387748de317bc37848a58f02180c30f489787fa4bd2427c05505c920b62ff85e90c3d20ae87e820c90530f5c1e682ba90430fe410047bb8c1605ac10647b78f0e42c23d9c6150f1618aa3d5c61f0f761dd23c8c59120dd1e3e26885eb0b951d3e0be842107151cd617182e7012a4b3a378c0a703ed1b463a68c1c8d6700f415a82448d07046c93842b38cea0acc120454d80861532332c4c1236918d66ae825b1ab518c67268e5304be357a2d3c16b02da2b220f7c1e903d607ba2c5c00321b1152602e80f287070154378431d82d23302189c0132255087e10f89490262256210fc139026a250a0f7c227007a007a080cce3012704040f78631012602440108067025304040f7809301220084318805f043e09fc094421f820207bc31880930122008402f831c8127024c68c827919d5024e13f809283df01246334101a3020124633810103de347413d8d2c83df012410f809118ce0404010831300ce07bc02f84f1070507be0f78d148707328413d8c9e82030404334821f0122008400182430092319c8c091a523e6152441085a7075a1d6423c884e82030404024821f0122319c010806300ca01748c08821070613c468a82651a090e0e64f82651939040610f8091004201241ef83d903ce040434786910d1601a417187b28203087c0488021000648c433482430026089c1ee85dd0b160e0c08043138c6a0c4c67f463584ca09a4688410187b20f741c785d90bba161c10f80910042000c91886690486004c0248c670202089c1ef83d30ba6079c35591810d5a1c6c3688625087a195439a874124c2131c033806102260b8c415878f0f21162e10f80910042000c91886690486004c0248c6707b20f742c5838f0c6a46043568821096e213a31ac3df07b2017c129918105cd162e113866907ba17741c1c34d0e6a4c143554091807a024210fc66900921174348821f18da31a41378c6f22f214dc63e918118f215241c1924927350e0e63d8c650bb217742c3838318e9087e024845d043e33ac9db86910a6e33f48bc8cc30cd217642ee91810a9233e467d858b2492161c1c18cf28b174e7467c45378cd214da10fc6910cd209d41388d112302152429b821e8a930f7c1ec91c525da461210fc5d92302)) (q (ReplayFast.packedGroup 6 0xd3c39f8745069a39ec15d8eed057a00b4115828b0cc208d43eb87d90fb6445443588270d961be433e878d0dfd19f63a3800b006600fc9b68d7f1e2a19f49158f190b8216ec244855b08ee4ebc78b46cb9e3a3bb433082bb05160af414986cb0d6a44fc78f800b0066448c68bcd7f04be3c0266ccc930a5e026c1fb80f5140e29cc0368d7f19b21dbc5f785f7014e2fe46f581311abe00cc68b8e7a99b30d3c3a38e7b02622fe265ec6a50e3d28561f38cbd03ea1bc40988a14999717b41f38caf826207d2643cc87153514be07a852f195e324c6ae8ccb20d634ac66c827b18cd332e07a852f195e324c6ae809b1996281c9278bba9abb0a1c7588d0580aa01641704caf8a5e0f54211841f192632bc665cd0519730c2c7894caf813603d45038bbb1ca62b3a649c09b15e70c4c604477183024c22297c09b09b614bc9388f1306262f321a2c3db068a0aea297c09b09b63c4c29785d3979a3022297c09b09b63c4c297842101ea0c4c5ab8acf019e347a297c52f06263412297c4db16ae2eec9418cca89b70c2c17b8b568137136c04d841b050e08e436986db0d864b643c383ad020241a418e83230a5e446488791128a5f136c04d841b050e08e43618101193a4b643c383ad076603d417191471cb2017c6af8cae84730fdc64982bb0ba60d343b7409b89b60eb41d982390a5e32d429792cf09b61dc466a8239075a0ecc1fb89f315e6026c3b0831d006a32e47134cb5a59e4cb41288063042a32d2579c4db0a5e4b3c11c83ad076627cc04d823700660af24f9cd7f257e01b44f9409b89b60eb41d980f5243e020c865809a8ee308e48e046ff87ee4b043b4834d227d0cfe6d88fa304be3e1a18ec3f7067e0c72297c7b70473136c1d683f707ae107421b91070e3a14bc36c92cf1e4a464c11c92f1265a4ed478f8e371e361bfc5794239a59e3c547808d5d0ee244e411c9112a32711bc930803f05711dc69678f1f1e2a44e488991a51e461dc42838c56a2730d341a58f210a7239ea297c3f70a5e1da226dd08b09b543f61fb823721f93986323864d0dd93966143869104723342713c3f7046e473211cc3f72232460411c4d17801e0572669d1e717b9136e1fb919309b51c761fb87450db61da226dcaf50e3a136c825808d0ef62f6a26dc1e307ee03d43c386d9220e10f4960876907ae100c20c82bb057e2d2c5ef823706a249840678cbf05ee44e471387d51cc2136c72c471d86be334c123825325e24cb464f86910e3a4b3c68b471d8f0e1b6438e51fd8d1a47f43ab52cf85ee0c3c5be4e5380da05a41d18eb51ca636028dac24916fd34f620b86111a7a4caa657ccaf1afe36248348273067e35ea758c3f71abe3ac2884c41723693ac69d580829cbf0c7c1c54cb597ba289c65a8af502d238aa18ec2ad07c1026e04d831d1cbe2d2c4f98ab302d23acc758825b1d5d0c7602b92bf259e27ca04dc09b07ee0eb41d9833f063a397c5a589f3156601b40b48eb3198235d41f080550556442272fc2f7257e015471b80cf19962b1218ec057257e27cc72f806d18cd026e1fb83ad076603d4976831d25ea0ae404d8cc8a5eb03d46af92bf169627cc559806d02d235d218ec3f707660eb497680f5046e0cfc04192bf169627cc559831d1cbd4bb607a90c922d6065404181e9257e27cc72f92cf80da35f46bf92c584b635ea95fcccb05ee42344ff52b98432017482c52af8106357c01a81fca5273c0471b82cd1e3d397e4f9806d1afe0f8415581051aa5357e01980829a2f32d46af8d170502397a946c05703294a0e123825319461a441408f1aa4e30fdc21d8c08a13b42746d251f7a196487c02b8005000e47dc0cd526f8d36017c12a524f80da0e8c6c040e980aa020c00280e897b72f6c5a55249a2d6015c04151378c16105c487816f1a792f6e5ed8ac517be104c89b5221a44209d41348eeaa44335f412e8d7aa41b483413582691b11483678582811af947f631e86aaa3ef185c65551e78746289a865c21500aa432a729c3f700ae020c11b8e52a39f015c0cd51cd80660ae28e0c3f7088146d614382e1212e033436f912b119146ce003819aa327107421d518580b246328c1c00d018545f601a8358a26f1b8c65f912ba09a4caa888c60918f132068b5921e8daf1b5c64050fd817e0ae2837c59520dd43ae0b48372a1cf06ec0b38218992317e464850b78c224412858d33f216e09440318588a13b366c1308dd0a07b0ef479a4e53806a0d4a65cc3db06b52f361d58a268627135c189452f869a0aea26dc75f179a2f1c56285eb0a5e136c30885ca86270c2c54c831301ea031c81e8dea86270c2c189839718b2102c729431398b24274859831302a6102c0938a9907ce10c483d8cb8a13b0c4c0a780f50db24274789923b1a2244dc835509d98b20c4c84e831f0db20fec87381e702fa1d3c210838f04520f8434d828b24d6004c02f936d043a17343b7509d824e102c688909d15320f9c8e181f099732a6462185ed03e90c4e8588d2b07f642c418f83570e8a1cfc1898cb8a1cf102c54c8b7f186a2bd41f3906d197d32e607a8cb8a1a7122435150b38efe3152858cc5908163444729ca99186a0f9c729509d9532029c61a508782a60d62160c3f705820d4a483c6c30549171e48387a726990b3e82880cf059e171c107506da2f61bc27c6c0a51bd5) (q (ReplayFast.packedGroup 6 0x1c0614c85a0a222146424ca38c12328a545c13515154e361d384db18d94e2e31d86f6a60b4e2c9828b808e7304e439c538b8dce1b845be538982be04c473e53878066030a9c2c16d22894dfe192838ea6fb10749afc3f108814d261cc8baa85d7414444288c926560334175533f98120e9c513532f82ce1d2c36f8f8e85d71b7c17553238e561d5a982c6e518ad356e39b8d5a990f0f3c1c747f38ebe3162198c421190d0cbe198832f0fe60a7a196c3e90659393639593690ead0dbe20e87b68413103c3ff905106de082412387c5819a0b821e4ce4d0f850cb63df87c5100a1f941e4832d053d4516208874d228a243a413c39d17b91d3e9b2817d104e1d3a97fc675227d0e161c282e0a5eb0c941f052cf807a304a901c17725d144fe01b82429f3b41444428d3907b632126adc22f067134be1f585ed027207d264bc405085d321620b8d2e9903103c6424af3823e0ca24ffc045244923563e187f9066d200e0b7860b06e6200c10647d78506201221ec41b08791ce6851833a8cfb001c007808286830afc15d82cf807a4912074c0170012030a016c0f5005a03a41fd82cf063e107c1a081e50bf64b3a1a0c0f5059e19f40168341075a325c6ad467d805a0d0407482cf2096325c20f831f01ea0fec39c8deb0cfa320239cc739018207ac46a4739807a00ec1a9434181d2289401680f5018e3e7489f8dea859f0b3c26b87d70682334c4ff4341859e4d142fd80e90e72108c0f383fb005a03d41a092f493d70fec297843e8faf0b3c26b80e9005a28943eb45c78ae63c62167c2cf0b8e334c01683bd2405171e57982cf81d22894167802d0b8e27aa97ac0e907f61ce4211843aa5db2f748fbcc5923cf1d346264d5da16e45ec50e4c81963e029453949ff8f1a14bc3308f3493af03f46bf473b9aba204239cc7390e7600b43ebd13f077a47da39dc73901d200b4512873b2136479c2e38deb16721f5c4ff80a51902275a39dc0e908360fec01680f523ce1cec0f285fb268a0d061a092cf87c24b0e14689488e7700b40748a250b8e1ce407a90690e7635fa512c41b0f6d1cee2838a248e734b0c57946338e7618cc39c52c381d2106c99787871a83141c62a48d59a82235295fc3e5054146ce93791b301894a0e899806100aa13226b0c00302b933c61fd8cf10edd235646a8d60a4e30b9c171805f226549be006800301892cde59b87be914f104445387bea49f184420b820ca4570fec3a385f70edd483620b88a69193105c4644f8d996a00dc1a94c6b891231aa4ffc9ff1afe03d453390691f19320607a816900da3acc6408d7ea40703d40638f9d1bd947de6698f12a3cf03a48e6c3ef2259470682881670415460e23b84cca2c303141024a2580da28928a5c66f0cd60d6264bcc97163e0c24603513f86160c0458f51398dbe0334172475b8c96190c3ad512380c60b92647cc8f0eed432e115822905c53ac6401836e99ab4cac20b8611258532d61a98bcd0481328e3a6877897b70b548a74b37910a2cdc36f932a966f1d7c20781e320a22214464836b019a201414182e6831b06340c3801e8d970c4c03182e086d71044308892d06d608322e3c301061e2cda189c2e705c21a5c8c640e9805a0c4c1cb86cb01d20c7c1d68cd507f62f6c2fd934521360d3c050876f0d8645841f084030b8d2f6e01686cb059e27aa2e3cc0916fe171c59c49f3800603b24f5cf9d1bd50b3e01680f5018d03a6758802d06261b2c07a83b301d21dec21b8787059e01ac65191f7236a2f6a167ccb513e503a618983b307f600b436591070a5e2dfc16780e913d63e3486540e996fe0b3c07a84411afe37ac20e87d7019e03a471b510f800a020a167c0f520d211046bf841d059e27aa297c52f1691432e03689d69f3b3e7459c4eb186263ac41de50699abe00cc00680c093d701b44f549ff80da27fa7cec0a522953ac618983b315e539661f284309ca71f3c726c5810371368e304874d121e165428e816d0ad935865e6927506a50c4e01683130ef62dfc59c8c7118b134e6308841720a2221469c4bcd86a619e41ab4313811a3584189802d19be2f347894d61811a3022645c31f1915337e66f8d6116ad33c61aa867519e1364e44787789ac30bec1788b1e9abb22144964d2b9a260a9266cc03f22a119863308c08997f105406982d2995f13746354c93883a4162643c617032208723edc40d082a2f7a167c7db15ea2a6414282f107da0b3c3df8e4c859f41441678cbf17bd285634d8756940f344c14f486b883a4222415c2771f39209e937838e8fb7104c20a8af68fb3367c6c982771b451f5e55480a514690a8e3e287e505451ee60818d608dff48346c08f0304da3cb2365c2f706022c0233ec78d1e4a19868598c588a5f0d3c9a244dba0f610ba149c51d0c1620aa0dec7b90379026e2f68cae805b00b4649852f01360a4c361810124050a4e0168287192614bc04d8239083e0ef2016c52f013600b436c8293268a0d3c3c68b48852700b436c809b0f1a14bc04d8c9309b600b433086d919aa0e5c1498f248cc303d45038a7317de01b40538d7f1bd6357c0199182852742cc643402d8a5e0fdc01682358bf64d141a7876e805b026c26d8c930a5e0e5c1fb8cd9005a1da43b7877b0bc617dc1e088130f82285454c402d8136136c2978c931e3a0fdc149832b01ea) (ReplayFast.packedGroup 6 0x47fa057c057015d196e340865aa90304246af525380565202612c51d248e14fa3eec04124a51c9e2af8c4e84971b943738c2484430884393836d0c6e1f741254b638d361d525afcb630dc22d7aa40c4e308bd210e2f58842a8ff2f841d08c0ca8fb18e43aa547b8cba14c426e845a90fb137432f887d0a3551be1fa946e9c030a64700547987e607f2a3bc34324f951d634786ac9b271b9c3e98d92870b0f6c1c2547382620f2404d54418c2a107410c42cf869a0b3a436c25d1f451b36271802b10da1b324ddceef1e06097c6c049b387e64f8a4d7c61325ad145628a89b30a1226ea28ac5150a223052467d441119d144e2898519135d51c602c82549ac3003c6b04e779cee3a0c73d8e8504e21abc2618d66a8df1e243b550578be2169482b546da2f60832a35cc6d22f61eea9c2c31727094b4618f83af25a151a61f89218a8cf17a44b15465873210b2a31c68f08fd20363af8285101a31e2a30c3eb03e9517e02f9382a8bb105c108545b882a1eaa939c25304a218e4939423f847a08fc0018639231942ce3c090b29a4305046904d51882a35424dbc5f1136d516633593b4a6f30fac9bc545787be040436183d3057d4d5631c9354a64b17cc9924735a1961cd295bc411256d0b0e02e82c290bb111c42e49c187da2702a2ac46523f2007a5a1c4111685511e1f39446a5d7180c975861ea8a7513406454518816101c2028b4e9b8337042508dcca89f27b42cc8b34a89b00540ae544b87da07daa24c00d00060322368c6d11785511e26d81f6855304fc1544af18c0618142ff8af0a88b19dc237544388121eea68ec0cf1a395106006800301814ff630287bf20a203fc1074d59a4de080a1c4c3890b05275e4eb93fd020e3562a02d0071b8250146e6543f8bb617442a9543d87f61dba975d2eb10b150ee2718f1486ab0f541e68354a873005400380c4a86f04740ae5429844e50a2a1ac5fb0edd50ce1ed831f19a132461fc8c90a3f314948fc54319afe3c6c1368f008e830c8c3a04c8b83ce322a4c5c3ed131550be36c922aa85b341c2194d1987ee08dc68c834506a550ae1f381f6a00f401c8088491203950a611582baa80b123c6e35007893a12a48034a2fa6b628ba89ad405061644d2154c5290551509e2fd8ccea84b19ac3378354a84719b423654218e9a300aa0fd0531cb150761f383e5148929fe2f485e70bca29faa0dcaeb0b222bbaa0ccd57020a369a1a2c3f70689505e1f682ff1381505662985911891504e1fd936d0edd503e1eb82188f57180c3d54cc5a81e331293fc15d196928b60538a2ca3f30c848fc52378cea49fa154c321246d082e30282a904154ff607f89d6a26b259c17f94048e831d0489a45a1a7fa16642d08c1ca8232fcc5908a1d14ed33ce01d8cf2a807032408a52bd8f8228727c4c3f72579329e3398ca69baf500c5694d539bae03ec07e8d529baf375c0818d5893af275c71b4f778c0a0aa41064d99815202945184b11881233f2531cb11133e4d6c53147d99b323e247bb826104f21f627c4cd99050209ac3ec4f779b2a09b47ba4d999b323ddc12e82750fb13dde7d3825f1b7136667c48f7704d236629fdd3fb1442164450f540f820a041c6a9540d87b60f441ad4cc5998a35faa00d4011805502e190813f0249502602e805f1cbd25fe12e8eec92f725ec4bf4ceda10633b41f04aff80b6044a4c4c2cb058e3c3a4bfc97f15fe0c044c4497b861625eaa03c6a708dd3e06706829d1f015016552830112dd500e1cf8ac8a80316445fe53ff8b9e04923e5c60508121f2a9feca210b2e283a9fdc5990b3e30f24bdc2f505fe25ea9fcc5ff0ad132960068ca492ff0bdc176897ea7ef34bc8bd8c80a7eb287483d8e588d8f194431f8748854702b436382a314394fbe205840915ed326e85b87d10fd61b8c17c824919364fba9f9c13911aa34ba9f7c41702d24fba9f8c0ad1bc14fbe75890b6a7db1efc63653eb862e4efa9f4c181049a0e429f3d15d251e07f29f2c2010e9131ce2fc8c72a7c717e410153e180ba065a122c6750489396e2b08e5aa2c300540039160870f02fc0a481fc86530e1c194510f80aa443c07553dfa48a090c33a876893e700144f953dd800a000c075531b806e020a5d2c1311749450e94d931b0ecd328e7028d5504da383a194c11f0e620ca2401c40f10050dc6208874d1946450c1b853db83c2078c51a53d9883211028a2c81b121d0cbe1d8808c865b05bc8a241f983c20cb419781f8841305a410453d7874a30220abc5f907fa02fc0ab53d58822328a545c12f15153e7620f8f9ca7a73bfc9e8d29b26361da29e7c0a121354f361188eeca79737b48ae8eee8e730c5c39c53c9859a3e8a9e3c3e306754ea63bf93a8a78b0f8c1f28b08a78700fc3ae538b8c724e2a9e0c40f082e2f7a9dfc28507d21e52875c317073a43aa9dec39d06754ede002801502c14ec69a2937702c14cbe066932ea67f0fcc904506da67e2eaa64cd06d19314ebe1cc8ca8a75b0ffc1f053a986223c9239cc3eb0e7234ba955c40d25554e9e8518c6ca74b0fac09788d518d94e8e399852906514e8636c83410ed14e7e3bd92d8a69330249a48bdc86730c5c19c539d883e425a647c40b191d4e6e6f681051e254e6621186490c9e1bb486551e7a3ce2f729cac3e727270c4482253918c92193c376538f802a))))) (q (q (q (ReplayFast.packedGroup 6 0xf02328cd51209a440a22ac3af2485002e00594a2889f0e5c7ce422586160f0200cc5671e8d004e1828e588017004c22a85b30ca2240c005844f0032249448682250d8e22ec4a0877f12724b9406488db123a11640568dee914710840be83af249919463288012913b038c9b246c78ef6004c9a385f50b661b1c9a846518b6e1152009d4f300262272326c5e9114a43fc1ee464787c60e9c217463f89da4baa2efc4232545114e3e5915b05964baa228c61712290076251848b1b09004e009890d0c8e004c31f801d0d5252ba00ec013003a242449943dd87ce529200ec78507ba1154009800b0032007430985bd25ca53c4a0143dd802652ca00ec5f30c55004e00e8013294611542618e610f0a1c8a00ec013294611547308451003a52ac1c185de803b004ca518455098639842d585b108a2113c229937307ba24ac326801d1e9a3cfc78f8f610e26196a00ec01d00160574228844f1176228c27484df1e6d193673084511bee13a46f843dd8c9a18fc96f94d6846b3ca42748f308027528c11a8647003a004c32884550b56114c0cb875511f252ac1ee83d9071e45ba47cc6470ca211542d58755003a004c22981970b6208d400c88f92762044c079924322dd23e62f9862b0bb2191c32884550b561d5400e801308a6065c228844f099216c4005815d1ede1dac36390ef11f20e4418f922906a543be730845120e53dbe32386510eaa18fc00583cf079a43bc1c788f91b1e3bf413a8f32846b465c228844f077e0ef49e484c9098e3dbc38d811502261e14009800b00320fec91582350b7603249b580f3050e107c11c4f6fa32e0efc9e48f6f1266002c00c92e50a5e500a7b7d1971cc21144a5a8f6ea793114422786470c7e1aac2644903a32e240a4c4c0cd13113e9e20c8fa6a527180c63c4e639cca4f247f442cd9cc63e841668fe69313262494954cb817a0ae204dc3ed01353e9e1d6924c90f7105c3dd482ba13a097c13c8fb084bb21ec12e826f04e6096c7d3425da9ea0974415548d81d60b92406c415101924ae084892aa6e739842288f6f9ede3d4a643cc8724311b3632f86cca32f528c3c485f30c56184c94886470ca21d548b7ce6108a223e4839cf5109d23db27becf6d09e2391a495c92b1cc211447bace3d1d9f13b47a6492b9cc213ac2748e4491f323e44a0874d125539867be8ecf12663dd42fa84551cc218fc2288651089e4b9483984010f0a4b04309843304061dac38a9373232e152c2de84c922de52347194f7d9d9e24cc7ba84550b664d1c3638f7d16913dd67ba8ecf1266398422a85b10b564b9443885fd29953df676789330f0a39827bac91d09ea24326cacf751efa09946ca54f59f3609847dd465b8916196a710c4df1c4153ce27d891c85d3147409882e91015242627b84fd121148561f79214a96f3e1c7ca82671ef552d648187811281335618082311bf9245e0668cd4922b038ca5a48c189be13746fa48a3803a004c0cb88c1122a228ca5b8916a9e32d242a59344a9df101c2184e75835e39d2a76d44320a62342a39c3e728e5145618f8cb4852705bc14945138a2a143c28954eb813604c40de54e9a1fe10baa73c0810225537e09c94dea9c317ec20094e1258153961ff86d90ed14b361ff92cca9c708c417f8f7ca9c31b644a44369850a03641b454df8a623a0aa6ec7870db24cc2a6dc6d918fd53663c391069913183c0f1851d1912510aa6bc6dd258148561d69214a9ab0db47fd54d387f60d5aa68cf291b021274796449189223622a67c3b30119533604081dca0e707942fd9072a0f741ec0fa4915922a04c44515221882a4baa4ddd2211375532e45d81e112821d7c49588db123a2494a64c51d143a52fe3e4878ea94310244e04455a5c65282229c5f308a61154a5f54c781a23912a58c3e72089528632394a1296153163098582a97f079ca5f54b1a9622434228844f09893f3673f8eba86f70dec7e64fcf8c2616127bfcfcf1efe0a7470554c38dda0b92214c4291e2d530679384291e2952fe30a85e0a013108c9b050078b9a10ca70fc2971c3d12c6803849b0962129c80454bd891a12646e154bb894a3722a5ccf391e8e12446c354b782d639c2a5ac42320b13dbe2748f6e99bb13ac2748cd4844b1144a5a822509163372112c22508a61154a5886210c461782a58c45129623a2aa5ac451089e3d1479b8cdb092652ac79c54b38026002c04454b18912191c31f86aca95f114422794af1e6e125479d54af891612847a4422588a2113c7a2848b1ea5088e11182250f2952b62118218a957188c3109072a9531f0c41e853ca94f0fbc22054a5881610baa51cecf1265528631f86aaa93f138479e4ecf89ee2472231c53908c533a60198ce886f73f5c2b38ece86eb0dec1ba549d8c72190c36e51b180b246c286ad0d5083e4e0aa4dc1c5239d52661f992b2a5a31d1c968549180721bd2929c65f24a53a2ea488f55092a3d1a73fce7f1d72158c7a84e7f8ac2157c7614531a93239fc2988e8aa93314d42998f40a92f13ac72354958aa24bcc2a954938d422be2a48c4ab09263d22a47c5f10c4d10ee1fa843aa91b523478d82771e255236139826f1e59118662a86a1183d00c60188460a8df17cca37548b897e4382a44c4b523b5521e25a90e0a90b144461c54838a0a26f2a3dc1d1011147fea3d90ad10ce) (ReplayFast.packedGroup 6 0xb8c17086df122d4ebe79f84dd1ed126262db913a8593262416453998bde511a7d8c229296e3ec47d182611fc13ec612d82731f614e4611382291bfa444a6cfc229044e365412d82711b3d024e0498020a55b10249d78c809c6b0e6418b93c699fb1b64a1440e98a0a03a2655c3e70812181421880fb19f903a6074892e927b0ffca6d49358836024a164ce351c8a0b2471b491187d61bc2074c0f5002e17cc074840112224b944a449118a0e24d2462c34f0771194e3208653268e4f92116c0a9269903b645b88a91222235a075c41f072903a6075878501d217cc07a8011002e18ac30a951c81d703b49c8893d0022005c07a80eb118a546ca6340ed81d203d4115822d03ce03b465583e104263322655c0f50c2a005c1e69399195503a607a80e8839307241de513987ce17bc0fa4fa18b223dda6aac0a51aa93e6e30a82189ee72044828888511f53be62d5862c9d8f523c2f892ac9bcf3be46fa95192a2a379a72ac78112793676177842a92230f9c4e0842b10261f04665891089b70f9c26d8cca91f7232489c932a91eb18142f4842f288e20440509051041e033408748f185de2702476c2290456108ca9148eb8bf607fa010c021083223b4475841b083a004400d88f5076606544788229118a23a4454824902d23b1a47ac65300421064324875711da23ac20d83cd045a089c1a988f511f50d966ce8e5506ca3b2a72ac36d28623e6a6cecfc328623b4a47dc229044e23a41248f731f423e6c1b383a304ea3b1c45481bf1b3923d6010841b11e323a417688d691db23b4010486d8452089c7c3886d1f8923b620c88f491d70084475841d118923ae010841b083223b447888dd11f623ac114822705da09241188f7291db0084476841b11d123b6a938021083223d4010840311da078c72a55278042100c30887cd041e106c327864904521bdc4c4531d8dce036498e53bf84620bb47c34e558ebe0c5c9df88d685971b7c73182cb059239523e3c7c725510086004822b002208b400b83f521060f8406480209c0b187c417944a9bfb192432086aa9aab08a41138e051aaa097c6fe55259b3609947bd552381c60b82a5bc229044e52daa90cd952a3f369c12f8f9aaa3b03ac6644093845608b41f8942901260f82a5ccd512082445a253c4a7297103b630a8011002e477c10c842301d9200e3a688029ca7182c0b58e529adf35bc24b84a31d4935be6b7848b1ad9411618690448f531e543d4538d87d64e32a8ac2991bd5420e0f28401210525fe4bf9514aa371b8449a4b1196220f0277cd5191df20a5c78e5519853a0a6c77655179b1a487e2748d84a36f08a478082271dda08a488980090022097c6bf921f23aa021c041921b236e3acc78c848903963c5c78a804f0ac239ec333885caa2b08a411395139dde3c0c12d8f1292ff08a4113897f1e01544645b80a511ad1ce61cc8738a4731d1c91c52678d1e46e250bc61b0a06499c50b550f85ce32dc170550d89ee25caa85c40f17c5542601689b09b7f52f46df50cb85ce432c07340c3801a000c0615507883a4a5240bc8170419541618f9308a9f3003400194f8aa070c7c1d783569a3b101c17793f49a03102417d8d011a3954062118880a95752ac3df54ff82d616647bb54fd8846038c10a54b3884652caa7dc2ef222d53e630a8d2701be085aa7bc5990c3d2f661f985f5250e2f6421953738bfe4dcaa7ac5290312161aa79c75f09ca13a440388890ee553c62f488a4810b473c003808497b35104a168bd89a6f0f9c0528d372895528e3c086468f7714fca5187baa94b1e04a524909850e2422a6bc287217e2426170908112120ae283dc3e720f60f72a5ad051207152ce30a888100160862729c4091ca60832a57c3fb0ed552ae8289102a94b102c3d554a3907a1f3aa2ad17921561312a1dc37f193d50c61b383631f410d9676983651d8d01fe03f8079003d50b604a803b0015504e82c9357879a080a666c305199a4d5a9fec5f30c2a1004219928726ee220410c8095001500c6333853300614f260308480a6e7179430f536f8a3a17fc2b551d18c2647429b6c03f194e11bc33b876ea6a31ae482dc09909a9002e005905aa60f002ca2a52fd801650b2951c00b282534ce0058d3299db002c6764cf3801633ca683c00b1a0d0636005818c9a4f002c69340e78016039a672c00b19c933de0058cf69287002c4a1473580161cd265bc00b196d225e0058896a53b002c9834c7d801631f20c7c00b031d05460058150a453002c9b7522580164db2860c00b2181465e00592fc8587002c161512f801644ba0b2c00b02c919560058654803f002c00f4caf894632ba8b7d0d921ff190c26a44a7894e36142468d82894f129c24d8f36a1df1e14a7892e2a09b00e42344f83a41e0e3c1284f6f910a354264bc399192d3c2e94e85849cc300d402b81190336459c0b04d35a77e204a5bbc03301112d7e5af8b770dc22dea5afc6e70dca3142125c24b16bd305608e9077079a10ca4a0c40907ce17a40fb87c127fa34d249cc3a729d924ce09881f2925701145ca923b2449249600580b91f05247675a8d81034639f2486d43b1bd524260058675196d07be00581ef004121be003886e920730ec3c08bf291f313f42818c1486ef07741bb81d491b750c445d8d8904ca3c2a45dc27f04ce35f2363c3a505fe)) (q (ReplayFast.packedGroup 6 0x209417f852f01d9194e34280e90ca6226a342c22704521a1444c80210d460cfa342c89901d21a2434286539132002400b865328051a1644988990d09224e114889304b623061388da4912708a4113952490eb09946cd481f8042233416588d30f022372344c021112a0bfc449468580421a8a31ac63504ca09c47254475877a107c48b4053844e08a488940319d3608a4113833f10da3ec47d18f870c921904008801b0d5a467c24484c309763f2c7ec8fd30062014c344881f222a42e423a86851daa156c7f581c5233521ce20a905e90cf0b2c47f82ef11d121761138de6905717d49a04825804223fa40dc61510e1194e20093910ca61e145a447ada20a414c81947a587c64ab2351c6a311fd1b364608dee8d473954497467f874a505a332c0ad1a2a287232cc8c1293d161e46688af015a23f2136c82b213a3dec1368f948a6322148288611041a4bdc49643898a4216942c3437588464eb218ec229044e36546cf951e856706b40d48d8685632e54020855484af212c1c440f98e461adc392407388164b84186881a808b16ac8b2402980523d940228f43094201ca042d007043101ce04280731b1d021601488731ec901ce0148f650cb201cc7b580851e22016407c8f6d00523d946738675006e48dc7918243244e0acc156827d0d3a3ccc7a8831d06ea13c464f82d91c8d03e679180291eca339c13f826704e609f46c78f111dfa3ccc01b82b304ad01ce0148f65008a3d0c791827f04ce09cc13e8d8f1e223bf479980731bf203e436694571c8d01ce2218f710a6200a47b280451e86339c15882571eda19fc2748f51097201ca298c0291eca14c44398d8e8a6300a47b285310cb350d477e45318cca0214788805900523d9402280371e4609f432c8f331eb6110c91a91b11cfe155429885891831199604286648ccf0c9499b408580523d941338f2280e747fc7ad40518c961b72023c1c7010900a60148f1110ce01446c7866f006e46ec7a880471eb6130c33381d1011201cc356404780a2363c875832b008e01147a1866724aa110c7468f710a62318c41288750c65199e79980290cce3c42023c489008e3bf433786a328ea3d42351c0452861199e1318f2280e71a2c02a8f7c80a300a4a5b40478d4600a60288d8f008e00a4a1940479b1e041c791402980a2363c8bc8ec3008e01147a184a30cce4944746802f0d2201cc3d290ad18c63dc48b69459005237e41678efd195e00c47b58f5b230212dc8394029808a3d0c01492531dfa3dac36c8c648ccf01446c792511d1a06bc0d18f3322f23b0a028c0451e864944746802f19ce48cc77e80510cce3c8c7238df9008a3d0c26f82971a1604443d6826f10463ccc01491d5093e3d6a333c05910ca3db427491ac80a301147a18ce724663bf4333805927061a448c2841f06be4944746803324ae219416a81090e6a486c8f580831ea2122426181771eb63b0c028885ca4af391c019805924ae51ec8d6d1ad1ea151ee761804d008a3d0c67392331dfa199c348918506be01649288e8d08e2122c42e8f5b098651eca45485d9cfe217292bcce724663bf48bc9486a4a3525c92b8d8f236212ec9285257a92e495492b8efca92f522ca198d8ea917339c9198efd290f3ccc1378f22a8bb0d3c1dd543584e63c8aa19cf3304f63c8a92bc2711e4549467a884e91eda2194a4b487384fe3c8a433d4331df91a8ea198f10808b01147914665a19a3c4232cc27d28690116928804524ae522c77e4045a4ae3bf493086651eca4944388945d1ea23d6c24c868124ae3bf433d80450a5a521c22182431ee20cac32c86a310ce21cc31954879eca09f4799545da4a2495ca438efca4a319949288d8ea4af19941398f64a4a309fc7b246659e46495c7a886651b1e4944a2e5257a92e495c02a805f1b1e52de78882651e4550d6a3d8f32a4af3c8ca1a8efd11c6363c673925728bb0994788545790ca3db2a1acf2304e2238c6c7543384b63c8aa14c039285150c62458f42a853016c25a8086a7fb000c24053e5880250d23b3c66b0cd21d9a9abc217042a17349ab5385869a49129bdc0070006066a9b7c11706ce06940b95203816a465c0a89202a64b07a48cb9456a5eb107c9bd841f050e0b8412683ff264a465c0f492f4a64b0ffc20f828728ae43cca6b503987ce4402750c3e71022204c82887c12072069c0fa4db79d42068c6db52fd8b224dba91cc5a9247124e61f1893891f313dc47c49338bda24ca231c02f08c5126e24d94bc870b0f541c252d1873a4e12949c77d252502be01a80aea3a316948e852b78c2e53d2841d08327f946ce1fd92d0a27f1844a2e4cf787ae33da875c66f227d07e61f681f89937103464d4fb587ea4c92652cca5236539be30492b69a33053c68c4cfd87f24bf249dc3d5286524d620790ea91e710643db48e5a4d20af2009c4090025230ea74861e916f4e4444cc3ff19f90b2e46b889907e250a436c9390858f0b2c73782c71f69226646b889907fe50a244cc89911ae23fc36c82f5061a239244cc89911fe24d446b489991ae089c186830b116e24f444c48b78456089c9f288c307ce22da461c22711da0c34479893d118523ce479830d044e24f449d53e587fa532a479c30d0452089c48b8f73079a107c1cb839f04c609bca14825d11e61c6c7bd4f739ee6234248bc2290456) (ReplayFast.packedGroup 6 0x1e2c492890b126e142c48d4447924a242c49f883b0c5618542fe862d0b1e08342cd852d11422494223844d08961d7c46385bd089222e40f08837115615ac41e874b0e9a059c29e88f702722372224c20d0b36111c226844923e20fcc09392850a7a20e441f880b0ad2078c3a688bc907718b42c7883b09ea247a41dc5f51166183445881671172166c226844708961d7c41b883d0a7a04e446388ab0e9608342cd852d114220ec46ecfa711dd231e45089289163228445889289167078427a88b290171134225875f0c12202a2cdc59b127d22ae226844911b9166e106859b124616cc423c7890c59166e10688a1124a242c49488ab0b36211ca8388c691631d7c304856a914324042d28923120222c445085ef0b5a163c223844d115604c429e8839127e0784226844b19d5228645881e1120216b42d2858f088e11342258913114217b4098853d1072247c675c75f19d522c648d820d0c2622c42fa8cfd8f1218aa458c92509ea22c2480c20d0c2617cc3c48628841b08344804ceb8c1a202a2b5c44d089215aa1c4c61307110836106891a9833158c4964bd988fe120431c800308d5083627c8937041a4b8a2cdc9290b3622aa2c2c5850d320d72327c3fd207e02dc21980bf0c9d245e2f98916924311a42338003247d245e3c28628841b083449f48f1880e23c246ec8dd24c9210631d84d49077248c49486090ebe2494223844d0892112c3ac88f70e9a15a4420883b100e14f40f08d3b024e22e4931887e91b30d7c5ec44458eb200a2106c20d088914ee923853c888b13e460c88c6841b1d7c2c78611041a1dec29d8917088a248a29dc1e30b1e13e4223844d089617ac40587bf107214ec39b893725ca2d2446c8a1d1171083630881e30ebe13e4675820d1242237444487cd19e74cac45ac4ed11910836675820d0bde17ac45a420d99d618440f1840b0ebe163c226844b1016237410687bf102220e4444892d088e113445c8923227228741ee8d2f0a76049c46c839706ce23bc39b83f725f623da490c925088e17ac4908785258243a47a24ceb8b1e16cc222c5a51156111449449178b66248a222c60b122e1114a214ce7a7fa11a2657c3e7074e470c6364925924a13e448d4c7d8be60112631c6e1191d24964928c19903624da60ac5f507fa40fc32a843297b31d643a68028972f0bec88b456b91ba21042b549818c2a17d43154925924a231a4bfc1270e8e50fa492c91b124a18b43c284f9126d08360f1844d0896172c3ea820c928717d4313492f81020752492c5b7115616ac2c78929127e211e3058917108e1f5443d4917889a11240b5856a921b0fbc893490581ce087247fd22b0e8e33aa47ec31f24ea0d6a3d4c40b0ebe0a141f287a891db17e40b2855691d30c7ca6948dd8896113440348d79e4e3cb42478f2891a7234c1ce83a11725234e4fc83991411233660e859d187922fe030885e916f17cc3b746cd8c82480404f46598cb21b32457c13d0c8122a630a818d0431226e0be936503a6036c06f81509133340c0fb489783ca30542f048958802509a449c6c30ef64b02134cdb104d23e8a436d37b2469219e2b1855f1dad2176a848b9686db0db42b38fac82b7007c0ad8161016e4f8a412c3fd0405207e1ea90848d473d342af8f588d133b5c76d855f1db1002600492028d0b00249924655801250b2329c00929f101fe004807e8c9f0024a59464980122f62320c0091249002e004800a8b0f00249834475801233f222ec00925450da60048cf2863b0024683418d80120632165c0091a4d039e00480e6858700244a1422b80124a72114c00918f9063e004818e82a300240a84227801248a20b8c0092449059600490c0812700248cb40538012225a024c009058500c600481648043002432a401f8012007a008d1910ed5002602980110012192432086ad1bfa1c640b88f1f0976005e2748f168013005c049800900221dec1658031063a0c0444a88ed120a11d445f40098012005e008877b002e00c44bf401791fe22dc01040098022192432080090456089c00b80930092014c29b86ad208e08a422e80c106d2130432788cd112a161c47e83011c121374708464f8022014c324853704520124113822b208e002400b845d01821904356836909821dec0188f1d1bd62174486951113010da61148049044e08ac324801100a614dc823845d01261dec1b48009002e03044668895115e0c046aa445d812623fc324864100a61ab400880810ef60da60188170863b00443bd88668453135c024c093009200443bd803111fd012602488fe8127004421b8092809301240b8c229044e03b668b8eec81d307f40ff83cd0b9a0862024c427076e0d7c0b891b680630bfc165401180224e4200dc6e706d1004644c802111fe03b444c80e90012004422e801b01061a2443681cb0061006e324864108ba3ec435680ed11320084004801b0102012418e886d00620efc883834f16920572024c04925c51176024889900424b8c35141718c921904114822701021ab488940499132008407681710452089c12e81d1077a08ac1df83fb0e4a0124391864f0c920024008801719da107c37b41718c9219040b8431d85fe207a076c65311322094076831d075622a2076c89911ae002444c80210ca60efc1fd822b002208a4113845d002e33b42019107072e))) (q (q (ReplayFast.packedGroup 6 0x248ca178b28a54717a495186e716d54a8e2cf92eaa53b17a41f388c297cb13dc27e8be4a4af1d7c92b529b87f605c43b5527d89ee240a93ac5e716d549960c58640a4bf0a2414584d49423179c2f28a10a4af0a143e3525385de27b2928c40705de39625c7cd51182122ae0988b8e91430f94a7d4837812604422e8c6171142174405c80b30b36063c10b45d18c2e22844558837031e166c2e847c787da078418b87c691570fe40aa81fc912f185c96085fb21364ddc9a888971155491e30b81e50bf6100484d934526ee22ac0a19141112e401c9a8918497e32fc43be8bf48ba341641eb85d12825490618e88eaa06700cc81952018c7a1914143920119a125e64c880d912f136966d28976a47f11041eb93a09f534d7c1eb83f12741369606c898e84d309a47e28fa904ca36f2134c26904f636928e2c349238a0dfc2c45239807211ba91acf191e1209946c34975a1c225d415d5229917a1aa2731ca2b0efa28a2163c2c71cc5489e5c186e718b50de63a8875306f1489606980d1156d11de23b86aa8b3f167c61644a98952041c07f8d62a403090c38b82ba8ec71d8c3699298942b28542c6437986f2480290dc30f05ee2e0a23bc4770d1a1622906c3db024a44ba358c63d0d6147768a08e468ccf454c8ee876e8317062c333520581a2034c55c4f879eaa3c241338f1884c33e8c7f082611f0d480e01c9444a14b0a1c1f892db214906760ce8d671b0206cc6c345dd8bba480a86ec1e921b903e639180f90ded36961318da48ceb0afc33a82b8904b14844125203a7460f82900cd29004147fe18b812f277947b623884c6a3d730443be8c0ca3ab13dc5a851b78bee48e28d8c4c5007213328d6c61b0f1a441a565c40b080a2b2a8d4c68f0b11399617d94ee9b6317a42f28a6e932f04e483d449d97661274624458582fe185c2c2887886eb0a1c1ba495f8bd2179c54344a99cca03f46d8449d9a5e2a7a248c49d0952123c24844a99e9212a46c2449d9e6e3cec24e8d82929b534401c88d6843f087c4af894d025e265a8cfc4cd098e466e336846ea32f18e423747938f26498c0fe50cb830605e486551918da6461692e93e4a2cb027426a5115a22a234e4698bbca2af0c4417d8b82a22b234c88a41938326062c00f511788f2132a88aca01074e2e2a87ec5051395432e723909aa183141484250b98a0a26aa84ec40b10b2218490687a1088d421627b89bca107173c9205075863e0e52839c40b2945146628c94849687102c20a8b42920b108c482505fa2de17822e8c5d1013d410e866927b212d40ce01a88eaa00f005429492989fb302dc7b64c9787c6325a7b6c1831ed9391e05b8e469f631b6c3a44fad8db242027d3c32527593e562f285e7185920961fe85cf0a52209421980bf02c11d5e26a864b0c861d5a7becb4927ca1b643c6418987ae4ae489740e78c2e108c82c82190312039a56ec5e50bce2b7269fc5af1a7d3dee2888ae49ee313dc5f943c387860b427b6c179003d3d9623c84c69eb748144de48c191823dea64cc3eb19310d1e1a3927d27ca014631e80509ea3424c93e4f43a7b20eea799c08d083214bc1dd4f23801e000c0b04f11989e1df46294efd802a046c92f45c98b921a0c9f240eb849e03aa761c1c323bd3a6e61884fb13852c460688b109d1b108c8414caf8bde32ba72ad3fb126122661f38898985317942f38c289c9714144e14e47817e007a3dac3e707c6296a0b9c17300031ed400047b18f623d72708c5e90bce2a020ddc06d075206ea704c6db0da600826fed1571cf931466288ee917a934b6696820e810b05d409e80849bf341d49e34def87d607da6cfcd5118a5366e2d9948e96f7102c5bd438787fa0e1a6cac149017e51e26c7cbd702d22bba6aac125003d193e2fa864e8443354454a420d841a0882000c20d00011e6610687988c6f083431b4d3ba0823542693c3fd18f53486577910316f1345e2628699194134561fc8c7a96f7101c5bd4d0b850e0ff421181e70dae330c87e82291a36432a5e9cbd30eb247dc0144cad99861d52655c3a1195925064a0810519551fb617b87ec9a0f0c7c3a74d03879e1d3a675d32d04a2018c8f74c7b8bea4a1c219803b110310844548095110127ae9a28655213524fe2fd94dc926f14bc04649318b763d72494c40b05fa410c63c4925877e0e42491c40b07ca35441779042923f1024177941f22050dae20b875f03c64144442836b10090ac611e929b0561246e3c5949892271e244f548a78bde105c9cc88a72855242e1eb87b6875b0eb48e649018b36416245ac3e702de182c40b420d841a22d449848f78c2e063c10e48efa0ea38d246ec68d116722f435548b1916631ec45888ea918f190484d48bd8cd619a49f248b589ee246a0a6c201029a0f3c1e680b9016620ea074c0e926c6052409e859a8eef22d43bb40e982fe4d849b180e907aa0f3406f843327fe1902455c6170b36085c45594129173166c10b48b38086477497c93e49163329c9f248ab8166063a450c5290312050c8f6483b9a42166c1658214906f4d5c2cdc0df0b35202e9b2844d0b37036c00f456b8846039c10a453d889a10842fc821520b2061c2eb86410d9a112a226c0df26b9112e0b291a8889310042fd936d11d6010c2a6846f0ce64f92223c781085d0836106859b0bd6246a106c447041a) (ReplayFast.packedGroup 6 0x4d5c272493191b22f22272c93109ca13dc1b78902926313dc837833117e6062c30d859912614bf6146801e8b3f167c53643318662515a272d06f28a61dec0c58af109ee257c5438ae528d6441c61d816b03c21d7c43d87cf0faa30b43cd851d25fa13942e5546b9876105ca358ba0a8a713dc9ab906f0b32062c27b861b28a651e4498c787126151e65fa94598f5a2b92a29d45710b61f0442c905115ca21ec5448c6d174541be0c584f71861367601d94528a770f942038d9c89b3137c26c853a85d31efc17487c2879304bc1e44ac1a22a0ee475a453d82da05ac560444b82da1d3483742c3889a14f406d82c3089605941e780b90c8206349745411871a0c940cb42e9907a0784174517ba2f65042a2bc5ff29ed356e15d8d5b0edd0db618f815906da3242a22c16d02d625b272ac61b1ca9510e1468952969f2c649288b4e8d97108c365543f8bf6508684d80b308e94dfe1d5822493d70b944f590749263441c4985149a2924dfc0b05185a1ba05824cfc2190842267a4d9cb490f631ec49a2456d8e9a15b2486c90f13450c76226810b13664b5484d9345121a02cc1489217063a4612085c0e302154fae2878c4ea573062c8f5c503189d416684d9377195602cc0c694fc9dfb50845de410b8842416410a85cd02151b2e07186cb29f9291e4878d51148d042e226853d030e190437e810b006a07fa72cd37722924d12655d09b01664d1420085fb03ca1084226864102ca11d477e86cf23092e3e36c871e8f5b105ca7f463f910a2e3c5ad420d921e2b220c5d43527d613dc481818a83731b8469e418ba18206e4228863f09ee062c1068ae518722f24302830d0f59083627b863f031608340dc85c112ff2ca41f28ae517921814115c4091955062e27b8c3b041a062c96a863f09ee2ca48f08c388317083427b81b9045630ec594863f081608349f584f70372186c572818b11ef204417f8e588c7f4fac7b8420d841a43022cfcc6d171908369f584f7120608321d0d2b917e5083627b820d0a0630e2198c85b0f8247aa106d325037213dc9f5863f041a079c30b80e306624d5c30188f70c3e163c2cf8a8717e614842fb83a108164e3483d85e112fe2e8247bc8610f42216c3e09411150e0e841ee463f83723eb405d80b511ee083627b935727d613dc572863f150e08345f948f78846038c47b543589ee2862a19c77d18714fae9f59036a86330e45948ba1278f0c0c9e6526588361e1c85a463f882e18fc9cb5241a0a222146794a31946231b455d51eb950e31b45d051278e2e1172859c0931f5942063e08ddf93da28744ec4d31a78e2bf2642cb3d0efa2cea55cc15f1bbd254e20f912691fb254c05689668ceb1bac55c422b883e07941fe8287017a420433a90f3045608a469848fb81ba038400f45f983ca100420f831f07c20a3442b85fb049e093422e817124820c7436a88fc8b8302f47d6418b910a24b43a5932b0dbe414492781671192033447d841f0bf23e741268c8526e20efc1e8831d0316190410285cf0b9a420c2c685c10972043a2fcc41f0bf241444428c8511f60f44146824d02ca4994102420d87ce42cc10688d10f7e06b4a5a50b3a0760f9c10681b311a11e0e30d91eb21661e0c62d542d8e7e08a43905427a0d60ea28acc3bf1e6a0ea61d49158a83f140c62354038a062eba9ffc503167545061188aaa93670fcc4d991410c814ef69de8a9e993b143c57c42399a3608e436186db02023274661809301c2543a9fec78724294fae51281b8a7c70444089803301914f1e3be8af8921b4d141f981e50832243486e93b0a77b1df454e42cf8f0e0fd4a7286d9057e0b3c15d41b983724e8e27b8b6aa6f32e0c3be8b86837306e4992c4f7187534ae50e80ad1a5523ae17693cc837313dc992877d187223ac1b784f7264a2b9430e937903722ca4176836f00362b920dcd325185a2864475877b127e539436c8a870e421c94098868b27462f2485b81690f9e16041d181b8a7474c943bd88eb242a497437b5379a64a23ac1b78ae514321deca6c8ba126e62a1ca559378a74345ec85b506385da418a9c8c4150ebe4faa9b9d0b508320eec04640a78152029c52253578bd22a1a992d03709ee2dac27b8c3b09ee23ac1b7865115c928b60548a2ca40b354457e4f339afe3a8673d81a31d650a2ea24810a8477024c70482bf057a0a2c897823b004129ae5358a1d163128ee8818a3a95731a9439149799e6642d2494c6e1157123fe90289788ccf010c33344478816111a45ac77f125121b620788b48c6b0714436436d87f623fa199c56306d901ce3bf8072841b17a4750402f805e0cca027c04f041918c631a8630a38b471485851dd87fa47728ffc3eb23fd146628c8f5a8b9300f42e453078b224dca486c419121922a621088a8a3c30f948f048d98ab62362326c7810c992b2e2048aca9f5b0ffc7d652fb80aa5202231c66308c54be630694f2902f102440b4e61837e3982106c6870419326e1d18c9a90e7033443952f787fe1b643b752db880e102455852b98f0630e21d0c3a117914ab6203840b08122ae2951c0bb0229491e203840b132123ae93e84f711d630ec3288b6a91d713dc9238ae491cb1b6405e8f7d11ca23aa923c4f7290613dc48184f7248e3dc450c903725462db6203840b16d94a8e54385e9271a30ec9518b6b1742)) (q (ReplayFast.packedGroup 6 0x1dec1f1832b15324d245ee85fb080210cc5a493cf024e1cdc14f8e348e9f0bbc1f1832b15324d245ee8af51ab603a462642d398b21d7c14282ef07c6101c0f182d30ef62a645ee909b25820c5c05086c324ed0b4e0f1832b26922f74450939110250a7e14282ef0ff61fdc3f28813054a224c45040d780360a7c3f18b3903c2101c17782850e9e035c3af8af517560b4c827936b23661fbc2fe8c4d19f6310a3a7cbad063e0ebc06b874f15ed1f8e3f18b3884670bd411947e3880e0bbc14287e28e9f10843a742d395ea4d9406682d28fc71fcc561429f853e006c19eca9909ae2eaa14fcb3915320f8c2fd84010866426c09380a127ae0a7c3bd92c116921b0c39b934d0fc61fe4118833c853f0a1417783e31142204c3f08231053d3e9e9a489c08dab1b543a44873a09e4d942fe88729a6b34d461a46cb850e1b2a6dfc14903fd20263af851d10124f526adc40b228934d627c8c549a0f1084683432d862e0e641964d2b8596076a67ec78d13a12f4e8048bd2913317bc44c4bd391b22f4a665c2ff27e932ae30883e70efe318a636c4770d5d08ce1f3823297e3184454c83e7116a2dfa505c6e305fa3fa2502d36921e91b2e44e86ca9407037400f49f780ea007a4f8c3ff1ab527be96a8a9893cb04fc0a7801e93c717ec0a5931313a34b0493c8b4885830d643b082c0939f23442178407156525465d581391885252e3a68a00928b251408a45658aca13ca4a3c5f319f92516a24809501e5227e303934a90070784954851d297d006e4fb8a2725ca006c51389f714624a4444383bb0f1618b45b2946f10e25364367817118ca184c2de86a50e464bc488947cf8be2154a3ccc0930579035620382f501a91b260688e488d8b0e7c500401b944e27dc972801a81ab0e7c215401b944e27dc00d80d514311a1e1e892c28ccb1cfc11340d5940a286406a8a088c6f1f3c23f40d581aa27b218cd0e921f21c9206ac0d50631113e50e87bf0816113c4c543cb862e200a18cc5f314561e1420592a713c227646ef87bf20a223240668319109a505a18dc2270ed90c661fd876b0eda1d1439f8229044e1c8c168c69105c903563c292c10d9e21c4309934521362d2420092e321de17d42de867505a200c484f8f23005242ec17f8eb3238e3c5a00dca2713ee035450c89f5003613ec4a5401b90360c6427d82ef12a2006c4a2431989f6251a168c5f32535035651389f710360352119cd2f074a470a06aca2713ee035450189e713e22774177801b1435035606a85f30f0a0b444f089f913ea08cc1fd876d0d86276433289ec85a31e142f990ef25822fc44389345213618b422486cf2536184c0a185bd0c821a9403b847b099107e6177801a81ab0cac5f889e101aa27d420981f924a628220fcc2d113ca274450580ad050a17bc3af81f885a327b451589d9050a1d7c56140d58f0a03544fa9253046727944e880d7a956287206ac9cf03c6104c4f1889f13ca274450583e9050a28746958a070ebe18443df879f0d861b2436282330796414444287e90e420c6c18c88c90dbe035c06a82d10ef21e64343863693c7104c1f1842b2102204a4e7c9ef13c652844e74bf18f0a43bc20092c116924a1c9a293690d9e02cc79186f713ea03cc07c938305912bfe8a3927127ba4292503c0ad140e287229dc40707320c5c69a853a958717bc05681f913811ea61778399062e1ea2542c31f06b528c63c492c6945317bca154a0589f6253a4fbca2909f228623d6c3ff0f5926ce3828f6092ff0d141a0497987fe1b6c335876e92633c6478d84a51e29240e86c835d15fd21ee1df8953077920be46c8a008f9f4f2428c47ada4560d043b745c9850e107c7d345c39cf614cc78c459fa80a12c46df456d93a2281409c89f68a331a5486682e489cb133c34784c68793213450443ad9c8e40fa1d0c39d079231b2198c16d02d62b0a18ed43924de065a0ddd32520de166427b84e503760cc418e818b0c361e344d943318f022fc218ec31d0376139427b818b0c360e843c68331220e29fca2b885b0f822fcc5438ccb18590cc69ab945720e620bc2cf431d89ca4ae20ddc18b09ee06ec4988c308377139427b943320de06ec2728331063a1462198c4f726ae13dc61c945710b22214949833109ee0eb45b541bb89ca13dc0c581bb186250cc27b85990c0651642e187cf0ada2b0a0ddc4e509ee1eb4837943309ee21ec2e4887b0b3213dc7ca836d03761ec22e4d2d521363e541b685c928611eb627284f720de50cc48193570f5a515c42c885b110a1f049498a31075a2ac2481cae3150a17a43d641b982d606e243dc7ad0f6313dc57244e589ee30ec4bc8f9509ca1ec427b8cab031630c443d8c5d17424b445e4487b89ca1ec427b82c329051ec6272897909ee1ec43bd89031f2a441c9b947b1831613dc61885990bc6186c7ca87b117e621ec1b6942f12fd21ee572893917411ec620087870f621daa3e7d137179106ee0b5887b0f9e2e844de85810375514e3c393728adb243c0b6856c99574cfc481497999561dec27284f712f2240a655c4f71876139427b945320de16643d69457294a21843a687a115ca2f24085937f1379042e96a810b195541ce618945710c21e848398ba0a8a713dc0c58c3128b22fcc99fc787267d13960c584f709ca2a1c6188c3b0b320eac32644e589ee) (q (ReplayFast.packedGroup 6 0x4b543d68bab18b2102c69a809b259a1dec36c875f07c60c5c14182d310260f723d6ca6727322f1a3cfc09b001234d43ba9349127a08bc6048bab07c60b4c6218bdd0f2b0c5c9f94775a5ea038485986850b9100266048bab001230d20c0c18102ee024a20ac415159d16162fb87ac859f1e1c046890b059d112e9b182a90b350da616585cf0b9a086410b83d501be166c1b4812481ab035461a44158036109c57080090b090b4e4f7809a858b4b5404d42a79532136c62140ab8bda0fb4408881320a21f04464924f285607d402680ab014604b204dc09b167105ce3c394ce81af1824225409b82e634d406b94d906de1e1ca679215003624dc62c8af501362f7206bcc09054e05cc06b82d303423164205841519a630d416291071886068444b875923ce31342dd852f0b2a3ffa20acc5901ae0a9c69a9059186a2a6450e936b0f9205cc8838c4303c21d7c626860919f5042e18f936502fa11341d780db13ca0cf206bc2a701ae316420581a102161dec61a8a990ba6262a085c1731a6a042c2e888f081af1dec153801b01ae1e544918b69113a402447842a7854e302219ecf8d03a50cde3288c0a854f0cf4153409b81362a62153c2a719a6006c62c8af519c20f945ee90b705fe32a2153d3ef054e174c61a82c5a82e2a62153c79f02e634d42fd82a716921d1439f8b7f083e17e411487c705ca038423a42a78f3e1dec62c85d303ca34d40b993ef07ca0fec195842f10222214153883b15660f5c30685f9191e1dd436f874b13d50a9e1f281731a6a2dfc2fc8f7285430fa414287e282e72ce45d582c50bee05cc9898d3507d20cdc1b7878707ea1edc959933124324f6c98a84030d862a643fa875f05420c5c5bf8c35050a02b411882a685431e1c2fb93310d860dbc1f48ac516960a1411882ed05421f7c3f484148feb23ac5c047e5a8921f9228cc51921b11f9606481511a9d1f1e06e93708f3f2bd40fc8c5888ab0c940a092e8858b05cc69a82c5066e1e1c1fa808d0f6e4acc90c839708062eac54c845516fe1d7c1428bdd18861f1c61a445587d22f7c6228c37062e08c422a473b8e760f7219ec1a105a50cde0b981a118120b4e06b8c34858b05cc69a85fb08024d1484d812701420b143c3808d26624acc90c83970d862eac5bf83e917ba0c5c19b87fb0fca4d3a162c17303da0cf41698b7f058a05ca169c2d302e50b160d082c5186a002460447959816035c61b417382e62ce204dd3a1013505ce3ca8d3502e6006c1fa878706de1fdc40285f70ed61cdc3cf8a5d157a2e746ae8bac8f3f006c4f88a9923fe1fd43fe90510f3e42dc50e8ae093e3006c54d8af7214647fa402c7f706de316400d8a9901361efc8288bd28fef1e1c1b790b50bf647c4a4c8b49011a100c0938737072e31645d583e9062e0cec3fa8b7f0ebe0a1440281e315e91e564f88bdc852b0fa43fb82950f292f4e85b8af495ef2a6c50e8c369517057c5458e7c95874da45a449f19a6a23cc0b9cc0913e20efc2e98a2716722eac0b98a9893e30efc2e987f31672538c5d54415882a4d0a4e8d39111110bce1f682f2939f1b843728b8091e323c462c42918522485c21a409b8136287461548d5801e000c93f4173825e08c446a8e7c825b04b40b94951884e224a46ad28f1ddd224e9eb8baa866f08c419b42d787c20b5c1ca47a7850a49443d392be858717ec161844d2842274241dcab312a62af2404d1a307291fce20093e68b0b2eac39c8af481ab34d406b800913de13cc5bf83e717ba440c828881101a913ce4f7801b09e62eaca178c4289e71b645bf852d0c1e17bc0f08bab075e346462c875f09a2440c06c86e70ca21f343e8877b100e1e7427a871d0a3a13cc60f846f0b0a313239cc3af1a0d161604085af23d90dae0408cf4867316149b1400981ae34d4004833913de539439b92cd0bee2f7439c8c4286730cac0049349198e0f8c00d80d725aa34d436c877b06722a640f08c590ebe0dac2fb8b7f17ba0c5c141877991123542141c7f705061e521b5c5ef03c20cac9a483e316fe2f744a88c4315ea0c5c26886e71aa218344048889189a1fdc9b08337045e20a2141c28313e10ce63bd8cc707c60ffc36c820715324e644e780a11022204c15e82bf0f821fdc11782831a5e0ce41b58bdc86732f7c62283390bee1cdc97b40099a6a035c00d89ef00124b342e6904f15ea4b342fb877884672dfc1198c428ef30cac5bf8951295644e2004c01b1a6a035c3bd877918b24f5c004936b07c62acc17a94b880130cac1ff86d915ea1134827817d26ca10842e680db25ee0d041ed87f326d2002441d807b02291fce8d7825507291de63bd8c590ca22dfa191c3db0646543a22ad2a90272235206bcb3901ae11543bc87f311263162478c75923ce00a2449c01b17ba2f4c57a47f380360cf42048d11282d1de659c832b26920edca71921d251608fc37f44558036035c3f98c5911262ce444e93ef083e505c1cb8bab15ea0fec18f8611143a1efc8288885249e23240b380cd08aa397c984874b049e1de436f82e726e20a3c4f281712a05224e59c87f3113a4fbc33f47f395320b4e2fd84010866426c457807501c2044a06bcb7f1672006c06b82d3067a344447847ef89a2227a169cb390656035c203801b05de3e9c16947e38dce39ba3a7c15103a90b4e62c82d30e9e) (ReplayFast.packedGroup 6 0x1d643a6902c8fb7180ca0e88b515391f5e3c8860307ce22d44918b3a8f23186c3c881bb031627b44ec8a2105de416462e8a010eb24fec2dd874d1fad07de05081f7288e1f041cb885b0fae163ca784221948e08823ebc0b501760b2c0eb81db00ea27923e3c7c70f9313dc59447c792461f1c27b8a888f8f347461d47ad8896053c225817f00f607523c8c1bb0f2213dc4f347919a3a248c50d47698f022e1a38ec505131d177e0dd89f48ba716445b945c1a8ce0d3c88083e512a916fe4b187a3113226f22d0c7810a2306ec515442d8f0228aa1eec51114310e0630d85a10b7e3d721bcc74d121e21143c84375901e4c1a1a7c5e920710d160bd91ee85a7104c96e42c587e64f9a15fc07b03963552156c317049232040b78eb0854f08dc6e0423b879e47d211cc0070006067a11bc49f095612b46e1423380ba43c42a4421d9d0639c40d58d668087010c23542099ebe128479e418f800a22b20c6c07d00ee007a04dd01f09d639aa004c09b07fe082411981e700120a1c2ef80e308460dd4661890905c2346c05d80930d2e018c704890512fe1734a1e400984660824004836f209633ac98286f31e1e46d45ee417181ae21149ea4009813608cc96a8209001206841ff85d302e2441c11c86d929ca4b341a285cf0b9a09840c683bd047608dc10e83d7057e02d40c78125117108760f393ad043a0a240c74237846e2f7210ec1250b36087211dd2690196503c15d418d84c2322c144823b0319098605d8c94831b0a2421085cd0b9e063490680df043908ee2109269057a02ec0c683dc847308240b891070012026c96a823b0cc208e211dc20902e2441c04d823325aa002411d936b0cc206842e98a990b763424621900102620d3c755423b846605c404d82090e3a0c7c0f383ff084234a43308c8b051208ec00481a10ba61da43b582ad0b9e17347e2835b04c20dfc1c0834922523b547f58fd30b1a3fa44e78567189509862108261067e469401a82d2846f06843ac91f70b7634247ff41718012026c96a877b0342174c104878d285e1704153823303ce082400481a101360ffc18f8421191634a414482c502e20de411b9385031a493434d838a86f3082411984210136079c1ff831f1a5200240d082c502e21d1439f8c8b051250bc36c92d5057a02ec0c683dd085a484483a8379239247a438f45c196ae293c5c08b710816136a216c6910d2e1c7a1eec31f069e057492683dd07150b161ff8c8b0512108418f942f0db24b5497b85cf0b9a0b1411b818d043a037c906834b1f060e2a162c2bd1f1202ec16242398342174c11c42d3831a41d211cc239054f1f6c15342c581960862153c2a7181108e65ab8a4f16e2331c26d42338412026c1ff8233058a0a1c8e6841b04710b162168233013600241678af517ba2dfc62a8c9b18b108ce21680090342334c04d820904660b14169842d00120684330903c85a71c7436c942d29c90b1621680090342334c104842d04660b14004877b01361e347d6942f01420b4c2e0860f220a1f3482887c110222a64499938117f11e7e1f394ea8b832eec67087ac885b082404d8283209608ca1eec00f241d0a0e97a906b01c21a1211dc42d061a0bd45be42338412002404d8233220e0b1411d92cd0bc62a641ee80a105062bd21eec79f18690a0e0d085d305062d5c5fc94ab12650a0e9f783e728561f0440983dd085508ee00481a104660b1410491070cc2174c16982831e4a10b49f784db047510b65ab82f9180d0a0e5398a9717e22a6a119c0090342026c104878d11ca50bc3bd85d305a610b4119879f01420a0c2e0479f8412026ca1786d9057a498432c45c1866e2d5a216ca4f0ca22a6a169cacf146a2ba49f784da85074fbc9cc423b861a3102119cbef25b610b2104c09b04660a0c5128209050e079c2ef80e306ea53f484992f515e508265d580090476209c11982830836026c14392d515322f7418b8c3515ea17bc10493ec84770a0c04d8233273e026c119828308360a1c97a80e10d0a0ffc2e48c5921e608ec127910915e90a0e11982831a6a2eac04d800929ba178c36c83ff104e31643af8b7f0fb60b4c5ee83170f3d0a0e04d8233083234d43c3935e8467026c1198287001206843e386d90b821dd483683b90b0a0a0a3e3c00903421e3433091588f3f04bc1f581e1274a07d411787bf0fae0aea306d25f0bc113ce36d874327c908ce60484f3058a31645d5840b16fe026c306877b259a2a642fb82328c1b102c0048d3b0c8d13ce60480090136315461a8bab16fe101c17e92d5195e2a62216c4db18550a0e0d0815f151639f45d28a5c81ab17bc9c64009813634d41ff801b00121e1c0b9923e8013302404d801b01aa1b2c57a809b1a6a002406a801b127a50bc9308283055242cc20a8c3509ea307a20ac0750b5e3d92141cc590c22026c69a800901aa006c96a86cb27b63eb4050942f0ebe0b4c61a8c43189a1474a5f8a2881ab302404d8d350036002436c8c5907fe0a0c06a82d31a220f9c57a8215016a02ec1b4844b259a479c3bd860d08164c0c44887a1085a0f7617a8b7e842b0af415f823707ae0a241658219042a175406f89e524190a0e69a809b00120cac00d8739082a13cc61a40098136006c69a80091f5a02843ba93490d961e7c2fb8c0901364b549ed8c59081634d404d92cd0ef6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc1a88cef0686212c678863d0b9e173450a4275850209d47b392311dfd08a6072812d063e1dc41fd856b13ca23a49088bcd0e7e08a420f81ef19ca093ca46456b83d6510a258d15f0dfe018c0cf918d000e48f2231d03b12c5039609680e508c60c4ea7e817b02ea2274071842300f60c4a231c0e506db038c08940e5884604b41b6831f02fa228c1d78771229e093c9b0904f26ca175407289e503a604942b58037235e0d62216d15f0dfe2e544258490805f045c23187af005d0e065fa890f17690db6211812d26c20a0e74d8215842a14144d1421591b243f2096c12d065604dc860828313d504b6096877b0bbe06ec0c58381085a441c10a93fd14110856510861b0b764fec4f087590332215c4028a00825b062c10a944f0bf2177c0dd8381065604dca6c8a09025a0db44f08a191456113c4ec412d8bbe06ec2fc94d9031628241c08c5d105e1ddc509812d1445085610a85f906da12c210ac3810bf2317410a412d93aa27a409689fc8bf306ec51585df03760cac09b838103164fec4f38a090962284420589e110d617e497587ab272e4cbc7bb486b831621ac2f387ab10ae28824f3c18b27f60cac09b85df24ca12c60c5838115e206ec258861f10b61f044f349dd997647ca4edc9f11e3127362f48a76925b107c1269074913f049c4e7486b8376062c435889e8bbf062c2ef904b13d508560dd84b103162bc430f81bb10b2216c82888850f82273410a885710d632044968a6a842b062c44f821513a927364ee89cd143a276a0f9c5e926b207ca4f8cf091f0e48d412d92811de927be88e93e093a70c3c1808b3a8b3f144437f44b18bd2179c4e9449ba80a167c258849b297525fe86b91b88f8f125c80e464d84f609fc79643dd81064c6c8be4381865604dc4bf8381037610b4512864c870325fc837855b065604dc3e38381037620bc1ee80e3089a19d472490bb09d63d4a4a5ce8f035e364242bc94b14551f1e195813710ae038c3e34857865604dc0f389eb20d625fc0dd885707f6254c14693e307b9215e1fc81e708460c7c42b8d0b0bf617e417286eb224d27ae0dd906f105f20bc51549e79bbe2862189d2fd0625277e02c8082939f0fb42f481f4921746fc48582e4938317ec42a93e492ff06ec50b490b85c2424c848869519ed225e14383f7275504de04782930216225c0dd890b0ef6156c73194d927f627842099215143e280409b8a2a87bb0f744a7490b912e412c085808f0376278450091371455242673a8d78920b218c03448978376193421681bb0526042c4f08651145521ae4fd91371435177e30d87830f1a21aa047c905112e05cc04785de920b225c04785df07de48643ac802918a2239e27c8c30867b0fb42f4860503c61b8c949880d1a7a222418a81670f824aec19e486ba20e3952047c4f70316225c047886a91cb311c2ce8c22917301ec4fb48b58dce1b9457d48ad8caa076a453c6010c3e21644429204913f06ec5094897a4fa13dc435c86b112e0a4a44ccc2d0b3a305a44bc6511875222e209845322b60bbc595486b82161ec2422c28505da4c6241dc095003d209e08a880f8222015404447818bd2179451947778376277a3b4c07b003d1c765558a391a3a2b922efc1bb1441174e06c939689df140c57c429380022d0209bc74d052504b605688a6811f1deca6740018bbe00040b98503170500062ef810b00022adc047812d0ef6441c2e98b78825b2de42c88b7323662e1c89b8b4c811f2d6c3b492ad236e18142c78b73170e16745b0871d09ae0204529812d169a0ebc0c281d9024e40ec04787be825b135c5298b87255a028c408839f2701028e302808fa0a222143bb40018216000455b808f0ed22d6a047c5df16b62de493a84090c0a078c3e58f7702de2d348d98b8716e61d7c975851d09de484a000c10b156e18142ad85df236e239c5ad8b73170e10242f287810f56187c3e58f7710b601343e084d714a64a7481d942b022e4dbc09b808f0001009e1f6944b014607d4013812c900b05bc772479b89de227a0fbc88b0e9a1e6c2b4410b821607da3fecd0324311fee01487f797661d345c547f597661df45d747ad80be4d7239cd40108ca1eb2288d2311375042e08585110fea21ac39c8c108f5b300c2cb8be88e731ce43d687591dfa00a23d6c7ad0b5e2f922b4c5e903c214742c885688feb1444085886b217115a697c85688fc716449ad47db8b222a3a3ebc74d14d11f1e0dd894f09f628623c8c74d134519360dd8a088a23042c0dd8a0906de285a225c1bb1cc5042e08581f789ee2e82085c10b218207dc22585de83ef17440fb818a88971ce41b4cb8716f223645a641f7889605fc3d6807b029e163c5c38a5303ee074a10aca1d13d107de1cb864c8217430421381f70f06186c21381f702161e3462d82fd1e49042e0fb810b25aa0854161ca9d04c3143c54342158c060f9c45a903483ef042c1fd86d904c207dc3bd8781259a144410a80b506d107de08586d925aa0fec20381f7153e144410a8c3b01420bd444c41f7a85e4b5453f86d907f6101c161821503ee168627b8a8683ef0f9c0fb42c3837650d2085c2c309ae16843c08a9f07f616843c082c30216101c59e8c3b17c60bbc1cf89c08b430b0c26b87c68587168428884270c361e443eb878d220e1f6c2e882c3037628849fd85bb1402) (ReplayFast.packedGroup 6 0x1efc3e088851026216c983822f06da3dc2117d307021617941178b7b074a10ba117d361080605fc9b1936b0216325c2178b4f072e180c98188a50e96163c95b81db044f01ec2cd4223850609d42168a9f044608bc113442d84ea2a7c5a1842d09ee29b2216c27502160f8c000842d085e204c52287c1093a248c529442d873229a21d9ca3f18e229221c0c2ef06f30e646ad437586de4faa1b6ca7b09ee140c1b78c2e868713dc6194323a6d60c8a19ec9d11aa10c8e27b8bec85070dbc161427586260db211cc7d7153d08be14286e709ee21cc1778a6c844f13dc525422389ee29020a7c5ff133a053c4c9420b8a0a25620fbc3f5243107be11882491ef104ee09d877883071b9c439414f83ee243a09dcb1d27222eda096c2311479039611c944921860322013ca9f14d2008e0b783788003009c0968821004e039419580230216000438e8ae515a6143ca6c8af881cb0cac01180010826009c047812d0e8e48ac8d986c301ca208409d814f24a20bbc3d38811045e41448438c81072e29a44c58bc8829f04b48d98bbd22f6320209dc32b0046023c09680272366082c58b40e5825a009c1d9891907aa10ea013c32b0046042c01380e5025a135c51c402781ca0cac0118001025a04ec26b80270bca36c448f8a42804f0cac011808f0ab6039409684d70392009a09dc02301ca04b426b8a7f0656023c00084130276106418f855b039204b41d985ff0216187c42c90511a7228ea09dc55b039229fc7bb816f14d103961958023011e156c08580e5283617a4453800081cb0cac0118001011e156c09d80e5029e247ca00414f8656008c04780e50b2204b40a783af02760fec2ad800102e6311c19e9414804f009c000414f8656008c047855b021608a4072413b8656008c047855b0306039619580230002104c2f485d2804f104c2e94023804604b401380e5104228e409d84270046009c072812d23662aac56484051bae262c572413b825a04ec011c023029e0f940f7812d004e2084302815307f61d1c883922b0e2e089c2c7895f0445089e2048cff0aaa0e5c5ca88d1281a0d6c40883d520a234b2111c3e50812181417f9100829f04b401391b3029e2c5c59a820ba26e2cf2011c027004646cc0964023825a009c410932714ee008c0f7812d264e1814013814f164217a4096932702a617dc3a3910724561c5c38d87590e82089c105861f17ca163c04084cd099e154c425847b0e72149450182e48417216442d88850f8228741c08bec83df04b401393272359053e09691b7004d02ae207913702de3e845ff404d8bf64b04367929a8027414c0094027825a135c3e4802701ca1ec2013c5a1004e07bc20483ed025a31240268bcf063e0ebc20f8d3910220762026c1ef004e0134624402783de10241f6812d034209d4013858f0b2201340a789270156076617f8430829f0fec09680a3075e0614105814f03b1028e27b8bc8809b0fb40518811073e2342013c75f08120fb42f4860503c6187c3e592eb1eee216442d909d009a1f04111879b004d09d62048ccb187507be0f7812d1ee20fec1d9827483df07bc1418a9d23c22a7a051c40901450a0e0f7850318b6102405187bf143a30e20f7c12d0a064c9c606402387f604b42828023076609d47ad40238a0a0394096802309ae25dc1fd814f1346103c4c389ab05fe16fa0e4c7db1525060e0c18b34829f0c7c1d7814e83071644597414f84163e3209dc0e5264e2b4a08bcd47102103de5168d99154d008e09680f7076642e40118605025a135c07b83970812045c2c78505130e0f9421788171026059c3e081d5024e118a08bc4090c0a4a74282895505fe1702011c12d004646dc26b80f707660e5c07287810505008e09680f7075e0ecc1cb80e51d360fec26b80230b1e045c09d815324561d1c2fb81d50aaa154c5ca86730a4a0d6c0cf83d51a9a0c8a09dc5910fb650044368bce822f28e42f48282804704b426b83b31d3617fc1d78397029e008c08b8a63081e05bc4e68f76822f17fc204929d14d217fc0b7941d102d008e3a381530a5a0ecc1d781a1065644d47908f191cf635fc0e480231d66045c09d879710ee18ca0a7c5ff03de053c6d8861f10b241446408bbc829f17fc2048183029e0f0494e881906ea29920f7d1350f02187c43087a1078207ba141ca3912ee2b4c6668aaa83df2a94517896e830710242ff8c8102de41447bb8817102217941f282251305053e18582ff12f904fe0b7881681ef039409680f703b6077409f814f07f6082c0f781830b3e463431c869119de457a140c84b231a1a4426642758f0e10f2114d4152836164489b8bce84170c7c3b8856b13c907be0cf84b100c614420e1c05d224503de09680f703860a0c2d78512838703dc096841f063e1dc41fd856b13ca23a439f9089063e04b43b8856b13ca2f34908841f0c3607bc672824f0f1a09a207bc58f01ca04b48e6822909ae09d40b381c3220e364479a80c714fe375c6fd8f770416105c20780f71349070e09682750386059c2c78229050616bc0c1812d01ca473426b828122961c64356869113760b949ee92308503457c37f842d231a18e4120803d27ba354ca3389a712e22b2c7bb4275825a074c0a782811b2209d479a4281825a074c0a78229050616bc1fd82810e3248c44dd8691127650943564281a2be)) (q (ReplayFast.packedGroup 6 0x2bc42249345213622bc03a82150b1e233484d9345115e01d4263806129cd07667ca8085021a082c578934526ee426c09e88af00ea0f9410a94150b22165c0ec8b73183623eca7342158812186c3e58f77118603340b3839729ce16e40ed420b95e20f9456e941b0c3e21843d09345213649444578aef15fa2364a52844715922adc3a5839727d1076620483e524a2114c0f78810827703c4608412b87ca216443087a124a222144688397139624347ce898e821b02140ec8313050604ec2968ad50bd2078408680cd0342000414f875f082e232463793970f9a1f4c3ea8be50f82223c244821526565184273812b0b961574394851f0b4504ee0ec8313021a0334000820b02761efc82888c9053d0c4e53b81d9862604340ec8338867b13f459141d98c0a0334204820f20a220443e4840907ce076219cc0850f610c8e0bb84548627043409680cd148a1814204820f20a223da150c13903e5043608690b9010a043413a82a112824212150c5052a1909d628284f712b9089e0428976844749043df40138026350a086c275044e088c14f8b210bd249045f287bf02190a7e27b8bf4850713dc5664275844629da113c08515a6088e1118085044e13dc5b5891f0ca22caa113c4f715622a9c4918ae68447539c11185a10002089c117cb250a122ca2113c40909fa305c4c5905d089e309a111c08509ee13f456b422187ce205c2b1873a842b13dc5c6420b810a2b4a0f7d051110a30649274183a552344c179417d874a538a09fc399027d05d617f830d16150436040810d2895053604284ee827704ec58e8d2f160d04ee50e89cf17d604e45c6412d810a28e2087d49315b5038e0b181e92379028e87687a2810b141484280850276038c051810f029a04b4191414d978a2ee41b7850f17a9043e042814d0276028c70880e300021ed45eb9365113a11340be860101b62dec22a8151003e01ec44d81d5072e163c46140a381c60214051810f26ca11340be812d01b611540a8801f00f607542da8be4821f2f245de850f06de2f82051c10f01c6028c27b8b2916d60a14177818281472274051410f81c602140878be3025b4d94226817d0762036c22a87691135043e608810f0bfe038c0428be326ca2274226817d01b611540a8801f00f6226c0ea83970b1e4a74416840716da216c95e8b0481c7021409d814d025a082c0ba80e3180630c4042813b06e9038e042813b00022ea40718b3482eb00040ba8a5b150207bc2878a7106de2a42105c12d010a0d0c09dd36301be036c0a8813a83df07bc526417588a22a4a09dc17f0b5224bc09d412d842a04b413a890f11121f2408581e127224e8a096c21504ea02140a6820b14ee042c1af855b0eb200042fb83f506de1bcc675931502ea04b210ac20b04ea3044085835f010a00042fb83f506de1bcc5c38ceb262a053a105c8d9080a00040878c3b17660a0c59e410f810a053454f40e38bd207842088399044e1ea4a23898b01422d9c0718313021d07de1cd837083df2a4c0f087a9166905d6487888903de07849c88175167507be54e81758e9a1b8c1248fb2829f2cf48c781ee825b29443eb812d0dc23e6209dc521067103a61f18378810b1414842813b02ea03a41a7841d07e602149bb88c70b360d12074c5e502ea04ec0a780e9268a4ddc84d813d0166202c2cd82cb23de50048ea8c111dfa516a0bac1750f91060e0c18bc882eb07dc213813b029e042c000861b268a426c67e8127014241640ba80a283ef04ec0a793a282eb0a1417783e307320a7c4508e3510261cdc3f0890727c9053e48a94fd01c617342eb817b02ea19043668dbf003d04ee282814f027626fa0a7c13b03ee08540a78d2f0f82216c9838e4b14f642e20a7c20b0c06042c21182230442053c0be822f0e963a6c3019307215215a2111c00114f614144ca414f800214140a789c28443000474d89950fc62c1a105c20b14f614144d6420b8002082c3e0885b260e392a10ac1f70bca04ec87e821502720e9483d42158816179400082151a6e2c3210ac0011335082e697899d11c22c3a0fbc223041604ec150822114f607dc10a4221876629e210ac13b041618042f282150392187c42c88850442291c5264215842a2a52150c5e512ca256c4ab86e714f607249104223841604ec282896512aa248c4ab420b8276402474d85e5201204ec0e48001042a082c53b85e52012180421181c90c3e05f428e8859107e2214111822f0e961dcc27493f8845f0ec464342238bca402430081c90c3e216c3e0849c84172914000813b0416180430f88610f421b1a09dc2750276108411183b10ff9088e09d822304ea08bc150833d069f13dc5f5433d82160fac5b9904f0bfa1b9c1d28c8e854304ec82785fd26d6088c13a822f16ea2cc45ff82ef080e0d3a09dc22303c209d4085822f027629ec62482a117962cb419e8b6e854308bc62488d9179d04ee0f0810b05420db45ff813b16a50db6085836d044e0e6421842278c064d8420183d502fe4d8c2f4907b253a049c2c79337044e07521b6c1e116ea2cc45e882ef19ae14ea150c10b03c20db45ff8b53163a2fdc1508bb686db07841b68c3f17962cb43d48b6e86db0db421684319626248c5a3442d921e410464b436da8a218045ba8b3105de0d3ea0a834e85070e644c5422f84ea042c1118d2f07d6) (ReplayFast.packedGroup 6 0x2efa000c0130002289481b4001a06e000400982c30c0a0c4c19c80810bd23eb449e877505460284930834503e60aa411180850156300a042c39f0109088e2f48bbd04462f8a0f9c0a10bd24b3c5c784cf0dbe163c97581f3176604e462442a985520b120a8c287083e4bd49d680dd01c205441bb42a3850e0a8a161c00100261b2c3d84013a64a4e8c328903700020b3c00082c30656004c3d842c380020d0c7b882c306264e8c19c85e900021ec4203808129ce045406d80a1017650aca2382cb0f7e0e5c1b588851b3d0b0e2ff8339010200041a3858f0b221ec4a7381150586036c05d83971a550d1e1898339010217a430f885b0f8245fc6f742c38672000404083130bd2045408980a1017602d43d89447068e037c203840b05862dd21a3c2cb0a910d16207840917790d0e0098abe867b17dc2a986670a9d088e111942a867313f427b8c168627000496a85a0858b105485942c38b6a1d3a151c6d90b090a861f182f526010a7e37181f7862e07da148d04102550a0e17e80e88503107c8e94275881219fa130c77f141508a61f68a06844f156c77e412b87c604aa10ac40d108907a63c18660837702ec44b418583d2172209bc293167d04b61958136811f0cac047410b834206ea042c3e711e9008e0f4900680271b2c0854001800204b4009802300021acc0428215030a4ffa10ac001042a13dc59142158002142419e4001a182085411385e9004600042da860500261acc04094e7022a033404a80a12892512c0a887bf23820752113c0130046089c3598274844f089c011800100261acc0428185944a0612113c01300461acc54e801300461acc27c8a868003089c009826100260004118822884c31e1c5128f2505da0a4a114c3f50f0e4f4a113c013042a008c00083f50bee4c5411394030d5e08c41148ef70d42316c1308ef509323bcc866911284c3105c2f486050b1e16a430f8f770f56313c42c816f0ace2f8477983b1219a14c2113c6b30585085600982150046021400083f50f0e17dc512808d0ed6319455f93bf156d085610a801300461acc0428001044e08c41818a3905462b92113c50f157508560428af88047008c3e4412d8a0a261a051c8b51251008e0118013000204b405185051336426c3c383f5268a4a1496086c30142049ca4c81c9931e4cf44d1414d92d625a499e896c8147004c09687870046031c0518dfa825b14140118f5a821b04347c0829b1c0104367c98e1f1fa9008e00980010046163c0e49335025a043404094e7058a098410a410d8046004c086812d029a23340008ba703924cd42c787f3268a426c51288af216201d40f7412d802604340e493350046163c0008591025a0204a73828117520b1413081ee825b008c0868013039200043f98a25025908560f78ba6841b22b40ee41ef846235ec77582651dd90726009810d0046021400083f5144a1e1c9e88185025a08545d3412d8b3a04b20c2c081128a539a096cb6111d62e62086c0230b1e004c000812d030a02041f981e5268a4ddc84d844913c6043409e80b30c8207241d881c1086e0d1c1f0829111f6242c26580690d2222ca0e4d345027a426c32084490102076c03284cb11664eec9b493e4830b008c472850f113105362cb8c1a825b507c011859d025a072410683e9002608a41138185072e0ec4281814d17c106161b58d2f0f7e41440b3818503de493ca854227841a072409680230b3a08a454e8a9f00260fd430281e305060e5c1d884f9044d0a0e1f4912d06d6294c0c2880d062e29a2114c503184507be302946d1a5d04b60428aeb00260fd409681e10392083401180850b3a2be456d822915fa180c0f7422987d20e5c1d88ac922821e520f7c3e9225a0dac55b8185101a0c5c56441c98506008c009808503920a7c61e85971836163ca0a822903de0ec43df889f29990a7e2c891ea8507008c042941a850302042d794e7022a025405c8f6d03aa22bc20a847908de1a9c266426180be0a0210ac2311dfd008e009808500020fd40118a250f0e1edc90c808d27a2100c1cb821504c20a0c11382a111d6294a141c29f15c909865d08abf0542297a113c3e917922a1c616814d862e08c49f94023829a008c08688f8829b05341068261044e2a72130c14d041a089c130420d8002500a013cafd041a2bba011c283002602141fa8023144a1e1c3db9219011a100c0138215a68a073c7ae40278002085414f82a1004d0a7e51c8aeb15fa2adc92b8ac8842b2afc150821480470214141829f193a143c627801318b6311c011933517c10a8630285e7015a381214fc00105060a7ca01860506262a741508c468627143c14142a1815a0a8214fc283010a3272141c283010a004c5729335186230b461d802317910a0e009808500020fd45438ba1185a2b94618921927ee2f22113c60514fe187c42d87c11a5e507a013ca8f004e2a4a10aca6114b2296c0118a54802713dc5f984f7165213dc009410da68a426c457931308921052009d483021a4d1484d88af00ea04f4989844926ee085400983e5082a22641138f9511162daa113c8fb022508560428ae4841723bc09541d9915e4d12095c40528c9004e095808500263dea095c08515e200040ec8e9b044e04ac4e589bd0bce187c0f7899b10221b1a0ecc10d2626043404283e504160764614810d010a))) (q (q (ReplayFast.packedGroup 6 0x4f419581c921364c4c20085f50c2a156c0f2817b112a25248ef80990bc22704028c0510a5505ee9a2813d26ee426c98982fb0bea4b2c30a832b0ab607940299191016e05ec37984d5042e178402f80610a561cb45a4877b041603a412cc50717c1082e203855b0eb22f8c18b839906ca04ac0e7881106f61ffc10583730ac23f42105d18f06663b420e4c5f50c2a0794989909b26ee1e149728b4921f64b020e0c0cf01564b2c2ad87590c920722067c231038202ac1b882fb0656156c2fd84012626426c105877b259a2d24667926f24ba4da49b286f70062096406782cc84170004055842707c60cac2ad820b04c2033c9a48b97102222141a186092605098644a9364841700049a28127262617ec1b882fb07c60cac2ad92f70e6e4da410591af17ba00041b885fb25ee1cdc9bb909b016e0b2c9a2813d1c8e049c1f1832b08421eb41ca8951062a37e45cb41c1846202ac130829f268a10042fd8ccf068a10743c391ef038210fa14fc0010bf6537427d8bee84c300046a08231931e02ac1b586150bea08c4200934525ca245c6678ec284630dac05582310ef62602118c23106d602ac96589cb134603a417e89c8846302ac1b58649135508b63bd862c8393089c014414d80022dfa067c00125d902ae06780ab09f62daa067c98f015705342fa80cf01560cac0f2878525ca4c4c84d80ef16924b0405093510ce21b0c3a4910b0bfa07249128d0c8393272c4de89bf130e1d7c28e934d0fce25dc0f1878e829b033c055836b00022bd42fd83e30c163404646877b0f9a4b0496687e10d86000461a822d1671033e05580cf156e263c0a681c927522e0a0e4c77b01e22e0a0a6cb850a0e2642067c0ab019e05340e48af90de609820e4c0cf0ef62be488888910f420a820a6c0ab15fa033e06789c909f226f2067c0cf1a4502ae118834701560fcc2ad85fb21364d143c3893f0142049c09e92c1250a333c93786c3033e053414f8969155e0724550429f8ab61d644c7829f04a70344129429f89f62d120fbc001131a2c045a581c986024c3a0a6d34507e61e1c942909b258224fc937813d0ab6067c361812701420cac0e4814d05ee07dc1f4829e83ef07dc551414d829a259a0e4c3f30f0e4a142ad875921364b0436185fb127e333c05081c9019e094c58b83e905e20a7e14282a50fbe1fa465f425382de1d3471741c987e61e1c942934521364b043618127014224fc0e4931d12f902ae1a3823106ea4ac485386b306561e245b2946f26661a0c0779369011a094c14f81cb01562adc068863081570ddc0558ac886ef033c318429f853e27221bac36b06e300046a0436d8002310a1b5c00113890d1e4d584fb17e50d160008c08846308c43bd834706890d3e27d8c3a868f0cac07788ff2582426c1f99345250a2d2434186b326d2023412981cb0c610b160008bef09f626a2118c34507e603bc195855b21364d149bb813d068e1e1c49f9285047a49bc0cf88ff1ca238c4118816f058908c61188b18868f03bc47f83470f1239221a3c00118ae141c4e34345935a13ec5fa43438002316214fc98f053e268a0fbc6e703ed05ce3c38172811f1b9c047417382e63ea219cc3cd04310c4e8fd84c485db089c22242cf910a009a161c0f1173d023e3708b588003023c00090c0855b0f8c7324293823a0582117c28715fd08a69128da483e71a441c841efa132164a047c08f218107a611c8a9283171e444e5410b80ae065a069c40f193102ae06987ec811f1dec055927d011e062c08587f48317042c93e80ab0ef6023c0f4818b0ef602ac93e808f011a042c96382cf065e07a40f98293161a418c5c5408fa63e023a0f4c0ab1751042e085933b24f9042e085844b0ef6042c0f4927d03de29ec96383f5065611041eb8d31277a4de4114822f27be0014001807b01764eca117c5e926f20ae405094ab1bdd08a6195877b27a223ac64241ef81563c42085c10b0316042c93e832b0ef60cbc51282cf03de07ce8e2825303e616a456141efa4fa0fd43bd832b059e4f44085822f03a207bc114428ba6d245b2117c61d13b508a62d7822e83e7327c996828b04a1042e055810b144249f405583f506561dec1978a25059e4f441b488eb166907a696a89e2829f3db499c801e825b0bfc33f8231078e08a2055c77b0c360b0c05592c703d102ae28182c301564ef40a78e63025a1fd417683f50ef607cc9ec8be083e717a40f9414f85da1dec197877b05da0b0c0a794cf0fe9053e189877d170e1dec17682c317c6053c1568d30829f0cac1fa8b8726fa33ac37993d1029d0c4e176877b065e0b0c5f088d918b507ce2cc81f285db0b0c3c142ad87360ab2161d27d144a49f4167877b24fa0bb408582c285db533c09642c3a4fa02ac3bd82ed065e27e450c89d913da0b0c4fa42eda4fa0dbc1fa855b0ef602341cb93d10eb20da401487f705da23ac1568b1685db450477682ed15550b161188aac858708c4176828504510ab620982ac855315b411188aa844f089c60842178596085a151c13908b252a49544223825e04d453741f382da0e82055c0ab089602ac96a877b13c502ae3bd92c11692156c30d927d06de24dca2986cf0c324c4c26b86710bf607943a4910b09aa003400a88c68147037c8f780570225000608580012869021645a80a31569004e5a18b5d081a) (ReplayFast.packedGroup 6 0x18242058c4715f22a7469788d90f7e2f84828820f019a4bd4944419f8bda265a0bac001081600242f9865325961b2c4c48175189e2de45eb877f05fa0a44970417589021d640be877f02e905f6379875918462f845c18ee9256905d6379814f02ea1b8423990290e9a13d45e4417597860a0c5b0414f987213d461140f1819e2ca427c8b3a819f000400492e510364b8c2d98b0d167a1d7c55581e3165e2ca452285eb1a5e1efc3f78b34812f014c74d9363019e4d82018c0310bea014c9a08e9a806303c401880531d364d1484d88bd262607340df809716920a9c12e8476812f22f404b871b27ca097414f4097917a11dc152403181e222f49898031012e2d249b486ac812f03c404b93e50e361e3204bc0f100624c4c9b488bd0d5900c69bb931301e222f403f909b080217ec0298e9b03ca16bc0ba8b4925824da492e8749194e00c4293872f1a7e21e40a791331092025c00890d502fa275c3f8417d80020b9416384a9131905d60298e9b0b5e426c9a2937701e222f403f840103ca1dec3c6871b0e321a9421a93e503de0084293872b0e5e34fc43c9133029e171404b83e121aa0b940ba40f1a68a05f40e7931301e222c41a2813f06d60c2c49840f1a62601fc20085fb00a63a6c2d782ad16924b049b4925d0ce200c43a4852710f205f41cb834501e21fc4185819e855b014c74d807f0ef605f444a9363068a03c61cb80f082fb01fc3f981ef068a32e4000899902fa2612153d2c1169210042fd807f00a63a6c8908c7326d24974018858924de43620cfc0010fe20b1412993ef085620448288d4315e903c61b5830b01e105d60cf817501e20daa152d229212a46a211bc2a7046e12bc25190108207369c0818e06853f4da43a4872b0906162212ec6a5097613042c48c7326461d443a4419f833e000466f42598c1e2c42129c001278908be0008b1f060226a20f7c0011125067e00089a9130a0bbc4c6413f8002307a03fc0ab1b2a014c74d8a7b07fa079403f828708364cd496c819f045e07bc9008717211e0aec09f947707c107be20d81e507c23d449a2419f815601fc84581cf268901fe0298e9b1056000403f825303de02ac6ca80531d361acc1fe81e5127e4d1484d919111ba11840cf8e4d21621ac499093e51692090c90b83e1086e09720cfc0010ea61bbc0cf407f84a607bc0558d9500a63a6c35993350d6211bc49f93452136237409e80b71c8e01fc88b425381561acc8c8909b016e07940298e9b03de15dc2b885fb253108c64eb836a83df000405580531d3624fc9a2909b027a391c69f84610d5e4c143798f60833f4c147b0413f870e0ff421981fd1fb2420a078c3c1022e03c2055c0531d3620ac00080ab050e0ff41b58d411efa1b641a040ab800217ec055877b027e2712055d09b016e0ff4100919100a63a6c1b5834509aa067c05580f0833f3df49a2813d2136391c1fe8201219617ec0f2936b0c2e4d8c726910b00c2017c02a85890e92073c45e86790fb105d60008b57066e2b3a09fc001046103c600084fb15c102ae0008d4320a220445bf82ad175501e60008bdc80a7014c9a381c880a702ac10b813f00a602ac10b80f10ab61e1412c817480a7014c0cf80f1042e02ac7468078833f03c45c9407993362afc03c819f0efe2eba0cfc2c309f22eba03ccba31762142c5cd4053842e17d405580530d0e16dc0788895172603c42ad807902eb1d643fd4079880203c4055855b03ca107c1f08175070a3c64759890b0ac23c5a029c55b0156085c2db8053218a11248c88079098e13948df8061298503c605580f10ef6526410b80f10ef60a9416682610156156c7469313268a426c5a494e125ca049c09e873724de02540cf825305d60a7c5648aeb15b607bc71a429f85da0a7c27d8bc885db26f427a89b485d70d3c4e542538ab61d645de89ab15a6094c60842cd8ef6260417582cd0efe2f8414f8af8859b2bf462d89cb059a2f8a175c55b05d90a96078877b042e096405542618b6e18b212cc41f0bea0794200931316924b04338874921e605be143868681e3085c05580f1027f1acc48d878916ca51bc96c927881e3085c05580f1027e05bc12c826105d63a349728ac9054a2aaa175ce8d12ed09867468afc84b30bac2fa840125ca1e1466786c882df05bc09fc0ab042e03c420f85f503ca100498992e50f0a1a1c0088b490daa4b02078c0f1042e09640558e8d027e2bf4564897704c22be209fc3e30c1604fc175c9a3065a272a12cc0f102df085c0558bbd13563044746890f15a6223c0b787d301a244fa09fc13f04b10b3618887a481e303c41f1821725960b3457c831515f90b36078821701560b344e48c5b05d62cec3f9830527990bae20f828700a6093417583a510220892166c0f1042e0b34078832b167a1fcc9e342cd8c1602ac20f8053049a0b34195c3e3062b0e9403942cd850e0f8c4e587c520a903c610b8c0d1356304496580f115a50a9618280e88543000459c429f87320f2a130c31101d108c69668d40842f00041b584fb1869082e0008af48157082c0558217268e13ec5d04217a68e266a105c0ab03820726000802d138907060008baa82f7477c10c80cf879a333a055c0ab02f6192496580cf04620cac0e48b5b07c62e1c8ab8b4d17060e643bf8d5a82f700045bf80cf8462033c0e080ab268a)) (q (ReplayFast.packedGroup 6 0xefc75142c1a20e1d1c16083f787ee0ef22a7cee71ba2068c756453b87563032298c52d092a3732296c5270956124c6e44527895e12b43e342498492308a292c4b923b5078673f8e52811f07840478c0e8a3f3d646c681ab1d81146e2a990e5116d144e2e7922c8a230efc1d4891c8a1f41d449243f787ee2a12236d167008a11b2284c8671ff5140e75f85031b15141663481ce8a07068c74344fd9d82068c74444f79dc2122c76f44ef9ada12846b943a387560e8c5de44e79fe2137c70b44e58262394a26cc33102d22b7a1a9c3bd06a512c60da8eba843b087425881a303623aea258cd87034e35d2209cad1181e104c30780d904221b9c895449d8692517c26644838cee22da23bc6e1170d078604786e516b903c6568860f045a30e453a8b5915a2303c60081e10bde13443af80f088c7166c8ef446187be183222acacd17ea2d445f6931d1769114e8419340889f138426e8e18889b4d1c00d444b8ebe3222223cbaf026a2a320b0c5210a520582222c5f3295d10fe7f287071fc110f601f919c80e701cc00444318dc6463a203cefd044e3012125c24b027e541c5f443c38be6189a125c13f08620bf495386f90de6092c78f42498efe309a0a4c6530c2a17d445781490b36504a039c4ff2a0e2fa437c92a704964b2c218840705fa309c5e1877f1aa20e7c124888d00e61fac1e1443b8e163f9a21bc57f0eae178221ac61522a910c627c92a716d510b6084820c885724746ba81af1ce1105e20b8909036a06cc6b244179aee3b640d88e72882b072c8ca420182d605b456341cf9962319c0d18cc0826f0fcc3c381cf026e10543598f42826f04dc0fbc8f3077504de1f985fb0f0e1db4367876b0d86073c3f9837504020ec484d9345112a02849379369024e072c12886f70c6204dc16481f6882b0fcc2fd876b25624a1c01d9439276215e402986290c263a6a0e7c7870bf6002485a91f125c610640e783ba86eb4cfc20a864906e910563248008826f0cdc06c813680030d140e4800088230d341df440d8cda19cc39244058e161c14388902e857f071415f4403898200e423643c189460f02137ccdb04fa098c137827b1e763c1477892331b050f967aa85611e9109561fd8c8b084218540f385f30c96190c35d86bf0eaa50f491585e110aa14ac83a800f04a905c61fd876b0e6e4c2c6068171003616dc0a74171988e541c0b881e10bda04c41f28c5b026217b420b87bb189d0f965768ae315f6181c268875f184905c6a8383e515da28dc57d8913083610640428171158d0f9662d860f03c61d7c1f28c39153a17ac26892b1024e30921f2c93715210f2e0d081ed2711000600089508037000400d43c7800221721e0c00110f90ece00093c0874b00049a443a1800233821cdc00113410e660008b00870f00045594385800230d21c0c00113710dee000851a86f300045c4437780022f1a1b9c00117810d960008bba86c3000456c434f800228d21a3c00115c10d060008ac4866f000455e433380022fba196c00117cd0cae0008b08862b00045ce430580022e42179c00117590bbe0008a2685db000450642eb80022c52174c00115510b360008b26858f000458f42c5800229ca161c00115050ab60008a5c854f00044b042a580022da2151c00118a90a7e0008c20852300044d8428382a61d1c2a9427580ca015c264425d92963cd2107c1a31d1d052e2fa814b006106ee0028003037603ca0f7c131196604c42f685950a3a182c0f182e909b224ca0edc4e5194106fe1e69222805b0004016419f800223c20c1c001153105f60008f2b1b023ad40ed81ab003505d62fa8c8282a30c3478940f19aa22224446888f100e1e743e980f081d3033c004c0010011033e06780e918a605448f08c4e82a34b8c2db812b983a13d461840e9819e0f940a8865325964a9c2f9881b131205d40748bb3170e2f8c62d82ef02fa04ac3bd89b71892060c61d417d970e0a1461381e110224aac3798481231e11cc6a240e983c217cc4c4881b254e4b2c329819f01d21dfc240817c81d3182495383e5037e0e040748307170506fe95392cb17c22d3463c88890fc20bcc5e4419f8c1251441f28b41175e2e2c17782850efe1b8c63c880d1ab622341b092c882eb0f9454f8a5f14d2294c54e877f07010546067820f037e05d455f8afd0ebe182412e815115f105d60cf81ef02ea2364141877f04ea30e2141d1e117c2113c61c41ef976647845d7419f8c164b8c3c2858f0b6616dc31b828303de3124613819f187507be18c88d9052209d461681ef182d0a467a98f4509162f0c2278c16850707845d98ba717421d7ca6441bf819e083c0df8abf15fa2adc3af860904ba2be43bf8c7911121f841798ae484bb4b8c2d98aeb10062b920dfc0cf041e06fc13a8bb303f22d02107ca9f041e478454e420fa5c616dc53e84f5150d07be09c84731d0210a40e78f28837f30ec0fc8b6a833f17bc28e82a2825301848fd40199cfe006401440f18c120b4c37380d90ac9033e06780f102522ebc27c8ba0825304a40bacc3b09f2316a094c175033e04a44738c4e825307bc094415189f22b92094c001001216cc57c88d917c20c8c0df8b83050e107c97a897f0b0a23ec094807b02a106fe1168650833f06fc6278a93187a1dfc1d2819e837f06fc0f7c3a50efe18241f18c62837f) (q (ReplayFast.packedGroup 6 0x1c7a129c40d08dd094638c91fb045d093e0c589c2849747ec65e90ba84933dfc1248dff05323872124c29705363e42123c5710916125480b423f87461b1450440fd81fa03ec6ab42319b6a36cc24b8fec80e301c4055422f899a149c055420b80ca47ea0fcc4e709ba38520e0c4c9092202aa0cfc49b0155065622c80aa8307155c47688ca82ff3ca424a8f2c82f31c0478f413f9c6e15fc75940d398f60ed46c040ab984e034c5f48183164a02ac8f08c22815704fc2f98785261604fc3c2817f15b602ac4da8c2701a62fa40bc8c1d032a306c88390ef173203a449c8a0e832b147460b85eb184e05fc56d861103c6034c5f481790ebe13443c788070faa2224679418381a62fa405589b5027e4b7c53e83e7184e4b948228c2282ff02ac4da813f0496206c61140d381a613e460b40d3827e308c0c1841902fe034a0c1c7b7184505e609f8249030604fc12492e5164a05e40fc8b6082f304fc12481790307206c56d4179827e09249728b250be61dec0bc87bf1072305c50e8a7d169243bc9a287371836049c971930b0bd6163c8388c1c82f341449278249027e05e48ec817f8c2621c20bcc13f0492414446480cd25ca2c942f9877b05fe05e437586e925362e648a193cc82f30b94391824f0ece1ab207bc0f711fa25ca0b9c4ef094612bc753414d843a006a096cddb1baa15846ee40c381863aa42458ea6818712542508ea4815713ec60b40a5a5be4d1c0554001800202941bf814d00110006052800102f205fc096917906fe018c1238167072e030c00f814d06d63314674803f046e0d841e3829f06e60ecc92783171d61030e096817306d6331404a80c282e702941bf814d8c26144c12b400186fe018c000918c826f1c448184001825a02948bc837f00c6460c34e869b0d2e149c09b86170b06173c000814d0a2615920a6c5cf0c2e0534312872306e1053607a841d0c2e324c21c8513198a343c16a81c90bb9000630b862705da0cb414f800905220f1c1f19393000104de0ca81210b06184c09f412d814a0dfc03181c5287604b412b85cd0bb2185c94688df2192431c1dd83bd002a106c1f791f11a360f8416a93e2825b0dfc03180a5287607140908195025a029429090f70c7242ac8bc91b108de5152096c4510115030e0898230814b46fc8bc80c3099a02941bf80d38eb200a43688c2681870dfc0e2949b2876066433e80a7a54e0022052d17906fe122431a852680f30674830801a807b0a8401e80a528d2030c053800906d602a420d80788187029c01e877b0686082c328814c814f29ec05340798ef60d0c03c81c10416060c1c283eb166e2442054c0090391029ea34819e814b002426b807e807b15941b883f1250a1be400082ef0aca0a8c05281730aca07b41518565005a0e9407a80a500fe1b6401e82bd1f5a029c4ff9273076e3ef47db84e3054900f61d286d907fe030c9c7803d127a0aec1288289270e0edca90403d874a1b644ff803d055649142c28163076e3a4c7db8fc10a720db2053c3b71c0d029601680f5014e00c41d280a9045e04b406380a501a6335490e928b047e328a069c2c705d60b3472b8a44814f00b405382cd065604dc52282eb07ea1e1c90480d305d1029e016813701ea0c0405341378f0e526409b808c825b0c54096832a845f094c16283eb060908ae46b894d0de907c617b814c814b03d405240018aca00040f88345005a070401683a7034241e20f8c00103db0c2c1a240a9861608ba053c0c71bd6029605380a5059900061518787001207241518001015224fca7294dd0e6e178c03c937d069e0cdc9d391fe815307b4151800106de0a8c2b28a25015107b62b2822b0aca07b427d82cc83db07041f6800903da029406383f503420c5c1ce812f03e21f0c3fc833b0e6e1dac2fb8ab881530ba41a7833706820d1c1c3828505e202a41f492c116924d1418b839d0d861cdc093931080030a8c000800906d60d0c51281c90c22078c11591050f9a1f040a6838503824e4448882a1127e060a115c4fb06ed0006004822b00f205a410382a3039200040d08ac1077245ac0e08365030653849a2800d218d0d960d081ed025e37f2115c2070ef6167c004822b06ca0e6c1d0802d06f2045c323422b8ef60d141b5802d03820f8c307822a8b3f1e1c151459d87b62f6a0c4c421191608640c381888b33169c42b45979e9a125c6c645319aea125c75c452d89d23ae215fc075057d149e29685270a62371a2c9cc5b1dd22f822c8c6591bce2ca221dcf6b0df610ea27bc5911619068e75c81a31d01136627b84a1092a3b72198c4d906622f12216c63d28f9102e2db855b010210b408943819462002219fcfdb0df63f72199c5f300110bce199833f04b621d211ec23d22ba00dc08a42c390de0222156c41f25cd0a9e20f8808825b0a9c07a8031025a0c14156941708160bca096c0f500620d140968182854f03d400040a5814a0e0405682a6814b02a405282c28553137c88691e306f5088e154822314ad16460978135151d111e5d7812f088d162637d8f1e8aff17d460a89488af306cc79445778aee125424590188aef403425090248ae3408c250900a8ad30eac4d540118ed61db40088fb0865316948e8832925ad1596004836a866723047d142a586660a9467c83768abb0d1496f8a768ab7020408a455582be) (ReplayFast.packedGroup 6 0x2bf20d3ca9d181a2be4627853b07ce53b20c2ca9d18722ebc19a85ef037a51820becc39188e303462d8af90896313a0b9ca9d1872311c1a085ef065a1f0c41e853f189d051e00492e5054a051a0b1c00925be4b9419986270c5a144c2fe877b0f1215440b183ab02fa0c340b9834282fb2a7462d8af9069e088462741738b863c520b1c55d17e6300c56981ef17f904e6913843108ed026e05d807d006e00e443782b90156476c3578181050e030c26c86f3034e021404d411f882e36dc0d381ab1ad501e639e8522802300441998079046e25e400492e5023e1a3c355411f80f2004408ec4c701c7129c05540118022044a039c69d0d220702008c07900124b9419992a300224d0408e401181c601cc07080dd00120e040538079003e061400883b9222a074c0cc85ab0afa037e11880aa802301cc07080dd003e061407180110d0a0ffc1c08287014e0ccc6768d3305be037c0118199077a0d4c1ab801b069a0d4206fc073030a037c06e8287014e01e400492e507fe18ec32186d3116e0aec360817d03321aac16340e38022037c03980e10d0a037414380a700124b7c19983ff01c6057c0dd8d33003e002ca1b85e109aa1ae445b817d0575038e00880df00e6038406e807900124b7c9728333268216dc4f28115279202ec0e080e312f243fc354401181be01cc070868500120ffc06e8381050e029c03c92e50666175430986210eda1dac08a86db01260ad40c28011275a0b6408f812502c604e48894163918a26ea09cc5b713ca4da4354411f833204762db93c9023d00461ff83d50642004206fc073001201e497285a50b6218dc08f407380f20024972833300e616cc2d285b1279207044bc86a90c86037c02e82330c2a036c109811509aa41dc04940df866601e40e08979001201cc2d892e50d52190c06f8685023a185406d8219022a13541ea80930a8a4ba208ec5b1015616cc00d85a50239037e00480730b624b9405585b30036169406f811d8de6165c2988085810a05ac5af407380f2002419983ff00e6023c08e813901e601840b1876f0ed61b0c36986210202135408a85e1055e4eb4399852b008a007600e80aa82c70ccc03c8073023a04e40798061038225e4429854900124b94047818f25be4a540b981630e924da4395872f0d520e542db83b903a505ce0e092df023e16dc2d5801b02ba47a401490750b26101c1b482fd1e65047608e8139816a045208fc6af03810476039808f031e01e400492e506661524079885300c2070408f813903c2106408e8789084e006c37983bb035e05c209cc425023e01e40e0800925ca04e408e873f00124b94379833312f21a7c1ec858f25be006c0ae86af0d56469c2d58643072214ac26a93850bc218840d783411ced04e6004833300f207044bc92e526d21aaa08fc33300f207044bc83d907aa002496f92e507fe51bc3b7876b0c42109408a8763056a04e408e943706b6047a09cd1a50721047e0e083bf023b16dc357408f802a003c079407380f2002496f92e506660ffc0f395070c2a036c06f81150c56024c05d88a9011e047c1ea821306aa1dbc36982b50ec6008c08e835b03a60ee42db80e900e605cc53a8baf02722fea0e9c1d30036445448e435586660ffc3b082bb0cf205f42f0910b023a1d241a681d300360d4611f891c82fb176c26a812506a2497208fc1e700124eb408f8f9a811f0f5c92f907680f301e41b0854702f901e604781e100f2044a0f0d297001101e603c817d822a0ccc1ff936c80f30024199913b06ca06ec1b2922b011e07843a383ff022a1b0c08080b501220abc03c83550caa33b4a04823f02f90d96004808f03c20ccc89d83ff13fe060400d9167033a0ea4024817c830302ec0c041e1841a0452047c08f02290606871818e828f2d640d6841281e300543b1408f866606041ff936d01760d84004946f0226144c28d808f11f606140a081470771023e089818107fe0d8405d83330012144c28d86550ede1b6c23682af26da02d489d86c3020251bc96f92e501e60184047815301d203c427c8bf2811f002497286f3024e0e5c96f801b103a4eb4212837d0a3e023c5af81e101090d8619983ff0ede1b0c080876b0012188408a80b526da15043b1418186660ffc0c0854726da04520c0c33307fe04549b6854d0e8e0d841b281d503020eda1b2c3bf06c3211c0044237846e133c055434f953a313c6238af909ca30321a3c16b180632ac6294343988e31245fe8aeb19562a3a179c50b01550a9695684da84d31c44152425f9cbe08fa0d7c1af05e61c0c3898f851b5e097c7cf41afa70a0d4413487030e2636bc74c81af1f7d0d066238131153906b6568816b180106960d281ad035235c219bc4c30d5d0cd65d783a718190cb661c8a9d22723032195c65918720c1418acf1d0e223d7a182c70705d50bc62c48f1c85df128474e412f975e04bc54e42ed89423c52175cf3b1e360ba638584dd18710b3679484eb1c710aae1558c38850b26cc78d401d803a0a12163c57d03810b1619a8f8a85572ebc2238a9d0bde30341d3907b18b505ce055817310be35ba152c7011f7d0a868a9848308d5072619985f303910a7e8df91b905c10a4623980aa8447068411142899d3e13ac71442859b06125c79b424b8496120212bc08129ce16dc2ad80e104a24d9c653803f280e))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa121c48d015508c624580aa845712bc0554223895602aa097c269025d088686b829e842b16b4229421384aa02a2104c2230ad907be309832883c312841544025804a0f020e9c1a10751052609e814880f317dc03c403181ea00c2009d451002507260e4929a837b21c400441bba1de00220dcc1c908b906de9718008835f19b420141a7aa0e00220d2c4450151063e40d800883130724a1e4185883e0b5a01ac5f510fe00d437e4181a3b6518c11b417f8cda010a0bec5f10712148482b86990aa2436400192f282f3397472d8e2a82e3127c055416385fe0bd41cc4127831e023c0ae40d99f7a1c1c7dd401980323f3206bc0d711b23a6a06bc5f52562317c1c0835f0eb218443af837503420664207816903c6049c06c8163263a2dac58184d102e205645b980d70a3a210a0b8c40f02d2078c5a08317126a0e7440082951da5058e3088b791b260b4a06cc74d166a2de416980d90fa21fac10a414d880a053419f41518c5e11b20a6c7010e0e3f8a0a3c6550339040e0818107283105060e0927b0e4503f607e87b91bb104e62cc8d7681bb0c2c06e411f86020c2c58d410181560ea41df808b0461037618782f716b1035602b82c28177015c8e78883032d027e08f81a50855026e0ea814c812713f46c640118022024c04080ab09fe027a049c09f0012004403592df25ca0ccc1ff801b0126459c05d80d5014e0a1c2c280dd0ef61d84080851301360cf42a98077024e31840b891f9075206ec0d781b88203024c06a82870b0a03743b080bb07fe1b0c080887b0012459c00d801125ca16c40d380ab23b61abc4ba82130752235a06ec0bb01aa0a1c1ff80930b0a1b0c080887b0012459c00d801125ca18b488385b1075202ac8ed86af02fd035600492e50de6024c04f80d50b621abc06140d580124b9437980bb0126006c04f80110666144c06188e312f24ed42a88ec7082a49a43a383a92a2502ee00480930f12078494a910701b9024e008833300120ffc05d95070f1251bc4a381e1252a18b498584430baa0f541eb84190b7a0ae40cc80770126517409240bb80120ccc1ff80bb0c4e176430980d502720a1c43d809f00124b9419980c312f21aac9da868d050200a411f8151080d04e606a800901760ccc3138613013e004497280c312f246ec355868d005204e478f86a305f20c345aa40d580124b94008909124720ffc00d80bb066644ec313861301364b7c90580d51ac20c4c04440d58012006c199913b0c4e184c0b1409b806a026a05dc09f0012004497283ff01aa16ac0a381410de6029c1438179017600dc0c0811082f302ac044805b055a0ef411f817e82e7001c007808882e3024c47d8110828f002497286ae8283030c04f40d58b7a01dc26184bf0d0a0352097d0030e0a3eea06ac01b060a030c84886f321260a1c43d80d50e223cb4078d427047d035678d8f1d1e2632dc1358f0081870a143888178813f0024972801101aa03c404f812f0036030c39b92df066605cc2de930b0ec2480c61c8659017602ac00d86af011214ec02d805904561044889412f86660024213878903c24a540b880dd88320eea04fc0c300120ccc04f862b0ec24b9406a801101e2074490180810d5e02ac9a091db02fe0824175827d05d9027e00492e501aa004407880c32406020435780ab06664d048ed8185038e01d40e6807b07fe17542eb8621241a47943b688b90126027c06e82b90de64bfc0b8922717060bd478f40f18022035400492e5066644ec313862d0c261e2407840c380120ccc06186270c2644ec06a801128de4b94078c17d0036020405591db0d5e3a2a061c33307fe1dbc36181010ed60354008800925be18840618035039a0574a1b80f0818700241ff83330ed6188406a80110ede1b6c91c86c302021deca3792df25ca04bc061848900fa16dc25c85ab00362a741a08c470a7605040db83bd031241ac0a341b781ea0a247518e9d02120aa46f041418556006a061c12f00120ffc19980d500221dbc36d923928de4b7c97280ab02824d040e891db048e030c0c288e9175e4bfc16241858eb2164c2bb41418156006c0a081ef101e00dca068e26828314ec22383bf05de1552097c00900224b9419b40d580220024972812f01aa238c0a081851d8d050609780d500124b940a081858b621aba0a0c12f01aa00443a390eb0012459c8f491bb11c6006c9728c3900d64b7c19983ff227618b428985510f121d840938c61057606141438e7f0de62d7c9d7412f80220ccc00483ff1b3602042d9807b00ea175431682a1067a0a0c2a887430ec2090c0a0879881ab00248b3801125be4b9419983ff003630e40e9877b0f1203543b786db025e16c431080ab23b6069c0db911f037a084e00485b106660ffc3b78789002207bc4078037058107be15a83f706b106de23089750aad069e00486210d8604042a185450ec64d4404ec09d022104be199800925ca4b7c00d81d30ef61e248b3913b034d03560049167153a17bc03583330e6e1d1c5d7812f066a0fac0f7913b28c21f0c2c087f9036e0cec0d683c501a907be2d891750a9602ac8ed80c283a700248b3801125be4b9419983ff0ed618b488391750a9616c405591db037b04bc06141738b5605ca0dccc0315a606e460841bb952628e40dc8a9e835f0f9c0d7834727021ef40db41afa08a) (ReplayFast.packedGroup 6 0x4d5408d8723235e061407c4049a13602cc5a49377268a06ec0c781130092095c8f486a50722013442982d92291095e3918129038105066278785027a068421381411e26076e29783be82830eac09eca21189e113484d80b90376426c0598257028204f408981db051716dc93384c683b71e141458b488283076c059813d02261e140a0413d917204f49a241db810216dc0ed4257a336426c65381cb08de1c7c392825727150cb61df93ca865313b42748e3c862f18e4420800d21b10c4e1158d4a86130c246de826b04563ff48c59004860b0c146c1830f85123622182c22b06090c361868295051236e2185c30b1b010c366d9822b1fdd0c2e14a8f26861336f414a8ff4860b0a5479d43018bea508217ece810af23d1a17dc487237e0e3217cc63f0f7d0bde17b823104d6371217bcdcb052a403a0fcc4e709c207e217ac5f30f0a4c340db42ef845640aa176c2ed20260a546e742ed82e20a146e242eb9e8a08c47a942df9e8a0a247b341cba4c6413408a41478212051a074c0e903950b1e2e685cf058d0b3e1678f3b05af08c47a442cf851209a479b42c7a27a160a047c08f225d04de3858136858b0a1c20f906b23090a8e1e691a0850713a42758e68848f3c642af8f16841b1e1c1974107820e1c2c01241ed883e0a1c682403d86160c0459081ed25ca00f2029c031047e0ef41238cc50506275c029820c8507041c11f8d80848f03fc01882472735047e27d811e848f4bec71c422d9e5209ac6c0413b86160bdc5ad41178e320b92018c22d00620a0a01ec30f027500c6123822d007a03d415188870f16006408b92e500610a8e90d8247946208b2029c0530b6e08b2029c22d0546091c44385ad22620b1c0148053061e164a029c0f500a6486420c83cf07e20e341c78485038e0b12163c2a3048e221c2d6875924320fc44e942c581ea33144eb8cd90381091e2d682a3076228c4123405380a63a6a161c665034900c607a80c701de354a016c02d00610a8e116828386160c3c180825996424b946064215846238ea0f8c28d050e030206ec7310ea9011e2bd8214807b03d401e81f12596096406e85b70b5a011ca20828284b3037412c81f12596185401e85ad1a92107414140dd83e2185448b80dc84b307c406e888704b216b485042838eb20da401482fb080d037601e80dd2a0e07c2123c2f706d107c60f8803d8506091c1518309062200f2123c42326c24b2c123842325290a0e512822d08464d8412cd2cb048f1d64014830b080d090e01f81c0845b0c2c180803d807a0d12114c66d28e908562428390840f09a47a341cb9e7605c47aa41c5a3b64f2408941bf9e6236340d48ec082fb1a240be8ff70ace3ffa0bec5610a11052e6c08f2b03563ad2092c19910de453428a41178bea014c9698e9a821f0d249508c9f038103de4dd92a122bd03460df90be819f16b406740ab896a48ba00cc019058607444234019803207440db82c30032043c06880ab02964b94467913501ee37aa087c019045a0b0a068c0190586074430a891680330b0c0e281d10396006406891df024a0b1c69240d18032034405582c3038a07440e5810f1d0a3d5408b817d15de0b1417783930051045e0878aeb0a6a14cc7b194911e75006616181d10032184c1e1401981020344055814b058607140e881cb1d36045c00c84b50c5a1dec2898029072e0f0c2e686150aa2328410383af26d228e457594df157d081e74d818b080e08941678810822f074417a81170eb107a61148d1e822f045c1d791cb01a227fc889411783a21314068c2c3038a074435780810976144c7e78e9b003210b48d240ab8156045c16181d10396144c16b40ab8156034408b86ae8157085408b81d123b602ac7a48f5504863cea074c28904463ce2068c0e9022e08540e281d101a2476c160801881d3045c10a91db038a074406882c5003202ac01c842d08d5034610a8c03022e081c0e880d1036e41fa055c0e9050602ac79b40e99e8e091c79c40d183a2045c10a91db058618b4068814b072e1dec0f4874b0eb20ebc07482df12c507a61618409029607140e88397003200a474d807501d2144c1d7940b03d230c441b94171669085608b82c3038a074410a40d1822e0b0c0e281d1042a03d474d8117040e476c83f80d1052238f208bc2c3022e08b63c28260822f02040a582ed022e0bac0e882c3029602041768117153a0c441cb862d0ef6096208bc1d10586045c316413b89f630e208bc13b029602041768397022d04ee606814b01020bb4116813a85eb12d425d8d1685df3d542b18ebc845b074411682c285db258c4d589c9061a52c44e542eb89f629b208bc77b022e4e0216fc73b13950b5e01c846905a717c4a4a429d9f0a3f8c14e8e12842b184c2898f0b04290afe7068de50ac2382a0bec61302fa4b5a0a5c2c30296072c2fa8433079e21fc0e880b30a260afa163c1cb03a2071416181250c2a086421189f323bd049630a821907aa477c03d859b0a260492161c2c30102085a162c3e51d790b0e00482ab06d50b0621691f2857312241bd42b58912116a157c48908bd02ae25280aa80df01bc05542ad8a1a02aa155c50101550aa627f80aa854b13d4055429f8a2e02aa14ac4a301550a2625080aa850b12b40554283893202aa135c497015509a624a80aa84ab124c0554247891e)) (q (ReplayFast.packedGroup 6 0x2ae0558008819f033c004425984b200221b8cfcf00110b4e1698008806b00d400440bb817600221b7c7cf00110db6205800886d7541c0044365a61600221b0c94300110d7e231800882a3054400443579df200221aac51300110d4e21a800886a30f0c004426184c200221a7c94700110d3648b8008869331f40044347916e0022022c04500110d164c4800886874a940044341a91e002219fd2b100110cf6a20800886774a540044339a682002219bcb6500110cd6972800886674a1c004432d9f6a0022192d16700110c6e3178008862744ec004431190e20022180c61300110bfe310800885eb169400442f38b660022165c5b100110ab62d68008855316ac00442a18be2002214fc5b700110a4e3c28008849f185400442438f16002210dc7890011085e3168008840718ac00441ef8c4e00220ebc625001107563118008833f17d4004418b8be600220bec2a517e5053e154814e82e304fc8b9416184aa05c479b401983ae00640ea415b84aa088c7a441578a4a04a60948112825f00841df812e826f04dc21f411f9e3a1c1c78d4119a37246fc17241018d1e43341ae82e48197531400440ad9dc613ac717407f823e26f44c382ff015a256a03cc0090076195408c80bb22ce01142fa80ca80c717842a282928043074c1e4400f801217d41fe84330012003c1fe82870042107c86e83ac8043002496f807f001e0ff49578021050e4634004863907fa17d410191dd232601ca007c00925be01fc03c8f23042e00841269115076a019c007864f029616c4080400f80120ff42fa84330012008496f807f001e000c03380631e4605842d28fce801f00241d6800900424b7c03f83fd03ca001c0078529028a04640ab80090c261a6c34e858c82af0b148c6413da5de002205bc05b23f501e600483fd25dd008605b80210012193c03c800920664b7c03f808b2492020c2d5805b104a3f3a03cc00925be01fc10b83b9222a006c972864f1d3606643ac80230eb2066403c8edb1f8614f4188820080f3066420385930b320c447654021816e085c010807900124b7c03f83b907fa17d408085b10892070410192cf1375040600492df00fe006c09e810080f3002401092df00fe02dc10b83b9222a193c03c814b9d3606643ac817c80f3002497292df00fe17d403c897923fa31b48e88e5880f3002430992df00fe17d40f2815b089247444d78437001a4342010c00925be01fc05b821707724b94010918713fe1f62010c00902ae4b7c1fe864f0bea0084347869504064a0c17240238316511476d40218012067c0ab92df00fe02dc10b83b9222a006c32785f50296184c23c80212322008c9d840218012184c2fa81e509e6148403c93750bc2008426981648297002496f807f0332052a0cfc00902ae4b7c03f85b10b5642ec00793b082af002496f807f016e085c1dc911525ca04f40ab92290619055e004813d25be01fc1dc91150d1e0c3209ec00907fa11240ab82a0816f00241fe85f5016e10ca07cc0f9027a26f20adc4cb033d02fe171812905c102de00480b7017e40fa05bc00925be01fc10b83bf00120ff42fa8203016e0794143841f21e64b7c03f82e305c2002c1c8838b064a0b140ad806103de472210bca310011081e8df81c083ff1c047f440a585fe02920f9c7250e46044c08a812904ae08bc65385b52241076e3478902836b1c9446d9237222506a642f8003233905ee26e84e11c3505d6a1180bd807202f20b1d0df01c505561038f54829307fc21983fd22c5050e035814b035212c209ec2f3027904fe008949c81ef1ab48f981f281a7034c142822318ed034e1898c7481731e1405c40bd807e045201ec759007902e62f9831a81670a1c82182e0815f13c471d407fa68e01fa004c009042d02a62db801a814b3ee42148fd2812f090c08a40538b2a26fa01ec24f005100b61ba803d005a029430a85f5012e052443f8433017202cc1658338805b00f41ba802d0ac900f601e80a9007a05d40a1815500a617442cd84630176044a029c03d02ea050c68a83f9250e006c1ba80af017a034c3278e47016e03dc8ef80cd265a014c7898d7f035204fa07bc0af06ea018c07b805380a615a478182651b0103de1ba823f1e25034e05e80af007a05d40aa8d1507f24a1c2fa801b06ea07940b1817b018a32947898d7f013206d42e340bd807a34540ed403d80360dd405e803d01a502f605e801b06ea034e1df82ad1e2502f684d80d3017a03dc1b5416392f61d74a8040f781420dd4138827b01ee02fc19640f784f609c444083b50c9a304c77740bd81a601ac84d8375017a029c05c915d02c6220407b4163814e058a069d09b01a602f4053821b02c7058c14f421b817a457405c80a706ea17d4440821b01ef0ed407b40d380360dd41b580af05ea0ff469380d30756234a17ac36b06ea3a344bd421ba5f6086c8ef8e6108650ab61ba81d282f717d430a817a815f0ab402b80af1abe21fa156c61523be086402a83cd255d0a7e1ba834483b70dd41de41bb9c42405207cc29f01f106166c1826b1e6d050614a8d8a827b272407cc2ad1871035e61884f9189e04f42fa80f91806314c3c587b307e61104577841901ae2f5a07cc5f518be050417f8b3480934d143c28b49213602cc0dd844905ea06dc9bb8401031e07940ed804900ee06342618c610602) (q (ReplayFast.packedGroup 6 0x11e02a82cb01aa0bcc17a805700ea05cc084917101120d7c02c807b20ca0b94160804718ba0efc0258391054a1152023c2f505960bcc02a805700ea035405c917100f60b04084906501120164172805b001a032401482c906d20e4415d88290822011c1188f7480f7022402d82ce80eb0b2c17a81c50596007202bc05505960bd401980570726007202bc2cb05ea071404b405585960bcc41380bd022a00dc06a80b9070d013e0fc8b2880970504213802f077e213402591bb1e4e08c4794404b81be0e4c34782f50d5a19a40d34047805e3d04023811324960612023cf3d0cba3cfc35a804700ae016402a8f050592013c02d812a808f022494f8033070d00be14f82ad05e600bc025804700ea05d41c980a5262e01ec0e389dd0052101ca6080cf20ca3d12067c0cf1fda13a47f940cf873e2f5c1378fc70ace3b3203dc29f055a01ec03a40a5853e1abc03ac2f3053e072c14f82ad0451011e023804b00ea0a7c05281c701ee062c1498766814b0a7c156807b87260bcc0ba802f030901d614f86af008f0bcc14f81cb00960ab414f8075038e011c1674075853e060a025c04b05e60a7c0e581d1055a1abc169404b85e60a7c0e581d1005e0ab40258113038207cc93d80b90e3d012e1c98184805f0a7c15681c5051208c47a4804b053e08c415681c5026e071c75c81d1039a068403a866b1d023d3c0178f2880eb0a7c0e881c70d5a47cc07b8691179201d41b383631f5d01d6a6a8fa480970a7c156804b038a08c426e8f4a80970a7c152829f01720a2414a823108ae0ab40258113047a0e4c6c2404b853e115c156804b038a0a2416b404b853e02e40e8808d00f6071c0e6807504620ab41c981710cd2012c35680f70d220764067814f0022063c1ea83db16520b8c0528454819f0a7c05c80cf021e07440468bf2821f033c14f80b905120a5411882ad022a044c3418bf307020cbc087823d072604d46cb825b1b4108f66d682571ba21c4c61c41a780c6044c925806302ea069c1188184834f05d40c28137852a361209ac13504620a546d541359b5209ac7e3411f9fb61c4c09b40d98e16047a031c29f0746018c2618135066e0efc010870b01b104d603184c3075a0b2c2c7829f055202a419b80d7877e008406b8c47005a0f2c54e40d7988e30345d7813515f2394c06b83cb1521018e14f82cb022a018c178829f074a006c1d182cb01ea069c9a28447047a009413c423d8036111c13d8271066e00441df823d1d2109e674a84bd13fe3a5c13c8eec834f0a7c1d181a7077e00843858f12834f0bc408a8113012a0a7c00d83a3034e1c2c75083810a910bc614f83a500360e8c165834707660f0419f870b05e2482c1d843c1877e00843858da6868f045414f82cb00c7057c0fd8063068d0ece9a284471acd0ec66b48dad0e0e111a1d2c3a5097a0eb61498724874b0e9437c83a3053e03d401283ad262e008479343ad866e0efa1d2c33707490ea626e8388874b0e9414f83a7804236021d2c29f077d0c1e00880c884130824223830709ed0e8e19b829f077e008479743a184ca3c32002c00504d6362a002c0051e95092615e8249130d050605e919c800b0504002439d8e421aba18bc1131379001679e8bd919c60c0449082a10a42178418b846b000a000c8b7425585e60ab46734161897e41320adc2ff01a90556813822b1b9503a60b0825523b603a40ad816104aa476c074815485770efc83a83bc81d3058447180e884ab05840748325209908ce021823283c7078c14282551b95078e6e7826b2041058607480bd022a05840f18233a33a08ba0b0c2a124c503a607481db02c1078e0f78301038905f609f90ce8167433405940af9e7e02bc79b40b183ca0f4c1ef80b105765122095ceb904623ada06ac21705e60b2c1a1812b067610648838011073a035400d8381038a05f42d382911d7105f66908b7915de314c59a8ba917ae1f340f193908257085c1a182cb02fa04ac10b82f3073a07147a9829118a63374577412b838a04ac213821705e60a442148f29220e0efa06ac38104660354089439d849e085c10182a10b790e6e035822b0a9d060e008818b022a044c04a839b073a49642a1854b038201840c1439d87360bd408a8113012a00449a280c92892120404b439b822a044c04a81cb038201841d0839b055a12021cdc5bd07360e721d0c061012a004401d80c903ca22bc2de839d831601848b7857480c7152c14f925d02be4edc0c592c103ca0bfc9bb84d500c50e6e282801a8177071c2f08573024202ec2cd810a830f10840c3890081730a4c05c42d3838a0702114c1c5059d02e605c80f881a71abc16740b9817208a406982ce813b4d4404e9352817302e407c4229817a454a069c71b0d5d010e114839917b2148418082a101a6178418b846b0086000c1694399a1f2119c82684690c72162c11743958116038a1c9d1d7117e044a18dc30103de0d54262831b0d62160a1c6c9bd0a0e30e21c4c2b923c631aa1c3c2bd0b210e16336815085a70a8416980d306fb001482f437b950e4e5461d43799f5609946e2433983160ce21bbc55b012a044a0ecc1d9213505860b08f3904623d1a1bac1b70101053e00883fb19690206040814e817304fc4814009817200221b9d0af0011035e06b800885170a2c004404980920022054c0a90011) (ReplayFast.packedGroup 6 0x15e10b84bf1e2a137c6f54027842e12fc26180ab0172009c02b80f70e4a30e422781ba80af03d47078fc900ae0ae4015838910623bb48568443055e198c7ef412b8f3e06b207bc0b9042e130c03e8011265203dc5948df3052e3bda07bc0b9042e12fc2618f3b09be37ca013c217098600bc07b86f90e2605f401340b98212085c2618e41042e12e426184eb1e9102ae10b84c3003200bc0248f2c80af383c26f8fc8805f085c02b802f021213ac724402f805e12fc2618f671bf63d140828f2480af00bc25c8f52805f001401780190afa0502017c0d5209a0baa002c00500ae00bc05586af05bd02ae02d919923761c8a02bc2eb005f001401780570686413202bc019028100be017808b000900be05c8005800a00bc11582891b8a1a7c02b80ab24b6433413640ab868611fa017c00504561a7c02b869d05123714870826c800b05dc0178dd1000a1a3c17b804721f100160178dd10d5e02ac6e5835d005e374435780050e2a374c2768d62800b00bc6e886af0156372c0b08dc5000a1374095927b09520c5a095c02f073a3742055c471015605c417b402f825600bc17b8295219a0de47e5402f82ee00bc00d8ec502ee45dc107412b852a05dc017812b003649641cd417783c60bb40b0817704460a146e8417783c60bb40b082ef1b9d05c61a190f8818300eca2680c0820b1c4408281e082c343e41a181a8812f001c019803480931dec06a877b012e05c41cb808d038a0584391818f066a08fc010831f009205a41fd86930d2e2354092839082e3004400d83970ef60234010853b06e606943a283ab0dba4eec59086b70606009a04bc77b012d058635281690041054e10a8e3c815702ac1488e9a828303540e2413985ba214a055c13501560712057c471059e1c6411880ae81bf093c06f412f988e2a74a398c0c824738dc07cc4eb1e2d02b62c9811f033202b2072c2ff0036011c2c787650bc21bcca1b812306b604bc06b40d39dae16647fd40cf93fe346c5ca40cd898206bc04580ab808e03a2052c2e5083e0b8c1ed828d20fa03aa044c1391b75021e01780a48103022400c8086807350a425a803900320222018ceb303563c62013c02703fe3f82013c7030e1a3f7200cc02f06ea044c074855b003208bc11b8ce9004e05ec1bb8306804f00bc074855b003233a41ba8377022608bc030801f03b202ac0188323076d0066017837501d20ddc1aa855b00320a8498980110fc90066040802f06ea03a401380190ab600ec0899267233d0206017834901d1009e19c802f01d2156c1ba81130caa059c10b877b019a07641cb813501021d848d391ab140a062c9a28011075e0d140f785fd019e2b2ca0e842f1596204482888850422009a067c0ab026a3034203843a810300bc1ba811301d2156c0408189194e0a2a040c02f06ea044c02e81d901d20ddc05583b702ee007c05e828a805f04d414f86af053e03940e38135055a0a7c8ed80d3055a0a7c8ed802f03a20bcc04081af2236033c8ed81af1d36496c0588e3301f210b401440f98ace3ca413b8f48810304d4040813501f2093c14f835081730ce409a821705e60a7c0b081410d5e02e20a0c525042d02e610b829f059d00be0178374815702e405540e582e201ea05cc02f028102ae09a8141053e03e2018c03105e60502018c2f302a602e400c82a109ae46dc018834506da156c1d7801101c900c68db8e9b05e604d40a984d7236600f43ac80310052089c2c98239015607741cb910707ce1dec11288130f821bc41bd40ab8172054c17980ab048d02e61798217017248aa0ecc36d01d105fe0bf81fc839b42fc173937107a203140fe4043846e010c11741c58b7a03a2027c2bd009d069e905871901aa069c008884924161c6409a868b02d206dc03185bc834f062c905871906c9013e736804e8343329c1659120832b0324a2490f082f7067c022817a830f12e425f84c3026a1be40108f271e5a37b432d8f2882f304d400d412d89da399a086ce2d09f60cc207fcded1e5a078479340fb8b4e363a029c0fb24c2014c08640fb9aa603ec25a810501fe04b207dcd53096a0afc07d8178826b04d41498260821b0af40864183857a48ec6094175849e0d3209ac1350526085a09ac02f03060aac01e8293055608344d582f3137e04d418c801d03a20bac0ba94c0830b062c10141358306518c0c182550269038e071843d045d0436086898683070ab4180834c82f7465c8dc4175832a26f20b9c7590d261d54398838a82e30a7c156825528c60c120b4c2c306e505560cf80448283086c10b4137871a13e427d89c880f701ec135822b1e9104d6292830482573714115901a823f08045ea816915d9043e0bd8f6a81ef1c34384811e81bf10840c38218819f3ae41348ebc81634f7423440a5808e16f204bc18b06c901be11f822c80b353740634047808e0bcc165806f00b101d61df83a680b30bcc1658047011601d46c1830f05e60b2c023808b05ea3a6ca31805880e319bc1c3406f80e201bc4a7407b9b1209a46c2407585e60b2c023808b05ea3a6c00d807117b201661488d8480af055402b826b1ba1015e134815480ab093c101404b8226044402d8b76806f209c01b8386808f0b2c06a80b902b60a8402a80470a82438405e846b0c7602c482d85e0808f0b2c17a81c5008e0b2c06a824301a5)))) (q (q (ReplayFast.packedGroup 6 0xacc6c0802b00c203cc00f811b00620c0419283610192057c1a5904880630184003824b237242f4075811e805700a40258025000235d41598d810016362c3858115043a044c04a8355042e001c1178d8506e249542b08d7b09d20a6428f87191c9e04e4379811f166608ec63f40018052012c0898025042e00cc02e802b036200c405e8001045e361427483851b1a0944905403180520094089805d005e0d249b340018052012c0128033000200bc25988da805700a40898115004a000432a800b1ace099473c402980b6002c015802f00ee00a401c80310976026461c84ed275e0d2405b40319c860ba471d40298052016c01884ed09d63d34015802f0016009490584c51e9209cc7198011172900c600c805b003600a40158111005e01f4012835506e2020403c84eb05f900a6015800b004a085c721870b052638fc71e8111005e01f41aa8019003600a41b8808100f238e40d98e24805338fc2748e451c9e1c9c014402b821200bc01580510062196425a805500c613a47b484e11bed018e7a584e11be10156005886504ce015202dc025036d01566f484e11e1900c60158099004a00c2028c099004a37cc7af84e1006306dc61c402b805e12ec260810900fa01dc0128007070e43ac02d923b011e419a005c02f01ea3c740058f1b0062130425d8f1509ba197c07c8e37021237ac01582af104620cc15c86f90df63c7c03891188063009478c8113022a35fc02580310362195473d400b804a3c6401780190d3e014408981151afe0254674801b006206c40058e7a80a33c743838025042e00bc03b80511e2e00e478a84dd052630e2028cf1d0cae1c1c01780f509d61a0471b81091bd6138415c883510d2434a012c02f01ea009402a809900a235fc78d84bf09723c5478b81e109d637ac0848e3680a301540128099005e03d404e80511b1212fc25c8f3b1e92137432f82b9106242b4157802b1be604242758e4080a3014404e8657004a02640178063015203d425f84b901423cdc1d481e109ba3bcc6f882b9021220c485682af056a04cc740834b04fa0b32050c02f00c6009c25c84bf013a009404c80a9055202840848293065502862758657005e03d471d83a909ba38cc15c8831215a0abc15a813304fa38941a582cc813b009404c8055005e03d46c58f5f097e12e479e8f4b03c213ac6fa81091c85026606c831480ab01ac028c115005e00940038051017a044c04a806311b6214c02f82d905aa23eca1f80cf208e0322028c025005e0aa40e091bf11b5009601784c3096e12f4028951700aa00947b484e91e95015679b84e91e7d009607a81070b120092028c02f0986044c08a8095097a02a400380f50272014402a8d8b1b0635f46bf865f0e160ae41c488311af642b415782b50266359c92a82631b01015601784c30226045404a8007027212f404e80550226045404a8007027203d4083802501da1be4337911880a300bc26184bd00a2026404ec3a11e39026626e80559e2a099478240519b1613746c140078316001a019c113028e0452009c0190779001e189802f0026018c028805505260c4c017800701be004c031809d003200b41a9815f00aa006c3b08011043602641dc9115041239f2009c02d002600540038033060e0452019c013000e037c00a8313005e011401684c3097e028404e84d50d7a1d6c019871f029a04242c9810f1871028601680a1000e037c190802f06a6093c0f38019067a0ef42f09437029d02861898007049e079c05d401380aa0a4c01780450146014405580550ef60c4c00c801b005a029c1a980110066036c2cd9165031a084c08a937b002602846ce85031e661c2c61c8c0d153a51fc9cc40ab805e01141a9824f03ce06242f0873f0a55014600880508147006419e904b0146066a028c09d00aa00bc0228353049e079c14980510bc102660f3824f0bc20064016802f06a6057c189806300aa011405380070242091479984c301c902061aa802f008a032c16391fd0635016e9408b950239012e00c801a806f06841174033805e0b2c0898033002a044405a809903d6009c17f81d50bc214ac31e86450c9606f436e81b900c500ce088811300660c1a017c04b0d5e02b402d8081005e1c6401b810902a602bc767403780961abc040802f0e36006405680368103016c056801c80b7076c025c0e9017200bc0ea8087015a02ac00c82cf0096016c2b7838306fa020205cc305015b03a402381ca815703a400c830102b6071202bc283025a3fe2017c18b0032009c1b28140804f02ac02b8109042e12e4054802705960aa403b858f003200bc024806b0316015438680b9067610643ac80ac8173006406b943f01f502ae02b8217055204242618725012238cc01384b904e6048a02bc2170986015c391811110ca03fa02bc057004e00bc3868c3880af009c10b82cb055201f403b858f003200bc024806b0036015c38780ab287e02e407b80df022203ec10b84c30e46219410b84c301ff00440da40fb988e2a74095812e81ef02e410b8019077a009c01780570e1e12fc261804901ea03fa05cc0ab004e00bc02b80190036085c25f82a90702412ca538111265a107400c81990e1e03d407d82671bc6078476440ab804e00bc02b870f042e0b2c00c8011015602340fb832c8157006400d82cb0552163c1df818701ad) (ReplayFast.packedGroup 6 0x4002802d02aa012c00c841f006a08bc38c804d0e36047409a801b233e01440e6809f223a002c01e4051826a006c002816502b20514146800f0e6a0042026c001026a27bc43781c3229a0732025c001006a0554016819f000a04d4023804900a2012c4378851009a003c18e404d8002067c0b781e5009901460008005033e05bc0f28135077e0fe443d404b80020014024819f02de079409a804b004201361fc8952809704d400d802d0027000474d8eb51b0205ac03680128093000474d8135003600b41de823f0332169c75a40358002055474d8135003600b40cf81e5000a19f40858049008e05bc01a80970292458c0fd80f1058a169c43d8eb4809300040168135221e05540028019083e012438c82e7109e0f449574049800200b40aa8019026a443c0cf80052362277c041800d054607b44a44019800204d400c403d99220efa01dc005026a0e5c8a7823e807304d41de823f00ad00de0438005026a0ef41df8193120a24b2019c005026a0e5c984823e8063000474d8135002d00be00080c7026a006c02383bf03a6057c07e8987137a258c10f93f08053000425c808a804b00048b44019877a08fc0a540058032093c002877b0309001600c836b0032093c1a68019005a001453b8005008e04d437c8bfd004a0fb412c4025941204c42f682f903e9001601283e7000a04d401489f51cca20444428d51145500a61f380470b1e01b49bf83ab29d620445b98f6f189100960008019000a04ec0128e9b00020aa409a808b005a42344ec4025808e163c00c8005005a093c09a8a9f13b22a3c036937f0756368c40a8a690b0210848734005800200640168025000a009c0178047055200a474d816702da00c44b18001248e136c4df40318002093c4cf402f82ea0062014c0470b1e0064012802d004e00044d5896328e626fa013c0010ad1001600c8293000204d40458177000a021c0c883bd047e0c22012c001026a253a00cc00101de04d400c8243011a00940c587b708320eec01e852f00b23322012c01906020d3a00cc01900020cd44bd401f9c6e13b478f4019800207a200bc001077a08fc3ac8199011201b40114013800225da008c001008e04d464883bf0562074c7368103130d002e01f883a800f107c85d90bd04420f6c0754001800e00440008f61001613a47a4400b801600440124001805e002c013801f0001002e00880070026002c0898d8d1b12499c90f4011800e002c000802f2302005c6c4400780021a7c0148011000e00bc00bc019004d004608a80370381001e00b8029000e00bc03e803111f6004401984e904e63bcc06782d904ce3c1a019c02f0062004403e800711f6005c1398efb019e0b641338f0e806300a4015c3291e9a13ac722401180521a7c00b8109002213a479f81051bed00a60098029016e04a2014c013237e005c45d8025800e004c08c8001005e009c149813e802f001c009800b005e03d46bf8077002e52248df84bb23f63c5478d80c305ca07840848dea803f1c6c09f8536802f00bc0058d7f004e000400b80198d6e1c5c09f86ec802f005c78f40119be23d240828f36800f007c008800b0002001c08981151afe02540488853003100460088001005e009c26192370526444c09f9470803f00040178217003e01f40088293265204fc29b94712225007e0058001005e044c08a8d7f093a024400cd2c51af9004e1a4802e801700bc1a48029001601ac0898001000e00bc00c9267002603840ef801f0e361a9410b80d501520094093804d1e45007e014806b0226004c070800b24ce00ac014806b0226000400980e103be007c78f82651e1d00ae00c801b000e02142964013805201ac08992670002007c009802b0226001c08a809501e6069c20f8669273a0b8c14786dc805701ac0898007022a0254079841f0002007c0148381001600bc00c871b0e2a425c10b82e30152167401283bf007650fc0644013800201ac0898029000e045404a80f30702499c005802f003200ac054801300621c5411f81bf09d23ca2018c001005219a49dc8029000219a400886dc802701ac0898007022a02540798381002500ae0358113000e045404a80f3005e00649b38ca700360e042c383b5028500a603588db003f01ac08a8001005e007c01482a90342081a014c115005e08bc11b8ce9237e19cc0a8401f803e000433493b4803f0004035811502260254003885305b20b5409c805f001600bc38d8217015212dc012803b003e43740fd82b701910096035809309d2068a005c06b022a044c04a8001000e00bc00c865500160aa405481a103320094039813906fe46fc0e092070e3609740248234804b01ac00081150016068401782a90226025400385490caa00940ab81a70381009600380190332107c43782e3212e0f4409e8194801700bc1a48355042e044c08a805d0caa00bc9b38ca70ec20dba000c001004a002c0148d871eae041c79c80bd022a044c04a8007003209c477a867b02a200ac02e85490332065c20f80ce805700a4012809b0002009400580291b0e3d5c0838f390cf6006400d87dd02850006014800b004a012c000821d005606ac0a18031045e49541388eae80630004025802b0356002c75f81071d6e00bc259827f1d7900ae014811500960094000821d0076044c04a800b000e00646c58d750e16)) (q (ReplayFast.packedGroup 5 0x1400a8329003e034403f8df6802b000410b871b0e32001409a910f27ba04746628183125600044c3824909d20a7400a8e230532380a00ac29b052e3e5a008c0010e36001c0638e6d130e1c6c09a8103019a013a007c24f062100361cb825f0041002e003833502d200ba001c001000604d404580430002000c10b8355026a022c0028719020204748c4868d0d22032c005824f06820e62005c001000a029400c4003800204d40458005010e000c006800b003a01ec9ee91890dd60b42006c0010006021c09a808b26d60ef40374003810e0c04002857d295a000409a80870afa218c866804701160014007800d0006018401b82a7047e1bfc8c5830a801f000486f851901620c12005c07b070a0072003c001000a04d40f2819f005a001c045840100220a1c00786d712ea00540438017016615f400583d5006611f443d86ad0619005e0008005000e04d4045840100220a1c4ba801c80170004180856f0016146200ac043002a058a008c001033e356400840158006010c119811d030243340308301022e075a008c001026a001c04580110086437c1ca80e302fd00460008135000e022c0168005008e021c3c9833322660044866919921be218c2be881f1f1e00ec1de830c8023000400380470f2604d4045801c8017436c2f040098002001420f8135237e00244f7820b103e0bea004d1bf000a107c09a850f229e1a6406e4007833e001c0228048800f00140cf80090016001c02291bf217a47ec140400b800e0024002813500ca11ec03384790232012420f81730a1d001e0008009033e001409a83bd083e001c033847902de02fa003c135077a0efc1fc8005001200b40cf8045083e002c0034009826a00241df83f9000a055401a8017033e00442b58474801700040cf89ef10de065c8a6837f05c20054102828701890026002800b0cea055401a8011007210040008005026a00d400b802d004600f4007819f00360e3c1938008807b00b40f283f9249a49ac0924039801600140aa8675235e2d22011d4110a1d006e0cb914d22c1005e0008e9b026a006c01683bd047e06643ac802301a600e48878016807313ac0864035800a107c02440118016085c000800502aa01241268011001619d40cf81e5026a011c01a850f02e60efc0b783f9195900d6005800304a609d438a92c080230004002800b0cea000c0aa8e9b026a006c016884f009a00441de823f0eb2008c668803902060a1c3ae40118002067c126816f05c5002e00081551d3604d400d802d000a00d40258019023a08bc20f871b0e32013401e919f00160934034939d2786004201ec00127ba00fc23280528017) (q (ReplayFast.packedGroup 4 0x12001c005000604d400383bf052619d40b44007801e00041498003000e04d410b804701520024010815f1cfa087c0368075066a41a40c34009800204d4001829306ae0014005819913de002401586e90dd60722005c001052604d410b800306ae002c8878029002208fc166400b802604d40018293042e02a41ab800b000a00c448e841f0012490ca82800d03821a6c8d7801480270004003813500060a4c10b80a9008e0d5c00580051ac21564018800903820b6c892906b223a004c0608d53004d00560e7926d06b100460008005026a107c92195051cbe2d8c39583dc80170064002801708461c64005801b1096425c09a8003047e0ef400a9267097612dc0738179033a010400840178002006438d800b002a018400184b30d4e00149ee91330306090400b401b801600549b592668033002c00a926706ae000a00ac0010006002c25d84b3096e001c00282170e321c6c17289d7137a019c86a8659217e031a005c0030d4a04d400a8025003200ac38c800a80330004001800f026a0054012800701520aa401884bd008e1a9c352800527ba44744f7815d0a22073c835824122a205a400bc71b070d00560008007026a003c00186a7000a085c38c80150056443c9ee911d023a05440f88735083e006200ac001000e003c10b871b0e32) (ReplayFast.packedGroup 0 0x3000204da001c003144a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31572 : (runProg 6 (evenMask 217) (s31572,get4 s31572 0) p31572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h40 h60 h80 h84 h88 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31572 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3574,Z7717,(R u1 Z18 1)⟩,⟨(R Z720 u80 80),(R (R Z4999 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5739,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6952,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z185,Z3868,Z185,Z185⟩,⟨(R u20 Z1009 20),(R Z5159 u102 102),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1813 u103 103),(R (R Z6042 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z365,(R (R Z4543 u60 60) u124 124),Z365,Z365⟩,⟨(R u20 Z1213 20),Z5426,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u40 (R u39 Z2037 39) 40),Z6406,(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,⟨(R u40 Z2846 40),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z546,(R Z4804 u102 102),Z546,Z546⟩,⟨Z1395,(R Z5580 u127 127),Z1395,Z1395⟩,⟨Z2235,(R (R Z6782 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3274,(R Z7505 u88 88),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,Z7781,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5044 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R Z5782 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2467,Z7022,Z2467,Z2467⟩⟩,⟨⟨Z247,(R Z4087 u102 102),Z247,Z247⟩,⟨Z1117,Z5208,Z1117,Z1117⟩,⟨(R u40 Z1830 40),Z6126,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u20 Z2647 20),Z7241,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u65 Z447 65),Z4659,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R Z6486 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R Z7431 u16 16) u80 80) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z565,Z4844,Z565,Z565⟩,⟨Z1419,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1419,Z1419⟩,⟨Z2260,Z6809,Z2260,Z2260⟩,⟨Z3339,(R Z7576 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z932 u84 84),(R Z5093 u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5843,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z294,(R Z4220 u102 102),Z294,Z294⟩,⟨Z1146,Z5247,Z1146,Z1146⟩,⟨Z1860,(R (R Z6234 u16 16) u80 80),Z1860,Z1860⟩,⟨(R Z2731 u125 125),(R (R Z7303 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z489,(R (R (R Z4728 u60 60) u124 124) u127 127),Z489,Z489⟩,⟨Z1336,(R (R Z5518 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2164,Z6582,Z2164,Z2164⟩,⟨Z2982,(R (R Z7450 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z594,Z4889,Z594,Z594⟩,⟨(R u29 Z1468 29),Z5667,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2294 u124 124),Z6841,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3452,(R Z7640 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z993 20),(R Z5126 u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1736,Z5954,Z1736,Z1736⟩,⟨(R u49 Z2529 49),(R Z7113 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z332,(R Z4386 u102 102),Z332,Z332⟩,⟨(R Z1195 u88 88),(R Z5280 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z1940 40),(R (R Z6326 u16 16) u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u39 Z2795 39),Z7364,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z509,Z4763,Z509,Z509⟩,⟨Z1362,(R (R Z5548 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2198,Z6737,Z2198,Z2198⟩,⟨(R u126 Z3195 126),(R (R Z7475 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4934 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5702 u60 60) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6906,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3528,(R Z7677 u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,Z7735,(R u65 Z22 65)⟩,⟨(R Z745 u16 16),(R (R Z5009 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),(R Z6972 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3882,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1076 93),(R (R Z5164 u102 102) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,Z6058,Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z380,(R Z4556 u102 102),Z380,Z380⟩,⟨Z1217,Z5438,Z1217,Z1217⟩,⟨(R u40 Z2041 40),Z6426,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u40 Z2854 40),(R (R Z7416 u16 16) u80 80),(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨Z551,Z4815,Z551,Z551⟩,⟨Z1406,Z5593,Z1406,Z1406⟩,⟨Z2239,(R (R Z6787 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u126 Z3306 126),Z7516,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,Z7792,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5051 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1624,(R Z5796 u102 102),Z1624,Z1624⟩,⟨(R Z2484 u80 80),Z7042,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z263,(R (R Z4110 u60 60) u124 124),Z263,Z263⟩,⟨Z1121,Z5217,Z1121,Z1121⟩,⟨Z1834,Z6146,Z1834,Z1834⟩,⟨(R Z2675 u124 124),Z7259,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z460,(R (R Z4683 u60 60) u124 124),Z460,Z460⟩,⟨Z1304,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z6506,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2907 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z573,Z4854,Z573,Z573⟩,⟨(R u20 Z1427 20),(R (R Z5640 u60 60) u124 124),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2272,(R Z6819 u88 88),Z2272,Z2272⟩,⟨Z3359,Z7587,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3725,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z941 20),Z5104,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z7081 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4314,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1155,(R (R Z5255 u60 60) u124 124),Z1155,Z1155⟩,⟨(R Z1867 u104 104),Z6250,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2753,Z7322,Z2753,Z2753⟩⟩,⟨⟨Z496,Z4738,Z496,Z496⟩,⟨Z1344,Z5526,Z1344,Z1344⟩,⟨Z2177,Z6594,Z2177,Z2177⟩,⟨(R Z2996 u124 124),(R (R Z7455 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z601,(R (R Z4898 u60 60) u124 124),Z601,Z601⟩,⟨(R u29 Z1477 29),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z6850,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3458,(R Z7646 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨(R u20 Z997 20),(R (R Z5135 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1760 u102 102),Z5974,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2549 113),Z7124,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z347,(R (R Z4410 u60 60) u124 124),Z347,Z347⟩,⟨(R Z1199 u88 88),Z5293,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 (R u39 Z1983 39) 40),Z6350,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨Z2817,Z7393,Z2817,Z2817⟩⟩,⟨⟨Z518,Z4770,Z518,Z518⟩,⟨Z1374,(R Z5554 u102 102),Z1374,Z1374⟩,⟨Z2210,(R Z6752 u88 88),Z2210,Z2210⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7479 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4960,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3536,(R Z7684 u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z7748,(R u65 Z26 65)⟩,⟨Z750,(R Z5022 u102 102),Z750,Z750⟩,⟨(R u29 Z1566 29),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),(R Z6977 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1091,Z5179,Z1091,Z1091⟩,⟨Z1822,Z6082,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z7204,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4594 u102 102),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1221,Z5443,Z1221,Z1221⟩,⟨(R u40 Z2045 40),(R Z6450 u88 88),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u40 Z2859 40),(R (R Z7421 u16 16) u80 80),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z557,(R Z4825 u127 127),Z557,Z557⟩,⟨Z1410,Z5603,Z1410,Z1410⟩,⟨Z2243,(R (R Z6792 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3319,Z7534,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,Z7836,(R u1 Z45 1)⟩,⟨(R u20 Z894 20),(R Z5064 u102 102),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1630 u16 16),(R (R (R Z5804 u60 60) u102 102) u124 124),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2490 49),Z7067,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z273,Z4151,Z273,Z273⟩,⟨Z1138,(R Z5226 u102 102),Z1138,Z1138⟩,⟨Z1838,(R (R Z6174 u16 16) u80 80),Z1838,Z1838⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7294 u16 16) u80 80),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z472,(R (R Z4699 u60 60) u124 124),Z472,Z472⟩,⟨Z1321,(R Z5493 u127 127),Z1321,Z1321⟩,⟨Z2150,Z6534,Z2150,Z2150⟩,⟨(R u113 Z2934 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z580,Z4863,Z580,Z580⟩,⟨Z1445,(R Z5649 u127 127),Z1445,Z1445⟩,⟨Z2279,(R Z6828 u88 88),Z2279,Z2279⟩,⟨Z3418,Z7622,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z983 u84 84),Z5111,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5859 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z7094,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4336 u102 102),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1170,Z5264,Z1170,Z1170⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6294 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2764,(R Z7339 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z500,(R Z4750 u127 127),Z500,Z500⟩,⟨Z1353,(R Z5533 u102 102),Z1353,Z1353⟩,⟨Z2184,Z6690,Z2184,Z2184⟩,⟨Z3041,(R (R Z7459 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z611,Z4910,Z611,Z611⟩,⟨(R u93 Z1486 93),(R Z5692 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6873,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3464,(R Z7658 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3830,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1001 20),Z5142,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4466 u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1204,(R Z5302 u127 127),Z1204,Z1204⟩,⟨(R u39 Z1996 39),Z6366,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2836 u103 103),(R (R Z7401 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z533,Z4774,Z533,Z533⟩,⟨Z1382,Z5567,Z1382,Z1382⟩,⟨Z2218,Z6757,Z2218,Z2218⟩,⟨Z3216,(R (R Z7486 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨(R Z692 u16 16),(R Z4970 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5721 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3547,Z7692,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,Z7757,(R u65 Z30 65)⟩,⟨(R Z773 u80 80),(R (R (R Z5026 u60 60) u102 102) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),Z5768,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6995,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4034,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,(R (R Z5184 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1826,(R (R Z6110 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u113 Z2615 113),(R Z7234 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4605 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1260 29),(R Z5453 u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 Z2050 40),(R Z6470 u88 88),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2871,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z561,Z4833,Z561,Z561⟩,⟨Z1414,(R (R Z5614 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2249,Z6800,Z2249,Z2249⟩,⟨Z3327,Z7562,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,(R (R Z5070 u60 60) u124 124),Z927,Z927⟩,⟨Z1645,(R (R (R Z5811 u60 60) u102 102) u124 124),Z1645,Z1645⟩,⟨(R u113 Z2506 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z284,(R (R Z4179 u60 60) u124 124),Z284,Z284⟩,⟨(R Z1142 u88 88),(R Z5234 u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1853,Z6190,Z1853,Z1853⟩,⟨(R u113 Z2713 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,(R (R Z4712 u60 60) u124 124),Z478,Z478⟩,⟨Z1329,(R (R Z5500 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2156,Z6554,Z2156,Z2156⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7446 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4871 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1462 u124 124),Z5657,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2289 u124 124),Z6833,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3433,(R Z7634 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z988,Z5120,Z988,Z988⟩,⟨Z1723,(R (R (R Z5867 u60 60) u124 124) u127 127),Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R Z7108 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4359 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1191,Z5272,Z1191,Z1191⟩,⟨(R u40 Z1928 40),(R (R Z6306 u16 16) u80 80),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z2775 126),Z7346,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z504,Z4755,Z504,Z504⟩,⟨Z1357,Z5538,Z1357,Z1357⟩,⟨Z2188,(R (R Z6733 u16 16) u80 80),Z2188,Z2188⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7470 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z615,(R (R Z4918 u60 60) u124 124),Z615,Z615⟩,⟨(R u93 Z1491 93),(R Z5697 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z6890,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3491,(R Z7672 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z176,Z3852,Z176,Z176⟩,⟨(R u20 Z1005 20),(R Z5147 u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1800,Z6014,Z1800,Z1800⟩,⟨(R u113 Z2557 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z356,(R (R Z4504 u60 60) u124 124),Z356,Z356⟩,⟨(R u20 Z1208 20),(R (R Z5307 u60 60) u124 124),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u40 (R u39 Z2033 39) 40),Z6386,(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,⟨Z2840,(R (R Z7406 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z542,(R Z4783 u127 127),Z542,Z542⟩,⟨Z1390,(R (R Z5574 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2222,Z6772,Z2222,Z2222⟩,⟨Z3237,Z7497,Z3237,Z3237⟩⟩,⟨⟨Z696,(R (R Z4988 u60 60) u124 124),Z696,Z696⟩,⟨(R u93 Z1532 93),Z5733,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3566,Z7701,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z7719,(R u65 Z19 65)⟩,⟨(R Z721 u80 80),(R Z5003 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,(R (R Z5740 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2385 45),Z6955,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3875,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1042,(R Z5160 u102 102),Z1042,Z1042⟩,⟨(R Z1814 u103 103),Z6046,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4544 u60 60) u124 124),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u20 Z1214 20),(R (R Z5428 u60 60) u124 124),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u40 (R u39 Z2038 39) 40),Z6410,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,⟨(R u40 Z2848 40),(R (R Z7412 u16 16) u80 80),(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨Z547,Z4806,Z547,Z547⟩,⟨Z1396,(R (R Z5581 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2236,(R (R Z6783 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3284,(R Z7506 u88 88),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,Z7784,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5046 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2473,Z7027,Z2473,Z2473⟩⟩,⟨⟨Z255,(R Z4088 u102 102),Z255,Z255⟩,⟨Z1118,Z5210,Z1118,Z1118⟩,⟨(R u40 Z1831 40),Z6130,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2649 u60 60),Z7242,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4663 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1287 93),(R Z5464 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),(R Z6490 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z567,(R (R Z4846 u60 60) u124 124),Z567,Z567⟩,⟨(R u20 Z1421 20),(R (R Z5624 u102 102) u127 127),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2266 u60 60),Z6812,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3351,(R Z7577 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z933 u84 84),Z5095,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5844 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4238,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1147 u88 88),(R Z5249 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1864,Z6238,Z1864,Z1864⟩,⟨Z2734,(R (R Z7305 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z491,Z4733,Z491,Z491⟩,⟨Z1341,Z5521,Z1341,Z1341⟩,⟨Z2166,Z6586,Z2166,Z2166⟩,⟨(R u126 Z2989 126),(R (R Z7451 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z595,(R (R Z4891 u60 60) u124 124),Z595,Z595⟩,⟨(R u29 Z1470 29),(R (R Z5669 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),Z6842,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3454,(R Z7641 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z994 20),Z5127,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1737,Z5962,Z1737,Z1737⟩,⟨(R u49 Z2530 49),(R Z7116 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z334,(R Z4388 u102 102),Z334,Z334⟩,⟨(R Z1196 u88 88),(R Z5281 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1943,(R (R Z6330 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2796,Z7368,Z2796,Z2796⟩⟩,⟨⟨Z510,(R (R Z4765 u60 60) u124 124),Z510,Z510⟩,⟨Z1368,(R Z5550 u127 127),Z1368,Z1368⟩,⟨Z2199,Z6747,Z2199,Z2199⟩,⟨(R u126 Z3198 126),(R (R Z7476 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4952,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6919,Z2329,Z2329⟩,⟨Z3530,(R Z7678 u88 88),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,Z7738,(R u65 Z23 65)⟩,⟨(R Z746 u16 16),(R Z5011 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5746 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),(R Z6973 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3883,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1077 93),Z5173,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1819 40),Z6062,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2602 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4579 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u20 Z1218 20),Z5439,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u40 Z2042 40),Z6430,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u40 Z2856 40),(R (R Z7417 u16 16) u80 80),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z554,(R Z4817 u102 102),Z554,Z554⟩,⟨Z1407,(R (R Z5595 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2240,(R (R Z6788 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3310,Z7522,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,Z7822,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5055 u60 60) u124 124) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1627 u16 16),(R Z5797 u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7056 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z264,(R (R Z4111 u60 60) u124 124),Z264,Z264⟩,⟨Z1127,(R (R Z5219 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u40 Z1835 40),Z6150,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7277,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z465,(R (R Z4684 u60 60) u124 124),Z465,Z465⟩,⟨Z1307,(R (R Z5480 u102 102) u127 127),Z1307,Z1307⟩,⟨Z2133,Z6510,Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z574,(R (R Z4856 u60 60) u124 124),Z574,Z574⟩,⟨(R u20 Z1430 20),(R (R Z5644 u60 60) u124 124),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2273,(R Z6820 u88 88),Z2273,Z2273⟩,⟨Z3373,Z7596,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3732,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z962,(R Z5106 u102 102),Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5853,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z7082,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4318,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1158,(R Z5257 u127 127),Z1158,Z1158⟩,⟨Z1868,Z6258,Z1868,Z1868⟩,⟨(R Z2756 u62 62),(R Z7332 u88 88),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z497,Z4740,Z497,Z497⟩,⟨Z1347,Z5527,Z1347,Z1347⟩,⟨Z2178,Z6630,Z2178,Z2178⟩,⟨Z2999,(R (R Z7456 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z605,(R (R (R Z4902 u60 60) u124 124) u127 127),Z605,Z605⟩,⟨(R u29 Z1483 29),Z5687,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z6855,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3460,(R Z7651 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨(R u20 Z998 20),(R Z5137 u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1761 u102 102),Z5978,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2550 113),Z7154,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4418 u127 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1200,(R (R Z5295 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u40 (R u39 Z1984 39) 40),(R Z6354 u88 88),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨Z2820,(R (R Z7398 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z519,Z4771,Z519,Z519⟩,⟨Z1376,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1376,Z1376⟩,⟨Z2211,Z6753,Z2211,Z2211⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7481 u16 16) u80 80),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4961,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5718 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3540,(R Z7687 u88 88),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,Z7753,(R u65 Z27 65)⟩,⟨Z767,(R Z5023 u102 102),Z767,Z767⟩,⟨(R u29 Z1567 29),(R Z5754 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R Z6978 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3990,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1095,(R (R Z5180 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u40 Z1823 40),Z6086,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2612 113),(R Z7227 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4595 u102 102),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1225,Z5447,Z1225,Z1225⟩,⟨(R u40 Z2047 40),(R Z6454 u88 88),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u40 Z2860 40),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨Z558,Z4826,Z558,Z558⟩,⟨Z1411,(R (R Z5605 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2244,Z6793,Z2244,Z2244⟩,⟨Z3320,Z7547,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z900,Z5066,Z900,Z900⟩,⟨(R Z1631 u16 16),(R (R Z5806 u102 102) u127 127),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2492 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z275,(R Z4155 u102 102),Z275,Z275⟩,⟨Z1139,Z5230,Z1139,Z1139⟩,⟨Z1847,(R (R Z6175 u16 16) u80 80),Z1847,Z1847⟩,⟨Z2681,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z474,(R (R Z4700 u60 60) u124 124),Z474,Z474⟩,⟨Z1323,Z5495,Z1323,Z1323⟩,⟨Z2151,Z6542,Z2151,Z2151⟩,⟨(R u113 Z2939 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z581,Z4864,Z581,Z581⟩,⟨Z1451,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1451,Z1451⟩,⟨Z2281,Z6829,Z2281,Z2281⟩,⟨Z3422,Z7628,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z984 u84 84),(R (R Z5112 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7095 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4350,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1172,(R (R Z5265 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u109 Z1917 109),(R (R Z6298 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u126 Z2769 126),(R Z7341 u88 88),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z501,Z4751,Z501,Z501⟩,⟨Z1354,Z5535,Z1354,Z1354⟩,⟨Z2185,(R (R Z6716 u16 16) u80 80),Z2185,Z2185⟩,⟨Z3045,(R (R Z7460 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R Z612 u80 80),(R Z4912 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),Z5693,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z6880,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3465,(R Z7659 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z163,Z3843,Z163,Z163⟩,⟨(R u20 Z1002 20),Z5143,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u39 Z1770 39),Z5994,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2554 113),Z7177,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4498,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1205,Z5303,Z1205,Z1205⟩,⟨(R u39 Z2003 39),Z6374,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7402 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z536,(R Z4775 u102 102),Z536,Z536⟩,⟨Z1383,(R (R Z5569 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2219,Z6758,Z2219,Z2219⟩,⟨Z3232,(R Z7489 u88 88),Z3232,Z3232⟩⟩,⟨⟨(R Z693 u16 16),Z4974,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6940 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3553,Z7693,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3619,Z7758,(R u65 Z31 65)⟩,⟨(R Z774 u80 80),(R (R Z5028 u102 102) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z6999,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4038 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,(R Z5186 u127 127),Z1111,Z1111⟩,⟨Z1827,Z6114,Z1827,Z1827⟩,⟨(R u113 Z2616 113),(R Z7237 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1261 29),(R Z5455 u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u40 Z2056 40),(R Z6474 u88 88),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2877,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z562,(R (R Z4835 u60 60) u124 124),Z562,Z562⟩,⟨(R u20 Z1415 20),(R Z5616 u127 127),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2251,Z6805,Z2251,Z2251⟩,⟨Z3333,(R Z7567 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z928,(R Z5072 u127 127),Z928,Z928⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R (R Z5815 u60 60) u102 102) u124 124) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z285,(R (R Z4180 u60 60) u124 124),Z285,Z285⟩,⟨(R Z1143 u88 88),(R Z5238 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1854,Z6198,Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z483,(R Z4718 u127 127),Z483,Z483⟩,⟨Z1330,(R (R Z5503 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2157,Z6561,Z2157,Z2157⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7447 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4872 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5658,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2291 u124 124),Z6837,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3434,(R Z7637 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z990 20),Z5121,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1733,(R (R (R Z5870 u60 60) u124 124) u127 127),Z1733,Z1733⟩,⟨(R u49 Z2525 49),(R Z7109 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z328,(R (R Z4360 u60 60) u124 124),Z328,Z328⟩,⟨Z1192,(R (R Z5274 u60 60) u124 124),Z1192,Z1192⟩,⟨Z1930,(R (R Z6310 u16 16) u80 80),Z1930,Z1930⟩,⟨(R u126 Z2778 126),Z7351,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z506,Z4757,Z506,Z506⟩,⟨Z1358,(R (R Z5539 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2189,Z6734,Z2189,Z2189⟩,⟨(R Z3049 u124 124),(R (R Z7472 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4922,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1493 93),Z5698,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z6892,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3495,(R Z7673 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z178,Z3854,Z178,Z178⟩,⟨(R u20 Z1006 20),(R Z5148 u102 102),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1801,Z6022,Z1801,Z1801⟩,⟨(R u113 Z2558 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4510 u127 127),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1209,(R Z5309 u127 127),Z1209,Z1209⟩,⟨(R u40 (R u39 Z2034 39) 40),Z6394,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,⟨(R u40 Z2843 40),(R (R Z7407 u16 16) u80 80),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z543,Z4799,Z543,Z543⟩,⟨Z1391,(R Z5576 u127 127),Z1391,Z1391⟩,⟨Z2223,(R (R Z6779 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3264,Z7500,Z3264,Z3264⟩⟩,⟨⟨Z714,(R Z4993 u102 102),Z714,Z714⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5734,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6945 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3568,Z7703,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7722,(R u65 Z20 65)⟩,⟨Z722,Z5005,Z722,Z722⟩,⟨(R u29 Z1554 29),(R Z5742 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),(R Z6959 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z189,Z3880,Z189,Z189⟩,⟨(R u29 Z1044 29),(R Z5161 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,Z6050,Z1815,Z1815⟩,⟨(R u49 Z2589 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u40 Z369 40),(R Z4550 u127 127),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1215,(R Z5430 u127 127),Z1215,Z1215⟩,⟨(R u40 (R u39 Z2039 39) 40),Z6414,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,⟨(R u40 Z2850 40),(R (R Z7413 u16 16) u80 80),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z548,Z4808,Z548,Z548⟩,⟨Z1400,(R Z5583 u127 127),Z1400,Z1400⟩,⟨Z2237,(R (R Z6784 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u126 Z3304 126),(R Z7508 u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7785,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5047,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1604 u127 127),(R Z5785 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2482 u104 104),(R (R Z7038 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z261,Z4094,Z261,Z261⟩,⟨Z1119,Z5211,Z1119,Z1119⟩,⟨Z1832,Z6134,Z1832,Z1832⟩,⟨Z2660,Z7248,Z2660,Z2660⟩⟩,⟨⟨Z455,(R (R Z4664 u60 60) u124 124),Z455,Z455⟩,⟨(R u93 Z1292 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z6494,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7433 u16 16) u80 80) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z568,(R Z4848 u127 127),Z568,Z568⟩,⟨(R u20 Z1424 20),Z5633,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2269,Z6817,Z2269,Z2269⟩,⟨Z3352,Z7579,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,(R (R Z5099 u60 60) u124 124),Z934,Z934⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5846 u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4242 u60 60) u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1148,Z5253,Z1148,Z1148⟩,⟨(R Z1865 u104 104),Z6242,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2744,(R (R Z7306 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z492,Z4734,Z492,Z492⟩,⟨Z1342,(R Z5523 u102 102),Z1342,Z1342⟩,⟨Z2175,Z6587,Z2175,Z2175⟩,⟨(R u126 Z2990 126),(R (R Z7452 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z599,(R (R Z4895 u60 60) u124 124),Z599,Z599⟩,⟨(R u29 Z1473 29),(R Z5674 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),Z6847,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3455,(R Z7642 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z995 20),Z5131,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1753,Z5966,Z1753,Z1753⟩,⟨(R u49 Z2531 49),(R Z7117 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z340,Z4406,Z340,Z340⟩,⟨(R Z1197 u88 88),(R (R (R Z5282 u60 60) u102 102) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 (R u39 Z1978 39) 40),(R (R Z6334 u16 16) u80 80),(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,⟨(R u39 Z2797 39),Z7381,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z511,(R Z4767 u127 127),Z511,Z511⟩,⟨Z1369,(R Z5552 u102 102),Z1369,Z1369⟩,⟨Z2204,Z6748,Z2204,Z2204⟩,⟨(R u126 Z3199 126),(R (R Z7477 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4955,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5708 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R Z6920 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3531,(R Z7681 u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,Z7739,(R u65 Z24 65)⟩,⟨(R Z747 u16 16),Z5016,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5747 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6975 u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3884,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1082 93),Z5174,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1820,Z6066,Z1820,Z1820⟩,⟨(R u113 Z2603 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4580 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u20 Z1219 20),(R (R Z5440 u60 60) u124 124),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u40 Z2043 40),Z6434,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u40 Z2857 40),(R (R Z7418 u16 16) u80 80),(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨Z555,Z4821,Z555,Z555⟩,⟨Z1408,(R Z5599 u102 102),Z1408,Z1408⟩,⟨Z2241,(R (R Z6789 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R Z3315 u124 124) u127 127),Z7525,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,Z7832,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5058,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1628,(R (R (R Z5799 u60 60) u102 102) u124 124),Z1628,Z1628⟩,⟨(R (R Z2486 u80 80) u104 104),Z7057,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z267,Z4134,Z267,Z267⟩,⟨Z1128,(R Z5221 u127 127),Z1128,Z1128⟩,⟨(R u40 Z1836 40),Z6154,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7282,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z466,(R Z4692 u127 127),Z466,Z466⟩,⟨Z1309,Z5488,Z1309,Z1309⟩,⟨Z2136,Z6518,Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z575,(R Z4858 u127 127),Z575,Z575⟩,⟨Z1440,(R Z5646 u127 127),Z1440,Z1440⟩,⟨Z2275,(R Z6823 u88 88),Z2275,Z2275⟩,⟨Z3375,Z7598,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,Z5109,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5854 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),(R Z7083 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,Z4326,Z300,Z300⟩,⟨Z1167,(R Z5259 u102 102),Z1167,Z1167⟩,⟨(R Z1869 u104 104),Z6270,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2757,(R Z7333 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z498,Z4744,Z498,Z498⟩,⟨Z1348,(R (R Z5529 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2182,Z6654,Z2182,Z2182⟩,⟨Z3018,(R (R Z7457 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z606,Z4904,Z606,Z606⟩,⟨(R u93 Z1484 93),Z5688,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6863,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3462,(R Z7653 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3816,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z999 20),(R Z5139 u102 102),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1762,(R Z5982 u88 88),Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z7168,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4458 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u20 Z1202 20),Z5299,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u40 (R u39 Z1987 39) 40),Z6358,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R (R Z7399 u16 16) u80 80) u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z522,Z4772,Z522,Z522⟩,⟨Z1380,(R (R Z5558 u102 102) u127 127),Z1380,Z1380⟩,⟨Z2212,Z6754,Z2212,Z2212⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7484 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨Z671,(R (R Z4963 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1508 29),(R Z5719 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3542,Z7688,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,Z7754,(R u65 Z28 65)⟩,⟨(R Z771 u80 80),(R Z5024 u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1568 29),(R Z5757 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2412 109),Z6982,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z221 65),Z4006,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,(R Z5182 u127 127),Z1096,Z1096⟩,⟨(R u40 Z1824 40),Z6102,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2613 113),(R Z7228 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4596 u102 102),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1254,Z5449,Z1254,Z1254⟩,⟨(R u40 Z2048 40),(R Z6458 u88 88),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2867,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z559,Z4827,Z559,Z559⟩,⟨Z1412,(R Z5608 u102 102),Z1412,Z1412⟩,⟨Z2246,Z6795,Z2246,Z2246⟩,⟨Z3323,Z7556,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3694,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,Z5068,Z908,Z908⟩,⟨(R Z1632 u16 16),(R (R (R Z5808 u60 60) u102 102) u124 124),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2494 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z276,Z4163,Z276,Z276⟩,⟨Z1140,Z5231,Z1140,Z1140⟩,⟨Z1848,Z6182,Z1848,Z1848⟩,⟨(R u49 Z2682 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z475,(R (R Z4710 u60 60) u124 124),Z475,Z475⟩,⟨Z1327,(R (R Z5496 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2152,Z6546,Z2152,Z2152⟩,⟨(R Z2942 u125 125),(R (R Z7443 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z585,(R (R Z4865 u60 60) u124 124),Z585,Z585⟩,⟨(R Z1460 u84 84),(R Z5654 u102 102),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2283,Z6830,Z2283,Z2283⟩,⟨Z3427,Z7629,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z985 u84 84),Z5115,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5863 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z7106,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z314,Z4352,Z314,Z314⟩,⟨Z1186,(R Z5267 u127 127),Z1186,Z1186⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R (R Z6302 u16 16) u80 80) u88 88),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u126 Z2771 126),(R Z7342 u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z502,Z4753,Z502,Z502⟩,⟨Z1355,Z5536,Z1355,Z1355⟩,⟨Z2186,(R Z6719 u88 88),Z2186,Z2186⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7468 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4915,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),Z5694,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6885,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3467,(R Z7668 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z172,Z3847,Z172,Z172⟩,⟨(R u20 Z1003 20),Z5144,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1789,Z6002,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z7181,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,(R (R Z4502 u60 60) u124 124),Z353,Z353⟩,⟨(R u20 Z1206 20),(R (R Z5304 u60 60) u124 124),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u40 (R u39 Z2031 39) 40),Z6378,(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7404 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z539,Z4779,Z539,Z539⟩,⟨Z1388,(R Z5571 u127 127),Z1388,Z1388⟩,⟨Z2220,(R (R Z6764 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3234,Z7490,Z3234,Z3234⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4976 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5724 u102 102) u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2359 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3563,Z7696,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,Z7776,(R u65 Z32 65)⟩,⟨Z776,Z5036,Z776,Z776⟩,⟨(R u93 Z1582 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u40 Z2452 40),Z7004,(R u40 Z2452 40),(R u40 Z2452 40)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4040 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R (R Z5187 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1828,Z6118,Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z7238,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1278,Z5457,Z1278,Z1278⟩,⟨(R u45 Z2084 45),(R Z6478 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2888 u88 88),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z563,(R Z4837 u127 127),Z563,Z563⟩,⟨Z1416,(R Z5620 u102 102),Z1416,Z1416⟩,⟨Z2253,(R Z6806 u88 88),Z2253,Z2253⟩,⟨Z3335,(R Z7572 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z930 u84 84),Z5088,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1654 u88 88),(R (R Z5840 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2508 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z287,Z4207,Z287,Z287⟩,⟨(R Z1144 u88 88),Z5242,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1858,Z6210,Z1858,Z1858⟩,⟨(R u113 Z2719 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z486,(R (R (R Z4726 u60 60) u124 124) u127 127),Z486,Z486⟩,⟨Z1333,(R (R (R Z5507 u60 60) u124 124) u127 127),Z1333,Z1333⟩,⟨Z2158,Z6574,Z2158,Z2158⟩,⟨(R u126 Z2978 126),(R (R Z7448 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4873 u60 60) u102 102) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5660 u60 60) u124 124),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2292 u124 124),Z6838,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3437,(R Z7638 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z991 20),Z5122,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1734,Z5919,Z1734,Z1734⟩,⟨(R u49 Z2527 49),(R Z7111 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z329,(R Z4366 u127 127),Z329,Z329⟩,⟨Z1193,(R Z5278 u102 102),Z1193,Z1193⟩,⟨(R u40 Z1936 40),(R (R Z6314 u16 16) u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2783 u102 102),Z7353,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z507,(R Z4759 u102 102),Z507,Z507⟩,⟨Z1359,(R Z5541 u127 127),Z1359,Z1359⟩,⟨Z2192,Z6735,Z2192,Z2192⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7473 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4928 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5699 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6894,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3506,(R Z7674 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z180,Z3861,Z180,Z180⟩,⟨(R u20 Z1007 20),(R (R Z5154 u60 60) u124 124),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1811,Z6026,Z1811,Z1811⟩,⟨Z2575,(R (R Z7191 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u40 Z360 40),(R Z4518 u102 102),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1210,(R (R (R Z5311 u60 60) u124 124) u127 127),Z1210,Z1210⟩,⟨(R u40 (R u39 Z2035 39) 40),Z6398,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨Z2844,(R (R Z7409 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z544,Z4801,Z544,Z544⟩,⟨Z1393,Z5577,Z1393,Z1393⟩,⟨Z2224,(R (R Z6780 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3272,(R Z7501 u88 88),Z3272,Z3272⟩⟩,⟨⟨(R Z718 u80 80),Z4996,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,(R Z6947 u88 88),Z2382,Z2382⟩,⟨Z3569,Z7704,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7734,(R u65 Z21 65)⟩,⟨Z724,Z5007,Z724,Z724⟩,⟨(R u29 Z1555 29),Z5743,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6971 u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3881,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1070 93),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),(R Z6054 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u40 Z372 40),(R Z4553 u102 102),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1216,Z5432,Z1216,Z1216⟩,⟨(R u40 (R u39 Z2040 39) 40),Z6422,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,⟨(R u40 Z2852 40),(R (R Z7414 u16 16) u80 80),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z550,(R (R Z4810 u60 60) u124 124),Z550,Z550⟩,⟨Z1402,(R (R (R Z5585 u60 60) u124 124) u127 127),Z1402,Z1402⟩,⟨Z2238,(R (R Z6786 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u126 Z3305 126),(R Z7511 u88 88),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7786,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5048 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R (R (R Z5787 u60 60) u124 124) u127 127),Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7041 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z262,Z4096,Z262,Z262⟩,⟨Z1120,(R Z5213 u102 102),Z1120,Z1120⟩,⟨Z1833,Z6142,Z1833,Z1833⟩,⟨Z2666,Z7251,Z2666,Z2666⟩⟩,⟨⟨Z459,(R (R Z4681 u60 60) u124 124),Z459,Z459⟩,⟨(R u93 Z1293 93),(R Z5476 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z6498,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z569,Z4849,Z569,Z569⟩,⟨Z1425,(R (R Z5635 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2270,(R Z6818 u88 88),Z2270,Z2270⟩,⟨Z3353,Z7582,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,Z5103,Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5847 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4243 u60 60) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1154,Z5254,Z1154,Z1154⟩,⟨(R Z1866 u104 104),(R Z6246 u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2750,(R Z7320 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z495,Z4736,Z495,Z495⟩,⟨Z1343,Z5525,Z1343,Z1343⟩,⟨Z2176,Z6590,Z2176,Z2176⟩,⟨(R u126 Z2991 126),(R (R Z7454 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z600,(R Z4897 u127 127),Z600,Z600⟩,⟨(R u29 Z1474 29),(R Z5675 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2304 45),Z6849,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3456,(R Z7643 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z996 20),Z5133,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1759 u102 102),(R (R Z5970 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2532 49),Z7119,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z343,(R (R Z4409 u60 60) u124 124),Z343,Z343⟩,⟨(R Z1198 u88 88),(R (R Z5284 u102 102) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 (R u39 Z1980 39) 40),(R (R Z6342 u16 16) u80 80),(R u40 (R u39 Z1980 39) 40),(R u40 (R u39 Z1980 39) 40)⟩,⟨(R u39 Z2807 39),Z7387,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z512,Z4769,Z512,Z512⟩,⟨Z1370,(R Z5553 u102 102),Z1370,Z1370⟩,⟨Z2209,(R (R Z6749 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7478 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4957 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),Z5712,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3534,(R Z7683 u88 88),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7740,(R u65 Z25 65)⟩,⟨(R Z748 u16 16),(R (R Z5018 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5749 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6976 u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z6078,Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4593 u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u20 Z1220 20),(R Z5442 u127 127),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u40 Z2044 40),Z6446,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2858,(R (R Z7419 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z556,(R (R Z4823 u60 60) u124 124),Z556,Z556⟩,⟨Z1409,Z5601,Z1409,Z1409⟩,⟨Z2242,(R (R Z6791 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3317,Z7533,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z7833,(R u1 Z44 1)⟩,⟨Z883,Z5062,Z883,Z883⟩,⟨(R Z1629 u16 16),(R Z5803 u102 102),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7066,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z270,Z4146,Z270,Z270⟩,⟨Z1131,Z5223,Z1131,Z1131⟩,⟨(R u40 Z1837 40),Z6162,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z7293 u16 16) u80 80),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z471,(R (R Z4698 u60 60) u124 124),Z471,Z471⟩,⟨Z1310,(R (R Z5491 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2145,Z6530,Z2145,Z2145⟩,⟨(R u113 Z2928 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z579,(R Z4859 u102 102),Z579,Z579⟩,⟨Z1442,(R (R Z5647 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2277,(R Z6825 u88 88),Z2277,Z2277⟩,⟨Z3417,Z7603,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z980,Z5110,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5857 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z7091,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z308,(R Z4334 u102 102),Z308,Z308⟩,⟨Z1169,Z5263,Z1169,Z1169⟩,⟨(R Z1870 u104 104),Z6278,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u126 Z2762 126),(R Z7336 u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z499,(R (R Z4748 u60 60) u124 124),Z499,Z499⟩,⟨Z1349,(R Z5531 u127 127),Z1349,Z1349⟩,⟨Z2183,Z6662,Z2183,Z2183⟩,⟨(R Z3020 u60 60),(R (R Z7458 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z607,Z4907,Z607,Z607⟩,⟨(R u93 Z1485 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6868,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3463,(R Z7655 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3823,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1000 20),Z5141,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1763 u102 102),Z5986,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2552 113),Z7169,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4459 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1203,(R (R Z5300 u60 60) u124 124),Z1203,Z1203⟩,⟨(R u39 Z1993 39),Z6362,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2835 u127 127),(R (R Z7400 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z531,Z4773,Z531,Z531⟩,⟨Z1381,Z5566,Z1381,Z1381⟩,⟨Z2217,Z6755,Z2217,Z2217⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7485 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z688,Z4968,Z688,Z688⟩,⟨(R u93 Z1527 93),(R Z5720 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3543,Z7691,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,Z7756,(R u65 Z29 65)⟩,⟨(R Z772 u80 80),(R Z5025 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1569 29),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),Z6987,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4016 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,Z5183,Z1107,Z1107⟩,⟨(R u40 Z1825 40),Z6106,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2614 113),(R Z7232 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4600 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2049 40),(R Z6466 u88 88),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2868,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z560,Z4831,Z560,Z560⟩,⟨Z1413,Z5612,Z1413,Z1413⟩,⟨Z2247,Z6797,Z2247,Z2247⟩,⟨Z3326,Z7557,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3697,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z5069,Z926,Z926⟩,⟨Z1639,(R (R Z5810 u102 102) u127 127),Z1639,Z1639⟩,⟨(R u49 Z2505 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z281,(R (R Z4178 u60 60) u124 124),Z281,Z281⟩,⟨Z1141,(R (R Z5232 u60 60) u124 124),Z1141,Z1141⟩,⟨Z1852,(R Z6186 u88 88),Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z477,(R (R Z4711 u60 60) u124 124),Z477,Z477⟩,⟨Z1328,Z5499,Z1328,Z1328⟩,⟨Z2154,Z6550,Z2154,Z2154⟩,⟨Z2946,(R (R Z7444 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z586 u16 16),(R Z4869 u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5656,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2286,Z6832,Z2286,Z2286⟩,⟨Z3430,(R Z7633 u88 88),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z986 u84 84),Z5116,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,(R Z5865 u127 127),Z1712,Z1712⟩,⟨(R u49 Z2523 49),(R Z7107 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z317,(R (R Z4358 u60 60) u124 124),Z317,Z317⟩,⟨Z1187,(R Z5268 u102 102),Z1187,Z1187⟩,⟨(R u40 Z1925 40),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2773,Z7344,Z2773,Z2773⟩⟩,⟨⟨Z503,Z4754,Z503,Z503⟩,⟨Z1356,Z5537,Z1356,Z1356⟩,⟨Z2187,Z6720,Z2187,Z2187⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7469 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z614 u80 80),Z4916,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3488,(R Z7671 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z174,Z3848,Z174,Z174⟩,⟨(R u20 Z1004 20),(R (R Z5145 u60 60) u124 124),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1799,Z6006,Z1799,Z1799⟩,⟨(R u113 Z2556 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,(R (R Z4503 u60 60) u124 124),Z354,Z354⟩,⟨(R u20 Z1207 20),(R Z5306 u127 127),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u40 (R u39 Z2032 39) 40),Z6382,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7405 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z541,(R (R Z4781 u60 60) u124 124),Z541,Z541⟩,⟨Z1389,Z5573,Z1389,Z1389⟩,⟨Z2221,Z6768,Z2221,Z2221⟩,⟨Z3235,Z7495,Z3235,Z3235⟩⟩,⟨⟨(R Z695 u16 16),Z4980,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),Z5732,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6942 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3564,Z7698,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3632,Z7778,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5039 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2458 u16 16),Z7017,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z244,Z4077,Z244,Z244⟩,⟨Z1116,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1116,Z1116⟩,⟨(R u40 Z1829 40),(R Z6122 u88 88),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2628,Z7239,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4619 u102 102) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),Z5459,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2107,(R Z6482 u88 88),Z2107,Z2107⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z564,Z4838,Z564,Z564⟩,⟨(R u20 Z1418 20),(R Z5621 u102 102),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2255,Z6807,Z2255,Z2255⟩,⟨Z3337,(R Z7574 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z931 u84 84),Z5091,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1655 u80 80),(R Z5842 u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2509 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z4210,Z290,Z290⟩,⟨(R Z1145 u88 88),(R (R Z5244 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1859,Z6218,Z1859,Z1859⟩,⟨(R u113 Z2726 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z488,(R (R (R Z4727 u60 60) u124 124) u127 127),Z488,Z488⟩,⟨Z1335,Z5516,Z1335,Z1335⟩,⟨Z2159,Z6578,Z2159,Z2159⟩,⟨(R u126 Z2979 126),(R (R Z7449 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z593,(R (R Z4886 u60 60) u124 124),Z593,Z593⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5662 u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2293 u124 124),Z6839,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3451,(R Z7639 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z992 20),(R (R Z5124 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1735,Z5939,Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R Z7112 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z331,Z4382,Z331,Z331⟩,⟨Z1194,(R Z5279 u102 102),Z1194,Z1194⟩,⟨(R u40 Z1937 40),(R (R Z6322 u16 16) u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2787,Z7356,Z2787,Z2787⟩⟩,⟨⟨Z508,Z4761,Z508,Z508⟩,⟨Z1360,Z5547,Z1360,Z1360⟩,⟨Z2197,(R Z6736 u88 88),Z2197,Z2197⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7474 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z618,Z4931,Z618,Z618⟩,⟨(R u93 Z1496 93),(R Z5701 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3527,(R Z7675 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z182,Z3866,Z182,Z182⟩,⟨(R u20 Z1008 20),(R Z5158 u102 102),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1812 u103 103),Z6030,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z4542 u60 60) u124 124),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R u20 Z1212 20),Z5420,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u40 (R u39 Z2036 39) 40),(R Z6402 u88 88),(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,⟨Z2845,(R (R Z7410 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z545,Z4802,Z545,Z545⟩,⟨Z1394,(R (R Z5578 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2231,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2231,Z2231⟩,⟨Z3273,(R Z7503 u88 88),Z3273,Z3273⟩⟩,⟨⟨(R Z719 u80 80),Z4997,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5737 u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2383 45),Z6950,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3572,Z7716,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31572 ok31572)
