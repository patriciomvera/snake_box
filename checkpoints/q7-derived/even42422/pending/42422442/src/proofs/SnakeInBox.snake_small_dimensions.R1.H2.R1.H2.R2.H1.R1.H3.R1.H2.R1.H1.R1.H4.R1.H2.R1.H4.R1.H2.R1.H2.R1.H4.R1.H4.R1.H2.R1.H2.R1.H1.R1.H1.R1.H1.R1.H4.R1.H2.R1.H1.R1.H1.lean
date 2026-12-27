import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s21309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568469331996) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 1135030259721961548) (lf 128104447385737) (lf 128104447385737)) (lf 59928551661581) (lf 2007157)) (node (node (lf 110512261243017) (lf 819741998700740638) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716973740197) (lf 114358605185036) (lf 101716973740197) (lf 101716973740197)) (lf 103366625961301253300994070) (lf 3440927)) (node (node (lf 117110136316053) (lf 819749695282135084) (lf 117110136316053) (lf 117110136316053)) (node (lf 1414164371881738282) (lf 7969822183543728963604) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 6241820701) (lf 3490145)) (node (node (lf 120958896808084) (lf 963869282075770932) (lf 120958896808084) (lf 120958896808084)) (node (lf 46734412128261) (lf 118758262374436) (lf 46734412128261) (lf 46734412128261)) (lf 15369543845) (lf 85772107743256))) (node (node (node (lf 7158066364012550996100) (lf 819740899323330588) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 7231754255613330292744) (lf 1417261) (lf 1417261)) (lf 5436465229) (lf 16577880279)) (node (node (lf 95118293049483) (lf 1134993975838081054) (lf 95118293049483) (lf 95118293049483)) (node (lf 30239992635415) (lf 1163278) (lf 30239992635415) (lf 30239992635415)) (lf 8191327264458147414166) (lf 3457327)) (node (node (lf 100615985504407) (lf 11543347244) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094009373) (lf 107762206408726) (lf 4094009373) (lf 4094009373)) (lf 6375989279) (lf 3391869)) (node (node (lf 319523) (lf 109963377180726) (lf 319523) (lf 319523)) (node (lf 1035937878814244998) (lf 135253084520516) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1621353597059760200) (lf 8264925054926368129048))) (node (node (node (lf 13221666949) (lf 10469605404) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763625100) (lf 114358336749576) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1744981) (lf 16510730462)) (node (node (lf 86871016292486) (lf 8264952085320225423400) (lf 86871016292486) (lf 86871016292486)) (node (lf 35737953558581) (lf 118756785979406) (lf 35737953558581) (lf 35737953558581)) (lf 119311441764505) (lf 3473729)) (node (node (lf 13745439023113) (lf 100067235512366) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592303) (lf 1622086) (lf 4362592303) (lf 4362592303)) (lf 123709958095056) (lf 878294296917508126)) (node (node (lf 8412490009117514285188) (lf 954868679756578880) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745221) (lf 8560262136579375169606) (lf 57730333745221) (lf 57730333745221)) (lf 1941613) (lf 10201186328))) (node (node (node (lf 11208417415) (lf 6641602572536254922782) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 7674737322161552801800) (lf 12282405043) (lf 12282405043)) (lf 134704738771093) (lf 3408145)) (node (node (lf 14161191059) (lf 9298167911833444024360) (lf 14161191059) (lf 14161191059)) (node (lf 101717107875993) (lf 82473304375316) (lf 101717107875993) (lf 101717107875993)) (lf 778315) (lf 3539279)) (node (node (lf 101715094446217) (lf 1135002771931119662) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592313) (lf 118760409858116) (lf 4362592313) (lf 4362592313)) (lf 7315726437) (lf 1008911880586788928)) (node (node (lf 8486322024707295297670) (lf 138551351017536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 128107132035269) (lf 16040960233) (lf 9297870667660967264284)))) (node (node (node (node (lf 1106053) (lf 783712102304301084) (lf 1106053) (lf 1106053)) (node (lf 1044928033423917192) (lf 14362001486) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 61028331806791) (lf 139104664461525)) (node (node (lf 900812294652502150) (lf 864777994974527518) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 134702322573461) (lf 118756651761676) (lf 134702322573461) (lf 134702322573461)) (lf 119311441748119) (lf 3195173)) (node (node (lf 6641530511650192507012) (lf 864785691555921964) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564851) (lf 8560172037099036901396) (lf 1564851) (lf 1564851)) (lf 15101305045) (lf 3211625)) (node (node (lf 34636696838159) (lf 963869282075787316) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926681115943859833552900) (lf 118758396592166) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7047274567) (lf 7895918115857467949080))) (node (node (node (lf 2483134469) (lf 864776895462899740) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856059404) (lf 78074452492296) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 5436448841) (lf 16577650871)) (node (node (lf 94567463469188) (lf 116558836432926) (lf 94567463469188) (lf 94567463469188)) (node (lf 93696104730989123407855638) (lf 114358739402766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 48934106603545) (lf 3359031)) (node (node (lf 118209782161559) (lf 116559775957036) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559213) (lf 108862657576996) (lf 12953559213) (lf 12953559213)) (lf 1827031) (lf 3383707)) (node (node (lf 1466531) (lf 954863182198456374) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 129756331606096) (lf 48933166964805) (lf 48933166964805)) (lf 15638257865) (lf 98966247473176))) (node (node (node (lf 1543577607) (lf 10469621788) (lf 1543577607) (lf 1543577607)) (node (lf 11142112669538808283150) (lf 91268592222216) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 64327403610133) (lf 135255903944894)) (node (node (lf 783713206178758790) (lf 8265006128515753967656) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953558553) (lf 9002839848374808018958) (lf 35737953558553) (lf 35737953558553)) (lf 123709622493385) (lf 3195205)) (node (node (lf 48929945346057) (lf 8265006131814288850990) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228243487) (lf 1933420) (lf 4228243487) (lf 4228243487)) (lf 1892581) (lf 107212987531294)) (node (node (lf 30239724216359) (lf 1135012667535753280) (lf 30239724216359) (lf 30239724216359)) (lf 48933703852041) (lf 15906726061) (lf 123155503644696))) (node (node (node (lf 1677795335) (lf 8264916051025648255006) (lf 1677795335) (lf 1677795335)) (node (lf 16308953267) (lf 8560226073697495678984) (lf 16308953267) (lf 16308953267)) (lf 8117540287063797563540) (lf 3195157)) (node (node (lf 29139004497941) (lf 7895990184446622285868) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288604825) (lf 108861583835156) (lf 106115288604825) (lf 106115288604825)) (lf 1810643) (lf 3424599)) (node (node (lf 972878684850667668) (lf 123156980039726) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115624304824) (lf 118760544075846) (lf 106115624304824) (lf 106115624304824)) (lf 7315693605) (lf 13086867532)) (node (node (lf 57727112241189) (lf 116561655005256) (lf 57727112241189) (lf 57727112241189)) (lf 128107668971721) (lf 130857723298000) (lf 756690504540028956)))) (node (node (node (node (lf 1138823) (lf 9297942725255005323292) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 117661971955796) (lf 3154485291) (lf 3154485291)) (lf 61028197523471) (lf 1135041812513980628)) (node (node (lf 13624254603) (lf 8265006123018195828766) (lf 13624254603) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 7969885229540465754124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 119311441649815) (lf 3211559)) (node (node (lf 7822230220957885309060) (lf 8265006130714777223212) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548349) (lf 8560226080294565445652) (lf 1548349) (lf 1548349)) (lf 14832803997) (lf 3285391)) (node (node (lf 1288081174635470862) (lf 123157382692916) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1026930679425286276) (lf 114361557975096) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15638257863) (lf 92369177608216))) (node (node (node (lf 9463472261) (lf 8265006121918684200988) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884133) (lf 81372987424776) (lf 130304812884133) (lf 130304812884133)) (lf 1728595) (lf 8389566525)) (node (node (lf 1171471) (lf 9298167906335885885470) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 134149948997646) (lf 135802102669479) (lf 135802102669479)) (lf 53332287332377) (lf 3277113)) (node (node (lf 118208171532423) (lf 138550008840236) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058205) (lf 1359910) (lf 12685058205) (lf 12685058205)) (lf 6510321745) (lf 107212584878104)) (node (node (lf 88255274414891845003001860) (lf 116560447045686) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 7674737355146901635140) (lf 57729796874311) (lf 57729796874311)) (lf 15638012073) (lf 8265006119719660945432))) (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 118756383326216) (lf 131403384938639) (lf 131403384938639)) (lf 119311307530437) (lf 3350935)) (node (node (lf 5435924489) (lf 1008898681950797864) (lf 5435924489) (lf 5435924489)) (node (lf 31339638497305) (lf 8560172033800502018062) (lf 31339638497305) (lf 31339638497305)) (lf 1008925627905638600) (lf 3391821)) (node (node (lf 10330573028832560988180) (lf 109962840309806) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581247) (lf 107764488110136) (lf 1581247) (lf 1581247)) (lf 1925351) (lf 13087522846)) (node (node (lf 127005338443943) (lf 12885540928) (lf 127005338443943) (lf 127005338443943)) (lf 128106595147973) (lf 139104127590573) (lf 6420178592157042720796))) (node (node (node (lf 4899151881) (lf 8264925058224903012382) (lf 4899151881) (lf 4899151881)) (node (lf 31339638579221) (lf 78074720927756) (lf 31339638579221) (lf 31339638579221)) (lf 9003002018649834291348) (lf 3490073)) (node (node (lf 83418980732527781374738436) (lf 7084360466799689891884) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864792845495894168) (lf 134150351650836) (lf 864792845495894168) (lf 864792845495894168)) (lf 122060556353738) (lf 3359067)) (node (node (lf 1279055281468375052) (lf 100067638165556) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 565315) (lf 118761215164496) (lf 565315) (lf 565315)) (lf 16443580645) (lf 1597518)) (node (node (lf 57728185999397) (lf 123151745400908) (lf 57728185999397) (lf 57728185999397)) (lf 8560262138234951729288) (lf 15839592656) (lf 6420241642551826022428)))) (node (node (node (node (lf 1204363) (lf 8264952078723155656732) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 138552827412566) (lf 11745452171) (lf 11745452171)) (lf 100949364644900102929432590) (lf 1135041811574325428)) (node (node (lf 3020136461) (lf 86866653708318) (lf 3020136461) (lf 3020136461)) (node (lf 9002857885867424645268) (lf 82472901722126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 135804653068487) (lf 3457325)) (node (node (lf 47832447000599) (lf 94563235102764) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389140541) (lf 114359276273686) (lf 8389140541) (lf 8389140541)) (lf 6510338127) (lf 3449251)) (node (node (lf 122058542669974) (lf 8265006136212335362102) (lf 122058542669974) (lf 122058542669974)) (node (lf 47834058006599) (lf 118760409858116) (lf 47834058006599) (lf 47834058006599)) (lf 16040911015) (lf 8264916047727113371672))) (node (node (node (lf 10000375941) (lf 85767142080540) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 1114120) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 14295916691) (lf 139104597409980)) (node (node (lf 43433863667727) (lf 94569274638376) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010591510958326464662) (lf 101164599672846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12691760790363645214744) (lf 3506491)) (node (node (lf 7896026205551489900690) (lf 98967723868206) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16980091037) (lf 118758396592166) (lf 16980091037) (lf 16980091037)) (lf 123709890961617) (lf 878297595318222876)) (node (node (lf 125905424130181) (lf 138550679928886) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259986953) (lf 8560226106682844512324) (lf 57729259986953) (lf 57729259986953)) (lf 15906726059) (lf 963853888912982040))) (node (node (node (lf 13355786375) (lf 6420223629252828135454) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260750) (lf 7305793433487435923464) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 117112149942421) (lf 3547567)) (node (node (lf 149538950201352) (lf 1008898681950814248) (lf 149538950201352) (lf 149538950201352)) (node (lf 101717107974313) (lf 8560226076996030562318) (lf 101717107974313) (lf 101717107974313)) (lf 778333) (lf 3359055)) (node (node (lf 101715094462613) (lf 11677564974) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226783) (lf 127555697705016) (lf 12819226783) (lf 12819226783)) (lf 1925315) (lf 95668451000366)) (node (node (lf 6715398561535624495238) (lf 117660629778496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 114912455614601) (lf 16040943791) (lf 711654508266242076))) (node (node (node (lf 92919001325703) (lf 810734799580200990) (lf 92919001325703) (lf 92919001325703)) (node (lf 64324987297813) (lf 1146892) (lf 64324987297813) (lf 64324987297813)) (lf 48934106488855) (lf 3473693)) (node (node (lf 86321931657349) (lf 8264952087519248678956) (lf 86321931657349) (lf 86321931657349)) (node (lf 499755) (lf 7305658332095684329492) (lf 499755) (lf 499755)) (lf 8389402717) (lf 3375457)) (node (node (lf 10478164998020038557708) (lf 8265006135112823734324) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1663171) (lf 134154915053656) (lf 1663171) (lf 1663171)) (lf 15906676933) (lf 16913031292)) (node (node (lf 101716168335497) (lf 14227767372) (lf 101716168335497) (lf 101716168335497)) (lf 15772246155) (lf 16443662547) (lf 774704903049543708))))) (node (node (node (node (node (lf 155655) (lf 6715398554930970476572) (lf 155655) (lf 155655)) (node (lf 128105521160329) (lf 16912449612) (lf 128105521160329) (lf 128105521160329)) (lf 100344827939109294114947140) (lf 68727329169461)) (node (node (lf 756688309476966532) (lf 7896026205547059920926) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716973740181) (lf 107761535320076) (lf 101716973740181) (lf 101716973740181)) (lf 103367511432038939215151126) (lf 3473695)) (node (node (lf 99516339626117) (lf 819749695416352812) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564861) (lf 8560117993903508357140) (lf 1564861) (lf 1564861)) (lf 8389369933) (lf 3514795)) (node (node (lf 120958896808076) (lf 1008905279020564532) (lf 120958896808076) (lf 120958896808076)) (node (lf 97926090784102505085681668) (lf 127554355527716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9003074085041038983332) (lf 9297861658262689251352))) (node (node (node (lf 1089541) (lf 7896026204447548293148) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 7305541231908302716936) (lf 59926403915789) (lf 59926403915789)) (lf 5436465225) (lf 16577880247)) (node (node (lf 95118293049477) (lf 963857187447881758) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633159703) (lf 101164599672846) (lf 65424633159703) (lf 65424633159703)) (lf 9076798002144061571222) (lf 3506479)) (node (node (lf 118208171548823) (lf 963864884029276204) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107757) (lf 7969885235038023893014) (lf 8389107757) (lf 8389107757)) (lf 15101321431) (lf 3416479)) (node (node (lf 1351843) (lf 100060793241654) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 114362497499206) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13282128667113555558440) (lf 95667712540696))) (node (node (node (lf 13221798021) (lf 1134992876326453276) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 118756383326216) (lf 1433647) (lf 1433647)) (lf 48933972369477) (lf 16510730430)) (node (node (lf 95667109314694) (lf 98967321215016) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772813353) (lf 127552879132686) (lf 31339772813353) (lf 31339772813353)) (lf 123709622509769) (lf 3506497)) (node (node (lf 31337759301653) (lf 864786791067549742) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592287) (lf 1704016) (lf 4362592287) (lf 4362592287)) (lf 123709958062288) (lf 783715955963707422)) (node (node (lf 8412526037914533249156) (lf 963875879145537600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166948361) (lf 9002983994349209714758) (lf 48933166948361) (lf 48933166948361)) (lf 59930162339885) (lf 1134990677303214104))) (node (node (node (lf 13355901063) (lf 7084324430306089467934) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 7969885227341442498568) (lf 12148170899) (lf 12148170899)) (lf 134705007206597) (lf 3457297)) (node (node (lf 12013723795) (lf 138549740404776) (lf 12013723795) (lf 12013723795)) (node (lf 106115288703145) (lf 1212436) (lf 106115288703145) (lf 106115288703145)) (lf 680011) (lf 3391829)) (node (node (lf 119307280490633) (lf 116559910174766) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575929) (lf 127556503011396) (lf 4362575929) (lf 4362575929)) (lf 7852597349) (lf 1008913531800387648)) (node (node (lf 1384489) (lf 13422395464) (lf 1384489) (lf 1384489)) (lf 114912455598217) (lf 16040960209) (lf 6346436651858344083484)))) (node (node (node (node (lf 1138821) (lf 7895990175650529263644) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468488) (lf 15033172046) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 44535523106831) (lf 139104664461493)) (node (node (lf 900812294652502148) (lf 864777995108745246) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134702591025317) (lf 127552744914956) (lf 134702591025317) (lf 134702591025317)) (lf 122610110881991) (lf 3260709)) (node (node (lf 7822122132367603810436) (lf 864785691690139692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564843) (lf 7674737328758622568468) (lf 1564843) (lf 1564843)) (lf 16980386013) (lf 3260777)) (node (node (lf 1288063580368977934) (lf 12080234548) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 125908377215173) (lf 127554489745446) (lf 125908377215173) (lf 125908377215173)) (lf 7047274535) (lf 86871619387416))) (node (node (node (lf 2483200005) (lf 864776895597117468) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856010252) (lf 78074452492296) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 6510223437) (lf 1112522164304265398)) (node (node (lf 94568470126730) (lf 8265105202209998159902) (lf 94568470126730) (lf 94568470126730)) (node (lf 93696104730988573316399126) (lf 118756785979406) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 53332287348809) (lf 3424567)) (node (node (lf 100615985488019) (lf 117659287601196) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559197) (lf 114360215797796) (lf 12953559197) (lf 12953559197)) (lf 14967038111) (lf 3211649)) (node (node (lf 29140078370853) (lf 963870381587415094) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 127557845188696) (lf 57729259987013) (lf 57729259987013)) (lf 15638257833) (lf 7084369463003828371480))) (node (node (node (lf 2617319431) (lf 1134992876326469660) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 107761266884616) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 64327135043605) (lf 8389402689)) (node (node (lf 1006739465) (lf 105564391079976) (lf 1006739465) (lf 1006739465)) (node (lf 31339772715033) (lf 7305793436785970806798) (lf 31339772715033) (lf 31339772715033)) (lf 123709622493337) (lf 3293509)) (node (node (lf 31337759285257) (lf 105564793733166) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575607) (lf 1949806) (lf 12953575607) (lf 12953575607)) (lf 1925349) (lf 89620801503262)) (node (node (lf 88859811120682653817520134) (lf 954868679756595264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 57729796874249) (lf 16980484325) (lf 9298167903037351002136))) (node (node (node (lf 2751537159) (lf 94568603549726) (lf 2751537159) (lf 2751537159)) (node (lf 8929043885775664726162) (lf 8560262102494514708488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 9003002018649834406036) (lf 3277077)) (node (node (lf 46731190542357) (lf 8264925065921484406828) (lf 46731190542357) (lf 46731190542357)) (node (lf 864792845495992488) (lf 118757188632596) (lf 864792845495992488) (lf 864792845495992488)) (lf 1810635) (lf 3211609)) (node (node (lf 972878684850667656) (lf 9298167915131978907694) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953567420) (lf 127556637229126) (lf 12953567420) (lf 12953567420)) (lf 7852564517) (lf 1597516)) (node (node (lf 31338833174537) (lf 117661166649416) (lf 31338833174537) (lf 31338833174537)) (lf 119311039013001) (lf 15973843176) (lf 7822176177757792567324)))) (node (node (node (node (lf 1204359) (lf 7084360458003596869660) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 123159530176596) (lf 11745468587) (lf 11745468587)) (lf 100949364644900102929465414) (lf 1135041812513980596)) (node (node (lf 11476787339) (lf 105563719991326) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759956) (lf 6051198666989325418510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 135804250415255) (lf 3260711)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 1228822) (lf 4362575925) (lf 4362575925)) (lf 16980353181) (lf 3482023)) (node (node (lf 105014031999119) (lf 138550545711156) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670170696942895236) (lf 127555697705016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257831) (lf 6641602569237720039448))) (node (node (node (lf 10000343173) (lf 105563585773596) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 82472499068936) (lf 130303739076749) (lf 130303739076749)) (lf 5839167571) (lf 14020088509751603462204)) (node (node (lf 3154370575) (lf 138549069316126) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669463) (lf 90169483231246) (lf 135802102669463) (lf 135802102669463)) (lf 48933972287513) (lf 3359035)) (node (node (lf 118209782210711) (lf 7084360467899201519662) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091061) (lf 101166210285606) (lf 16980091061) (lf 16980091061)) (lf 6510288977) (lf 107212584894488)) (node (node (lf 99517413531813) (lf 117659958689846) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 7969885260326791331908) (lf 44535120453641) (lf 44535120453641)) (lf 1049465172316979368) (lf 105563317338136))) (node (node (node (lf 9597689991) (lf 123155772080156) (lf 9597689991) (lf 9597689991)) (node (lf 855780147877691534) (lf 127552476479496) (lf 855780147877691534) (lf 855780147877691534)) (lf 134704738771155) (lf 3449251)) (node (node (lf 149534520999944) (lf 11274911784) (lf 149534520999944) (lf 149534520999944)) (node (lf 35737953443865) (lf 7674737325460087685134) (lf 35737953443865) (lf 35737953443865)) (lf 1008925627905638552) (lf 3457357)) (node (node (lf 10330573028832560988168) (lf 95662746730542) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819292335) (lf 108863999754296) (lf 12819292335) (lf 12819292335)) (lf 1990887) (lf 1008900885470511148)) (node (node (lf 100616656707719) (lf 1135012667535769664) (lf 100616656707719) (lf 100616656707719)) (lf 110514274869385) (lf 1135037413930598572) (lf 6641539521041959993372))) (node (node (node (lf 4899282953) (lf 95668115193886) (lf 4899282953) (lf 4899282953)) (node (lf 64325255864371) (lf 7305550241306580729868) (lf 64325255864371) (lf 64325255864371)) (lf 1761367) (lf 3375389)) (node (node (lf 83418980840614172431630340) (lf 810742496027377708) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864792845361676440) (lf 7231862348601457147924) (lf 864792845361676440) (lf 864792845361676440)) (lf 1810525) (lf 3391835)) (node (node (lf 1279072873654419468) (lf 864790089602433076) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 581699) (lf 127557308317776) (lf 581699) (lf 581699)) (lf 15638241477) (lf 14228676692)) (node (node (lf 57727112224777) (lf 639052) (lf 57727112224777) (lf 57727112224777)) (lf 8560262142083443769480) (lf 1990771) (lf 6715389547731715719196)))) (node (node (node (node (lf 1335435) (lf 98966515908636) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 138553498501216) (lf 15772016811) (lf 15772016811)) (lf 1712209) (lf 2023543)) (node (node (lf 5167620109) (lf 954849988058906654) (lf 5167620109) (lf 5167620109)) (node (lf 31339772796967) (lf 9002686725987477143566) (lf 31339772796967) (lf 31339772796967)) (lf 122609976533143) (lf 3506477)) (node (node (lf 47832447049751) (lf 954857684640301100) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 118757322850326) (lf 4094074925) (lf 4094074925)) (lf 6510338079) (lf 3187075)) (node (node (lf 122058542669966) (lf 105565330604086) (lf 122058542669966) (lf 122058542669966)) (node (lf 98531217821732469624815622) (lf 129755526299716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781959) (lf 94568200896536))) (node (node (node (lf 11074117765) (lf 954848888547278876) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 101164197019656) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16309215443) (lf 139104597278908)) (node (node (lf 96217938911371) (lf 783718699374067752) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925158) (lf 107761669537806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12691792317210438467608) (lf 3375425)) (node (node (lf 7896026202252887867526) (lf 7084369475098456277038) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9298023808193998979228) (lf 127554489745446) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1013431976714764496) (lf 107212853329948)) (node (node (lf 125906229502117) (lf 8265042170506912530496) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 8560262135479863541828) (lf 48933703852101) (lf 48933703852101)) (lf 16040943819) (lf 1008889885857775640))) (node (node (node (lf 10134610055) (lf 756691604051656734) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 7674728314962298044424) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 121510599237781) (lf 3383707)) (node (node (lf 149538950184968) (lf 11274928168) (lf 149538950184968) (lf 149538950184968)) (node (lf 101717107974297) (lf 9002947934765865107470) (lf 101717107974297) (lf 101717107974297)) (lf 761939) (lf 3408207)) (node (node (lf 119307280507029) (lf 963865983540903982) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564847) (lf 134152767569976) (lf 1564847) (lf 1564847)) (lf 1990851) (lf 107214061289518)) (node (node (lf 8486322024707362447522) (lf 9298122889031309770816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 119310502125705) (lf 1958119) (lf 7895918118056491204636))) (node (node (node (lf 92919001325701) (lf 8264952079822667284510) (lf 92919001325701) (lf 92919001325701)) (node (lf 93089501971846011145191444) (lf 101164465455116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 65426915254295) (lf 3522845)) (node (node (lf 99516339658901) (lf 98967589650476) (lf 99516339658901) (lf 99516339658901)) (node (lf 516147) (lf 107762072190996) (lf 516147) (lf 516147)) (lf 6510321693) (lf 3408225)) (node (node (lf 121506572181645) (lf 105565196386356) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 91270471270436) (lf 1728707) (lf 1728707)) (lf 15906676901) (lf 6346382606463792283672)) (node (node (lf 128105521160359) (lf 1135023662652096588) (lf 128105521160359) (lf 128105521160359)) (lf 128656485138570) (lf 16577880275) (lf 7822194192156302082076))))) (node (node (node (node (node (lf 286727) (lf 7084333436405832597532) (lf 286727) (lf 286727)) (node (lf 828755251310133384) (lf 14227767374) (lf 828755251310133384) (lf 828755251310133384)) (lf 100344237589254090412032012) (lf 139104664576213)) (node (node (lf 900803497552822404) (lf 8264961087021922041886) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 99517816152213) (lf 108861046964236) (lf 99517816152213) (lf 99517816152213)) (lf 103367511432038389123694614) (lf 3490079)) (node (node (lf 117108525670533) (lf 8264961094718503436332) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548467) (lf 7305793440084505690132) (lf 1548467) (lf 1548467)) (lf 6241755165) (lf 3539297)) (node (node (lf 990895282651824268) (lf 12080218164) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926681079912863791333380) (lf 101166210285606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449944167) (lf 6420178589958019465240))) (node (node (node (lf 872488965) (lf 8264961085922410414108) (lf 872488965) (lf 872488965)) (node (lf 11068316684945203691532) (lf 7969624018563054534664) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 6510223439) (lf 16577781975)) (node (node (lf 774704907278172292) (lf 1008893184392675358) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93694038668630720082395158) (lf 107761669537806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1777753) (lf 3522863)) (node (node (lf 100615582834823) (lf 1008900880974069804) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389107741) (lf 1343524) (lf 8389107741) (lf 8389107741)) (lf 1843423) (lf 3473789)) (node (node (lf 1368227) (lf 1008906378532192310) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 118760544075846) (lf 1646665) (lf 1646665)) (lf 1621353597059530792) (lf 9297942723055982067736))) (node (node (node (lf 1105927) (lf 963856087936253980) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 127552476479496) (lf 25841409253391) (lf 25841409253391)) (lf 64327403610181) (lf 16510599358)) (node (node (lf 95668115988618) (lf 8264961092519480180776) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339772813337) (lf 129751902421006) (lf 31339772813337) (lf 31339772813337)) (lf 123709622509721) (lf 3522881)) (node (node (lf 48929945346069) (lf 864786791201767470) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228309039) (lf 1769560) (lf 4228309039) (lf 4228309039)) (lf 123709823844560) (lf 878297595452440606)) (node (node (lf 8412526040113556504708) (lf 1008911876090331200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 8560262142076933308496) (lf 57729259970569) (lf 57729259970569)) (lf 68726792233005) (lf 116558433779736))) (node (node (node (lf 13356032135) (lf 774706002426953758) (lf 13356032135) (lf 13356032135)) (node (lf 16308936883) (lf 8560181037701221892104) (lf 16308936883) (lf 16308936883)) (lf 121510330671253) (lf 3490065)) (node (node (lf 14161207443) (lf 7084333445201925619756) (lf 14161207443) (lf 14161207443)) (node (lf 106115288703129) (lf 101165002326036) (lf 106115288703129) (lf 106115288703129)) (lf 1558297154291384394) (lf 3424597)) (node (node (lf 119309428007049) (lf 8265105211006091182126) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441187619047702584) (lf 134153572876356) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047258181) (lf 13087801408)) (node (node (lf 31338833174565) (lf 1008916274136858696) (lf 31338833174565) (lf 31338833174565)) (lf 128107668906181) (lf 16040927441) (lf 6420223628153316507676)))) (node (node (node (node (lf 1204357) (lf 8264925057125391384604) (lf 1204357) (lf 1204357)) (node (lf 1044936279962452104) (lf 1135030259721961550) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 61028331806735) (lf 139104664330421)) (node (node (lf 9597722763) (lf 7822284265248361283614) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 134149814779916) (lf 134702591025301) (lf 134702591025301)) (lf 122610110881943) (lf 3309861)) (node (node (lf 7822230220957885309074) (lf 7822284272944942678060) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466539) (lf 7969885233938512265236) (lf 1466539) (lf 1466539)) (lf 15101304989) (lf 3309929)) (node (node (lf 1288081172555022350) (lf 116560312827956) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1026937276696404162) (lf 7969885243834116915238) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7986798631) (lf 9297870665461944008728))) (node (node (node (lf 4630683653) (lf 7822284264148849655836) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 7231763262812585050120) (lf 130303739125925) (lf 130303739125925)) (lf 15101206729) (lf 2072701)) (node (node (lf 774704907278172292) (lf 117658348077086) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107957911) (lf 127552879132686) (lf 101717107957911) (lf 101717107957911)) (lf 53332287348761) (lf 3473719)) (node (node (lf 118208171532435) (lf 123156845821996) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980123837) (lf 118758262374436) (lf 16980123837) (lf 16980123837)) (lf 1826975) (lf 3277185)) (node (node (lf 88255274414894044227608610) (lf 1008906378532208694) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 40136939708425) (lf 129756868477016) (lf 40136939708425) (lf 40136939708425)) (lf 15638241481) (lf 8264961083723387158552))) (node (node (node (lf 4764803079) (lf 8265096193911231774748) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 108860778528776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 102762089264516544363790356) (lf 25770819680)) (node (node (lf 5435940877) (lf 8265042157312772997160) (lf 5435940877) (lf 5435940877)) (node (lf 35737953542185) (lf 7674728318260832927758) (lf 35737953542185) (lf 35737953542185)) (lf 119311307448473) (lf 3162439)) (node (node (lf 48929945329673) (lf 9298023799943902789678) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575599) (lf 1998964) (lf 12953575599) (lf 12953575599)) (lf 1990885) (lf 107212987547678)) (node (node (lf 100617059377319) (lf 963875879145553984) (lf 100617059377319) (lf 100617059377319)) (lf 57730333745161) (lf 15906676909) (lf 138548666662936))) (node (node (node (lf 4899020807) (lf 7084333437505344225310) (lf 4899020807) (lf 4899020807)) (node (lf 1482805) (lf 5534662810227242549260) (lf 1482805) (lf 1482805)) (lf 9002984002601856041108) (lf 3408153)) (node (node (lf 46732801155093) (lf 95669054717996) (lf 46732801155093) (lf 46732801155093)) (node (lf 864792845495992472) (lf 127553281785876) (lf 864792845495992472) (lf 864792845495992472)) (lf 1827027) (lf 3277145)) (node (node (lf 972878684850651272) (lf 138550143057966) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953567416) (lf 130855172161606) (lf 12953567416) (lf 12953567416)) (lf 6778560549) (lf 116561319460942)) (node (node (lf 57728185999399) (lf 123158724870216) (lf 57728185999399) (lf 57728185999399)) (lf 128107132035209) (lf 15973843152) (lf 8264898035527627112476)))) (node (node (node (node (lf 1335431) (lf 810733699934355484) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 138552693194836) (lf 11611234443) (lf 11611234443)) (lf 100948774286038799349235726) (lf 1135041812513849524)) (node (node (lf 13624270987) (lf 8265042151815214858270) (lf 13624270987) (lf 13624270987)) (node (lf 9002839869819446395028) (lf 9002677718788222386190) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 135804116164807) (lf 3391789)) (node (node (lf 30238650343447) (lf 8265042159511796252716) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575917) (lf 101165136543766) (lf 4362575917) (lf 4362575917)) (lf 1826911) (lf 3162487)) (node (node (lf 104464276177038) (lf 864791189114060854) (lf 104464276177038) (lf 104464276177038)) (node (lf 1026937276495052932) (lf 134152767569976) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16577847527) (lf 774702704026288152))) (node (node (node (lf 11074084997) (lf 9298023790048298139676) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884109) (lf 90169080578056) (lf 130304812884109) (lf 130304812884109)) (lf 14430150867) (lf 139104664527069)) (node (node (lf 5301854223) (lf 774711499985092648) (lf 5301854223) (lf 5301854223)) (node (lf 135801968418967) (lf 91268994875406) (lf 135801968418967) (lf 135801968418967)) (lf 53332287234073) (lf 3391803)) (node (node (lf 6715326495144419672198) (lf 810743595673223214) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12684992669) (lf 107763280150566) (lf 12684992669) (lf 12684992669)) (lf 12986944728738600517712) (lf 13087473688)) (node (node (lf 95119098552453) (lf 123157516910646) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745223) (lf 8560181070686570725444) (lf 57730333745223) (lf 57730333745223)) (lf 16040960235) (lf 8265042148516679974936))) (node (node (node (lf 10134560903) (lf 9298167905236374257692) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260774) (lf 129751499767816) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 119311307530389) (lf 3482023)) (node (node (lf 1225023080049508360) (lf 1134999473396219944) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 11511025036863824265240) (lf 7969885230639977381902) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 977398781112287384) (lf 3490125)) (node (node (lf 10330573028832560971784) (lf 954858784151928878) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819292319) (lf 114361557975096) (lf 12819292319) (lf 12819292319)) (lf 1892547) (lf 1008913530458210348)) (node (node (lf 100617059360903) (lf 8265096213702441074752) (lf 100617059360903) (lf 100617059360903)) (lf 119311039013063) (lf 1957999) (lf 7084261378811794538524))) (node (node (node (lf 40134926082057) (lf 7084360459103108497438) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339638464533) (lf 7969633027961332547596) (lf 31339638464533) (lf 31339638464533)) (lf 48934106587207) (lf 3391773)) (node (node (lf 86321931657363) (lf 810742496161595436) (lf 86321931657363) (lf 86321931657363)) (node (lf 516157) (lf 7969732111551181389844) (lf 516157) (lf 516157)) (lf 6510321749) (lf 3539291)) (node (node (lf 1279072875734867988) (lf 864790089736650804) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1614019) (lf 130855843250256) (lf 1614019) (lf 1614019)) (lf 15638241445) (lf 14362894422)) (node (node (lf 57728185999369) (lf 138546787237964) (lf 57728185999369) (lf 57728185999369)) (lf 1663051) (lf 7986913395) (lf 7084324429206577840156)))) (node (node (node (node (lf 1597579) (lf 7084369465202851627036) (lf 1597579) (lf 1597579)) (node (lf 15771984011) (lf 76974940848136) (lf 15771984011) (lf 15771984011)) (lf 44535523156041) (lf 1684411689229664310)) (node (node (lf 5167751181) (lf 1008893184392658974) (lf 5167751181) (lf 5167751181)) (node (lf 31339772698647) (lf 90169483231246) (lf 31339772698647) (lf 31339772698647)) (lf 135804116066455) (lf 3359023)) (node (node (lf 87421443301523) (lf 963864884029259820) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074909) (lf 127553416003606) (lf 4094074909) (lf 4094074909)) (lf 6376054863) (lf 3219847)) (node (node (lf 999903581552427150) (lf 9298023804341949300790) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1035945575462789314) (lf 130855037943876) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16577781927) (lf 783709903281045528))) (node (node (node (lf 13221601413) (lf 963856087936237596) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674252) (lf 107761266884616) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 14430134419) (lf 139104060407996)) (node (node (lf 96217938911367) (lf 8264925063722461151272) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925142) (lf 108861181181966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123709622509781) (lf 3408193)) (node (node (lf 7896026205551489900678) (lf 7896026214343152943150) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564735) (lf 1507384) (lf 1564735) (lf 1564735)) (lf 1013431976714764496) (lf 1008913529384468508)) (node (node (lf 6641602578041397330052) (lf 109964048269376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874309) (lf 7969930297422576746566) (lf 57729796874309) (lf 57729796874309)) (lf 16040943787) (lf 10201169944))) (node (node (node (lf 11208351879) (lf 8264898036627138740254) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 7969876220142187741192) (lf 1466419) (lf 1466419)) (lf 134704738771141) (lf 3293449)) (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719529) (lf 8560262105793049591822) (lf 106115288719529) (lf 106115288719529)) (lf 761931) (lf 3440975)) (node (node (lf 101715094462601) (lf 1008901980485697582) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564831) (lf 108864805060676) (lf 1564831) (lf 1564831)) (lf 1597603) (lf 13087653934)) (node (node (lf 8486285992611741450374) (lf 123158187999296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 128106595147913) (lf 16040911023) (lf 8264852999531353325596))) (node (node (node (lf 110511187370117) (lf 98966650126366) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593337380) (lf 107761535320076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 65426780905495) (lf 3359007)) (node (node (lf 117108525703317) (lf 9297969755648862617644) (lf 117108525703317) (lf 117108525703317)) (node (lf 516139) (lf 7231952420594004721684) (lf 516139) (lf 516139)) (lf 6241820749) (lf 3440993)) (node (node (lf 103364630315148) (lf 109963242962996) (lf 103364630315148) (lf 103364630315148)) (node (lf 1613893) (lf 7305658340891777351716) (lf 1613893) (lf 1613893)) (lf 16443547845) (lf 6641530511643681980440)) (node (node (lf 128104447402121) (lf 14362001484) (lf 128104447402121) (lf 128104447402121)) (lf 44535388921925) (lf 16577880243) (lf 7895981168451274506268))))) (node (node (node (node (node (lf 548871) (lf 783712102170083356) (lf 548871) (lf 548871)) (node (lf 1044936279962468516) (lf 1008923970718318670) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 100344827939109294114947084) (lf 139104664576181)) (node (node (lf 900812293645844612) (lf 100066161770526) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702322573477) (lf 114358605185036) (lf 134702322573477) (lf 134702322573477)) (lf 119311441748167) (lf 3522847)) (node (node (lf 117110136348821) (lf 100067101294636) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548459) (lf 7674728321559367811092) (lf 1548459) (lf 1548459)) (lf 8389369885) (lf 3178857)) (node (node (lf 1302559) (lf 954862082686828596) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 107763280150566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986815079) (lf 711652309242986520))) (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 8559919828922833928200) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 53331750395977) (lf 16577781943)) (node (node (lf 85771370446980) (lf 10603839518) (lf 85771370446980) (lf 85771370446980)) (node (lf 93696104730989123407855654) (lf 108861181181966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 53332287348821) (lf 3424565)) (node (node (lf 118207768879239) (lf 11543363628) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559221) (lf 107763145932836) (lf 12953559221) (lf 12953559221)) (lf 15101321375) (lf 3539325)) (node (node (lf 1400995) (lf 12214435894) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 127556637229126) (lf 44535120453701) (lf 44535120453701)) (lf 1621353596925313064) (lf 810731501045317656))) (node (node (node (lf 1006706695) (lf 1008892084881047580) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 134149546344456) (lf 61026049777679) (lf 61026049777679)) (lf 48933972254741) (lf 15973728446)) (node (node (lf 95668115988614) (lf 100066832859176) (lf 95668115988614) (lf 95668115988614)) (node (lf 35737953558569) (lf 134149948997646) (lf 35737953558569) (lf 35737953558569)) (lf 119311441666201) (lf 3547567)) (node (node (lf 31337759301641) (lf 7822284274044454305838) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228309023) (lf 1900648) (lf 4228309023) (lf 4228309023)) (lf 843877) (lf 878301993499017246)) (node (node (lf 1368103) (lf 12885524544) (lf 1368103) (lf 1368103)) (lf 57730333810761) (lf 16980484331) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 7895981169550786134046) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 7969930263337716285448) (lf 12282388627) (lf 12282388627)) (lf 9003002018649834406084) (lf 3522833)) (node (node (lf 1220629) (lf 783720898263105580) (lf 1220629) (lf 1220629)) (node (lf 101716973658265) (lf 107762072190996) (lf 101716973658265) (lf 101716973658265)) (lf 1827037) (lf 3359063)) (node (node (lf 972861642219094152) (lf 117659421818926) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115624304824) (lf 114362497499206) (lf 106115624304824) (lf 106115624304824)) (lf 7047258149) (lf 13423370312)) (node (node (lf 22542605918217) (lf 13422411848) (lf 22542605918217) (lf 22542605918217)) (lf 128106595131529) (lf 15906709713) (lf 756690504405811228)))) (node (node (node (node (lf 1597573) (lf 95667980976156) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 16912449614) (lf 1400875) (lf 1400875)) (lf 43435743043599) (lf 134705544077493)) (node (node (lf 11476770955) (lf 7896071241543333707806) (lf 11476770955) (lf 11476770955)) (node (lf 134702322458773) (lf 7674737324360576057356) (lf 134702322458773) (lf 134702322458773)) (lf 135804250415303) (lf 3326245)) (node (node (lf 7822230218758660702340) (lf 7896071249239915102252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 104466222563498) (lf 8560181044298291658772) (lf 104466222563498) (lf 104466222563498)) (lf 16980353237) (lf 3342697)) (node (node (lf 1288081174635470870) (lf 117659824472116) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 954873085387358340) (lf 8560181054193896308774) (lf 954873085387358340) (lf 954873085387358340)) (lf 16577798375) (lf 8264898033328603856920))) (node (node (node (lf 4630814725) (lf 7896071240443822080028) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 7674485120582419595272) (lf 103915460010125) (lf 103915460010125)) (lf 15034097864) (lf 8389566573)) (node (node (lf 94568470126724) (lf 123155906297886) (lf 94568470126724) (lf 94568470126724)) (node (lf 101717107859607) (lf 130851414065166) (lf 101717107859607) (lf 101717107859607)) (lf 48934106505241) (lf 3211577)) (node (node (lf 100615985488007) (lf 9298167914032467279916) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058221) (lf 127554355527716) (lf 12685058221) (lf 12685058221)) (lf 1843297) (lf 878297595049787416)) (node (node (lf 88255274378863047984037892) (lf 12214452278) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852103) (lf 130856380121176) (lf 48933703852103) (lf 48933703852103)) (lf 15638241449) (lf 100065759117336))) (node (node (node (lf 4764852231) (lf 116558702215196) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 114358336749576) (lf 131403384971407) (lf 131403384971407)) (lf 102762974726248130400632852) (lf 25770590272)) (node (node (lf 5435940873) (lf 92364211847208) (lf 5435940873) (lf 5435940873)) (node (lf 35737953542169) (lf 7969876223440722624526) (lf 35737953542169) (lf 35737953542169)) (lf 123709622395033) (lf 3375437)) (node (node (lf 48932092846101) (lf 8265042160611307880494) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575583) (lf 2015350) (lf 12953575583) (lf 12953575583)) (lf 1876163) (lf 1008913529518686238)) (node (node (lf 96218610196615) (lf 1008911876090347584) (lf 96218610196615) (lf 96218610196615)) (lf 114912455614661) (lf 16980484269) (lf 6346391615862070296604))) (node (node (node (lf 2751668233) (lf 7895990176750040891422) (lf 2751668233) (lf 2751668233)) (node (lf 31339638579237) (lf 78074720927756) (lf 31339638579237) (lf 31339638579237)) (lf 9003002017000365523092) (lf 3424537)) (node (node (lf 46732801187861) (lf 6715425585324827770924) (lf 46732801187861) (lf 46732801187861)) (node (lf 833265998702641304) (lf 129752305074196) (lf 833265998702641304) (lf 833265998702641304)) (lf 1827019) (lf 3293529)) (node (node (lf 1286173) (lf 8264961099116549947444) (lf 1286173) (lf 1286173)) (node (lf 12953551032) (lf 135253218738246) (lf 12953551032) (lf 12953551032)) (lf 15906709733) (lf 123158389325902)) (node (node (lf 57727112241161) (lf 138551887888456) (lf 57727112241161) (lf 57727112241161)) (lf 8560226109437932765320) (lf 15973810384) (lf 92369446043676)))) (node (node (node (node (lf 1597575) (lf 7896017197248293535772) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 123159664394326) (lf 15772000427) (lf 15772000427)) (lf 100949364644900102929465358) (lf 1103514964915290292)) (node (node (lf 1155085) (lf 109961766567966) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 82472901722126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 118211661586583) (lf 3440941)) (node (node (lf 47830836387863) (lf 109962706092076) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575901) (lf 108861718052886) (lf 4362575901) (lf 4362575901)) (lf 6510338135) (lf 3277175)) (node (node (lf 122056462221454) (lf 864791189248278582) (lf 122056462221454) (lf 122056462221454)) (node (lf 1630279) (lf 114362363281476) (lf 1630279) (lf 1630279)) (lf 16040911047) (lf 7895981166252251250712))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (node (lf 846771849111306380) (lf 91268592222216) (lf 846771849111306380) (lf 846771849111306380)) (lf 16309199059) (lf 139104597410012)) (node (node (lf 5301985295) (lf 8264916056523206393896) (lf 5301985295) (lf 5301985295)) (node (lf 135801968320663) (lf 9002758783581515202574) (lf 135801968320663) (lf 135801968320663)) (lf 12691792317210438565912) (lf 3473723)) (node (node (lf 7895918115861830975622) (lf 8264952088618760306734) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091053) (lf 108862791794726) (lf 16980091053) (lf 16980091053)) (lf 123710025179345) (lf 878288799225069596)) (node (node (lf 125905692598437) (lf 9298167919530025418806) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166964745) (lf 7969930296323065118788) (lf 48933166964745) (lf 48933166964745)) (lf 15906726091) (lf 109961363914776))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (node (lf 1071952929991475342) (lf 130851011411976) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 134704470319301) (lf 3514795)) (node (node (lf 149538950201356) (lf 963862685006020648) (lf 149538950201356) (lf 149538950201356)) (node (lf 106115288719541) (lf 9002902898769591320590) (lf 106115288719541) (lf 106115288719541)) (lf 1008925627771322520) (lf 3539277)) (node (node (lf 84122774184073) (lf 1008901980485681198) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564855) (lf 118759604551736) (lf 1564855) (lf 1564855)) (lf 1990891) (lf 878301994572759086)) (node (node (lf 127005875364007) (lf 116561118134336) (lf 127005875364007) (lf 127005875364007)) (lf 128107132035271) (lf 1958123) (lf 711654508132024348))) (node (node (node (lf 79791760605869319544422404) (lf 810734799445983262) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325255864357) (lf 81373255860236) (lf 64325255864357) (lf 64325255864357)) (lf 65426915254343) (lf 3440925)) (node (node (lf 117108525670547) (lf 7896017206044386557996) (lf 117108525670547) (lf 117108525670547)) (node (lf 499763) (lf 8560027921910960783380) (lf 499763) (lf 499763)) (lf 6510321741) (lf 3318163)) (node (node (lf 1279072875734867980) (lf 7896071253637961613364) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1630403) (lf 127557845188696) (lf 1630403) (lf 1630403)) (lf 16443613413) (lf 15033983072)) (node (node (lf 128104447402149) (lf 1008922871206674508) (lf 128104447402149) (lf 128104447402149)) (lf 5302231115) (lf 16577896691) (lf 774704902915325980)))) (node (node (node (node (lf 1597587) (lf 819740899189112860) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 76974940848136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 53331750412365) (lf 13798700558169410289718)) (node (node (lf 42334217805837) (lf 10603823134) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 91268994875406) (lf 65424767508519) (lf 65424767508519)) (lf 9076798002144061571270) (lf 3408175)) (node (node (lf 100615582834835) (lf 1008900880974053420) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107765) (lf 135249997512726) (lf 8389107765) (lf 8389107765)) (lf 6376054815) (lf 3375485)) (node (node (lf 303139) (lf 8265042165009354391606) (lf 303139) (lf 303139)) (node (lf 963880284776317062) (lf 134153572876356) (lf 963880284776317062) (lf 963880284776317062)) (lf 15503777959) (lf 7895990173451506008088))) (node (node (node (lf 11074183301) (lf 1008892084881031196) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 108860778528776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8929188018558074372242) (lf 1139544861982818492)) (node (node (lf 783713206178758790) (lf 95668786282536) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 114358739402766) (lf 1515577) (lf 1515577)) (lf 119311441764553) (lf 3440961)) (node (node (lf 1253401) (lf 8264961095818015064110) (lf 1253401) (lf 1253401)) (node (lf 4362592311) (lf 1605700) (lf 4362592311) (lf 4362592311)) (lf 123709958095064) (lf 13087506460)) (node (node (lf 8412526040113757855906) (lf 105558351380544) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120437257) (lf 8560226107782356140102) (lf 44535120437257) (lf 44535120437257)) (lf 1071986469458493610) (lf 1008889885857792024))) (node (node (node (lf 13355835527) (lf 92369580261406) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 8560172030501967134728) (lf 3691421747) (lf 3691421747)) (lf 119311307415701) (lf 3375377)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719513) (lf 9003056021156922195982) (lf 106115288719513) (lf 106115288719513)) (lf 778323) (lf 3457359)) (node (node (lf 119307280507017) (lf 11677581358) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581121) (lf 114362363281476) (lf 1581121) (lf 1581121)) (lf 8929278100447367282850) (lf 13087703092)) (node (node (lf 8486322021408760414342) (lf 9298167925027583557696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 119311039013061) (lf 1958063) (lf 86871887822876))) (node (node (node (lf 110512261111941) (lf 7084369466302363254814) (lf 110512261111941) (lf 110512261111941)) (node (lf 93091568025198314593337364) (lf 108861046964236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 103367511432038939215151174) (lf 3408159)) (node (node (lf 99516071190661) (lf 7084369473998944649260) (lf 99516071190661) (lf 99516071190661)) (node (lf 417835) (lf 7305739396888977145876) (lf 417835) (lf 417835)) (lf 8389369941) (lf 3473761)) (node (node (lf 120956816359564) (lf 954862082686812212) (lf 120956816359564) (lf 120956816359564)) (node (lf 46734412161093) (lf 101166076067876) (lf 46734412161093) (lf 46734412161093)) (lf 16443547813) (lf 7895909108658213191704)) (node (node (lf 128105521160357) (lf 15033172044) (lf 128105521160357) (lf 128105521160357)) (lf 42336231399437) (lf 1108019665060905138) (lf 8264916049926136627228))))))
set_option maxRecDepth 524288 in
private def p21309 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fc61a98bf0984b13a424f4c0f805a30946078386856f069415b8c2c8acb159463a43d5834a0f52247c59b091d325e37d86e38e461b8a1c3c3710aca0e1a610c67506c912662fc84f101ca10fa232c06518411166232845883c301840d282b703c10f562ce83d4892b126424a445588aa13c21d0c37700b20e8264ac5250a811ace39486b306012f5e1a8836a82c7058c01980848dd30d445eb43dd86ee16441ee83a088e30694374446d88da13a4238439386ea0e4a649c51102fd32461ba803d0721125624a84f083bf06940ef4c8f86b60c3a1eac2b103bd05660ac83d48397199433f41a18342163415181ca991b15c430b40038b26000a645c35d191314b40cc448d891a12242784c2f80ca30ba643c435094532162fb857d0abd0e1e223838697c30dd45f0465d8dee1972641c03118b930f60cf8c3c99030d446044c7f801a002409a4c7d801204da1cec37707390a6602f83a0852b0a641828294948f142438dc5230a791ba603286e88e2b03f4288846a891f123c1ce461d89ce04f61ab8644827304f400981388b0f0b3430c45638b0e158c2fa85a10e0e1c6c38a861c946b28c45238279146918663d482d312f5037e06f81088c2b18642a6861498f7142c216854098f30c0c3234c778e4a1a66389869898eb16242d14c7384220932638c2b70566081a22cc45909e131be2fb861298db17dc2be861298d70c0c634c5270335319e1a982b898cb037c09b46db8da21c8c36d4c638ffe027441f4c61884227fa0d7c19f0052088c0d74c5f8b6a174a62ec08d0151316e2fb861697ef2fdc2784c59834a07862ce81e08a8b030c10a808d047d150e2a284e70a851aae38c86aa98af08e41208215014d315604680a698a710dc2ff4c51811a0302627c1a7042a0082626c34d06cd312e00a855e989309841874c4781ca122421f4c458026006406046e58e321b92366c71b0d99310e5928b4703d22cc2620c19f035d30fe02a80848bf317e42784c3d84ea159c01581b0984b15941e085a297c7183431d46b181be042a357c3f709ee1012337c1230a560672057c52d06ba191a055c0ab001602ba2cfc42b01ad16161aa8be2879f14a431486448747190c158825a870b0d1c08a818e87070d2405c819086df1824302855e86db0d4429286450b2a0cb4285863d0b6a031a147c52502230d44323410d8906194c34040c78c7618f42fb85770abd022e086800d022102261b7830306d901b60458009011101ae020838e80d310f400f8013094612842cd83a0809b16ec1fd404b812202a2023c063008d012638c866e808f0ddc24e859b074501161ad8648800b15cc1c64003834a0abc0fd81de800301345a08049162600040258047008a2a845988b4b04a2000a000c0d100022d0a001cc1f0b3e0ddc0638133074500061bb806b00d201b4025804d008a2cc42cf8669070a0e8c61b8b47168a11cc1e78585167e00140008003164a11042228ae3169a037c01f828f021e0e0c0948c2489730d5c321446388c2134a22bc45708c613c2003c5f7056618aa000c007000212e231ac269061d126e34486ae892f2f24420809d10010f5606f813a873f1c44358438586ee0e7a1c1c59f034a0ddc035806900da011c0228aa104a219a461b83a316962d1c1ea84730936127424b8b45169e0e142008003000a2d245718b2501be00fc2bd802107060254220844509e22d3431a828f0c3130ee21a84f0983315e41c6471d842608da365c58100860e42078c6f70d95000e2238003000203c2387c6eb0d131c74344468f8bee18aa1cfc49107aa0e7a334c3d70ca3164461b40058b0a159400280011832168c04e870f035e19443474383800e00042b28585070512e62b283838b46303c1c340f189720e0c375871d013619a407846ed8e221bb261cc377073d30de1bb83a0986b165c2cf8254985f0ddc61741b5836a008233ec51b0a422492082c1050cf930ce32a8682870b161c1c24c3183c216642ce8648985f167c1d04c2d8b3a077a615c1a503c130a606f81348db31b64082c7290df103de08280f70041309e1098258984b2d0460f8b30978f14445e34c2386ee0e8a610c3770b3e0e8a60fc1a50b3e078260ec32b06d5306e196836a983316141c24c178e521b62335c7110cd530562fb86108dd3167c0ef46e78e521b9a36fc6650df5195632a86de8d2b1c8c34a465b8cb61b6420c46538ca61ba2609c32b03050e0e003800107061b2625c86c90e3a1baa608c6a70e3219da606c51318190e1600380010aca0e142d18c0f8d921c743844c0d8672060a605c21304a930261728bd4980f0bdc1544c05834e06a41874c03842608f2600c30704a92ffe0298087001603025f2c33f17c92ff632a866301ad19d635e86658e4619d232bc6570cc92fee1768b3c97f306cc197823697ef03940cc4bf586f20dec2784bf385022fba5f8c26117df084c197830e97db141c0ba4beb86622fa607d818097cf093417f82a897cb097c1544be3824206625f0c57d07251b160598aa0818b031400880c68cb3196436246a58cb21a92350c7130d411a76394869c97bf037c0104bdd886a11aa390c7230e412f6e35d8bd98e5219f2342c7030d092f5e1718bd5864e0d9a5e9c32f04712f4628c851b114d2f3e04c8177179b035c5e5c6750e4619825e4c099013624825e3c0fd0301) (ReplayFast.packedGroup 6 0x19ac06c4c018a3e045c0c7436998020da26c2c5270a81360e296835d0c8936061fb84fd09c90ae60908355057135fe1868305036608e26bec50702ed334e282809b01ae197c3308bd90da2334c0c84d7b813605da6bcc35b0bbe190a6bbc5210c8a190419e85d519ba06426bac1b3041935ce1ae81949ae30bfc19f8c4b06c90c0619f821106ca0c04625c29b049108ce01d8233034515ae5598ab503ce28aa13cc1170232221a110c017189500b62b6802c815b08840564129825205a2079c56b04f203ca6b7c031010d35b626784c5073935ae34c86c09ad3100447343ff87fe1bc22b2c3ab0ac90f7e2bc83df0721359e2a885d29acb0e942a3418d822e06325f1c50f06662f8a6b1c09f02ed35860e682e10415357e20f84f7013e05dc65e8d529abb15e42bb84668d7f1aac35f4d5b8b7613c26acc4fb19a9355e60680391a5104b609681310041355621a84bf08d1354e27b8d0c9aa3172c2e3855e9a9f181c305855e9a9b01bc06d413386aa14ac09981989a97154c2a486169a9313ec6a04d478a56048c0cc4d458cce1c12115c07301b5089e11582f9044d350e2608d329a830c8404c817697732ee453483ad177d34fe0e682569a7b16dc0e24d3b867218ea69cc4330952113a688c5131a2134a62898d289a5b0c5469c43fd8a2634b212dc4e307fa113212bc25b0616095a649c0fd19251c9e19887269a7308441144d3788661bc269ac5df1a6134763148d1c9a6703f42344d3186b6191a697c50d17d534b607d8d289a57142c64a4d2986720602693c6d30d0534961a682549a4716740ed436786a20d9a690c32d0c79347e02e81d89a3b04a415e4cc78a520442393c0fb02f91a9612686a5082d19ee1908cc70c0619ec39386329a3703842fd843e8d471a8c1264d198af606fa351c6850d45345e04e8406998314246604d158d3a0932689c57f0af618fa319c5c50a0618ca688c3390c79343e19c8bc68d2f08a413f86a70d2d34361fb84069a17148c2a04d0988c21352683c1d518cd341631186271a0717342e4855e9a030b741b34cf7866e33da67fc21306b6096267ec3f7080533ee292853e99f31aac3404cf78a16337a67ac57d072133ce2cc81da99e3177c1ad825500ba0962677c0c5158d33b62bd81c299d70ca41b54ce981f60a4a673c329199d339621a84a0854f07241534ce38a46131429f4ce187ee105a356c6a10d59337e2e7863c99bb30cc20b4cdb8a4e161266cc59b0739335e1948bd699ab03a40ba4cd389c2101a668c1070301333e1a6836a999b0d3412c4ccb8a1a169a664c25f0d6533062918cc0998f0c6c27e809f01de05e2662c5090a7d330e1748088983b0d4460e4cc1897a14fa65fc59303b51a9635286e0997b1b4c33c4cbb8b360e8265cc1c509e119b6332866c97ab0d2c16b8bd4996f15d40df4c138a1a304a65ac50d03052f7e0318c388b730d2c2dc459f813a02cc0c8859f0cd7198c34142778cd609dc24d45bd80b62f7a03bc5bd061d000600080768d6f093435086b699671494322458180be31d2245c58109150abe295819a83ef07dc0e1406180c20abc0ef4cb1807a0e3a021c58100860e52026c091009916f62de821e995f155c2a586168917010c1c944878916121c27840f381e606c2656c45f00d532ae2b983e11921326e0fb8c9a87a315cc1e8466b84ee19aa654c0630ca1329e2c88ca68cd715ac0d8449b89360b52079c66b01e5329e1eb829887a30f441c84c3f82be30fa652c29d118d00b601682750361328e2bf81c29943139c2514c9f865e300a29ec4ed0a79327601a823a9937164c2ba81df03ba070c5f881c0990b0c2c11e4c79806e0f8c0434c4780aa057404141bd806a06f21eec05907b919ae335868a88b71664615445588b611522dcc2df06cd023e2dc808e987b09a46294c318436157a5f2c47b0c3d2f3e2de808f811e087a5c1c34f06d52dfe1ab830e855b0ab409d4b7b8a1211a2396c35d0e5314b40cd4723806e1c0e2b983908b67163c2d945a7865606022d2c70316fd151e2d385470b491c6629381968e2f016461c471386aa31a2388c50d02fd1c0e5c181ed16f51c062cc81dc89332fd424c43a386ae0e8a363c321179d1abe0d28c308b0f0dd4642438986be161a1b6c36d051d06b620f86ae833f067c0d641b1833e06c21b8c37107110e6e1608be486e70dcc1cd438787820e1a343c6c70d0d19ee363867a8ccf1b1c33346f78e061c0236ac7030da919c638186708ddf1bdc37746d38e261b4a331c7130cc51a9e38c86a68d731c8c35c46b58e461ad2368c7230da11bc639486f08d531ca435446f58e221cb2379c7110e2d139637a84e48de31bc427246b98de61392180c6b906011ade35b83008d6b1ad41804a47897a291a14cc377053106be2b481ae983f0dec62343798a4a31e2026c37900990e0e2908382983307c461e406b86ea01aa1fdc375183100161ba8004843f069c10f41dd834a07720edc1a503b507161bc83fa8347068c0e241c38346070a0dfc1a3037d07060d181c083b306940ec438f86ea0e3a1cac375072909ae0d4826a887f0dec21f41bd834606f21c8c37507210e361ba838c856f018415b400380c2000a607c357079d01960328c1e8d970dd436542418782303a11dc23b060e09021c3c02d070d326602c8c758b2e30da616c5791921)) (q (ReplayFast.packedGroup 6 0xa1c6fa4da7833602346e2423f86ba14b42b180af0377176c2eb832f06ba14b40cd8dc51bb2023419785cd037608fa6afc52d0b090d861b08d33815e374264fcdcd125a214c699867e8ac7066c0498dc486c337442ea835706c2158c6f88b4992d224b442983410e4308443908d408ac70d5c1308331061e083c2ea831912d2282c1a080b7049a2d2434f43618a5a0d5c130832f1b8e0c3a142c3610bbe067c4c885631bca376c142892d193e07ce69888af1416214c28a80b503e6350264fcde5066203ec64f4cd3913a27c42908da6993f376c2ef83191a6226d44578a0b09ce145405a81850322025c3418bd90cc61aec06b836508360b1c70088de850b0e941424c9b89ce06125f7c5b11abd158e2ef83a51bca376c142892d050e361c35d8bd91a6226d445787c90a2a0e12143c9b505921f22142c5df06b60c64197821319fe302c1428cf118a21c940608bef17f208dc0058de9050e2cf464d859d169a0b1c5a38563169d1c962ef821319fe33c46288c9f17f217044688dcb11b21fb46fb867901361b4c68642858662177c1ad821317de33fc6788c51050a05f21b0c19f06c2264238fc5b11b610d862ef8d31015e14545f883610e3e1c945ec86d318c2334c6d3c89d1b4e27c2669cdaf141531864348da712490d862ef8bf1181e02bc1308361125a27fc31985c50c0222bc5058c6119aa334a1b0c0af125a2cf44ff8361142e22bc50587c91b5e349c6004daf8a0617146d74e0598a22fe2186c341068621c2142c32f061a0a1411b46af8d5e01743944c31859226925fbc9ad058e23623aac30d060e30c205dc0bb004117fe0cc8bf70275099613285fe8ea71d4c3aa855e8ce319c43614e03920a0b243cc4df78a06141c41f426384c600820cfc19f13b934561c183490d451c8668a86728dab084419185030b8a02746cf869b0daa1c82150c2490542062a0f9c1f30ce51c8668689ce83e72f640c8419f932207cc390819e9beb0c646fa4df390a61af4699c6651a811c8639082bf1be61c842f085b50ba615ec69982e705b6237c6798c429a670afc18c8df71a660bc26dac6271b69334e42980b50686334a700c5b10bdd1c862ef835b1a621c846ffc0ab1bfb29e46fdcbc910a537e632b86c29bd309546f482589bef0b646facde106ca1af45a4c695169137be1ad86270c4630c66028c31061d379e4d680b51109376e1a1833f11091c8627383310302060c1418039061e0864054419f9322379c6ed8319057e0b646f083650d7a1c842d883a51bde14b41ae819f1b052d264b4892d13fe08446cf419f9692066431781e1033e18cc4ff4ddb9bb60afc6f9c0af1bdd37c605887291b91376e6998cf31bb537be18c83d69bdb26b405b893e9bc30d046f04ddb91be26d46ed89689a670d5c18c82bf1a660f5a6f5c5b10bd5379e6f28de69b4f0d0c6d34de980ba077a6f3c5df0bd634c46bc85ad0b5214a46f3868f169218bc5a64de786b60e8c158862304aa086410d8221018137962ef80ae9a3f2a8446489491332347c6edc1c916612a760e48a9e83e707cc4ee4281836608220f9cddb0501076654e8aad03e607a451481d9153d378e53c8b43019a2a826f0c33f127d37760688a789bb7376c6ee4ddf8442157c00e80c29bbb02bc6df8cff1b9d36fe062835b042636fc6788c509bb717342e4832f0bc6177c2ed8dd9018a37246308aa89bb314b41ae819b1b8a301400e80930abe375e132830e9bab046c0c5484d909a08144fb4dd38a9a152431543d792d237341a085a085030a041eb4c6198c2282a6e8c0c51b9f2a846e4cdc912ba02d44384dcd92d2282c1c188ae9b97234410287ec97e706ec11d43d797e617ac05785ed018a0f5c5a58b4115421044505428197e60c642ea82809b9302cc05b88a49b8f08546e2c1990336016c0614281865e0afc4b48a0b068202dc1b286bb17b21a741c1824d115e083c1ae828097e70cbc1ad821317e608e22d0cbdb06c9158600c813a833f2d1c5988b4d0ac2162c14585a118862c943848689033d370e2fd855e9b83014c6b941d980ae07626dfc213065e2fcc11b4dbd8126087a6ddc0b50a420642140c23905020c3a6dcc52d06ba19226dbc107030936d6311855e9b6702dc21080d881ef144407b4db1839a02041054daf813a34362108d0c9b3f17146cf4d338a5a360c1598198899b13346994dad8a3e06426d5c343032136a608a818a9b4f02d40c84da5816e0932668c33119a1368e08d851f031d35062838d409b4317642f54d9f813a08a26cec229080e366e36a869a9b3309346cbc69d0d75365607d8331030935d619881809abf02046ba4d4d884202746a645d98bb217742af459f8692167a1b4c34d06d1096e26e825a9aa70c846af4d1d86ae34726a1c4351a8533a620f8d52831b147c0c64cd5866233a2012c31d19a900060128000855b038c1564d638642358a6bec3251af918ce191863299a314446684d938a1633ea0fbc57503ed123e1bb848e9b230d3c6344d8f86562f1a119c57b046534ee2898d3a8e470f9c3914d8d869e351a6b1c5051ac5362e2828c211ac5362629384cb0a7d355e0c18d57015103de0c08183011a03da0e9c1d300a60822633c1cd18cd04f6292813c9b0f0c541b24d7b8a023502102c5051af5073e0e78207040a17840298256821b04340c7466b8322) (q (ReplayFast.packedGroup 6 0x19be2ea824c8c9b27b42598a128c0f14446db45c380de01c4466423f816e108c06c422b847e2fc4115423f847e374228ac06f00e61ed2268c52d06ba1aba1ebc2c9136d0e5629680af1b0606640cd85d50c36044c0588be6870302bc39485d50162093215ccc550062082214dc26106aa0a6c18742a18f920b4c46f429b8a5a158a145c2f906c9098e0d9823a835302d434d4023804603ec0d48d29143508866c38d6b1a5907660e5820483832fd40634121813229e207fc09b1799008e0d4802305b603fc5f8835304c2177c6f28d791a62188c31384e702420ccc31e8c05061e02ac2e385cb1aa2086411087530e7a1d3c3b780c1013202d453741219bca215449788b1141a0d0c6dd867f0cca358c50040238352008c09082e703820afc2ef8de51a62376c273867d0d761af45ec86650da20f5c50d831506662f8c31e884d19a619bc2e0809d09fa3434423412180460afc0d48de1024219f435d86bd0cca098c0ec8be3015619bc6318a7883b337844db885512d624bc458831704220a82090c1a900460b9c1978de1057e04842e786390516134415c87ed104a203414d81c9018a076465f8a9e85730c5c1b286bb0d7a2f64332820519a504866f0885512d6134418b88b106ca1aec5ec8383141903fe011826101fe0ae419980ab024203146e48dfb14dd0af60628dc919a6026c537412186ae0484057830f1ae6085e2eb8dbc81ff008c130832f0572173c31e863901fe181c305821709ce0cbc1ab861d0c8e301431385d71bbe373a15cc1a91435085e09082b906aa0c3c15e859d042e08840ee4023804608ac6ff4363810210ba115c2131bca177c1808cf11c0a33fa011c1a904da14541b18e011bee214c4b4864d14361cac1998be30d12284c11589ff0cf2026c34c80ff125a02ac1088d2d044a17042e181b10c72008c1c0860b072a29f207fc3330366173c62b8d7f01fe0a4228acde1035214541318e0e854302cc15042638cfa02bc2ea841317c6098a33ec3651b0e0c5c3ff42638d761af434e86650cde203442382630ffd19be18b884d040a35ec48f4413925e104c6cb8d868a2b06a470784d1865e37841ae80af1b0630142eb85db09a2173c31c86070c1637c2268c855062e0d9435e8665040a2802242c3170409104e4b5892f141a098e1088da48457104c42941a983520b6c17382bf063218b4136828513da26d446f833f06ca1b04331848510a60cc407d826309a2379411544d183e63722242c319136a0cfc1b286bd0cca104e10289fe84c701cc06c842913fd07ce1ae852d1c1107062ef81c11b7e33fa0e0c3590426177c6788db907aa302a0ddc3431b7506a60f981a9037618b413682850826098c1a982610662177c18782190382319c69f8125018107061308cd5066203ec148857f008a003c0e04413837606a40f9862d04da0a1413180fb1bb60cc42ef8d3109ce06145058097115e02d46dd86830cc6035c21189ec8457376c2ef8d3109ce14542948185012e08ac20989ad17ee281c1b2811b17b5104e6ed80b51b76267c3418bd90cc61aec06b836508460b1c466422b9bb6221442e822b058e198c36083648457225442e88a5084608aa1ebc8690cfa3182131c0fb06620d643938be919a2351c273819b190613440b641f3835206ec6f285df125a22bc1a181f2839f34fc12a8219018106a60dd8213065e0f5c07d8777082606cc5fc8239039e0a4405080a30352098a209cbf106010f5e0dd831917e20c040f18de50e490c06109835b0bbe35e46f4859d18150a865ec869d05421aca14dc7dd016620320ddcd330baa06ec14d8dd106ae14b40908e091ae602c45a4429b83760c046f081bb1a661754316826d050a14b41ae8e0907ae02c46f6819d0cde044c14d88eb129e25744068965084635041cc851d0ce6305c373841309c6121430d8d8285370c6405b8e17124a19cc33282110d3a1acc35e824b05360d921ebcd3306ba14b47048dc7037734cc2ed85d50c5a09b4142832f037609841ab8d1d1b620e741868dc9018a2a9c1eb894f12ba0e644b243d7954e0c3c455820f0d4638720ddcd330c5a09b414281bb12d203146e4832f0baa0c6445783d713da282c68a8e010846083c0d98abf0bc608e20ddc1bb1a652ff61ae80b10e511a6e5fe86828caf035c32b869a9c3b36b41c18a069157225445283991155386e4348d410fb938664758d411019381e70389049c2f24946a088469c2b108c709c3990829267e4cf88851c2623125edcbdb031d37d6354869d03920b1c6fa4e1380e619ac21189ac9c2305b40b48055010d382e0628aa09bdf130421a871485ff0d240c840bd84920bfc15540bb817a02ea64dc0b5139d0116130833101f63354148857f1bde0704022803b193536b605983491b5936c61ab82b902420c3c6b982150d0b0174061436193ba0a160cf8991050a0d846d88e0b0d0937366968bef8d3219e2342cbef0603372418c892d12d226d46e6868317b21a1435086bb06012fbe5f78e011c1f03146e48aa29c1b02c46b94e0b86ba14b411f8e09015e25a450585d5016e2d22704cda70e4d381e6a088249c03237c6fbc2c7136937d615382ff049137c63158ddf0cdd376662b80090a8906ee1ae852d0ac606ea6d8c2851322067c1b08db11b97372406282871545371e2ea8b489b6326441428361047e) (ReplayFast.packedGroup 6 0x2ac53c4045811e048409782870046056460683330456177c6988be309ce37ec16b863b051a01120acc121025e0a1c011818307ae2cf2097c023024a023a022c04514ed04961a68c1a8243320459840a98b62083202ec25904aa017462840a5802200240544083803a003c052405b86661834287863e808b29f43e44023811e379450d8283010609b401182db05b2067c09040238506023c041835304c209b401185df06c201140e68c67057609540ac805b0c520c1c10d813718ca007c11f8db4808b01b4150841280470a0c047808306a6098401188910bbe01146338125025d0116011826d011e177c3b1822b1222232402289651062026464d81ec85072f540414121857a1aba041c12119a2020c148826d0506067c26b8b450c9a1f22141c083166104860418291057e08ac090890513320a0c70341218522020c15f822b125a04844488e1b0507376c33a8d8682430a0c1a38df31b0d020e14882e305ca0c9c115892d072a0a4c51c81210106014c6f38aa082430a4c51c8825053604821cac2e505c622bc46f87c9022a01bc589872514710a461ca8291167a0a1e14389dc85070a0c4184413882628ea1cac29100462244011808f0bbe0a0c4188beb09ce34c2141c99904560a0c48842d7815637ec53d4291811e0c9c6264283919a3502110c33f06c9073e2ab85510c5505660d381a504a904be0e681ce80b70754683805b04ad04b667c82a48257074412b40db825e04ac0104093868e36ea047c22b01b60afc049826105ae056419981ef0a2634a4606828d012e18fc2e0808f061e0cf409641ef845637f40c1c22b0155056611580db01260b5c16c82db04da0af451c806d033e05641988083115637420acc29b03de29e2049c22b0126199c6068dfc825b27744b482211259024e11580db05220cc4333817d0306139c08182831ba20d7439688950332301418781590126087c2ac812c852308ac34f85150522199c06d82bf04da29e40f7819f1ba214b41ae88951b8a002c0428a390e9e378433e86bb0d7a1a743548665072a381a34fc32717ad199e6e8852d06ba369a2e1c009018514564a4896b10190af615e819f082714542e1878e87af2fb469d42bd909a1f2a14dc7b50062004405242938f5a01bc462429181b6008c1738b4a8383144c68881c10b6a02ba144c1131c190a16455808482ab039c0aa420f8d020546024815081b70af406d8d110a260cc42e38bf70112083c01182bd0662036c69d8d11045634a46068289011e0c3c1ab8dca841f036c15e8d110b8e0cc42e08be30a2602241158761129224444ea89c5038213f404e8891139e0e0c6938d0c81b7022436a802304560af413689e506ba02bc2ea820f0522036c6f087cb07ae104a06dc28501b50a46198829a847f0a442bf829281b7036c1088341085e175411f824d016e37b43df89f10592277c5c8423f862a1a7c35086950d82367c3dd8d8681b71e844ae8957129e36bc210809d00e21b5c33380da841f008c115833104da24bc4758799124a0c641428341016e2454038823f0cbe198c34e86c1049a0d941078c491c05279604486d5057a286c0118dc9018a334413682851426135c3e489ed09662aaa3ddcc310f75277e210842913c91b5604489df045624444a486d51389267e28f84a9133d238604e85c5044d213603788e08cdf081c1068057185518ce31989fe857b214c4b4866f06660af45f186390b822e2c190809904222134114cbef0451281e0e382ba8cdf19bc429496b86be008c115826d12d623ac70c80990ce619e45ec866312d61e841af8a0706c21cb44a780b100e2034a503c30d10e236ec4ae49bb85920d923d8c05b0269120e19383668703147460b86e7082e138c24142bd90a619bc3068089045602ac4b48b8b06420264108884d188e19e43328bd90d3a1a6435e82290b821ec4011834117d20d5c1c082bc8f630ccc31e84f3138a281c3638421139d19be04489bb04da25a46258b8b0f62286c10880991a820d840f686730e9e02bc34e83410cdd1ec650d822b193d1d3e3a787b0989702c43968dc8937708ac136802313be2524488850706c226ec50386c70846273a319c3230c6631dc6cf4c478ce621361908d7b109908965f7822497f319fc34186b50d42312a5c5c22b12592cce1a78c0890ab07c45c545e98aee15c42f441ef925e026442a41eb83d628ec59981ef16b12fde1ae8c0503812fc621080b701ad2fb61468d2897d30a1c6f0836497cf10cc086c51f021923361a388cc97b72f2c06d466d8cda055259dc50116752d2e4a48a071a3d2d262808317167703ac0ba4b31804627720e0cd83015e14b42ca81c085430a844ee4a9f8166382a53eca1301d6214a0cec52b026206722e8c32f0c16174431c48cd8ce62f644664a37864a0812503c0b7139d26de1928bec933f10cc086496580e60d844dd48cd9b76273a458c3ab14c122ae02a8dc0914b072452448958332016c0cd408381061ed4019817c8fff2cc4550824716951ed601880828edf00c404241f5801602fa0f6cd7d1796034a0f5c1f503da07ac52241f5967607d451b47538d5219ca3a7c071137504ee02a813a8e7b33cc691864283bf015c0ef42ab99f20aaa395ca8914a2032c56045a3874a168a393c05718b1116e02b845a8e4b31fc62346af80da28e2351c1150551)))) (q (q (ReplayFast.packedGroup 6 0x95c1ea855b860e0d9a236c35d0a5a00746f28dc481072dbc3b28291010504d66c18c711ae5020e66180170aaa190c2ef8c2b003a030c2ea8bd7064e0cb42a7855b0c260cac1948083001e068c00f83750212378c39685e5026a1d24104808507d611b442187570e5d190e1a881110c8614a44f2475786ee0dec2528db7140d1d2628c851b0e991cbe29a86f917b2305c3a4872f070a37cc1a487568e931d343a487451c0b02dc1eb4e038a6a1b7c6334e01820a14d26ffc2b3011137f61a48cd48e6304646984557859606ac12f85568e5f146c398872f0e6637ee1c183f70172107c66e478f86921e3a6fbc735095a1dd26f9c1911b7602cc3ad4df1866e173c31c4cdf866e337a6f6c34106c937a61bf8ae69bcf1af46c34d15817234526f0c44515d5377e2878ddd8b9e348212cc5df04b1375619c81849ba315542ad862b1a8f0d746a34dcf875a2912263c52b098d372e2898bf49b930f5c60b86729b8f17146a947798c961de2683c0eb1a0d110e22185349b7336e46e1c42d0a85370623b8b1a9b7f148c2504db99b461d9a6dbc52909410abe1a782ae9b63149c6d2c50d0a7d368e5a283751b460ea459f4da386ee2d026cbc4e703012ece5d983b7079a0f0c5da4d8b8a5213c26c4c3a9076a297a6bfc3c114c935ae5b08b69075a290a6b3c50d16c922c61e288b09ab30d640cc4d57816206326a1c6770dca11326a0c35d1a730c9c1b54b6f8ed6107c3b84b658a4a2fd258fc5e704752c661958cce8a6734e45bb8b7107622da223dcb1b0a662c6223bc477162e11ec5b7447788f211dc58f444596ca2b9c2228af096cb11242238b649a7f11a467a846a9a7334e45b983b516cd34e61e383af16d534ce21289f297bf12445ef44878a72121a2bec57d17b909161a1831304be0d9412286ba9a6303ac0a88b3a9a4f149c1a781989a3f014c0424d0782e6340636f853499f30cb431c4c9789ea145c69c8c970a692f7628484bd17b926de4db81cb031d335601281cb1801334e1ac852d0e5a066408e80ba99930d6c3214cbf8b220e72651c0b919b9327e18e817483830ce40e044cd8a22133238fc2e10e3d326e1a38dd4823f0b8408f4c778a123622633c31d1ab12e2e41e84a710752e263cd84ad12552b065608b8b171131966b188fe98c30d0c60042ff81660bfa15bc2b7093d087610e85be94bb2ecc52e8c6114d5318e0318196988f311c23740e181c2042a303c3310c0d2eee2e7805a97672ecc5dd83ad178131861d58a6297670ee41e28bb298b713dc27a89c092ab13dc27a895498b3144c606808d1aad315e2b9839298a713ec27b84f51075312e45484a7115931261908d8a988f1b2c14a47cf81361f3a622c5491acd210e27c84fb09ee210a619c30918a502fe0058009017d30c64e389131ac620ca608c349128530165de8bc50772299a5aac30906060a5a5a5c033052d0aee4498b4b10bd03461ab8623057503365518b55019a29ea067c0d1019e2a040658a40819f03340678a1c97ef04140c740d1955229bc0688a2897df027404c87d696ff09845bf4a07940e1f1c25387c497db045c58d4be99686377451c4a7d94fa2762263c123098e12822bac5750b652ebe04d87f4972313e427b89c89717091c5d746118aa615243084b838f1612c44544b819512088c5c04b4b858e221a598c7b30962275a153c345054d27ee27c84f709ea27ea53ec4a713ad281e25684b1142111fe28b847e93e312b44ec4561802215824f2c55b0aaa18aa122c3490489277e2ad854f0c2d092e108824a8d67143c1b7863a854b045c1078c00848b2f6435486b303160914152429b85820a6c0494999988a09aa4b5c0fd030925962bf8612929f14446a1492f86560d9a0fac05303ea02123d8c57b0345038e071830e856b21343d840778032099c03b417d86ba0ce460281c081f3028c07c817c81c70ad4071422b867e08aa48aca791472032c55045c38016170a475c00b00120302466c5290c8d213600c8013017d1f2e5fa8dc309e11efe62d8644825f0d1c161825f025d038e071826b8bfa09aa3ddc25f063a084435bc3450d6d1ed630d87ad84be0a4e1a3812e823f047c14947a185be02223ccc2cd13b91e3e059866a8ec730cc1eb476183562c923a7c313062a23e235ac21106361ad2351c25f058a1a8a0b1c3eb02c51c96162827e8daf002c00c810e84bb0cac15e42498cfe1a0c35a86a104ba281c12446d586562e0a0ecc1d91b751afe16085a08d5f2f2c5f8467d836e08ea115c2c10455005600d8015017d19d600c80130185199e16282a88c9b0d146644559982200922abc31d01d2056401245158b9e023c31c436193ba0d844da42bb84d20aea13ec25f04f9135e0e683531815104e1ec808487af0fdc2108416873700c40534395869e33aa1b0c2c113210a6e5ec829a85f702d40c642d98a0a343216bc5c11a410af61a58d0085430d3c60d429b8d76361a0a8c1510ced0a4e1338c66849f0cfc6c34217849e085a148c2dd01110a3617d81131c1a093213dc57b04f50a0e34d8dba84f700d40e1422b87361afc1b241ef863a1404077817483db00cc084419f868e368a0c1c5490c25056633b86a704f504be08d851f055233e40c7408f847a08e401d8ca2808b0f6425040238456023c0118333008a09841a981ef0a260c3c10c8d568243) (q (ReplayFast.packedGroup 6 0x8446d78d9b064516d62fa8be4802b00542da475f802a1dda3aac01516d9003e00a800e8973005425c4745802a1d7a39fc0150ea903de00a80f6836b00540da473b802a1d1239cc0150f951ace00a86b281b7005406d40bb802a02ea399c0150e7d190e00a873a8bb3005439c4593802a17622c3c0150e65157e00a8642893700542c94449802a161a1b7c01506dd0db600a836c818f005406341a1802a157a010c0150041014602881a081bb0d6c1ab81da80570fdc5b7401b889200ac06e4015803600520d2c45509a900560d2801509362a8200dc01b06ba14b40d28dc4989f142426a4c4382b61c4235fc3130d7d306e1668c4897f3027c6e68d62979714245e54b7f865e2dfa5fbc52713ca371215bc471056d2fd66798d230c811c6e261871a97cf082c01a82068ebb365c0cc40f382be1d7206ec0dd01e5139628183f709c911866948d3b08c2364a2b7c5710ade18da5e5c4c9085a14ea543c45109e1102e2058a8697530d146fa4b65884a2d920b9c50102e52e4e1db8d8891630ef4458459f8a36167a324c35b0c910dde2848376970b15c4637474186161d025bac34517f117fe44a85fe817b0d1405e42f785ee35c2115c31304552dbe28e8e1486470c8c6cf46a3868e1a8a5b6c5290ebe19123bbc5290b6b0cb41a885b502211afe1a186bf033d069e30d8774834b06940d3877696cb02dc3974ae5863a0812559c09d1a592abe21f8cb881ff03fc2424a5988a2307a34dc74b01661a6a3bbc35b0eed15761a1855c93cb149469a49df8c3608c24cfc4c30a85230e28d838490ab0d0462447798a3214d23acc5131ba91d2e28d82fe8e871794621454f8a9e35aa398c4a90e61126e3a58743016a1d620a7c2751832053c24d474b816602dc3a547778bbe0952333c25f0ccd1dd616087ac8ee7171c3b9864709ce13bc31e83070b7d1dce181830b0c7a13ac2df44b98e7e12e23b8c625041d19262ef86488edb362452c476b8022002405344e38a0a03ac0b9837f0cf219dc36986e5080a138c22647699b9208123b3c51d08460e6420c41a99b7610940d447658ae230523b1cd4501b116d62da86448337175414740f78336225407b475f8c4a18842af475d8276003461f4229813208a46a4475b8a4a0d44322420f8a5219020c7c20f031d1d5e5ec83828eab149428586450b6a191a3a8cca307051d362868cfa8463045c4cf422d845a08c4187400f811a00e400745b58b2a18f42da80c68e93017c61c40d381a62f2c0bb47478a362fdc29a45bd96fe18aa2dbc5b701220712007c00f0b791d160078cd28d67003c35940db801e036a05dc00f01751d0600787548e7f003c6da473b801e341207bc00f01ed1ce60078d028bb3003c2ec4733801e3682321c00f1aa1164e0078d4e8aeb003c627436f801e0dba1b6c00f06d9031e00780c68abf003c2af4021801e00820ffc1ff0ae9161661b855103890f46334800907a1153e2a78a3f075228f22a7c3c3076e2d720fec037071d077e2c981fd03bd11f6019805502ae02121bbc435097a119a0b9c0eb02e506d6007823d047202340da42278356089a041cb1514760504572401f8f22230c16788ca803b003463e400f801e020a00bc47d16d1003e6dc800f098a1614321400f810636e42c28017003a2d9428485390a1a003c1bb80af0181003e00f800f02160074053873b0eda1ccc2a787688e6f0d6461347358a4a1902378cd291a1234ea336cbe309a5190e29286470c820d5c4f2461386ae191a2d2c52919c910362968110855b0ab418741e98b4a07a40f288548817088c5d4408381061dda204c3b1079629621bbc4090b0a0ddc5b38aa7081a2db2204c5850c26102c2048aae8c272aa42c2841116e9161604187771ace16120f4cb8503d22e4a2c2c0830eee003c00e80a70c26161400e80170bbe030c39685d50ed6026c39b87390e7602e429087630705184e3b584210ee1096e21980eb04b61bc22c2cdb9150214e429b8bf48ad70fdc66e455d8b4231822aac4b11a0d153e04d80eb14ed131e347864483231a6c0c8446d86a2306a231c4fb1c05110e26d810c86f70d1c08d8be686eb0ee452d4259967603ac33641dd8da61bfa0e0c4ad1c023182041c55d003e005c041846d0382372c19c8d3b0a2614a40ee81370ea20ce469d851303ba37dc69d852f1a52118c58d8775022e1cd20eecbeb178e277a064c35b04b1020e2a7873f010613ec3bc80c90ece368c25283751a6a0dec3a8851b03ba2f6437c8b6f0a690dee6c185851ba10dd63b383770a521dd43b883991681032604184fb01922fd429687710ea20d0c6dd83170cfe1994102876a8193005c1ba801d09ce143c69a8b6f0ed61dcc3ae87710a320dec3a880c903ba02e45ec8687154a1be42218d8086f70ddc1bd84c71b0616144f2454f810611b439f84fb062e1cd42a78bf50ee2143c28c8b6f07da1dca2a7c73509f614bc00f80170a5214b46fb81370eea1d4408b8343163633542698be30ebd11b63bc808287db12c429a86df167507763b8875107061d720e1ce010705020e5b785550a9e005c007801d010611b406087650c861d343a0861303ba1d1405b8abf156a07243a38bd503862acc2b581e9010e0fb4561472f89f61b1a321c01d002e030430986430d8a1d6a321c017003a030405a8aa08c270d442ef8d7904b2) (ReplayFast.packedGroup 6 0x35e20c0c0130012043a06dc03906aa33dc06d87fd00720d5467b812081b70d5401c80db1a5e343c68240db80720d544f2818110de031419c8c590552036c12683d585da2ae206dc0391a76183401c83550a4a036a0c0ccf71b62060469487cb02b61c62154c03906aa0ce467b89c3121e02744e6817d111e02d4290842103220cf439f424d927a1f1a0c5c341022a0aa40c5868317b2186c35086bb049a19021aaca1707aa0d54405886713fa24ac4288a09115a02d43bb48679bca0d541ea886710a1247628c83f71a390d564ec83d50072337c2738d3500720d544fe8851115a259c215809b0d350d566f88de506a920f604d875d8d5e12121aac0af0baa176c2eb849b06aa27f44288a0912ce146439dc0b70ed10f5601c85131a22337c2e585c713b21cec3ae892b1af21ccc1ea89fd141222b404e81a88ebb144c66f891c8e7705f401c40a3814600821aac3170626205a1a6c34303b1047628c83250ed2175405740f5823a03d43ae417781f21cea069c31d02ed00e650c80d3125e05bc01c834d19d620f20b6c03702d900e601c88ad153e259a01cc35501a624bc0b78039069e0e5463b8c0901561ff44c78615151924be428835501a600e46978d8f131e24ba069c35513ca27640698ab4969b02dc4ad4ab586aa214401c8d2f0e9a132c4c78615156a03144378ab0956b14941ae8c8b1b4e310a451c37f08090d561aa835f1145263e55a898e823f16bc08f8d6086ab0d5450b40f9866a03e2451c8a313b2285c6738c1d101621444958de50e5e22b405a8a08956b180c508492f9b1e2d323edc51b0fb5237628c89cc9147276463d8a170072228c17482df12ce22b446e89b306a21cf405981c9018a2ad2451cd0712ce228c49788509b2719946a448a3915a228c4954d0786520d9a63dcc7b142d219e433896698f7259c63d8cd710cd31ee36a885091472f4c3a5486f98f621bc05b88a297a7072c6a44b4d8c2a2d3248ec967125622b42cf89fc907b02ac53c87fd907a027404d87fc907b247404c883c93d70aa40c5861b0d062f6439a86a10d7609362ea824c85530d0c164811503161a0c3408bd90d421aac35d82a88073286401c87c692b7026c65a493d859e263a491c9b3022a22b20d9c1b317a50f561a183d4807300e44f281fa809b1ccc6c1403983f6013401c89fd12ce28242fa892a807300e4069c9fd12ce121433c8663013624f201cc039018a259c4fe80d3115a282405984210a4219ac038892313d524f65f88a088073214419a80391a0d248e2168abe81a70d0c1a0886e809b1f1c02680d313b1235e4b383831411034e0fd885113ca27f46cb8a370cf21a64331867317b2026c1928507051e17546c98c7b127a235c4ad80d306460af4194892291af14843b440d391ae01bc0694d9781360d3c675812093571704686493d98f624f4290895b13560d246d44d9390de2fc4451493d85fe0e1449e4d1b8a4202d43b4432384220c8a271c09b085212cc2714cb5979a35f2026c1fb009a276263dc0b3016a256a634ccb100d61c420fdc1fb142d0a2e28c8a08849b0a2c1264bd7868208446cc8d8683f728640fd835491d3097c15341fb942e07ec6f28a1903f61b5429681110baa21444b383251412146405b876913f9220e6eb85bc90cf28245b2892a9017109450441fb942e286432581fb13b11f6e28c88a287ab0cfc44143558c9627620fdca1706aa0d342ef8cd719922f5c044830719e209541ea82b103f61e260e78dd30ba617aa378ca0709a62d121aaccd706aa1e243cf87970b3e1ee21aacc1d018a335c1aa8cd717ae0c9c37886c51016256c04c80b5015629ba378c7fd11d223dc3a585a78396319a1aac7db10de219c5b288a2809b332c609850d0a4a0a3c3ad8c950e9a01342d38d1b09e106062938d2318f61bc206dcd2318f6135201cc50d196a060401c835501b602346344be58bb22f926c4c5131bb936062e28bf89847084c1ad85df1af2302c02e85fd0b3a1764601459b8b36308a65ec5291979356e29484350a1e18dc31e8609197b0c0c3aa8d5b0c8d100e65e84029ae3172c67c4d6b8a1e0dbc31b4c239846011c02f8d728ee7175c3b94d678c52192208fc07b023e01e401044bf80e228a2237c4350a2212fc306805b020e181c616846e855f344469d85c706de06662ed8770801f14ac157834f181a34a40078198897f144c21a860d020e12fc23546d98db214d2154c2f705510056287801489af177c26b4d5186560d3c07b45a78a6e14342d38c13051e013422a4d4f873a30e42a48009072134261c8837699b30e7466c8d089a87166c14c4d238a1614fa68ec0b70d4934262ed87349a0f0d74645856117ed34162868c950a4a34ec6888c0d1a9615dc2e385e30b6e1ce439a4d038a96071236bc50d0a4634ec68885770b8e1d1439a85db0abe126c2fc85b7038a1b5c3ac4cdd8a0203ac6a18b4899a7143464a4ca384c20b6c68e4c7d8cca28da638c5270a1a150238dc42d0e3531661ab873e8def06dc2d7820c8d87146435d86c3182e1bdc20b84dd0a692f96109830504ce08e4601803b00410e261c4801e8ea7173c6884667804a1d4c3334b6d96da0b14164897a96db1ea416087b29427264450986031435036e29380db03311a16128808d0d09195e04e82110cae0c8a3e5c33918b11dde28286c68beb))) (q (ReplayFast.packedGroup 6 0x10d42878d5b0ee6172c65e820f0aa61aca083c107035a303c2948341125e11bc258893d136202e4164818a88df146c3a38535022a1be43ab89ae835b14a43de87730f820e0c6e8867f0c4a18843a286650abe356c68883f90f8a1e040f787a8820f1e2c44f84f717a2041c5c1850f055e356c66f87df0b822fe44354107981e221c1648535020e22a41578be30fbe380c43e410786821bec38286650cb22d243ef87531b0e21aa048c091172202f43d98893138e0d24607846f133604543a384b5166226f44e885110a36303c4cd83850d021aac33f86d10a52374430d86a312f6041c3038d55012e0df40d6446f8122303c05e88930a36271c3d989e1133620cc1c28c7d0cfd02464e3852910ea0d2405e87b309ee169c2898d3b1a2215dc2378773041e0abc00c85f9038a0244051446f981e11bc5988747022a266a2d3cc0f0a36310c598899b10662f8c1c285a712f5310e27b8c0f0692146c3a38535022a1be45ec8c4290eb02f444947d58faa009443a4c4390fe0e0c4cb4bf58a32146c445481d8962213a2aac4f70aa9182e6b1802511e10aee632881c817b182c15d864b12da182c1a0864b057602bc5078a030baa14641fb80bd126208445fe86a497cb14d46a28b788577303c6c186250c42083c2af83f90575182e4e889c70c1602f44a589e10bea244a5bcc09d17e12d6e29a86fb0cca30c22aac09f0aa92bc64e8883316ca244a305c35d0ee6303c6c187550c4a172c6b58b311a3a0fe6199860b0c710876472809d128500fe1fc821c8077068c01f803b0eb106e60dc8583006e082256dc207041600d404241d58426075255bccd7017909ae2948c0f17e9017e135805e950b175c37049618166216e05a895e909b170c62a483587aa257c05a88728eef146467047718b5e0682370c3510ea9199e52680cb150909a631e86390a1e352a0ebc3450ccd07560ea830f04d2075c5f246d9816e216a2bac4fb0aa911a621a844b07ea0212225c037006611a21fac05500b233920f0c1e1094106d62ba81b4869b03b457842a781660a9a17ccca9093d051e0a38a3085ef37845bc844b16c10a9e05a896084c71dac3b7410f816602dc3c340f78a3638043a540bf909a02fc08740dd847a15ec11b40bd81ba36e407b80dd0a5234d4607894b111e274405e85291a6a098c62180dc84c703dc2948d351296303c06e888f13a2098c05ec89319ce1a0c3408bd90d0e1a8432a86ab0df202dc28c8c0f0a52271c4f0899b09ee0f5c1fb8da309ca14d42ea8d77072e10c425287710c8e186c31084a10bb20c2c08981b31196072405e426381ee14a469a894b01ba274405b888f015e351c2ea82630a32271c27b86d907ad098e6688b3081ef03746dc80f6841f1dcc3a281a10bb6083a07bc64b140614a469a8c0f085625b44dc8341141e146405b83f701ee22cc0dd81a91aee1a0c3408bd9012e186c31086250d421aac35d85d905ee098c47182c7054d03de1fb80b70682303c0578d470baa31641eb86a50dc20be432c836481bb37241a680dd1be2337c2878caf0b9e344419b8c0f01ee224c673867f0cca271c4bd8ae510650d366e480dd1be2337c2878caf0b9e344419b80f7018a0fd449c887312be2564407831306990fd655083d5816e02cc45342bb96da2fea07bcd830e5a1ddc3a240dd8a5e14a469a8c0f1baa25ec4a5888f13a2037405b83d501ee17540578647041e1dc4062833d0c4217646e5842f1bd60bac55182bb1b2e06a21eac31f063a20d207bc519138e1da441940dd8a5234d46078dd513a2223c07b8d9b018a224c06e84350a2213c41fa8d7707aa253c6368dee87ab2db41ea40dd8a5e303c2948d351baa03dc4498ce70d06195428d80c51b36223c4a5861513ae2b6c21789d116b6191c10787710c4217646f580dd156e266c0e488ca96b717541eb89c681ef0cd4294835d01ee303c6a382ed16da14a469a8dd50c2a275c5ad4dd58c9626e4501899312da0cfc16083131b9e0d9445986bb015e305c50785d50a323812392c25f01d21c921f6c4fb07d9373e1a18dce9ba30fdc05c8d769b9f16843a54545912a15126e6c0c51b362aaa6e5c0c51552366e6e58d9b1115372e05a80b710d937262948d349b7337c43b981990935363e6c78d8280c710d424f8063190d36d63b580ce988714ac197872d06ba310c33a85c318aa22542ba823c9b5310ac41c4da38a320fdc20f84149b4310944c54d678a52359a3e5c7cb1165367e27d84f51059366e05989449b330c2c6e2448b891608ea6cbc9c7013620ca68ecd1d1b1f124c6454d619ac2363c1d58dce9b1f2dac1e28a3e9ac32d745b183b91479323e1098c8e9a3b0bb45b68b56994316046b945bb8b7602540e24b6d99422db44cd4ce78e962514049893a99432db465048998a362262650c7af059e25c263dc2c9135d31664dc82c90f99275e4bd89e10c06275a621c35d0b9217343aa4bb989d232821bacbb911620dd45d84ab5985e16046054019803210f465c40a38016043c3ac40a18142028a546c5cf180524f650284b10f8124be27a84f713f1226e50189ef06fe2852209c0590825223e212842b137d219e27a84f71135202e212842b13e51f2e454860310f9017e2ba830e8043017c01047778afe376238cc31d03b1183601c846d01b50d5666b80da8553186c6bc424d8e66) (q (ReplayFast.packedGroup 6 0x41c41545bd82aa092c00780af0baa13dc4f88a8d0a32107c15ecb830a69092e05785db1b06003c12582bd065a0e8e315830f815e175c6f28d8306ba17dc2fe8df107460c3a15ec24b057a261a1d1c21f1b7a2dfa15ecde5015e175436a82bd095a13dc28b842b0a6a1bf402486fb0cca1be43548c170dd20e8c7028a770fca113441343a3864e0d9c15f86d51b06186c6f28849135e29dc1028119068a301a15ec4ad09ee145c21585350df6199437c8c17126a38143c3424b930e12b436a8d83015e176c2eb852d0c461ccc12580150abe35c41fc824d8c022ff2125c0af1b06188c2ed8de5001e092c19385630b79092e4c384ad09ee145c21585350df61b4433286f9182e1b5405785d51bca360c49a8777016235cc1598d07049638144008daf102105ce256846282ab13dc007852f02aa036c28b84ad057a223c1d185350dc634d427386fb0cca1be45ec8d790ee609343138b910b9602f419c8d6b02e60bec3ea46e382721b8c31acb1b0cda21fa1d1c2bd001e055406d84ad0a2e14bc27b888f0a6a1be437f8bd90cc627ec436888b16f23734431866d0ea630c215ec00f02aa036c256851709ee223c29a86f917b2224c17d8a8c845310ac07b415584522c640aa82290656003c30684ad0a2e0e8c06284f70856229c4398535016e1bfc331893d10be0af409c8a988747003c30684ad0a2e13dc21585350df22f6442d415584520cac007860d0c6a0cac62682bf1a6a139c47f85df022e12b428b84f7085609e429a82bd07461bf442f88eb18ba01240378155030918d608b84ad0a2e13dc2158279114e21cc29a82bd0dfe217c331893c84531a7c007860d19ae12b428b84f70c6a045c21585350e8e0d1c3728229104d18d627b88ef08563402051cc1d10fd01de25c85db00ee1acc2af8635179e028c10f487f96da0bb458a46e38232045c43f41d78232075a0b9c6fb0dc6199437c882b02e6272a0e1c41f038525de3b9856f8bbe34d412684e70b9615bc2f5482f905e25dc62189cc98b30cb469a84e7172130c637c86fb17b219943ea8c010692201401289328dcb12b428b86e50a6a177c37c86fb17b21994477818d0162156e06483a30ab524d6424846313150ac66678089060e0ac412a46e5895a145c29a86f90df62f6433286e511de0e0c3c3c939004a203a372c4ad0a2e21243c3846318020d2449a425b8dca096a0e5c1cb18612ff621586ab8a2e13dc29a8bfd109e1aac40d4bfd8df61b8c33286f9004a05cc4c64b918ee609342e5863c96ff15846b945638a5a0d742b14b31842a2dfc2b04a77946e25b24fdcd9b0319261e007860c927b01bc6d948ff9846323a42dcdad10b6063217ac2f5040910360cf88fe855b14b41ae889519161cb4196840d0112085c156491d9be21dcc6c180af0b2a126a47ec2f116290ffe15f808882e710cc0b980eb07fd23be3ef802510f91d7e2ca8882889b04643af43ff87fe1132355c0ed0d55101e09c8279163508a637d84070451228664182089133146444c481d886a362a3afc06f0596054a30cc841004a26122bac50f1aba356a16bc50f05ae354a125ca370495086e2dd821b038904ae2ee812a8a63022c53b44df813a1fca26cc5dd1721086e10d825489630dfc67e444f98ce20ca00fc01f05a21862203c6f90df62f643328385004a358c477424b804a358c47e42298cca00946b18860822300946b188fa801f37240074091868a0724125400f801e25645988091001e307466b896d12be203c6e388ec801f024411484dd09e6136427b84f90a6214a4088875f13f6175400788a10ea227d2114c091156e14a408885d50452248410889f31a2a2d9442086d5113d08a60488229089e1d7c2898529002a04441a886450c4a303c54281ad1ae218042038781103a2f9442444079ac62d9433b893d0d4e1f0420389a90e4a261a227c75f0a2614a400a8ab7096224a43cd8801080f10ac04d80eb0aea05cc27084df0cf219dc36986e5080d08a604885290222175455b844f0b3e0844215852902221754607822917fa1b544438345123a229a5fec42b104e0d1448e8848845308445b282290b8a283a227c931124e02dc5fb886b0daa04744004407880e2ff42274be5885614645f24bfd8b822ff2621c41f08c52fde28d8dfa8a57027404d8800801f14ac00749fb89e62fda007c00f1aa227ea5fec60119f12fe6111892097ef1d7c4214bf399ae24623ecc41f12bd12c63cd84b112511f3e04e87ce879f0d2c1e7478790f21f646338786977717345f941e183c2127a5c8c5a90bdd1fc604d809d0fe12e0e37c8c1717fa1dda598c46d01212a3623789d090eb0d745fb4777883e1dda392c31d0e490e261af83888eaf0cdc5464355956e0d52171c2e30c29091616082448d5712b464b414f83e2053a114c321045109de0f882768383147c0e046a389f614d22d3cbbb102909961a0834310e506b63b98333017a126c27486390b96157c3a28264812306b404844b58c96280a048c9f3084a0242237c64b141d06b621580908317107c3e041079ac6242a05ec333093618ea048c091020e192c4b68c0f020e024405e87a310e625644a0834309ee04544af87470962258c2878d5b055e337c2e0880f1aa623b2083c94b012302f404881070c961f344598c0f0a52192c4dc8c59141e02e40c54107820e) (ReplayFast.packedGroup 6 0x7ea2cbc4c10b3a095a2bac50f0c6e17b430486050b25156e2f484b8861f1dcc126830e8557046c155819e89370d7c2ad899080770ce42898d1300750a5e24d85db052e19022aac3391a76352c260c7731af234d427380c686df0fdc25a420f8ee6130410787550e8a1814619430f8ee635ac1b785cb0aaa157a0d6c72d06ba360c0578dbd0ebd06660cc81ac817b1dcc05e861d0c4e0c3a2adc79911bd130626084350ae915563998c3c89b30fdc5b786db1b5d043e087879d016a1e120bfc9e502fd12d628e8d3688f713f41fb841d114511be199873e85630d2c2ef82b11af10a5e2c785ea85070a0c66b8296880f1484203429785061ef460e829685071f244f2828288d71424235428385061ef21ffcba90d760ffa231c5cd0be10ffe1a083fe85070a0c3d9444d86ae04f432386430c46189c2eb87710be10a0e3e4844d05050b1e16387ae889b1e8c2268cf708c611bc20d847b0f022d343e0447b82fe1e2a237c47b08de1e0223dcc710f1511be04d84850d5e1f02231c78d02fe1e0c41e87c2889b1e8c0c38a9e880f17543a843ff858e0d921fcc73302790a0e3e489e505050e8e11382cd0d2a379a1c2c38507390c9e2af863c85071f243de87a305061e6c2fa87c085071ecc3d18283015e17540bf83a3064e1e543ae877a87470d043e08b79016e16f432f41a587ee02dc210851d0d4905fe0578d8306ba14942868c711b6210b46d38c8b0e5a05fc24985bb03490a0e3cd8283052f02ac1938a7885070d043c58cd3083610b414b80db07461f0c04e80b305050e8e15786d6852f36b434186550a3e1f043db83f70172384a112c09f044a358a130c2ed0419023e130829680b70cdc31f805b011d0e163a48384871329745d9876c870b165c617825687030e243d94327813a026c3bd42bd866a323a125c1510146003c297824b02fa01dc09c89fd095a101c15e866d16350af60518151049601dc0be800f047e27f4203813910fd01de68885cb0ea6144c3b9833906ae02f45c880768497092c11fcc1d02a3028c42080a3001e08fc05785db02a20af4193833303f50c9e27d89fd095a269c08c844f13090af60a8800f047e360c05785d70bb6028c29783850c4627f42af84ad1ad6134c04582bd15d505460a8824a847f0544051800f0a5e08fc09c824b13fa12b42038634847f14bc0a884fb0146003c44c824b0ee625dc4fe84ad113e045c1fc867f17b2199437c85350c32106c1998be30cda02f4130847b0c3a007415987330d6208fa125c0a3043f12d44e341fb8746360a0aac42508c5054600781550496028c297884109f627f4256889f022e054409c81fb130a2f8c26984ad17da227a0fdc44f134d054600780a313fa0554125889f095a210427d815117aa26120a8c11707fe0542048c6ad01210556237832702aa02bc6c185950c361754297800f03f612b428b884306a2028c42088831bca175c4f98d330a6a1be437d86fd0cca01245ea89a702320e040588d730ac2087c68386e9057e054c26c844d11a913660658d7c88df14bc00781fb095a145c05188411a66118c4c2415586a234e40aa442785a205420aac00f014627f40aa8426889f0b140a841559086210444f834702a9109e00780a3084e27f20a8c1510049109e44f89a71082210c4c286191bfa19cc4ac8bd91aae075a203c119022e220205ec773017a09362a4824c87f331846088c00870b1dcc0578d830bb60c3e31187330abe0fe2076c2bd102a03b441d42bd81d203ac4bf424d8bb612e20ebc5df0ab507064fc89211af621020c7c0991201055666a898482230b3c18983648147003c0aa82bd022218342568d110b9634ec0be87730a5e028c33684070935028e30684ad0a2e0ce40be87530ee6028c20d8427083e279c453898b124e0d0c6308117059e2f640c786bb01da0c54502895f09b21aca051c60d095a145c0be875309ee070429a886b10fa1c141678659062a21cc4bb813904f2028a088c2bd02aa003c3b9835f03ae02bc6c18de50bb6036c28b84ad049a0444199849b0c72172c2af8733061d044627b81110a6a107c42489271316257c167885482231bec38286650cb204443c38801089e206a126c4ad015e176c3b985cf1be224746b5824c83af13dc5e88385095a11bc2e88be30aaa107c4248927140a075c6b1455589ee07043ef886b0aaa22a22e8cbd109ee174420f88a71092262c1a18cd48ba312b40e087df08c621f2237c4ad0ee614bc66f8df10a1e1804269846f09361744203c5db0972101a237c4ad0d56022c20f8aeb109203a44c5438597a222b4428846f1256358c3398bd9070a235c4bb89b288df14bc66f850f0de1113e1678314857b0554007844f08de0af22dec69d18e50af605785d50c960d7c27b8a19151a145c25682bc889f003c0aa864b089e11be20f846e862b0c546f6444f89ee28640e088b2855b17545fb425b8b761cb2125c3950559075e339825b0ced0546074815082ab16f40aa80af0bb6175c6f28d830a5a0d740eb85cf1be20cdc48e8d6b0bee185c2b18da70afe08da0ebc00f02aa092c4f885bd02fa360c30d80af0bb6175c6f284f70dc618ac18783330bfa145c0eb841f0a6a1bec332860b089e204a0ebc945105625d40eb89968dc727c427b86230e66157c1fc85fd0a2e274420f8b5a8bfb273428c882e820f))))) (q (q (q (ReplayFast.packedGroup 6 0x302c02e88eb0bd607dc11d411f9b9200e46bc861b0bbe0d6c325834303761dd45ec89b90d7609340e188e301a30734170825501a2086408f41c386260b341b240018dca2a3435780c50b2e00040e18ab71226167c10f40018a360bfc3418655016a109409f864b06261a6c6e7878f058226e4607803900021b7c2558b6f09ba03da000c1e3074a16c4000865d0e1a151c56145978dca146c35782ff17b21aec0628a8d016a165c0e186af04da2adc607891313360bac18d821116ea2ae20e1c6af151a1b9401c81c3043d165e325859b11c5043626d84f90b2e043232dc4790cb50b0e16188e88c3b223c3de436f8a2e14d437c80f7128e25141b789428b370c4c1668dec84430c4c11042fd8b8209a2112cc1b03560bf4112415982b2327a227c7f503de24320c4c325022e10cc0758b3b136e19cc5ec86e7096a06240c6412d895a1b8c3ef844f110d02e640d882710921fbc3ef880f017204b22adc61d12f5113e08c844e83970c3c287899b19be072a25cc3570ee6191c2ad84b909ce172c31b44758b36360a0e1c517038602e41c186830d0e278432a84e508ea368a3dec5170a6a1be45ec819f132a24ec0e1899685771be437d8bd90cca067c15d47b98bb617ba36fc9bd0c9627ba367c3470dbd070e27b81c289630fdc25a86cf09611ed615f87b4898f0d441968ddd0b9e37c42738269098d1ec64e684a713951eae1a3834313351e7619b85cf0b4f09a426041c989ee210c2d38c52825b0724096478d8162032202dc5cf00b504b612f82c302591dee3bd89fc825b0d1c09644178a32105a112c321044917f62fe88328ea314843a84305860a1e3211fc13f047d1e661968c4c836711cc0d9424d8aa20932125c13f04951e5e0518936883f09b420f479584da06ca0a8c13f02a1145619b85148f1b3794611446188c234123c3c4fb09ee1fda205c40b16551e1609280a289bf137c40f478397022eb2015c0b5005509f618d81ab04f91dfe3018a028ef7129c4fc40a9810202a213ec2c304f91de61c18a0e8eef13ec27b87d68bb3176448681ef11e117666b185d9138203bc4b9440f81920c1c20742bb85762652083c107137d0f861f08be88b730cb42dc476d8a2e23723a0c7410b7d1d76498864b1225072e0e5819e8e672f4c6d6459793b6046c4ce40a58eb2103c0528c5089032434253890e881f177c2cb8cc8881b103448741898312103c240469f9386129c4e0468f9256189e25389288b1f1f3c5f7886487d300f467a43e182be322a1bdc665117235243f7418f8136063a0c5c18b065e09b420f869f11fd062e136841f1af2186c69a84e709da177c125800f0d3e062c3a4878b0dd22f540e78dd30ba617ac2f6858f0b661a3c1f083e908ce1ccc1bd418b84da107c125869f0c5a02f43ae876d024a189c0c5476d801e1f1a3aec24b0f151d263d9864b0f990dee3e287c706f61eba39fcdd30b651cce6e48a068c4f0d0c1a387aa87ff003c1ff86270efd1c166a488488dfb145c3ed41ad835a1a8a1c4ca5d07122ecc5c98d7e8de30ecc5e04147806a2d2a0a1c143028d1a7e1368de5083d176619084fb02e9107e34f81b301460474125841f0682192c0c5c4730f161f3405e8be30f7a24bc3d78a070236062c3a3441f84961eca1ffc1510f71078643587df16ca229a0d9c69f01b6003c05186f10e0a192c37e81e1033217f4651831713721ccc4988a8d0a5202e420f8bf71ba2175430d86250c4223341ff85d9061606cc47141e18dfa192c007835507fa167c498406580ca0782382c6f101461c1437e47339ac619cc5ec838315191c1655b859f12251bf60cc821e8de30474378864b033222ca378c11d11251b96449864b11651b8e27c84fb0fc11b7e08d8746814724e40518c810dbe18b435746df8146320436f896d0332259c2538be312c51b7e08e86df10e625b45f189551296259c4ac8343017a250408d87d90e8d1b7e0cc896c85f712b408282fa8daf08fc3d14105820a17a2357c94b0c9625b2356c665101e352447641ad8dbe352208ec11d035a350449c41ad823a06b44a541838aa6060a08ec11d19ae1aba08ec11d0dae04740d686ac8db7026c04c88f28daf262c40d8b6511f51abe08e81ad12f51ab636a897a8d57170c68f4563840e2f9c3d8411d8ac60d7460481ad0ac61aac296835d1c1224744e8883313c202dc08e89c68d57158c59981ad0ac614b41ae8e0915e1158e6a08562882f109405b84168ac706b4296835d1916158c6e289d10d560d7448980af1b062d942ed88330662003c44146ab956e2cc2352c4ad0f6519b64ec84ab13791966253884e8c7f109405b87630bd118e6253898c81471e8c05189588c4f358c3cb428b8bc602ba0f9c517051506b60f9893903e6192c0d6896c83e707cc313817d015e262c40d85d50a3202dc18b86358ed22612313c1f30c3b192c4c941f383e606b648e83330ee606640d6460b884a36a20f9c60b03e60d7c2fe80af062e17545468519016e18663b4821e8c17192c12587cc8bfb192c42b45e9884a1de2071c35d015e360c39680e319150da62ef836881a30d4c2ef80d10e82095210bcd19196e17aa096c11b025a326a071c21701c517465758ae1029228c22deca69180a0ed4530459d80820e4202dc50f00b508f611d823d0afe0c2c3df41fb817a0ccc05781990bb6) (ReplayFast.packedGroup 6 0x1ff434d410d89f6034c5728d4903de1ff4107891a820f043409640a98002029411f852f079e0c3c62c80c50152281c08784d3155502a600085b9014b000405482b1000202940548cd7020e0f3c01c812f02e6068c4768d490cf21b4c4b68daf12b1068e18e834903b206920b9c9270e66257a097ccd7020e203c096c8010b3e2102083c8a70fbe21cc082cb6510d502a60528001020a146c05481071af2372430d803901120afc3d689af0f5e209c089c42502e5041e00080a519ae041406286c5022502e617780888153041428d80a5000209b405c8d790bbe372466b861b1ba600e408382e9189a0da418381c7199a23ac0d1812d135e209c4838425035a12ac05489a0825b097c1a382aa820f041c0968425016a072c0cf812f06f619fa0e5c72f120d04b64d7812f11b5041e413812f0fdd02e6082851b014a00041a880b905d233ac1b3811306220bfc1a4867f0cca041c096820516ca24820d2c733124104b6413880104be1ad2083c705124d02e60008105014a041c05c8039198e04b4089c94112be044c049412d8baa146c17f834901661a0c3508c73124e2fdc49040b984da02e40868941033e044e356867e821b0c741a48733124e0764490410799ae0002082c0a50002229c3ef81050f16335c096886b00722d946e48872820b0004044800104da0ba442f81050bbe0c0410b876110d5041642f8887114e0d44062873d10e602dc54e40a5983a00061368001020a0294083817d0e5a0d54058888f12261cbc4194107815e360c2398107061e374c0e741079bca252c0be810d08e6223c083410d88e637946c1835d0a5a1dcc19b8df10b9e0694026872d0afe1512083cd9f0eda041c29a87b1094e12045b2882c820f1bec37f86650cc6176408387f516f220a2052c0a5181e0414000830f14fa1bf4126826d021a177c3ce84c109720ce420d8d9f0a6a1bec332844f1a9220ca086c0a5181e0414000830f14fa036c4478c5b06de224a052c10d020a000405280db06aa3724472886d12762514049867f0cca1b446a488051a22170410e8ce9128502960828bf513a200041368105021a252c21288930226072c082800104da04344a5879d1126271c212811308e6344405285c1084a13dc1fb81cd0a69029619c826d0f3a1a9407e80a4839b1be437d8bd90da2345c20641138f3a11cc53e8c5b0a6a155415d410d821a0d5408288931226167c4e3410d820a11cc1218001111e092c089810d11261ecc0e580fd0eb2025c34d411388e60414000877304da0cdc2e78cdf04d235ac2798a7d0c3a224a086cc5b021a044c3de84810b3e1a7a089cc5b111a22240e68862821b316c44587b10f790416189800104da04146f2817d021a303c18780db03e6044c10c880f12c610941f68d5f0f45044e082800102fa043439680b10ee601341878c53015e17541a081131bca170c2e5817d0a5a09b419b8df118aa08f2086c105015e360c2ca800102fa379408680db06aa1884396855f0162356c62981f712be203c47684250d8d07de000810502fa043406d80af1b061654310855f1ab6314c3968355016217541a081139016125c06b865f0cc21a743328c7301a62002086c105015e17546c185950c3600040be8de508e6374c31585f71be2202c0e78113128204344af41cf8b2a14b43b9850f04b61ce20d2cdf10b9e17dc134862a820b041406d83551b92303c13281a5128223b4439829b12bd069608280db1b920692082cbd100021dcc13681f7061e073c10c856f10e609944b18dbb09ea129c0824219861e09344af8a050bbe1e7426084a70972249c19c841b035a21220fbc00104da073c0fb84250432221c4a083431b7602d43ce8683120e198c06b809d134d0866160833f062600041368219045635e430d8775113e21ac27b809d1892093c3ef86bd1a221b444d5422b8d7e21ca10cc79d0ea621cc40781d912b107de45389af12be0aa43ba41cf848606961ea8e0a821b08ac144810c8227145c18983410226109405b810d039e2d9410881a5103d073e48087690fe5043628b82c1021a0882089c517022626a448189a31042129c21581ac82270b04110822b0d7a044c3328d7301622f5c48c84850ff107362538be4823f063c26f40018002092c3a4410d84561aec32d86c2800300046f28d83015e1abc546861b0baa02dc0868d47039a357c08f41cd80721b7c33683990ece1b7432a86530dfe11fc26d85e8823f00040868de50d5e2a3405b8519015e17546c1859504da18ac2fd89e109f20c7c08f82190c3217f208fc5190bd21be460b8e05043d04360008de50d5e2a3405785d51b06186c325810d1abe26e2086c341062602dc28c8425058208ac1b28bd70d761b0c4988c1706aa11e420c40018dca2a34000835b1af2177c6e4861b023e07340e7810d01a30934068410d8cda00e4372842513360d1c08686ce839f372401c85df1af2186c1ad871f0b6202044cd8dd3039e17ac12f82930ba60afc182822d041907363728a8d0002047c6e480b5084a146c0e686df0cda278427c88cb0a6a01cc3b141cd8dca2a34000811f1b9200e469a84ed1af2186c05a84250a3609b40fb84f9119604bc4cd81cd12261b1c0d585fd043214d437d869511c2087a10cc4a514fa1c5463684cc83ef1b945468001023e27820e6c5df1af20d6c1098cff0c86)) (q (ReplayFast.packedGroup 6 0x3ee000896881a718b406940bd817a25b407d800112d202f605e8a9f116504161a085a11b5902f605e80fb84da118205ec001143602f400088af0a2636b433f8d1119be1a542e0800113fe2acc49640f780022772069c9d70c2a33ba05ecc1d13c209b468885c10ea602f46878c0d012e118400089c512922754488842107ee13f418d82111b3902f61368461014700044e740a18002286a049cc81020902461a981d51815017619a80a118050056109835b0bbe0172000c0150002041c04980911a6a3724273887d114e337c1998be310d6227c31e8c4b013a17040694091817a000400a81070126028c07b819917c61e5444f88671896145c215853501221bec24286950fbe1d4c688886b0b822aca07bc001002a041c43e40bd821a041c00a88928127041c00a810d0dc90056086800101ee1dcc00a8ab719be37c42e780db09ce13cc2878d3501460a5c000810f0c7208a200ac80b012634d427380f701f60ccc31e85c11af2372405e818b17c6186c1fe810d01b6314c08986270029044e08680db02261964253877b1aa62812089cc53002903ee08680931a6a139c07b80010226043c04e80fb06722e443d581a9131503ee089810f013a0482049c0f7021a0004051874b0cfe1a5408d8be303321e5420f809301f634443ac85c1012e1a6c21589c71a5a2482049c74b0cfe1994049842b0381024e629874b17b21be428d80930a6a1ccc347411b8002028c089859f021f00044c240f7830e0434000855b021e0cbc47f810f021a0004051811b021a1d2c1aa8ab70002156c08e85fd043e13dc07b84a70d36025c3038a7d0c96285208ec67f0cca043410f8a37090a2782087c001021a156c0c5810f1a6a139c5468425016a1d745f5810d0e5e17f2087c10d021e046e2128a8c821f043400080a30e962f6437c855b0366062c28d810f0bfa03ec198869b012e181c0c284f30a6a087c2cf868e821f043400080a30ab61e54399875c802b146c29a80150df6209c6c98906821b3074000810d02a2043c0c5877d19ae04943d3879316ca028a087cc81020e0004087811b19ae218208dc10f021a00043c2810d0002368408e811b06aa23dc47a88f3055a331a08ec74b17b21be428d80f70d4607243c3411b8c72377c47d410f820e04341968001021e1f4c43c887716ca354c05185c10b4d043e08680011b420cb408d811d014637242608981102e043c4c4411d8166167c3978814823704340008da10236028c20780b10e5e206a08dc7330b3e2052086c10d19ae062c089810d020e062c00087a9103621f427d8d490ce62f643a588c301463724158803905f626ba086cc810002206c0868cd70227000447d410d8002041c43e80991a9219cc33c8bd90cc61d2c0518dc90072067c4b8800103ae02c46d080d6820f00046f2811c820b33ac661830b0a2903e65d7890881eb34442e3833900de1acc09581d10b562282069c4f719d207742f440a98a1e15d431b842f0c1218142d88586814b0b0411040918ce619945ec86fb0e96312c29a405f866a225407c80f500bd01be288896a802b0d1c08d84430e8d003e5e680d2800f08e411d8583042a00f40534001801e0004136806f065a038c2968015065a02bc6c185951bca1b5455b8d071be2173c003823d109a35ca037c001001e0e540078de5000201bc66186d70122003c05785d500021b5405288011092209c18d8211016e097c35b40a5812200040378cc3014a08fc3cd40a5863a08445b28d49135e1934339409180020a44037c00f015e360c6f280010daa01bc048880f12be23b44a084fb084a352404c86790cee1a6435380a5117e02642ab822704fa18bc3d240a589a214b41a8826d1b1a374c6d38a81117e06fc3a1409180de003c05785d51b06186c00086d501220294054879b120e319c33986a9058622e2054c4fb16ca1f044d7855711b5029618e800f015e17540008d8d0e5a02c4052409190021fbc0488826814b00e428b80a5124e1da449040a596ca1eec4d7406f801e379400086d51abe0f3c01c851700de203c4af81130f4501be00083cf0072003c6af80af0baa1b54052878110921fbc2568425016e01bc31f80d909ba197c60b8416814b00041e780390a2e003c6af80a5124e1e6c5c48154814b13ec00083cf0072003c6af80af0baa2d946a487c111b619cc256869d0149024604882c2814b03a4108831d05a206ac213828d02b1024e62980f7094e2e2c2cf87fa801f000460e800f0fbe003c04980a510e6372445640a5801e09b400080a5015204b408288a68127003c1368001014a02a40968c1d03c2024c09287d08127163c3bb80d30cca1bec45384730bd2312c43582d7113d003e0008c1d014a02a40838001047e04bc049800f024a1e7a049c12f020e146c1368001025a043430581731b92331c4018809100e175405a856b012505ce3fe8823108a0d1c0d4410d825e041c1368001025a0c74086867317b205cc6e48cc712b2257c2ea8d1a82e726cc0498a08825f041c000812f101e209c6bc87b50f3104be083826d000204b419684fb1792034c3398bd9033e250448389af134e1304087c2fd1aa5041e0008c1d0a360bfc33f866504da0004096823f021e041c1ff412d956e131a087c51b05fe1a0c350867f0cca0d240598001020e0434305810f198e17546398800821f) (q (ReplayFast.packedGroup 6 0x6ec0d641a5818a2a84083c10700dd05be050824d014206940b7875701d106960d2816f804605bc02f41a581560284011879c831f378c1b1891482e302ac0548a7a82df09f40d18421025e03ec04d8505016e003a04ec09d01ee008c02f8023059e04fc5fd40fd814602dc0d240e9815629e4054c52b05fa085a04ec0a1004603f404e8d891be2377430084f301520e54124823d0ab21c92054c09d1b12049412d826504ce09a4572809b0cf2198c5f881b2813b02a407e82a1024a0272054c16f015604fc0b8825b04ca087c0c78ae50a0a03a433c86630da606cc6868d4d16f217040ea8269015214c20b8c16f02e208ac10b8ae50a56141433c86770da61a9c392860119f21704686821882e3017c190816f05fa02ac196813f04be0b1407481710cee1a9c13f86010c76143c298409d843a092411e823f04860a34108809d0636344469d8d2904be0b142e0860101ce1a5a07ec0fd08da028207ec0fd022a04fc1658287030e008c43f82ed056a041c55142cb827e061c6e48139004621fa161c02315ca089a160c2c105960b0c16b8a62860330d461b42258116115466241e1800204340f08227039631241a18341047a37943cb41e1821a000407b812f044a31241a1834103ae37940f042fd813a02640e642fb85f6342207cc52b01f2026441442fb86ee01045ee42e98ede3272170c5ab0ee10aa6612853e849b0ff40864175888e0aa2077c0ef0a020932077c317090a05d411480ef04990b5e16583b114d50b2e16082c3078e0ebc53242c387960f2437842c18b7a30141e683b7177d0af61ed8716857713a429e4145828a232a047c32f011d0ac61588375116210220a6c2d30596266a0a2c2d30592231a0a0c5d1028a05040a68b1a828b290c0a28a3285630dd415883bf074e2992158ca5f07662ed2157c03d0e0502e669c80b885270fec2454245822a09120d5c0910356017a0a5c7f10132201a05ec0831466052c570405d83c202dc0d64001817a0884011829301ee03d4097800100ba03ec13e83170136081433c866317e2068a149c023052502f607b82cf01790ab62b985790be10aae1f3803707250aa61e086c9070d0a6e5bb847916d50006000849a8507000414142978002284a149c00106c10a1e0008286851b000443842898002280213ec00113fd09ce00084b684e3000425d426f8002193a134c001127d099e000882484cb00044b7425b80022692126c00113ed092e0008a16849300043ee42438002227211fc001110908f6000887a84730004448422d80022712115c00111f108a60008982844f00044bc422180021f2210fc0011209087600088688433000449242178002247a0fbc001122107ce00088c083c3000445e41dd800222da0ebc00110b9075600088c483a3000446441cf800220c20e6c001107d072e0008818839300043f641c7800223420e0c001141906fe0008846836700044d641ad800223620d4c00112ad069e000880c834b00044a441a38002282a0c5c2c9022a0d0c05989ea830b0fcc1f784c9008505de2e6867c82e714942a18c4f0a810236046839a82b71dac6b74159862e30845a4415582aa1f8c04e87e682ab026404d88b482a30c0c642412f8002214a096c50d1ae904ae28284b0802f11dc00b8b4e821b044c07ac10d01a2183407a8def19260fa44a7410d81a2183407a8511086a2f1c4a7838b197903d6068860d01ea351c2948d350002284c30a810c81eb3034068860d0a520abc07a411d80021d3a08dc00113d9043e087811381a21834262874c821f043c0bb833501a2183464785291ace177c324899919fd043e000833501a218345e38753142618546a3810d81f6043c03740fd800226d2068c0151a5e008a015c4cf1b85005600a89e5005500560008991183a005201dc00111bd005607b802b002a00046f28d79136a069c4574015800203dc01d802b1bca005402e89ff11be22bc49685c5013a0d0c1d14091800224b202ec5df06b6034200ac02b0bbe0cd41098177057a135c048801504ce33c402e800b19da1c7207ac5131a7634446a585b701f900ee0158de5021a00040898a1b00020d8401580f71bb600ec037c001115d00ee000803b067213046bc8d3b1a22154c2a4861b0c2e17043d6806f01ea241404b83a31189044e0008a1b00560ce42898b90821b000450d879d005700ac0868d2f12720434069810d1a5e00ac54f887c821b00ac05ec05f00470004011405f80022642015c02b01a600044b48001017a18b4015826d1abe14b41ae8d831b4e017c649892d1426084431940fd8bf2157a05ec0bd0056034e645872d0e9a21d40ad808d0e2102f6015800102fa286a015c0bd0c5a09b423980fd0a1a00ac64a874d085a132c0628cd90c2a22a441a88a7021a225a015c0fd0a1a034c05e862d04da147c64a874d085a132c062861512c22ac46d586030d0627a450289f90caa00aa086c60307322b5a07ec001115e000405e80d3061a0d7c18f862d04da043407e80c512d2282c4b081051b5a0afc1b0867f0d060d5c3318113125a084435a824904e609bc13886231526259454a411380020cd403789ff012e2fc2086c0010c5a09b450986150002043c4b440d3983a224c08680d309961d32069c94b01a602f2087c0b319dd034e059826d01a5043660e80f6820f000405a80b312b9) (ReplayFast.packedGroup 6 0x1c5c180853f09da06f400b8093024a05e443787fd14e1005e38b80168603017c01d816502ba0bac38b816105be13a428581bd002f005c01c4179892e20d40bc42fd892e048200bc2e50e7e005a17bc2f711510be65dc8ce285ef111417b42f58ebe191a172c2f516d62ddc1338b62849300dc012405f849200ec0ae816505ca1c5c2a180db002e149467d850903fa0bd402f85b30bca184c6e942f585ea0a5c1658b5c85eb2da41348b6085cb092401d815d02ca0b9467d42eb99c60b962748bb9197636fa16dcaab154e099c55242d9816a0a6e0c58aa6849300ac01d41c3813602d421080d50cbe19845ec866505ea36ea0dec037071e06ae2848d3e82b313ac0ac405f85362c7201dc1ab05b60b7c0ae803b01ee017c645806f0686070c35d8bd90376068a0d5c2d905ca335c0de803b03562c920b7c16f04910b6601182ea84e30e9413842d7874a0dca052c3c301490b461e280a485970f04052407380e60292163c42901490b1621180a485870efc05242c1877a029215ac3c901490ac625780a485570ee405242a9876e029214bc3b501490a4e1d980a4851b0ec40524287875e029213fc3ad014909a61d580a484cf0ea40524265874e029212fc3cd0149096e1e580a4849b121416141ef87ca07ba122cd950219090e6588292803f04fc00f423f8ae60aaa10dc095043508f66f288fe8457036c1b68038843f0eec0524219990e10d417c421789660292108c0db1a4200e200bc0171b8107be14184cb0009075e0eb86d910b1075e05980b51175062629182a880e301c405241678ece02920a5c14b0a56239a09dc6db031104de02a813b0e2604da05ec1670179067e29980a4833b153c052419b892204aa0c5c399014905361ac8c3506020e1414c819c828b05140a682c70f6505160a2879080eb01d4052417f87e60b04052417d9ac20292095c3ef0562029208dc389014904461bf80a48043025401040f5868e076205bc5250899029605b8917023602944de836d13de27944a889e30bea279a05bc0a519ae26f2052c0f506ba046c4f180b713de05f4237883712fa121433286bd014a268466d87b702220d0409540b793c603d408d89e512a2279c05b842101a6256c41b40f581ea20dc4f1889702fe046a07ac897183a03d44de417f81ea26f4147836d0baa27bc1928d1b13cd034e069817e831314ac40a4141873a154c2a8814083032e6456087831ad22eb20a1c52b1076026448d4141987200440098aae817b050414140838106050c05e417994e629b423c8a7482b313bc29f410f821e0b4c1688226821f074416781f281eb0d0c4f1810f01ea20da087c1590236044c087828282b3278c08d852513ca0d5c4f389510c8e0fdc2108406825727944a8410f821e25444f2811a821f26840c5811a81eb0c5c0ec89e681d734bc08740bf87ee1d4204fc2e701e900961c8857d071d005604f829702b202fc00a8603183a215c18e8b3b0ce62f643bc8188802b056405f813f030e0a5c50a8015004a213c095898e817f02fc07587c4817f027c30180bf0f99056604f89d7068605640c086030f9a043442b81ef02f219ca0c0c297004a213c08987c482b3275c04f82970302285400a898f02b227944b1418193ae027c3018180831327944b641818686044435d817997b236ec5074159848a303c4d8412b8a1a1f146658c131632031441a871b03021dbc25f89e8804b0a5c04f8a15002a263c09587c502b2275c28380250ce61a745ec89e5181e0a3c4b189b1140a17541a280b7070631cc3e583951251056628380250cca1af460780a51361005604f8a15063e0a5c4fc89e512c60054427815913ae0a3c50285d50a3a1cea0acc9f9013e285418f829713ca258c00a884f0136121433c862f0da60b645024015852e005460e817f0506275c3e582cf020904ae0958d470f9504ae4fc80eb13ae0d0c086884f013e285418f81d9140903ae04f8a15063e0a5c09587cb01d6263c29184c51b4a28144fc884f0336346a075c01501d6213a095c02b13d236341ca8d91142224a405889f909b22812075c0eb0cfe199457289f881d7067c3d089b0817f0a5c04f860301d602fc42b40eb8a1a00546718a18817f0a5c015809f0c0627bc0f786790da6180c3bf8a0f013611ea04fc2971326263427f862f131602fc40d80eb13ae027c10b802b12fa26141bf83f7080628da075c0bf1036262c4c98631131a0a5c1af852513ca08440eb80eb02561f2c0ec898481d70d7c3d48b6d02b102fe14b850d132602fc4eb809f19c603444c740bf93260a5c086852513ca1ea41088939017e05fc3e540bf931a062c4b88c0f027a277c4c7409f8f52263414b898b013e10b44c2897d09c60dfc038881b1996304c36a8b1918d2060405f876f0f962584516409f8f523074045898d183a206c07589930c6218bc27f82970a8606243e58395130a23ec1fb809f02f219cc33c84b50da6263c23d84c312f906262a184a5131a03ac27f852103122bbc4c784c307f625f46f48984842f10844c2412b8256043440d412b852e264c4c6862f0056351c4be898b130a263c20e812a84230d0469a893883af24e44eb899306320a5c2928c0f0c26263c2ea898b0a3a02dc31a416f837606fa04ec09d02de08820eac1d5044e0c5c0e541d586260c740e741b38452078411541ad83ae)))) (q (q (ReplayFast.packedGroup 6 0xa3c2eb835106da149429c80190112335c69c80b905c6048409d80ad028607b4295877f0699007601d800109aa008c141822b022e0004158818700a2007458d40518046000466c803b051e1794028403b80460a3c2eb8187000203dc141803b045603ec07e403b8a121d6c1478525086a1b8425e8019103a00ec0e2807f0016183c08440fd81fa000420d8071022e041c0c686830d02198c02480d500b614ac15f8d06820f045c07e802306da000405982a7101228dc04d86770242012468382bf00b503f6011828f0baa0db407e883912a627d41a480b30e422fca07ec023198203ee05a8023030e03140008cd9053608aa07bc509099633ea077c0710f1d03a61098ab504a5037e37b80010d96324458f820c8147028c04f82c31485035e28484c908be114422e8c46819f05540a5811f19e62292064c40117f102860508b5e816328ac55d827f157902a60a480a505522d72053c29f169d00be01783708147028c5db8a5b05522ec2051c0a3014a09fc5de40a394c2099c533401b8036060454440a1948209fc5b3409f947a0a4c5ae409d8232016a048c59d08b215246818011186d01fe21a852305f615246818011186e128424f86291851017e02f807f147a0b04522407f84b62d8c16180ce80ef0b4c03a406185ea191202fc0cf1481017652281611485013e027805d16c609945b5405d85820a345ae400f8046003a02dc2b100e2054a027cb6716be09a45b94023800210ba007cb430346108413e4001885a00040078cd701d1003e0008b1900021b5421681a4800300042168023001e0434027400f885a09f4216800100be016c007841b025e008c0f082bf03aa026c10286790cca198c35e80d706ca02c4030807f00b901861a1833d0bbe3794613821c801f008c20d81d1045a028c11381cf0122141404d807f001e084c05880b504720d6439b82530bba01840ca405b885a09f4216816300be10b4011800100b6024403b81c703c20772048c1f703c208b203bc42d0046000402f805b03660b340b8405b885a008c000841b00ee016c03f81cf037e07340e581a717e237e42cd407f804601fc116822701fa1414007407f804601fc33180d701621cb4083407f8cf21b0412682290b3606a202dc42d0002008c20d821300fe035c32f866117b219940488cb5049a0284116805b01dd02460e78de502dd01fe109878c80ef008c0ea841b038e07cc0e881c9040a1414339800f17b202c439681ac80bf10b40118001009f0a0c0878b3d000210b401182f2800310b402780e9085a013c03f8001004603dc0538077012204746f28dc900bd024604880fb062a1af436086950cc60274191827c813b0a245bc81c080ef029c3168077013901fe03f825d009e16c40f1842d015602a4545835f00a501fe1af804f0b62078c216807f015602a40298a8a80ff10b404e862d009e16c436a807f1b92177c3c48d7880ff0d7c0f180c5020e014c561404f99ae013a029cd6504de1bd4385404f809e08f403f804f085a069433a85c3013e014c14581b4813f10b40d2807f016204d404e85b108361344140820b05da027c0b2407f885a01fc39681a480ff08f4027c1350b6210b419a832f02da013c03f818f066a0c1c11782350ed608242f58599019230aa03fc32f122a08bc130404f83c602041f183eb07b201fc59f8b4516822d1c550804f0aca162438382410d9a2b8c16b80df08f22c4a0b6c0b1066a10b409a809d08360596097895b04f904d62d8842d02ca0cd426b81a5015e05b40bb81b7026a1a1415c416d885a135c0d2804d015d05962d8816502da02bc0268135836e04d20b6c16509ae16c405785c30cea178c0da81d3036e01362eb804c82cb10b426b81a482c7026c097404582c601120b0c2cb1479052651f82671479044608880a50552097c565865115a1044656782d104fe2b743288ad4802b00543e540d181a21832067cb7305a22d7a065c3f90bae184a056c0ab018a2452053c023021901be162806e80a30e3c17240218a1210d4672802109e1009e172804102d9006e0b08cbf02c2033c0b28b25015a006c2c88c370012315c5258c2f194e292451585e514ae095c12389630222256200dc591186e002462b8c2f195211cc65380a516422aec5c380270292079c028854b0ae22e7c00d8afb014e032c54140a78b2230dc0048011038a12540bd80a680a32e1c55d85b30bca095c5ce80cb048e2a0c3d182e7021a1daa013c02717362c845c38ba10ad2079c151858d00a21a4434986890de606c42da861f04da2e7c2f98c8c815b05840b280cf1472164461b8009002230bc6548b2507a20294013844108e62e6c5908b870ad205240f3828304e6253c3758689035e31040568a82819f05940b08179019e16042f64179855e05e20b2c1610b22179c0bc8c2d02c905e60bc82b5043e292a0bcca4f014a2e5a0b2c299019d05860b085e716820aa40b08267149632ac5928a5504760aa41338a4b1956287c11185e514ae02446558a1f0ae60e444938497001600242088db1018228aa0b0c161149e0aa45d14161850e0ad4526415d8a920e820adc0090725049603982c50f1d024e09f806d00e2287203ac21700ea0962037c18b16cd017e037824b0aba088201dcb7b08d616542244017807600ac02f81610076332c0ae8d2705be05945ff815b05d6) (q (ReplayFast.packedGroup 6 0x5d40f88c190d160e7c59c81af169d010e0188b6316c2053c0538b3480632bb457582cb15cd00be0178af315ee0b2c57a402f964e2cbc0ba8b2c804f00d4594803315d201240148043006200cc607802703be2d742b6811d166e2da453f81e5088e00b43f5868d013603c40174027802e01f40248026808b00040434043821a012407e811b086a0fd42258199008a021a014c10d009200a408d83f518f100a602181b7165200a40db801716a500a611f81b716d600a411f810d009206dc01b801708e604fc2b381f100ae3844094816907c609c40c286ef056e1c340dd858b0b45015e0f88049036e055c6db818518f2303c02b8b17194a2cda014c23f009206dc01b813f178206f458681571b6e2c8c0c283e318f232c45f0805715222f0c0148b8c837b01240db823f178207c401b801701ce306470886890e1235920ddcb8f15f22df460c870f04e106de01b805907a6021a0dac04901f106ce2bb8c14836310d40cc402980520a7413b41af853e0b52067c0cf16c22da41328b70834b06945de82691789069613282c1178100ee2d2843502ae0692007c03b001d03de07b800e81d703ac00740d381a6003a06bc0d7001d06b6124800e8227044c00741ab85d6003a015c02b001d06a617c800e8197032c00741a799f6003a0d2c1ab001d068e0de800e83332dec00740218042003a0cac1ef001d04de09b800e82b3056400741898312003a05bc0b7001d0096012800e83230bec007418f844a003a0c6cd0b001d061e4cf800e830b0aec0074181830a003a0bdcc69001d05e6638800e82e7348c00741718e6a003a0b7ccd9001d05b643a800e82cb2f2c007416398ee003a0b0c75b001d0556665800e82a7349c007414b890e003a0a4cd91001d04f609e800e826b3614007412f9ada003a096cd2b001d049e64a800e824b33dc007411f9982003a08ec711001d046e523800e823331ac007411186f2003a087c28f001d0436291800e821314dc0074107897a003a082c4cb001d040e264800e81ff130c00740fd8a12003a07dc527001d03e62a1800e81eb14fc00740ef8a76003a06fc539001d0376286800e81ab142c00740cf819e2d9c1338b5e819f0a1c10f8b5c818f149400740bf8b2230bc14c8256803f007c1c040b593ca003a059c173001d02c61f8811a815b015c38040a983d209ec0f540a38b5e118a04cc351017101fe2d587b880e702a4051406784be2e9a022c1570089016e5ed8d7c80a310cc2548cdc80931314007403b9bfe349a011c52b1232026441c4007800e279401140078046001c0898283183a012401d89d080930004011800702260a0c3a6803b00a2303c30684d5022e318466886810092016c167898a80a3001c0118113050600ec60e8187000231ec0288113030e3344660860d0272045c43f4051850601c40628c69106a28a45528aa300da080c1768aad025a09a40818413154d00ee0008521000e307420d803b01de252a01dc0b500e2148401d4007800e00760c380c50d8a257a003c001003a0a0c038841b0a4202d4003803b868619aa003c001003a061c01180c5000e0a0c2908525083600ec0778942807701c405a8a2907ee070c6bb8805017e17543ff86130e4d0076003818700460314000801d19b2036c16c8007003a036c28f8023000233640c380c5083600ec1a180511072254c18b80b3020a064433582bf0132019c0398919119e037c05840518836008c003801d01b600ec0008cd9030e03144af83430a3e000420d80b301fe0644335852b00ce01cc67b87e910960c640588105057e037a01dc187128a366c4df882b1b5a141433f86c70cca242c51b8cf713a50076003818700460314000841b098a007401d89451b3626fc415809b0a0a1b1c4858cf713a628dc339867917b2198c36982ff01aa1384033840506fa0294088876b0e5500ee4f9895f016603fc424401d8046131429280010836148405a803b068601444ac8191024a025c4208099003a248465986470bae234c0bb8744803b025c04c801d1241014601184c5007606ec34186550cfe1b443328687016a14840c380c50a4a106c1fb848507ae10542ea83970c8e0c0c18580511b5e139440084310942049c40781bb0d06198c1a180b50a42000420d81911b66025c08886cb046d01460118525016a106c1fb8d770c4a18840dd86830caa14841eb85d50c8e0c0c028867f0cca1214331834310222de40c88801012e0072028c50b064d00ee6078007007601444a18805127625341a381990e3224ca028c0b50a42001c011841b069201444e48cf701f20642028c0070046149420d80bf1ba217543128647060627842858018807702d42908023181e001c0c380c50a4a000420d803b100a20a41c183f70a06195c05f867f0d061ae440085d50da219542188647082a019400e8ac1012e099c202403b981e001c192803b128603d449d403b800e0d240ec89c6803b1494181830b02a203742e485e30e8a190200cc773018d001e0c380c5000e022466b8cc30156005c48a4007804600ec14785d70bc617941b681870002007460786e1003201fc30a8051000e01b2028c28f0bc61794028800785fa0ca40db800680a300041418071051e0bbc683805080ff00041418071051e17942ed86e900da01441218bbb02361dac61b4051819e048200ccc0f0506) (ReplayFast.packedGroup 6 0x31c000801901fe303c0c28064803300542d8800100fe17bc05a860d08ca0064337845b0301006600880b5002a16c406280010bde17540f1800d001e005c0638165000a032c09e85cb0aee186c1418019106a007c4eb805315bd007e167803910f90066062802a802b003400b80b5018e000400a85db0bc20064054826b08ca02b40ed812b0af2032a00cc011016a0314002800d001e007c0eb8ab8802b031c323830302e20014006800f003e00440b280010bde16a400c8615002a2e5200cc0d50031004600b80d3001a003c00885cb0b9a0cec0714011818e360c6458005015e175c06587450021003600b80c702ca0004002800d01fe008c0578d8306ba07ec23a85e1036600ec06585790af604ac019829505663222019c35d01a6001401986b1191100ee01d80170046360c05785d7001a03fc0008dd3008100ee0638023001a03fc1ae832f00c208540b64023801a03fc05a8049000200141418023016e04e4062883500762a5a011c0b5018a000401180ab1bc501260008023016a03140078017018e001417e85cd0196051417888351545010609685d2807709e4491400f802e05842368c1d06a2043c05a8001030e33ac62f80ab1ba6003c0628de2802f00ec06385ad019601040578d830bae1d1400b4041818e00ec2d680cb0b62059405a80050092183409c8041057e051423681610506120c3b280c504f220d400a8a9a8083031c01d85ad0196001402481390b62010447e80c7007616b406580050b620262024c001030d010600081870c1a00ec06385ad0196001413c8282807700042f840398a3e31841a188350d0608c432a89f907ae2812015c835002a2b22011c0dd024d005e0028c8b002315840b6400d800203e2004c33f1375001601580050012005c06f8109020a00440068141167e2d1c1348b40801301ac00b8011000a037c2f38211197e04fc0ca810501a2106c0048097167e2d0413f889b0316016c4244009802e00442f380d10012054424b8a788013005c00285e50212191a002c017002200ec2f38039002e00ec0208703001600140b1800901821b2c2f38cab04761c8c0088cbf01a21cac01186671579008e0c582a90046287a020c0b50022005c01d8cbf0bca02bc062883505b500ee008803b007b353c38b8030807700d407b81fd05c9006e00388a6802f03e400b83e10022183405a801b018a20d403780a71551006e0088cbf0079005e00880d1002e00ec00d813f032a01040af808d1ae602d441a8b3f168209945544041803600ec09f8195002e027a01dc03b003600f600880a5008100ee027805d024d006e00b819f0036005c39180ce8037005c03982af02fd005e00880d100750046008802b002e037412280eb02f600f40258078802f047c008802b0486125c12181208023005c0158011009200c200bc011009200ac00b839705c900460da801100560124086801b07ba06ac0b981890246055c3b2800705ed006e024802b033a012401581b5022617942f38c2f194e19a465480bf0ed606a40b581ff0476006a008c0490362040407e843508ce00ac08680110432083c5c24011809200ac086806302e60042031c1b10b4a11f40584011809206c408080fd086a119c0c1802b021a30dc008806318de340c24a406b81aa04b42f285e700d5027e04f80a0814f0b1c4f9405f81ba0632020c2bd00bd00f601e80410239026e0c58071147d024e049808f07f617c2049cbdf009d00be04d802e811f024c083808f020a040c036816f02f9024e0638107020603f409385e502e2184c39f408f820a041c047828308be040c03680a701260d2c1a782ef0272020a049c0a702061b2c22f808f02aa0414141845d00da33ac0558071012628d409d40a782061b2c047845f08ba2d5469c408f88be1174082810300da041c06d82830d96029c17982f119a2023c05580711a9e28fc50e818b0045029e082810300da0a0c06b801f00e228ea04fc09f0586099451f4091822e1f2a006c049020a0032040c0df021213c40408a590a9a0e32035c1110c7900966a7810d00d600940058009186e16142a4838d08ae0642035c09100d502960248105025e30e42a4815a8137026c14682c11609026e58782651611010e02183de807300e406a8210810f31ec4e8405d81fa32c201ac05d0069020607e8109150d01f60af848901ca04da03dcc2f01d1019e55382691559017602e82a900cd0176526829714a500361c6838f0a9a152c006843f00b901e608680fd1875017608480df001632e2018c05d00620b4412f8b6080af114c24c405581f20414081811b0165011621c84d48087002c69e403b8ed630e2017c02f162100d65d58a5105562e92018c05d16ee02945b1402f961609a45834029821a03f423440178052005c040807b00920e441c7815d007500b65528aab05962ab2014c017010200a465d808100f231d40b840298052005c040804905c900a61ee8b40804f06842c98740802f0124013801701f1009e024810d00aa01646db84e901e9005e0148017009204fc022807d006605a4013802d15fe2bf458083dd05962c0a016c473005a2d440ba8b56805b00b424e8b52805b2d641ee8188804f012400b8045006605a403e8c0f006a00a4239813f004e11c424e83dd005e00c4021805703d200b434586ed16ee111c139405784ea))) (q (ReplayFast.packedGroup 5 0x2140cb8013026d003e0008034800700540058007000a00040078c2f004a004400c800306060c1c08c8255002d006600380fb000200146b98d5900d2350c35585c30042128c07080bc8007003c0088001000e009400a800b01f605cc0028131186e000c0c985eb188a01ec00bc6ab0061000e0078007026204cc08f80070e520c240008c37004a30bc00a800b01f605cc00180050c2200c4036841315b6051c1764011800e03ec000858118c631d2007c0150016000400280170022003c07e81a6801f090c6588497001d005e00082e4802b001c2f280ae8017001c07d8001000a037c00a84f1002e002c0cb807d17be020460f808f003617942f38018803700040be400b8016178c05780068017000c06f800701f6000400a84f1003e006c0028017001617ac0118d590b0e02ec128848d00ae06e2011c0010006005400d85eb0b02001406f800701f613c435585c3004611440be4023871e05f200fc0050002005c005800701f60a0c036801e8037001400080df000e03ec278801700160a0c2f285e70036006400fc08f09aa307c0998d5905e2170c08580828033001400b80fb0b5616bc00c82e10b7e00fc6cc40178876005a00cc0fb000a006200dc0fb000a01b435585ab0b5e00666ac8027091a005e21b84d4802b001c396809502d9000e003834f06d60c1c07d88950292054c0448005000200542f28ca90006349406186ab0b860254381819d000e0d3c0a980fb0002001406f848d09aa17fc148808e802b001c1a7836b060e34e41ca814902a602240008005002a037c5ef801702fa01b4355829103f203cc10d848c802f001c0a481530002020402185bb0bd5005605580fb050603d40ac84e901fa063c00a800f0286085c52840158d56068c0a682e4801f289c51282970596288c0128a20801710f40224007816a002c60e8007112620d400282830036001c00080710836036432f8663182e1b0400788870592093c004886b06320494459400f818e000460786130c1a17540b3400b906a031400282830002003c0388a29004a104c38b805907ba002c0168585029500460fe81070051003e00b809700220014000800f00da00dc1c881770029005e0628005050600040388a6f04c628a2008c0c50002003c008806715490046002800100da098c06285e70402004200ac0070b1d004611d8a7115762b140648b24801f0004002828300e2031441a8a28801b0014006800f000200440c3801505da005c06380cb016a04f414182b30aee172c3068165018a20d454c8091158d005600a85b1002200340078017016a000400280c50032081c2b18233016e2db40664019816a) (q (ReplayFast.packedGroup 4 0xa0c03880b501f232b400180c5106a0b145698a2f031606b406d4009825602d400680030d560b146b9883515b22b341348ad2800f003400380f90166046c6078c7f071e30fc0cd40079b06034c003849301f1001e0068003058a011c14180070c1a026c049818b01e6098c05b8497151d001e00080f88007000400287c100062744003884902aa017c0bc8089065603e41b580e71412229c15f84a5067a0a92003c00100aa00240038a048013000c4e8832119ae249a003c00313a2022415f800101f2129400388a7000a1f046988117022a28244d7818705ba01d446d400780062744000834f054204d41ca8d39141e03f450289f3124e19ec4c5400386be00143e08001001a000c453817910920c5c0038a050236282400589af010e0024338809c801702d44af8003114e001c50280fd0002031c077808f02f2212418780b7141e249c6c089f2800f000400188a702f2212418b80af001a00143e08441042e01dc46d8007181e01340b78a0909aa16bc0d28050800f000400188a702f2212400287c11692199435e800d062e01dc46d80af0bae0d7405a895f06be26bc0438731062a282449380a30ea9000e05a801c80030004002828300e2001c069800b00020054001803d0002001400180150016001c0078011006e0b92008c0fb1a3e) (ReplayFast.packedGroup 3 0x5050600040038005024e02d400680dd01f201c46c78003058e290413181f51bc5001e0008005001a02ca001c003000a00040878c1d06a200342ed800901f2001c04784d5079e02e2004c3a10b0236d463a4007801a001405986e9001a3074087800505062a1408d82ad0b5e022c076802e8007001c006800505060004038800901a602bc00185e1058a293c03688ab050a098c174820108162482004c00d016a00040048003106a0b1455f4009816a0312003c00d000a0004003800900163284057400b80020014006828300e2001c00480b501f2000c0628835091e0b140b88c99145d00260048c8b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21309 : (runProg 6 (evenMask 217) (s21309,get4 s21309 0) p21309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h72 h80 h88 h102 h103 h120 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u64 := (R (R (R (R (R Z7433 u16 16) u24 24) u80 80) u88 88) u128 128)
  have good : Claims4 f s21309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5099 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,(R Z5809 u102 102),Z1031,Z1031⟩,Z1943,Z2946⟩,⟨⟨Z187,(R Z5249 u102 102),Z187,Z187⟩,⟨Z1335,(R (R Z6938 u16 16) u80 80),Z1335,Z1335⟩,Z2211,Z3463⟩,⟨⟨Z501,(R Z5445 u102 102),Z501,Z501⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7241,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u45 Z2336 45),Z3762⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5619 u102 102),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1730,(R (R Z7505 u24 24) u88 88),Z1730,Z1730⟩,(R u113 Z2558 113),(R (R Z4918 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5130 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z6721,Z1095,Z1095⟩,(R u8 Z2034 8),(R u127 Z3037 127)⟩,⟨⟨Z281,(R Z5283 u102 102),Z281,Z281⟩,⟨Z1374,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z1374,Z1374⟩,Z2237,Z3540⟩,⟨⟨Z544,(R (R (R Z5478 u60 60) u102 102) u124 124),Z544,Z544⟩,⟨(R u29 Z1508 29),(R (R Z7333 u24 24) u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 Z2397 45),Z3874⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5669 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1814 u103 103),(R (R Z7650 u24 24) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2649 u56 56) u60 60),Z4974⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),(R (R Z6785 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2136,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5347,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1414,(R (R Z7111 u24 24) u88 88),Z1414,Z1414⟩,Z2272,Z3617⟩,⟨⟨Z567,(R (R Z5529 u60 60) u124 124),Z567,Z567⟩,⟨(R u29 Z1555 29),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z2485 u80 80) u128 128),Z4192⟩,⟨⟨Z932,(R Z5718 u102 102),Z932,Z932⟩,⟨Z1832,Z7776,Z1832,Z1832⟩,Z2734,(R (R (R Z5033 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5209,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),Z6848,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2178,Z3393⟩,⟨⟨(R u65 Z441 65),Z5410,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,(R (R Z7173 u16 16) u80 80),Z1447,Z1447⟩,(R u45 Z2303 45),Z3688⟩,⟨⟨Z605,(R Z5564 u103 103),Z605,Z605⟩,⟨(R u64 Z1613 64),(R (R Z7446 u16 16) u80 80),(R u64 Z1613 64),(R u64 Z1613 64)⟩,(R u49 Z2523 49),Z4534⟩,⟨⟨Z988,(R (R Z5750 u60 60) u124 124),Z988,Z988⟩,Z1856,(R u120 Z2867 120),Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5107 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z1983,Z2989⟩,⟨⟨(R Z192 u72 72),(R Z5259 u102 102),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1343,(R (R Z6975 u24 24) u88 88),Z1343,Z1343⟩,Z2219,Z3489⟩,⟨⟨Z506,(R Z5455 u102 102),Z506,Z506⟩,⟨(R u93 Z1489 93),Z7251,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2356 109),Z3794⟩,⟨⟨Z741,(R Z5626 u103 103),Z741,Z741⟩,⟨Z1737,(R (R Z7571 u24 24) u88 88),Z1737,Z1737⟩,(R u49 Z2578 49),Z4931⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5139 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1119 u24 24),(R (R Z6733 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u8 Z2043 8),(R u127 Z3044 127)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5295 u60 60) u124 124),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1383,(R (R Z7074 u16 16) u80 80),Z1383,Z1383⟩,Z2246,Z3572⟩,⟨⟨Z548,(R (R Z5491 u60 60) u124 124),Z548,Z548⟩,⟨(R u93 Z1528 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u127 (R u109 Z2420 109) 127),Z3881⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5680 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,(R (R Z7662 u24 24) u88 88),Z1820,Z1820⟩,(R u120 Z2660 120),(R (R Z4988 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1169 u24 24),(R (R Z6806 u24 24) u88 88),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2152,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R Z352 u103 103),Z5368,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1419,Z7125,Z1419,Z1419⟩,Z2279,Z3633⟩,⟨⟨Z574,Z5537,Z574,Z574⟩,⟨(R u29 Z1567 29),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2506 113),(R Z4220 u102 102)⟩,⟨⟨Z941,(R Z5723 u102 102),Z941,Z941⟩,Z1836,(R u120 Z2764 120),(R (R Z5048 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z5217,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u93 Z1293 93),Z6857,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2184,Z3413⟩,⟨⟨Z471,Z5425,Z471,Z471⟩,⟨Z1456,(R (R Z7193 u16 16) u80 80),Z1456,Z1456⟩,(R u109 Z2314 109),Z3719⟩,⟨⟨(R Z614 u80 80),(R (R Z5578 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z7454 u16 16) u80 80),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u49 Z2529 49),(R (R Z4592 u102 102) u103 103)⟩,⟨⟨Z993,(R (R Z5771 u60 60) u124 124),Z993,Z993⟩,Z1861,(R (R u120 Z2887 120) u128 128),(R Z5080 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5113,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1996,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z227 65),Z5263,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1354,Z7002,Z1354,Z1354⟩,Z2224,Z3500⟩,⟨⟨Z511,Z5459,Z511,Z511⟩,⟨Z1500,Z7266,Z1500,Z1500⟩,(R u109 Z2362 109),Z3823⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5644 u60 60) u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1761 u102 102),(R (R Z7635 u24 24) u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2604 113),(R (R Z4949 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5143,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1139,(R (R Z6749 u16 16) u80 80),Z1139,Z1139⟩,Z2083,(R u64 Z3171 64)⟩,⟨⟨Z300,Z5305,Z300,Z300⟩,⟨Z1395,(R (R Z7079 u16 16) u80 80),Z1395,Z1395⟩,Z2255,Z3585⟩,⟨⟨Z556,(R (R Z5506 u60 60) u124 124),Z556,Z556⟩,⟨(R u93 Z1532 93),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u64 Z2449 64),(R Z4088 u102 102)⟩,⟨⟨Z907,(R (R Z5690 u60 60) u124 124),Z907,Z907⟩,⟨Z1824,Z7733,Z1824,Z1824⟩,(R u120 Z2673 120),Z5007⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5180 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,(R (R Z6822 u24 24) u88 88),Z1193,Z1193⟩,Z2164,Z3328⟩,⟨⟨(R u8 Z366 8),(R Z5385 u102 102),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1427,Z7131,Z1427,Z1427⟩,(R Z2289 u124 124),Z3672⟩,⟨⟨(R Z588 u16 16),(R (R Z5548 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7434 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2511 113),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨Z969,(R (R (R Z5729 u60 60) u103 103) u124 124),Z969,Z969⟩,Z1847,Z2778,Z5059⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5230,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1310,(R (R Z6889 u24 24) u88 88),Z1310,Z1310⟩,Z2188,Z3437⟩,⟨⟨Z481,Z5432,Z481,Z481⟩,⟨(R Z1464 u124 124),(R (R Z7199 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3733⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z5595 u60 60) u124 124),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7461 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2550 113),(R (R (R Z4640 u60 60) u103 103) u124 124)⟩,⟨⟨Z1004,(R (R Z5791 u102 102) u103 103),Z1004,Z1004⟩,Z1868,(R (R u120 (R Z2892 u88 88) 120) u128 128),Z5088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5122,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2002,(R Z2998 u124 124)⟩,⟨⟨(R u8 Z261 8),(R (R Z5277 u102 102) u103 103),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1359,(R (R Z7056 u24 24) u88 88),Z1359,Z1359⟩,Z2232,Z3531⟩,⟨⟨Z522,(R (R Z5473 u102 102) u103 103),Z522,Z522⟩,⟨(R u29 Z1504 29),(R (R Z7299 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2384 45),Z3861⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5658,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1770,(R (R Z7645 u24 24) u88 88),Z1770,Z1770⟩,(R u113 Z2614 113),Z4961⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5157 u102 102) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2116 109),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z320,(R (R Z5324 u60 60) u124 124),Z320,Z320⟩,⟨Z1407,(R (R Z7107 u24 24) u88 88),Z1407,Z1407⟩,(R Z2266 u60 60),Z3595⟩,⟨⟨Z561,(R (R Z5518 u60 60) u124 124),Z561,Z561⟩,⟨(R u93 Z1536 93),(R (R Z7416 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2472,Z4136⟩,⟨⟨Z925,(R (R Z5705 u60 60) u124 124),Z925,Z925⟩,⟨Z1828,Z7742,Z1828,Z1828⟩,(R u113 Z2714 113),(R Z5023 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5194,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1198 u88 88),Z6839,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2171,Z3339⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z5392 u103 103),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1441,Z7146,Z1441,Z1441⟩,(R u45 Z2297 45),Z3680⟩,⟨⟨Z594,(R (R (R Z5556 u60 60) u102 102) u124 124),Z594,Z594⟩,⟨(R u93 Z1593 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2516 113),(R Z4390 u103 103)⟩,⟨⟨Z983,(R (R Z5740 u60 60) u124 124),Z983,Z983⟩,Z1851,(R u120 Z2817 120),(R Z5065 u103 103)⟩⟩,⟨⟨⟨Z175,(R Z5239 u103 103),Z175,Z175⟩,⟨Z1327,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1327,Z1327⟩,Z2198,Z3455⟩,⟨⟨Z496,Z5438,Z496,Z496⟩,⟨(R u29 Z1470 29),Z7218,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2332 45),Z3758⟩,⟨⟨(R Z696 u13 13),Z5603,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7471 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2554 113),(R (R Z4724 u60 60) u124 124)⟩,⟨⟨Z1023,(R (R (R Z5799 u60 60) u102 102) u124 124),Z1023,Z1023⟩,(R u109 Z1917 109),(R u113 Z2927 113),(R Z5094 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5103,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1035,(R (R (R Z5814 u60 60) u102 102) u124 124),Z1035,Z1035⟩,Z1945,Z2965⟩,⟨⟨(R Z188 u72 72),Z5252,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1336,(R (R Z6972 u24 24) u88 88),Z1336,Z1336⟩,Z2212,Z3464⟩,⟨⟨Z502,(R Z5446 u103 103),Z502,Z502⟩,⟨(R u93 Z1484 93),Z7242,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2337 45),Z3763⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z5620 u102 102),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1734,(R (R Z7506 u24 24) u88 88),Z1734,Z1734⟩,Z2574,Z4919⟩⟩,⟨⟨⟨Z35,Z5132,Z35,Z35⟩,⟨Z1114,Z6722,Z1114,Z1114⟩,(R u8 Z2037 8),(R u127 Z3038 127)⟩,⟨⟨Z290,(R Z5286 u103 103),Z290,Z290⟩,⟨Z1380,(R (R Z7071 u16 16) u80 80),Z1380,Z1380⟩,Z2238,Z3542⟩,⟨⟨Z545,(R Z5482 u103 103),Z545,Z545⟩,⟨(R u29 Z1509 29),Z7363,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2409 109),Z3875⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5672 u102 102) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z7652 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2652 u60 60),(R (R Z4976 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5163 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R (R Z6786 u16 16) u80 80),Z1148,Z1148⟩,Z2138,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5349 u60 60) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1415,(R (R Z7112 u24 24) u88 88),Z1415,Z1415⟩,Z2273,Z3618⟩,⟨⟨Z568,(R Z5533 u102 102),Z568,Z568⟩,⟨(R u29 Z1556 29),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2486 u80 80) u128 128),Z4198⟩,⟨⟨Z933,(R Z5719 u102 102),Z933,Z933⟩,⟨Z1833,Z7779,Z1833,Z1833⟩,Z2753,(R Z5034 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5211,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z6849,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2179,Z3395⟩,⟨⟨(R u65 Z446 65),(R (R Z5415 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1450,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z1450,Z1450⟩,(R u45 Z2306 45),Z3708⟩,⟨⟨Z606,(R (R Z5569 u60 60) u124 124),Z606,Z606⟩,⟨(R u64 Z1619 64),(R (R Z7447 u16 16) u80 80),(R u64 Z1619 64),(R u64 Z1619 64)⟩,(R u49 Z2524 49),Z4536⟩,⟨⟨Z989,(R (R (R Z5758 u60 60) u102 102) u124 124),Z989,Z989⟩,Z1857,(R u120 Z2869 120),Z5073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5109,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1040 u88 88),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z1984,Z2990⟩,⟨⟨(R Z193 u72 72),(R Z5260 u103 103),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1348,(R (R Z6976 u24 24) u88 88),Z1348,Z1348⟩,Z2220,Z3493⟩,⟨⟨Z507,(R Z5456 u103 103),Z507,Z507⟩,⟨(R u93 Z1490 93),Z7257,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2358 109),Z3797⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R (R Z5629 u60 60) u103 103) u124 124),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1752,(R (R Z7572 u24 24) u88 88),Z1752,Z1752⟩,(R u49 Z2579 49),(R (R Z4934 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5140 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1121 u24 24),(R (R Z6736 u24 24) u88 88),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u8 Z2045 8),(R Z3049 u124 124)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5298,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1386,(R (R Z7075 u16 16) u80 80),Z1386,Z1386⟩,Z2247,Z3575⟩,⟨⟨Z550,(R (R Z5496 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1529 93),(R (R Z7403 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2421 109),Z3888⟩,⟨⟨Z894,(R Z5681 u103 103),Z894,Z894⟩,⟨Z1821,(R (R Z7667 u24 24) u88 88),Z1821,Z1821⟩,(R u120 Z2661 120),Z4991⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5170 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1170 u24 24),(R (R Z6819 u24 24) u88 88),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2156,(R u64 Z3280 64)⟩,⟨⟨(R u8 Z354 8),(R (R Z5370 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1421,Z7128,Z1421,Z1421⟩,Z2281,Z3639⟩,⟨⟨Z579,(R (R Z5539 u60 60) u124 124),Z579,Z579⟩,⟨(R u93 Z1580 93),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2507 113),(R Z4222 u103 103)⟩,⟨⟨Z960,(R Z5725 u103 103),Z960,Z960⟩,Z1837,(R u120 Z2771 120),Z5049⟩⟩,⟨⟨⟨(R u8 Z147 8),(R (R Z5219 u60 60) u124 124),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1304,Z6863,Z1304,Z1304⟩,Z2185,Z3417⟩,⟨⟨Z472,Z5426,Z472,Z472⟩,⟨(R Z1461 u124 124),(R (R Z7195 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u109 Z2315 109),Z3726⟩,⟨⟨(R Z616 u80 80),Z5579,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z7455 u16 16) u80 80),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u49 Z2531 49),(R (R (R Z4612 u60 60) u102 102) u124 124)⟩,⟨⟨Z997,(R (R Z5776 u60 60) u124 124),Z997,Z997⟩,Z1862,(R (R u120 (R Z2888 u88 88) 120) u128 128),Z5081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5116,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1998,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z232 65),(R (R Z5265 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1356,Z7039,Z1356,Z1356⟩,Z2225,Z3503⟩,⟨⟨Z512,(R (R Z5461 u60 60) u124 124),Z512,Z512⟩,⟨(R u29 Z1501 29),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2365 109),Z3830⟩,⟨⟨Z767,(R (R Z5650 u60 60) u124 124),Z767,Z767⟩,⟨Z1762,(R (R Z7637 u24 24) u88 88),Z1762,Z1762⟩,(R u113 Z2605 113),Z4953⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5145 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,(R (R Z6764 u16 16) u80 80),Z1140,Z1140⟩,(R u45 Z2084 45),(R Z3183 u61 61)⟩,⟨⟨(R u8 Z308 8),(R (R Z5310 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1396,(R (R Z7083 u24 24) u88 88),Z1396,Z1396⟩,Z2257,Z3589⟩,⟨⟨Z557,Z5510,Z557,Z557⟩,⟨(R u93 Z1533 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u64 Z2452 64),(R Z4092 u103 103)⟩,⟨⟨Z920,(R (R Z5695 u60 60) u124 124),Z920,Z920⟩,⟨Z1825,Z7734,Z1825,Z1825⟩,(R Z2678 u124 124),(R (R Z5009 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5184 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1195 u88 88),(R (R Z6823 u24 24) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2165,Z3333⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R Z5387 u60 60) u102 102) u124 124),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1430,Z7137,Z1430,Z1430⟩,(R Z2291 u124 124),Z3675⟩,⟨⟨(R Z590 u16 16),(R (R Z5551 u102 102) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2512 113),Z4350⟩,⟨⟨Z970,(R Z5730 u103 103),Z970,Z970⟩,Z1848,(R Z2785 u102 102),Z5060⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5232 u60 60) u124 124),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1311,Z6892,Z1311,Z1311⟩,Z2189,Z3451⟩,⟨⟨Z483,(R Z5434 u102 102),Z483,Z483⟩,⟨(R Z1465 u124 124),Z7205,(R Z1465 u124 124),(R Z1465 u124 124)⟩,Z2329,Z3735⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z5599 u102 102),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7462 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2551 113),(R (R Z4664 u60 60) u124 124)⟩,⟨⟨Z1005,(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),Z1005,Z1005⟩,Z1869,Z2893,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5124 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R (R Z5866 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2030,Z2999⟩,⟨⟨(R u8 Z262 8),(R Z5278 u102 102),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1362,Z7065,Z1362,Z1362⟩,Z2233,Z3533⟩,⟨⟨Z531,(R Z5474 u102 102),Z531,Z531⟩,⟨(R u29 Z1505 29),(R (R Z7300 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2386 45),Z3866⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5660 u60 60) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1789,(R (R Z7647 u24 24) u88 88),Z1789,Z1789⟩,(R u113 Z2615 113),(R (R Z4963 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5158 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),(R (R Z6782 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2121 109),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z340,(R Z5332 u103 103),Z340,Z340⟩,⟨Z1408,(R (R Z7108 u24 24) u88 88),Z1408,Z1408⟩,(R Z2267 u60 60),Z3614⟩,⟨⟨Z562,Z5521,Z562,Z562⟩,⟨Z1552,(R (R Z7417 u16 16) u80 80),Z1552,Z1552⟩,(R Z2482 u128 128),(R Z4160 u103 103)⟩,⟨⟨Z927,Z5712,Z927,Z927⟩,⟨Z1829,Z7748,Z1829,Z1829⟩,(R u113 Z2719 113),(R Z5024 u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5200 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),Z6840,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2175,Z3341⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R Z5394 u60 60) u103 103) u124 124),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1442,Z7149,Z1442,Z1442⟩,(R u45 Z2298 45),Z3682⟩,⟨⟨Z595,(R Z5560 u103 103),Z595,Z595⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7441 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2518 113),(R Z4392 u103 103)⟩,⟨⟨Z984,Z5741,Z984,Z984⟩,Z1853,(R u127 (R u120 Z2818 120) 127),Z5067⟩⟩,⟨⟨⟨Z181,Z5242,Z181,Z181⟩,⟨Z1328,(R (R Z6935 u16 16) u80 80),Z1328,Z1328⟩,Z2199,Z3458⟩,⟨⟨Z497,(R (R Z5440 u60 60) u124 124),Z497,Z497⟩,⟨(R u29 Z1473 29),(R (R Z7228 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2333 45),Z3759⟩,⟨⟨Z715,(R (R Z5605 u60 60) u124 124),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7489 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2555 113),Z4906⟩,⟨⟨Z1024,(R Z5800 u102 102),Z1024,Z1024⟩,(R (R Z1920 u102 102) u103 103),(R u113 Z2933 113),Z5095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5104,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1036 u88 88),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z1946,Z2978⟩,⟨⟨(R Z189 u72 72),Z5253,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1341,(R (R Z6973 u24 24) u88 88),Z1341,Z1341⟩,Z2215,Z3465⟩,⟨⟨Z503,Z5449,Z503,Z503⟩,⟨(R u93 Z1485 93),Z7248,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2338 45),Z3764⟩,⟨⟨(R Z722 u77 77),(R (R (R Z5622 u60 60) u102 102) u124 124),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1735,(R (R Z7567 u24 24) u88 88),Z1735,Z1735⟩,(R u49 Z2576 49),Z4923⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5133,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1116 u24 24),Z6724,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u8 Z2039 8),(R u127 Z3042 127)⟩,⟨⟨(R Z294 u72 72),(R Z5287 u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1381,(R (R Z7072 u16 16) u80 80),Z1381,Z1381⟩,Z2242,Z3543⟩,⟨⟨Z546,(R Z5483 u103 103),Z546,Z546⟩,⟨(R u29 Z1510 29),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u127 (R u109 Z2411 109) 127),Z3877⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5675 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,(R (R Z7653 u24 24) u88 88),Z1818,Z1818⟩,(R (R Z2653 u56 56) u60 60),Z4977⟩⟩,⟨⟨⟨Z88,(R Z5166 u103 103),Z88,Z88⟩,⟨Z1160,(R (R Z6787 u16 16) u80 80),Z1160,Z1160⟩,Z2150,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5358,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1416,(R (R Z7113 u24 24) u88 88),Z1416,Z1416⟩,Z2275,Z3619⟩,⟨⟨Z569,(R Z5534 u103 103),Z569,Z569⟩,⟨(R u29 Z1564 29),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2487 u80 80) u128 128),Z4200⟩,⟨⟨Z934,(R Z5720 u102 102),Z934,Z934⟩,⟨Z1834,Z7797,Z1834,Z1834⟩,Z2754,(R (R Z5039 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5213 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),Z6850,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2180,Z3397⟩,⟨⟨(R u65 Z447 65),Z5420,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1451,(R (R Z7191 u16 16) u80 80),Z1451,Z1451⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3710⟩,⟨⟨Z611,Z5572,Z611,Z611⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7450 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2525 49),(R (R Z4544 u60 60) u124 124)⟩,⟨⟨Z991,(R Z5763 u103 103),Z991,Z991⟩,Z1858,(R u120 Z2872 120),Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5110,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1041 u88 88),(R Z5830 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z1987,Z2991⟩,⟨⟨(R u65 Z221 65),Z5261,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,(R (R Z6979 u24 24) u88 88),Z1349,Z1349⟩,Z2222,Z3495⟩,⟨⟨Z508,Z5457,Z508,Z508⟩,⟨(R u93 Z1493 93),Z7258,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2359 109),Z3799⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5635 u60 60) u124 124),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1759 u102 102),Z7598,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u49 Z2590 49),Z4935⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5141,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,Z6738,Z1128,Z1128⟩,(R u120 Z2073 120),Z3158⟩,⟨⟨(R Z298 u102 102),(R (R Z5300 u60 60) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1389,(R (R Z7076 u16 16) u80 80),Z1389,Z1389⟩,Z2249,Z3577⟩,⟨⟨Z551,(R (R Z5500 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1530 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u127 (R u109 Z2424 109) 127),Z3890⟩,⟨⟨Z905,(R Z5682 u103 103),Z905,Z905⟩,⟨Z1822,(R (R Z7668 u24 24) u88 88),Z1822,Z1822⟩,(R u120 Z2666 120),Z4997⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5173,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1172 u24 24),(R (R Z6820 u24 24) u88 88),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2158,(R u64 (R (R (R Z3285 u56 56) u60 60) u63 63) 64)⟩,⟨⟨(R u8 Z357 8),Z5377,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1424,Z7129,Z1424,Z1424⟩,Z2283,Z3642⟩,⟨⟨Z580,Z5540,Z580,Z580⟩,⟨(R u93 Z1581 93),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2508 113),(R Z4224 u103 103)⟩,⟨⟨Z967,(R Z5726 u103 103),Z967,Z967⟩,Z1838,(R u120 Z2773 120),(R (R Z5054 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u8 Z148 8),Z5224,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1307,Z6885,Z1307,Z1307⟩,Z2186,Z3433⟩,⟨⟨Z475,(R (R Z5428 u60 60) u124 124),Z475,Z475⟩,⟨(R Z1462 u124 124),(R (R Z7196 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2318 109),Z3729⟩,⟨⟨(R Z617 u80 80),(R (R Z5584 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z7457 u16 16) u80 80),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R u49 Z2532 49),(R Z4624 u103 103)⟩,⟨⟨Z998,(R (R Z5780 u60 60) u124 124),Z998,Z998⟩,Z1863,(R (R u120 (R Z2890 u88 88) 120) u128 128),Z5083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5118 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1999,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z233 65),Z5272,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1357,Z7050,Z1357,Z1357⟩,Z2229,Z3528⟩,⟨⟨Z518,Z5468,Z518,Z518⟩,⟨(R u29 Z1502 29),(R (R Z7296 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2382,Z3850⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5654 u102 102),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R Z1763 u102 102),(R (R Z7640 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u113 Z2612 113),(R Z4958 u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5146,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1141,(R (R Z6779 u16 16) u80 80),Z1141,Z1141⟩,(R u109 Z2110 109),Z3201⟩,⟨⟨(R u8 Z309 8),(R Z5318 u102 102),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1402,(R (R Z7095 u24 24) u88 88),Z1402,Z1402⟩,Z2260,Z3591⟩,⟨⟨Z559,(R Z5513 u103 103),Z559,Z559⟩,⟨(R u93 Z1534 93),(R (R Z7413 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z2457 u16 16),(R (R Z4112 u60 60) u124 124)⟩,⟨⟨Z921,(R (R Z5699 u60 60) u124 124),Z921,Z921⟩,⟨Z1826,Z7735,Z1826,Z1826⟩,(R u113 Z2708 113),Z5016⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5185,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1196 u88 88),(R (R Z6824 u24 24) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2166,Z3335⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5388 u102 102),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1437 u60 60),Z7138,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R Z2292 u124 124),Z3677⟩,⟨⟨(R Z591 u16 16),(R Z5552 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z7436 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2513 113),Z4352⟩,⟨⟨Z979,Z5733,Z979,Z979⟩,Z1849,Z2787,Z5062⟩⟩,⟨⟨⟨Z161,Z5236,Z161,Z161⟩,⟨Z1321,Z6894,Z1321,Z1321⟩,Z2191,Z3452⟩,⟨⟨Z486,(R Z5435 u103 103),Z486,Z486⟩,⟨(R u29 Z1468 29),Z7208,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2330 45),Z3741⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z5600 u103 103),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7464 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2552 113),(R (R Z4684 u60 60) u124 124)⟩,⟨⟨Z1009,(R (R Z5794 u102 102) u103 103),Z1009,Z1009⟩,Z1871,(R u49 Z2895 49),Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5127,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1088 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2031,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨(R u8 Z263 8),(R Z5280 u102 102),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1368,(R (R Z7068 u16 16) u80 80),Z1368,Z1368⟩,Z2235,Z3536⟩,⟨⟨Z539,(R Z5475 u102 102),Z539,Z539⟩,⟨(R u29 Z1506 29),(R (R Z7301 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2393 45),Z3868⟩,⟨⟨(R Z776 u77 77),Z5661,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1812 u103 103),(R (R Z7648 u24 24) u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2616 113),(R Z4971 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5159 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),(R (R Z6783 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2122 109),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z343,Z5335,Z343,Z343⟩,⟨Z1409,(R (R Z7109 u24 24) u88 88),Z1409,Z1409⟩,Z2269,Z3615⟩,⟨⟨Z563,Z5526,Z563,Z563⟩,⟨Z1553,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z1553,Z1553⟩,(R Z2483 u80 80),Z4172⟩,⟨⟨Z930,(R (R Z5714 u60 60) u124 124),Z930,Z930⟩,⟨Z1830,Z7769,Z1830,Z1830⟩,(R u113 Z2720 113),(R (R (R Z5026 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5203,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,Z6841,Z1254,Z1254⟩,Z2176,Z3357⟩,⟨⟨(R u1 Z408 1),(R (R Z5405 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1444,Z7152,Z1444,Z1444⟩,(R u45 Z2299 45),Z3683⟩,⟨⟨Z599,(R Z5561 u103 103),Z599,Z599⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7444 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2520 113),(R (R Z4412 u60 60) u124 124)⟩,⟨⟨Z985,(R (R Z5744 u60 60) u124 124),Z985,Z985⟩,Z1854,(R u120 Z2820 120),Z5068⟩⟩,⟨⟨⟨Z182,(R (R Z5244 u60 60) u124 124),Z182,Z182⟩,⟨Z1329,(R (R Z6936 u16 16) u80 80),Z1329,Z1329⟩,Z2209,Z3460⟩,⟨⟨Z498,Z5441,Z498,Z498⟩,⟨(R u29 Z1474 29),Z7238,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2334 45),Z3760⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5614 u60 60) u124 124),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1712,Z7492,Z1712,Z1712⟩,(R u113 Z2556 113),Z4908⟩,⟨⟨Z1025,(R (R (R Z5804 u60 60) u102 102) u124 124),Z1025,Z1025⟩,Z1925,(R u113 Z2934 113),Z5096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5106 u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1037 u88 88),(R Z5823 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z1948,Z2979⟩,⟨⟨(R Z190 u72 72),(R (R Z5255 u60 60) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1342,(R (R Z6974 u24 24) u88 88),Z1342,Z1342⟩,Z2217,Z3467⟩,⟨⟨Z504,(R (R Z5451 u60 60) u124 124),Z504,Z504⟩,⟨(R u93 Z1486 93),Z7249,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2339 45),Z3793⟩,⟨⟨Z724,(R Z5625 u103 103),Z724,Z724⟩,⟨Z1736,(R (R Z7568 u24 24) u88 88),Z1736,Z1736⟩,(R u49 Z2577 49),(R Z4929 u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5135 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1118 u24 24),Z6725,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2041,(R u127 Z3043 127)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z5289 u60 60) u103 103) u124 124),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1382,(R (R Z7073 u16 16) u80 80),Z1382,Z1382⟩,Z2243,Z3566⟩,⟨⟨Z547,(R (R (R Z5485 u60 60) u103 103) u124 124),Z547,Z547⟩,⟨(R u93 Z1527 93),(R (R Z7401 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2412 109),Z3879⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,(R (R Z7654 u24 24) u88 88),Z1819,Z1819⟩,(R (R Z2654 u56 56) u60 60),(R Z4983 u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5167 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,(R (R Z6790 u16 16) u80 80),Z1167,Z1167⟩,Z2151,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5360 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1418,(R (R Z7115 u24 24) u88 88),Z1418,Z1418⟩,Z2277,Z3620⟩,⟨⟨Z573,Z5535,Z573,Z573⟩,⟨(R u29 Z1565 29),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2490 49),Z4208⟩,⟨⟨Z936,(R (R (R Z5722 u60 60) u102 102) u124 124),Z936,Z936⟩,Z1835,(R u120 Z2762 120),(R (R Z5044 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,Z5216,Z141,Z141⟩,⟨(R u93 Z1292 93),Z6856,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2183,Z3399⟩,⟨⟨Z459,(R Z5422 u102 102),Z459,Z459⟩,⟨Z1453,(R (R Z7192 u16 16) u80 80),Z1453,Z1453⟩,(R u109 Z2313 109),Z3716⟩,⟨⟨(R Z613 u80 80),(R (R Z5574 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7453 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2526 49),(R (R Z4580 u60 60) u124 124)⟩,⟨⟨Z992,(R (R (R Z5765 u60 60) u103 103) u124 124),Z992,Z992⟩,Z1860,(R u120 Z2878 120),(R Z5079 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5112 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1042,Z1042⟩,Z1990,Z2992⟩,⟨⟨(R u65 Z226 65),Z5262,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1353,Z7001,Z1353,Z1353⟩,Z2223,Z3496⟩,⟨⟨Z509,Z5458,Z509,Z509⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z7259,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u109 Z2361 109),Z3800⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5640 u60 60) u124 124),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1760 u102 102),Z7599,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u113 Z2603 113),Z4947⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5142,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1138,Z6740,Z1138,Z1138⟩,(R (R (R Z2078 u72 72) u102 102) u103 103),(R u64 Z3169 64)⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z5304 u60 60) u124 124),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1394,(R (R Z7078 u16 16) u80 80),Z1394,Z1394⟩,Z2251,Z3582⟩,⟨⟨Z555,Z5501,Z555,Z555⟩,⟨(R u93 Z1531 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2435,Z4068⟩,⟨⟨Z906,(R (R (R Z5684 u60 60) u103 103) u124 124),Z906,Z906⟩,⟨Z1823,(R (R Z7669 u24 24) u88 88),Z1823,Z1823⟩,(R u120 Z2667 120),(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5175 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,(R (R Z6821 u24 24) u88 88),Z1190,Z1190⟩,Z2159,(R u64 (R (R (R Z3289 u56 56) u60 60) u63 63) 64)⟩,⟨⟨(R u8 Z360 8),(R (R Z5382 u102 102) u103 103),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1425,Z7130,Z1425,Z1425⟩,Z2286,Z3671⟩,⟨⟨Z581,Z5546,Z581,Z581⟩,⟨(R u93 Z1582 93),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2509 113),Z4236⟩,⟨⟨Z968,(R Z5727 u103 103),Z968,Z968⟩,Z1845,(R u120 Z2775 120),Z5058⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5229,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1309,(R (R Z6886 u16 16) u80 80),Z1309,Z1309⟩,Z2187,Z3434⟩,⟨⟨Z478,Z5431,Z478,Z478⟩,⟨(R Z1463 u124 124),(R (R Z7197 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u109 Z2319 109),Z3730⟩,⟨⟨Z671,Z5593,Z671,Z671⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z7459 u16 16) u80 80),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R u113 Z2549 113),(R Z4632 u103 103)⟩,⟨⟨Z999,(R (R Z5786 u60 60) u124 124),Z999,Z999⟩,Z1867,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z5085 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5121,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2001,(R Z2996 u124 124)⟩,⟨⟨Z247,(R (R Z5274 u60 60) u124 124),Z247,Z247⟩,⟨Z1358,(R (R Z7053 u16 16) u80 80),Z1358,Z1358⟩,Z2230,Z3530⟩,⟨⟨Z519,(R (R Z5470 u60 60) u124 124),Z519,Z519⟩,⟨(R u29 Z1503 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2383 45),Z3855⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5655 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1765,(R (R Z7644 u24 24) u88 88),Z1765,Z1765⟩,(R u113 Z2613 113),Z4960⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5154 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),(R (R Z6780 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2115 109),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u8 Z310 8),Z5322,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1406,Z7104,Z1406,Z1406⟩,(R Z2265 u60 60),Z3594⟩,⟨⟨Z560,Z5516,Z560,Z560⟩,⟨(R u93 Z1535 93),(R (R Z7414 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2466,Z4124⟩,⟨⟨Z922,Z5700,Z922,Z922⟩,⟨Z1827,Z7741,Z1827,Z1827⟩,(R u113 Z2713 113),(R (R Z5018 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5190 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1197 u88 88),(R (R Z6825 u24 24) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2170,Z3337⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z5391 u103 103),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1440,Z7142,Z1440,Z1440⟩,(R Z2294 u124 124),Z3679⟩,⟨⟨Z593,(R Z5554 u102 102),Z593,Z593⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7437 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2515 113),Z4376⟩,⟨⟨Z980,(R (R Z5735 u60 60) u124 124),Z980,Z980⟩,Z1850,(R u127 (R u120 Z2815 120) 127),(R Z5064 u102 102)⟩⟩,⟨⟨⟨Z165,(R Z5238 u102 102),Z165,Z165⟩,⟨Z1322,(R (R Z6902 u16 16) u80 80),Z1322,Z1322⟩,Z2197,Z3454⟩,⟨⟨Z492,Z5437,Z492,Z492⟩,⟨(R u29 Z1469 29),Z7209,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2331 45),Z3756⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5602,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7468 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2553 113),(R (R Z4700 u60 60) u124 124)⟩,⟨⟨Z1019,(R Z5797 u102 102),Z1019,Z1019⟩,(R u45 Z1873 45),(R u113 Z2921 113),(R Z5093 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5129 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1091,(R (R Z6719 u24 24) u88 88),Z1091,Z1091⟩,Z2032,(R Z3023 u60 60)⟩,⟨⟨Z267,(R (R (R Z5282 u60 60) u102 102) u124 124),Z267,Z267⟩,⟨Z1369,(R (R Z7069 u16 16) u80 80),Z1369,Z1369⟩,Z2236,Z3538⟩,⟨⟨Z541,(R Z5476 u102 102),Z541,Z541⟩,⟨(R u29 Z1507 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2395 45),Z3873⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5667,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1813 u103 103),(R (R Z7649 u24 24) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2617 113),Z4973⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5160 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,(R (R Z6784 u16 16) u80 80),Z1146,Z1146⟩,Z2133,(R Z3209 u125 125)⟩,⟨⟨(R Z347 u72 72),(R (R Z5337 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1413,(R (R Z7110 u24 24) u88 88),Z1413,Z1413⟩,Z2270,Z3616⟩,⟨⟨Z565,Z5527,Z565,Z565⟩,⟨(R u29 Z1554 29),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2484 u80 80) u128 128),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨Z931,(R (R Z5717 u102 102) u103 103),Z931,Z931⟩,⟨Z1831,Z7770,Z1831,Z1831⟩,(R Z2731 u125 125),(R Z5031 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5205 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z6842,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2177,Z3392⟩,⟨⟨(R u65 Z434 65),(R (R Z5409 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1445,Z7160,Z1445,Z1445⟩,(R u45 Z2302 45),Z3684⟩,⟨⟨Z600,(R (R (R Z5563 u60 60) u103 103) u124 124),Z600,Z600⟩,⟨Z1606,(R (R Z7445 u16 16) u80 80),Z1606,Z1606⟩,(R u113 Z2521 113),(R (R Z4460 u60 60) u124 124)⟩,⟨⟨Z986,Z5745,Z986,Z986⟩,Z1855,(R u127 (R u120 Z2822 120) 127),(R (R Z5070 u60 60) u124 124)⟩⟩,⟨⟨⟨Z183,Z5247,Z183,Z183⟩,⟨Z1330,(R (R Z6937 u16 16) u80 80),Z1330,Z1330⟩,Z2210,Z3462⟩,⟨⟨Z499,Z5443,Z499,Z499⟩,⟨(R u29 Z1477 29),Z7239,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2335 45),Z3761⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5618 u102 102),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1723,(R (R Z7501 u24 24) u88 88),Z1723,Z1723⟩,(R u113 Z2557 113),Z4915⟩,⟨⟨Z1030,(R (R (R Z5808 u60 60) u102 102) u124 124),Z1030,Z1030⟩,Z1931,(R Z2942 u125 125),Z5097⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21309 ok21309)
