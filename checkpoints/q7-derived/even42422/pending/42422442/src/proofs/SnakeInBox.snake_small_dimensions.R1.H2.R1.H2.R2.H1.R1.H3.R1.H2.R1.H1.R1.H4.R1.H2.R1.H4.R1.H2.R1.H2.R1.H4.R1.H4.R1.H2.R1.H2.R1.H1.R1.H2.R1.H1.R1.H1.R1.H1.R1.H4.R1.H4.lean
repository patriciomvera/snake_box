import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s30915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 107763145932836) (lf 57349)) (node (lf 8191210140077751713934) (lf 95663954444304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 7084369471799921393704) (lf 8389107757) (lf 8389107757)) (node (lf 16443547845) (lf 16845537300) (lf 16443547845) (lf 16443547845))) (node (node (lf 1122313) (lf 963853888912908312) (lf 8560118003799113007142) (lf 1122313)) (node (lf 7046897705) (lf 6641611576436974796824) (lf 7046897705) (lf 7046897705)) (node (lf 57730333745223) (lf 6715425586424339398702) (lf 57730333745223) (lf 57730333745223)) (node (lf 17248936173) (lf 16510050422) (lf 17248936173) (lf 17248936173))) (node (node (lf 1224988445433233416) (lf 11678277678) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3020234769) (lf 94568469331996) (lf 3020234769) (lf 3020234769)) (node (lf 103367511432038939215151174) (lf 963870381587415094) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056427) (lf 1130537660042870852) (lf 2056427) (lf 2056427))) (node (node (lf 6715326495144419672198) (lf 16913031292) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 7895981169550786134046) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956932425629850) (lf 891797947497889800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178789) (lf 1153011673687425032) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3342703) (lf 107764488110136) (lf 1204363)) (node (lf 99517413531813) (lf 105558351282192) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309039) (lf 1134999473396187176) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 140754333892628) (lf 16577798375) (lf 16577798375))) (node (node (lf 92369178402950) (lf 13087506460) (lf 8560181070686570725444) (lf 92369178402950)) (node (lf 1044936279962468488) (lf 9297978751853001097240) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906463941) (lf 864786792409727022) (lf 15906463941) (lf 15906463941)) (node (lf 16577880243) (lf 1130534359360454692) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 107214598111286) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 9297969746852769595420) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 954868680561950784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 1130538759688732742) (lf 3195139) (lf 3195139))) (node (node (lf 48932092846089) (lf 774704900767711248) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107974297) (lf 7822230222052832739358) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338127) (lf 698139315498287116) (lf 6510338127) (lf 6510338127)) (node (lf 3391797) (lf 81373255860236) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 107212584452112) (lf 134153707094086) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 786448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922748) (lf 95669054717996) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449976939) (lf 1098963531296833558) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652990688889487364) (lf 783718705078321192) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7315234853) (lf 963853889584152600) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 11677728814) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513980596) (lf 1098969578946330662) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117110136283269) (lf 12885450816) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025301) (lf 1134992876326420508) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385241) (lf 1135023662652096590) (lf 5973385241) (lf 5973385241)) (node (lf 3326217) (lf 1130538761970434152) (lf 3326217) (lf 3326217))) (node (node (lf 972878684850667668) (lf 86866250678288) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1007677) (lf 954849988058873886) (lf 1007677) (lf 1007677)) (node (lf 106994141370981130044981282) (lf 1062934733606715404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178821) (lf 107761669537806) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 138549404860432) (lf 135255903092846) (lf 1543626759)) (node (lf 2751782949) (lf 711652310450946072) (lf 2751782949) (lf 2751782949)) (node (lf 15369674949) (lf 94563235069996) (lf 15369674949) (lf 15369674949)) (node (lf 15906676909) (lf 13288128539) (lf 15906676909) (lf 15906676909))) (node (node (lf 43432789794823) (lf 878307491996762156) (lf 43432789794823) (lf 43432789794823)) (node (lf 61026049777679) (lf 6346436651858344083484) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771141) (lf 963869282075787316) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913369) (lf 1098979474550980664) (lf 7986913369) (lf 7986913369))) (node (node (lf 84023517546408279848181766) (lf 963886881576763476) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855638) (lf 6420223629252828135454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778323) (lf 1130480481410842632) (lf 778323) (lf 778323)) (node (lf 3277079) (lf 78074452492296) (lf 3277079) (lf 3277079))) (node (node (lf 846763051944411276) (lf 783720896249823248) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 774711499716657192) (lf 1466539) (lf 1466539)) (node (lf 7315726437) (lf 1130511268139532302) (lf 7315726437) (lf 7315726437)) (node (lf 3391829) (lf 127553281785876) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548871) (lf 3309929) (lf 129753378816036) (lf 548871)) (node (lf 417827) (lf 864790088797028368) (lf 417827) (lf 417827)) (node (lf 12953559197) (lf 819747497601056808) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 1130504671472320532) (lf 1892455) (lf 1892455))) (node (node (lf 40134926082057) (lf 10939990040) (lf 8560262118987189125158) (lf 40134926082057)) (node (lf 92919941079177) (lf 7822203197156533583896) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166948361) (lf 7084369475098456277038) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105583) (lf 2097403) (lf 2105583) (lf 2105583))) (node (node (lf 12013723795) (lf 878307492533633076) (lf 12013723795) (lf 12013723795)) (node (lf 1369119578441187344) (lf 783712102304301084) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 119311441748167) (lf 116560447045686) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050138345532) (lf 140754334285892) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7896026205551489900678) (lf 774702701744422928) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655833) (lf 6641611579735509680158) (lf 3825655833) (lf 3825655833)) (node (lf 6510321693) (lf 1130531058946473992) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 1153022668803866632) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3342711) (lf 129754720993336) (lf 1597587)) (node (lf 125906229469349) (lf 12885426192) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 11274928168) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 1130504671606538262) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 810734798842003486) (lf 8781623064364780814404) (lf 9597722763)) (node (lf 11745468587) (lf 7896071238244798824472) (lf 11745468587) (lf 11745468587)) (node (lf 1810573) (lf 963865983540854830) (lf 1810573) (lf 1810573)) (node (lf 8389566549) (lf 1130504672680280102) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108257235091) (lf 12215148598) (lf 117108257235091) (lf 117108257235091)) (node (lf 93089501971846011145191444) (lf 819740900531290140) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1777753) (lf 117660629778496) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 1130531064315183192) (lf 3326211) (lf 3326211))) (node (node (lf 84122774184073) (lf 864776894657298448) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703145) (lf 98966650126366) (lf 106115288703145) (lf 106115288703145)) (node (lf 6375989279) (lf 16845471756) (lf 6375989279) (lf 6375989279)) (node (lf 3277113) (lf 108861046964236) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221568645) (lf 107213926793232) (lf 129756868477016) (lf 13221568645)) (node (lf 127005338443943) (lf 6346382606463792283672) (lf 127005338443943) (lf 127005338443943)) (node (lf 581699) (lf 9297969755648862617644) (lf 581699) (lf 581699)) (node (lf 1639378441399517284) (lf 140747891458070) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 95118293049477) (lf 92369916067880) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 6198817663272125448220) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 819754094670823476) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 140748629696550) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 117660831105096) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 10469621788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973286937) (lf 138546787385422) (lf 5973286937) (lf 5973286937)) (node (lf 3244301) (lf 140754334613612) (lf 3244301) (lf 3244301))) (node (node (lf 237595) (lf 1134993975837704208) (lf 237595) (lf 237595)) (node (lf 417835) (lf 1134993975838097438) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 1098963530625744908) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 130851414065166) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764917767) (lf 548880) (lf 17181884534) (lf 4764917767)) (node (lf 2751782921) (lf 756688305114120216) (lf 2751782921) (lf 2751782921)) (node (lf 47834058006599) (lf 94564443078700) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484325) (lf 14496235547) (lf 16980484325) (lf 16980484325))) (node (node (lf 96217938911371) (lf 1135001672419213347) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260774) (lf 756690504540028956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406084) (lf 116560312827956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986683961) (lf 140754334187576) (lf 7986683961) (lf 7986683961))) (node (node (lf 87421443301511) (lf 1135023667417153620) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968320663) (lf 756691603649003550) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1130485978969063432) (lf 1810643) (lf 1810643)) (node (lf 3408153) (lf 82472499068936) (lf 3408153) (lf 3408153))) (node (node (lf 8117414155484147122316) (lf 94562832187408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 94569274638376) (lf 2056363) (lf 2056363)) (node (lf 7315693637) (lf 1044920335231418382) (lf 7315693637) (lf 7315693637)) (node (lf 3424599) (lf 17181081620) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 101166210285606) (lf 1138821)) (node (lf 1466531) (lf 1135006070465789968) (lf 1466531) (lf 1466531)) (node (lf 16980091061) (lf 864783492666884136) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 1130512368053829652) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605869320014209030) (lf 756694358065217564) (lf 1153055656166457382) (lf 79791760605869320014209030)) (node (lf 128104447402121) (lf 6715425574329711493144) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532535098123517960) (lf 7896026214343152943150) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2105577) (lf 891802896575283236) (lf 2105577) (lf 2105577))) (node (node (lf 15944596496403) (lf 954870335466537012) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282405043) (lf 9297942725255005323292) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 954868679756546112) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445872513900345131196) (lf 1130531063107223622) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31337759301653) (lf 83567715745808) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825639465) (lf 783713201815928862) (lf 3825639465) (lf 3825639465)) (node (lf 1810645) (lf 1130534357481406472) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 1153029265873731592) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 108864805060676) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 589840) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 11275075624) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 1130512368188047382) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 107212987547678) (lf 8707908156658962727000) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 10201137176) (lf 15772016811) (lf 15772016811)) (node (lf 1062970471896088716) (lf 963865983540903982) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104664576213) (lf 1130512369261789222) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516339658901) (lf 105558351282211) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740181) (lf 864776895597117468) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348809) (lf 138546787237960) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 1130538760896692312) (lf 3482023) (lf 3482023))) (node (node (lf 119307280507017) (lf 1134992876326060048) (lf 119307280507017) (lf 119307280507017)) (node (lf 864792845495992488) (lf 864777994706092062) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1585320401457348696) (lf 828747552983023628) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473723) (lf 135249326424076) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221666949) (lf 100059182293008) (lf 17181638744) (lf 13221666949)) (node (lf 127005875364007) (lf 702645109988229144) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 9297978762848117375020) (lf 1630403) (lf 1630403)) (node (lf 1639378441399468076) (lf 11141079078) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 774704907278172292) (lf 11274616867) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877763674252) (lf 7084261378811794538524) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135043605) (lf 7896071253637961613364) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805189939383) (lf 891813891691561016) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47830836387863) (lf 116553870327875) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 116558702215196) (lf 1499191) (lf 1499191)) (node (lf 119311374647448) (lf 117661971955796) (lf 119311374647448) (lf 119311374647448)) (node (lf 3408145) (lf 1130538762373087342) (lf 3408145) (lf 3408145))) (node (node (lf 1269907) (lf 810740295393411088) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 116558836432926) (lf 1548467) (lf 1548467)) (node (lf 1892547) (lf 140747891376140) (lf 1892547) (lf 1892547)) (node (lf 3227975) (lf 9002983963562884136974) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208302727) (lf 774708756306296856) (lf 1153012775078117412) (lf 11208302727)) (node (lf 57727112241161) (lf 92369177608216) (lf 57727112241161) (lf 57727112241161)) (node (lf 126458200121538) (lf 954857685445673004) (lf 126458200121538) (lf 126458200121538)) (node (lf 1957999) (lf 15570526312) (lf 1957999) (lf 1957999))) (node (node (lf 95667109314694) (lf 11543085091) (lf 95667109314694) (lf 95667109314694)) (node (lf 8781505959233624260750) (lf 92369446043676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 12080382004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7047159865) (lf 1130522266879852612) (lf 7047159865) (lf 7047159865))) (node (node (lf 118207768879239) (lf 1135024766928781398) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076626847213796245654) (lf 756691605259616286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 738675560167014408) (lf 1827019) (lf 1827019)) (node (lf 3440925) (lf 107761266884616) (lf 3440925) (lf 3440925))) (node (node (lf 10551960982613777399830) (lf 11543085072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 783718698971414568) (lf 4362575925) (lf 4362575925)) (node (lf 6778560549) (lf 1130534357884059662) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 118757322850326) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 130853024677926) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 100062001020944) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564735) (lf 9298023796645367906344) (lf 1564735) (lf 1564735)) (node (lf 7986798663) (lf 1130533258775068692) (lf 7986798663) (lf 7986798663))) (node (node (lf 756688309476966532) (lf 810737553593761820) (lf 9076770962947600744504) (lf 756688309476966532)) (node (lf 128105521160329) (lf 810731502253277208) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663115) (lf 864786790799114286) (lf 1663115) (lf 1663115)) (node (lf 16577896691) (lf 1130531060825522212) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 1135014320561684532) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308953267) (lf 810733700068573212) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 963875879145553984) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050817) (lf 1130534361642156102) (lf 17249050817) (lf 17249050817))) (node (node (lf 48932092846103) (lf 1134990677302771728) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825541145) (lf 9297942726354516951070) (lf 3825541145) (lf 3825541145)) (node (lf 1810589) (lf 1130538755527983112) (lf 1810589) (lf 1810589)) (node (lf 3178801) (lf 8560262102494514708488) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 135253084520516) (lf 2483134469)) (node (lf 1368103) (lf 1135023662652096528) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 783720897994670124) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282128667113555558440) (lf 1130531059885998102) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 15944059559941) (lf 10603749406) (lf 1153052360986968152) (lf 15944059559941)) (node (lf 7315234859) (lf 7896161310237346398232) (lf 7315234859) (lf 7315234859)) (node (lf 12322920488879339945998) (lf 116559910174766) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104664461493) (lf 1062940781927301158) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136316053) (lf 105564055797824) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447589) (lf 9298023790048298139676) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287332425) (lf 14227767368) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 1071984265065775208) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007061) (lf 783713199668314128) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845361676440) (lf 864777996316704798) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 193520556802136) (lf 1130512367516958732) (lf 193520556802136) (lf 193520556802136)) (node (lf 3408193) (lf 81373390077966) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 13086867472) (lf 17181769832) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 85772107743256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953868501719538221060) (lf 7896071249239915102252) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16980484331) (lf 16845832248) (lf 16980484331) (lf 16980484331))) (node (node (lf 43433863553039) (lf 810742501865848876) (lf 43433863553039) (lf 43433863553039)) (node (lf 3154468879) (lf 7895918118056491204636) (lf 3154468879) (lf 3154468879)) (node (lf 119311307530437) (lf 98961281581108) (lf 119311307530437) (lf 119311307530437)) (node (lf 1112522164304265398) (lf 1130531062167699512) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832446984211) (lf 1335374) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424767508503) (lf 1134992876326617116) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 14362083414) (lf 778333) (lf 778333)) (node (lf 3195157) (lf 140754334679156) (lf 3195157) (lf 3195157))) (node (node (lf 10478164980977407000588) (lf 954855485616750608) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564851) (lf 138549069316126) (lf 1564851) (lf 1564851)) (node (lf 1990851) (lf 16845488142) (lf 1990851) (lf 1990851)) (node (lf 3359055) (lf 101165002326036) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 83567716098072) (lf 8560262117887677497380) (lf 13355835527)) (node (lf 31338833158153) (lf 7895981166252251250712) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 117659287601196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943791) (lf 15973179502) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 810743601377476654) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362461225) (lf 774704903049543708) (lf 4362461225) (lf 4362461225)) (node (lf 48934106488855) (lf 864791190456238134) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 1130533261996294212) (lf 1024123) (lf 1024123))) (node (node (lf 118209782145171) (lf 786499) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 6715389548831227346974) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 828747552714588168) (lf 2056403) (lf 2056403)) (node (lf 3408159) (lf 134149546344456) (lf 3408159) (lf 3408159))) (node (node (lf 855771350710796430) (lf 95662343831568) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 95668786282536) (lf 4094074925) (lf 4094074925)) (node (lf 15638241445) (lf 698140415546802196) (lf 15638241445) (lf 15638241445)) (node (lf 3473761) (lf 17181098006) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 108862657576996) (lf 90117)) (node (lf 303139) (lf 1135002771930857488) (lf 303139) (lf 303139)) (node (lf 8389107741) (lf 819747495990444072) (lf 8389107741) (lf 8389107741)) (node (lf 16443547813) (lf 1130493676355878932) (lf 16443547813) (lf 16443547813))) (node (node (lf 22541666230281) (lf 107212585041944) (lf 9076626837863919976486) (lf 22541666230281)) (node (lf 7046766601) (lf 6715398552731947221016) (lf 7046766601) (lf 7046766601)) (node (lf 48933166964745) (lf 7896017207143898185774) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958125) (lf 16509788278) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 11677491246) (lf 1543675923) (lf 1543675923)) (node (lf 4362444817) (lf 6715398554930970476572) (lf 4362444817) (lf 4362444817)) (node (lf 103366625961301253300994070) (lf 100062001217590) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072701) (lf 1107993270875504708) (lf 2072701) (lf 2072701))) (node (node (lf 7895918115861830975622) (lf 702645106632753168) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543159) (lf 774706003769131038) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 1130512367248523272) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 9002758780282980319240) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3482023) (lf 108863999754296) (lf 1335435)) (node (lf 95119098552453) (lf 954868679756480528) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309023) (lf 11274879016) (lf 4228309023) (lf 4228309023)) (node (lf 15638257863) (lf 10403102742) (lf 15638257863) (lf 15638257863))) (node (node (lf 92369178402948) (lf 756691603313459230) (lf 1153030369411907652) (lf 92369178402948)) (node (lf 1044936279962452104) (lf 100065759117336) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1810629) (lf 9298023799943902789678) (lf 1810629) (lf 1810629)) (node (lf 9224480056519836713138) (lf 1098968479434702884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840614172431630340) (lf 954863182198366262) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 98966515908636) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076770979996205891734) (lf 9298113881832055013440) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3219847) (lf 140750777180230) (lf 3219847) (lf 3219847))) (node (node (lf 10330573028832560988180) (lf 783712100156669968) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288719529) (lf 7896017198347805163550) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338079) (lf 1130484879725854732) (lf 6510338079) (lf 6510338079)) (node (lf 3424565) (lf 90169349013516) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 107212852920336) (lf 135253218738246) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 16912449552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441922744) (lf 810742496161595436) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040960235) (lf 1130537656955863062) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 810740302842593320) (lf 95118293049483) (lf 95118293049483)) (node (lf 7315234829) (lf 117657945423896) (lf 7315234829) (lf 7315234829)) (node (lf 16309199059) (lf 138550143057966) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513849524) (lf 1130537658029604902) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6641530511650192507012) (lf 13087801408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 10469572636) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 14227767374) (lf 6510288969) (lf 6510288969)) (node (lf 3457291) (lf 140754334580840) (lf 3457291) (lf 3457291))) (node (node (lf 7969822186296669536392) (lf 86866653331472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516147) (lf 1134993975838048286) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 1130533258238197772) (lf 1892581) (lf 1892581)) (node (lf 3195205) (lf 118756785979406) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 138546787147792) (lf 17181818990) (lf 2617368583)) (node (lf 31338833174565) (lf 86871619387416) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295801989) (lf 11543314476) (lf 14295801989) (lf 14295801989)) (node (lf 2072813) (lf 13288824902) (lf 2072813) (lf 2072813))) (node (node (lf 43433863667727) (lf 107213927022636) (lf 43433863667727) (lf 43433863667727)) (node (lf 96218744414351) (lf 6715371533333206204444) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307415701) (lf 98962489589812) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913337) (lf 1130537659237564472) (lf 7986913337) (lf 7986913337))) (node (node (lf 87421443301523) (lf 116561319559252) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107859607) (lf 6641584558137745408030) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 698136016694919176) (lf 680011) (lf 680011)) (node (lf 3293463) (lf 81372987424776) (lf 3293463) (lf 3293463))) (node (node (lf 990878240020267148) (lf 810742494416699408) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466523) (lf 7895981175048344272936) (lf 1466523) (lf 1466523)) (node (lf 7852597349) (lf 891797947900542990) (lf 7852597349) (lf 7852597349)) (node (lf 3424597) (lf 129752305074196) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3342697) (lf 134151425392676) (lf 548883)) (node (lf 1351843) (lf 98960878764048) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 9297978760649094119464) (lf 16980123837) (lf 16980123837)) (node (lf 7449944167) (lf 882790749048438804) (lf 7449944167) (lf 7449944167))) (node (node (lf 79790579942186610048679940) (lf 10201096216) (lf 9076770953051996094502) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 7895990173451506008088) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 819750794525327406) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248919785) (lf 747687708499165220) (lf 17248919785) (lf 17248919785))) (node (node (lf 14161207443) (lf 107214463893556) (lf 14161207443) (lf 14161207443)) (node (lf 1369129474180055056) (lf 7822203199355556839452) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 119311441748119) (lf 117659958689846) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852565098911132447113276) (lf 972886381565771846) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7896026205551422750854) (lf 783709901133381648) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953542169) (lf 6715398556030482104350) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369941) (lf 1062934733338279944) (lf 8389369941) (lf 8389369941)) (node (lf 3326245) (lf 7305793433487435923464) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 134152767569976) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 5235081232) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 116559507521576) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 882790749182656534) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 819741998096760862) (lf 1153040265016705092) (lf 11476770955)) (node (lf 11611234443) (lf 864774697781821464) (lf 11611234443) (lf 11611234443)) (node (lf 1941645) (lf 1135002771931070510) (lf 1941645) (lf 1941645)) (node (lf 8389566517) (lf 882796796832153638) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516339626131) (lf 12214362166) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337380) (lf 9297978754052024352796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348821) (lf 1135012667535917120) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 1130533263338471512) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462613) (lf 85766739034128) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703129) (lf 7084369466302363254814) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038111) (lf 738675560435449868) (lf 14967038111) (lf 14967038111)) (node (lf 3359035) (lf 127552744914956) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 98966985670672) (lf 130856380121176) (lf 10000375941)) (node (lf 100616656707719) (lf 6420169582758764707864) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 98967589650476) (lf 614467) (lf 614467)) (node (lf 13429788191944845590572) (lf 11007123492) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537246853) (lf 107213658587176) (lf 10537246853) (lf 10537246853)) (node (lf 846771849111306380) (lf 6346391615862070296604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610181) (lf 9297978767246163886132) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 140754334040102) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957885309060) (lf 138551552344136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 7896161312436369653788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441764505) (lf 786510) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162383) (lf 1099009161364930670) (lf 3162383) (lf 3162383))) (node (node (lf 253979) (lf 10603446288) (lf 253979) (lf 253979)) (node (lf 1007667) (lf 10603839518) (lf 1007667) (lf 1007667)) (node (lf 1876131) (lf 1130537656284774412) (lf 1876131) (lf 1876131)) (node (lf 3342661) (lf 135249460641806) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 1597456) (lf 6789149506826970382372) (lf 4765048839)) (node (lf 7046766631) (lf 7822176175558769311768) (lf 7046766631) (lf 7046766631)) (node (lf 43435608825863) (lf 1135001672419491884) (lf 43435608825863) (lf 43435608825863)) (node (lf 139104127590573) (lf 14496784472) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911367) (lf 1135001675037114412) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071952929991475342) (lf 7822176177757792567324) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117540287063797563540) (lf 963869282746941492) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852597337) (lf 891820488761327684) (lf 7852597337) (lf 7852597337))) (node (node (lf 100615985504407) (lf 14228414548) (lf 100615985504407) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 756691604051656734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 10402988040) (lf 2056413) (lf 2056413)) (node (lf 3424537) (lf 90169080578056) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 94563234840592) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 6641611585233067819048) (lf 2056347) (lf 2056347)) (node (lf 7315693605) (lf 1130531059349127182) (lf 7315693605) (lf 7315693605)) (node (lf 3359067) (lf 1153055654958497812) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 118758396592166) (lf 1204357)) (node (lf 1351717) (lf 12080021520) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 7822284270745919422504) (lf 12684992669) (lf 12684992669)) (node (lf 7986864231) (lf 1130522263658627092) (lf 7986864231) (lf 7986864231))) (node (node (lf 79791760605869320014209028) (lf 774708756574732316) (lf 7969876246530466807864) (lf 79791760605869320014209028)) (node (lf 101716168319113) (lf 7084360455804573614104) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 819750796135940142) (lf 1663051) (lf 1663051)) (node (lf 140753462198504) (lf 1130512369127571492) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 29139004465171) (lf 963869282075697204) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 95667980976156) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 1135012667535720512) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345000124) (lf 1062958374113345606) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 48929945346069) (lf 83568118398992) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825639449) (lf 7822203200455068467230) (lf 3825639449) (lf 3825639449)) (node (lf 16980353237) (lf 1098963530357309448) (lf 16980353237) (lf 16980353237)) (node (lf 3260711) (lf 7969885227341442498568) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 118760409858116) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 138546787237904) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 138549740404776) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 972862741730230294) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 954849988058832926) (lf 8781695132953935151192) (lf 1155085)) (node (lf 8633859947400709554314) (lf 954846689524039704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197556295) (lf 95663954706478) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576181) (lf 1130522264866586662) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108525703317) (lf 105564055650368) (lf 117108525703317) (lf 117108525703317)) (node (lf 99517816152213) (lf 7822284264148849655836) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288983) (lf 639048) (lf 6510288983) (lf 6510288983)) (node (lf 3514795) (lf 140754334449752) (lf 3514795) (lf 3514795))) (node (node (lf 119309428007063) (lf 10469212176) (lf 119309428007063) (lf 119309428007063)) (node (lf 864792845495992472) (lf 864777995108745246) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1585320401457348696) (lf 882790748511567884) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522875) (lf 17181016076) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 105557411520528) (lf 130857453863016) (lf 13221798021)) (node (lf 127005338427527) (lf 7895909108658213191704) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663171) (lf 100067101294636) (lf 1663171) (lf 1663171)) (node (lf 16980484331) (lf 16845684774) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 11275624488) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 711654507863588892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632900) (lf 864790090944610356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805928259798) (lf 1130512370469748792) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47832447000599) (lf 117653516173379) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796951) (lf 963856088607408156) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311374647448) (lf 1135023662652194900) (lf 119311374647448) (lf 119311374647448)) (node (lf 3457297) (lf 140753461534830) (lf 3457297) (lf 3457297))) (node (node (lf 1269899) (lf 819747494782369808) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 963857188119035934) (lf 1548459) (lf 1548459)) (node (lf 1892515) (lf 698140415144149006) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 1153040261392826382) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 878296495538143256) (lf 8560118002699601379364) (lf 13355786375)) (node (lf 3825541157) (lf 6420241640352802766872) (lf 3825541157) (lf 3825541157)) (node (lf 117661100425350) (lf 9298113870836938735660) (lf 117661100425350) (lf 117661100425350)) (node (lf 61030076637231) (lf 16846225512) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 95668115988618) (lf 11544059948) (lf 95668115988618) (lf 95668115988618)) (node (lf 3154485289) (lf 6420241642551826022428) (lf 3154485289) (lf 3154485289)) (node (lf 9003002018649834291348) (lf 138550545711156) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693418338862694456) (lf 1044942876092203076) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118209782161559) (lf 14362001475) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 9297915704756752678942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 1130493675550572552) (lf 2056415) (lf 2056415)) (node (lf 3490077) (lf 108860778528776) (lf 3490077) (lf 3490077))) (node (node (lf 10551960982613777399822) (lf 810743593928343568) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 7895990182247599030312) (lf 4362575917) (lf 4362575917)) (node (lf 15906709733) (lf 1098963530759962638) (lf 15906709733) (lf 15906709733)) (node (lf 3375457) (lf 127553416003606) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 134151559610406) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1135007169977434128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592311) (lf 105564391079976) (lf 4362592311) (lf 4362592311)) (node (lf 7986798631) (lf 1130534358286712852) (lf 7986798631) (lf 7986798631))) (node (node (lf 83572078723204) (lf 1134996726765027356) (lf 1153049060304551992) (lf 83572078723204)) (node (lf 828755251310133384) (lf 98966247473176) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663173) (lf 864786791201767470) (lf 1663173) (lf 1663173)) (node (lf 16443662547) (lf 1062939682415673380) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801155093) (lf 12080930868) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308920467) (lf 7822230220953321111580) (lf 16308920467) (lf 16308920467)) (node (lf 135804653068487) (lf 105559559356480) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249042624) (lf 1098987171132375110) (lf 17249042624) (lf 17249042624))) (node (node (lf 31337759285257) (lf 10200743952) (lf 31337759285257) (lf 31337759285257)) (node (lf 94298575369917379513745432) (lf 95668115193886) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 16980353181) (lf 140747891343368) (lf 16980353181) (lf 16980353181)) (node (lf 3211569) (lf 1153040260990173192) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 17181474884) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 14227767312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115624304824) (lf 783720898397323308) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257833) (lf 1130533258909286422) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957921293) (lf 13087522846) (lf 1153055659521900632) (lf 24740957921293)) (node (lf 59926403964941) (lf 954846690329395224) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920488879339913230) (lf 963865984212058158) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664330421) (lf 1130533259983028262) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516339626117) (lf 1135012667535679552) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447573) (lf 105563585773596) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288981) (lf 117654187327560) (lf 6510288981) (lf 6510288981)) (node (lf 3211529) (lf 1130534363923857512) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007049) (lf 810734797835190288) (lf 119309428007049) (lf 119309428007049)) (node (lf 516157) (lf 9298023791147809767454) (lf 516157) (lf 516157)) (node (lf 876645) (lf 972862741059141644) (lf 876645) (lf 876645)) (node (lf 3506497) (lf 90169483231246) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 116553870237712) (lf 134156257230956) (lf 1543577607)) (node (lf 8486322021408760414342) (lf 6420178589958019465240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940559313576148996) (lf 864785692898099244) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726061) (lf 13153894427) (lf 15906726061) (lf 15906726061))) (node (node (lf 25840603750411) (lf 810742495423397932) (lf 25840603750411) (lf 25840603750411)) (node (lf 3154436111) (lf 711654509474201628) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771155) (lf 954862082686779444) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805122822326) (lf 1130533261190987832) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 47832447049751) (lf 639043) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 10469769244) (lf 30239992635415) (lf 30239992635415)) (node (lf 761939) (lf 138552827412566) (lf 761939) (lf 761939)) (node (lf 3277077) (lf 140753998405750) (lf 3277077) (lf 3277077))) (node (node (lf 10478164998020038606868) (lf 92365419511824) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564843) (lf 6420241649148895789096) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 747682759824424974) (lf 1990819) (lf 1990819)) (node (lf 3457359) (lf 107762072190996) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 107212584845336) (lf 1153040262869221412) (lf 11208417415)) (node (lf 57728185999397) (lf 774702705234247704) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 1135001672419639340) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 16846274670) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 864786796906020910) (lf 1140973581) (lf 1140973581)) (node (lf 3154452497) (lf 7822194192156302082076) (lf 3154452497) (lf 3154452497)) (node (lf 65426915254295) (lf 9298023804341949300790) (lf 65426915254295) (lf 65426915254295)) (node (lf 1007731) (lf 1071964473856475204) (lf 1007731) (lf 1007731))) (node (node (lf 100615985488007) (lf 1597536) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813353) (lf 7084324430306089467934) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 1130504670667014152) (lf 1728667) (lf 1728667)) (node (lf 3440927) (lf 135249057988616) (lf 3440927) (lf 3440927))) (node (node (lf 999886538786652302) (lf 95662746484752) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 810740296735686696) (lf 4094074909) (lf 4094074909)) (node (lf 16443613413) (lf 1130485979774369812) (lf 16443613413) (lf 16443613413)) (node (lf 3490145) (lf 1153040261929697302) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 118758262374436) (lf 90119)) (node (lf 319523) (lf 11677319184) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 819747496393097256) (lf 12953559221) (lf 12953559221)) (node (lf 15369543845) (lf 747682760227078164) (lf 15369543845) (lf 15369543845))) (node (node (lf 40133852274697) (lf 1135014318682636312) (lf 1153022670817132582) (lf 40133852274697)) (node (lf 57728185999369) (lf 783709902878392344) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 810743596881182766) (lf 57729259986953) (lf 57729259986953)) (node (lf 17248936169) (lf 16846340214) (lf 17248936169) (lf 17248936169))) (node (node (lf 10134659219) (lf 13087653934) (lf 10134659219) (lf 10134659219)) (node (lf 4362412049) (lf 7084333436405832597532) (lf 4362412049) (lf 4362412049)) (node (lf 103367511432038939215151126) (lf 12214452278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675347516) (lf 1130538759554515012) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7896026205551489900690) (lf 711652306021711888) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772715033) (lf 9297933719155262193694) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321749) (lf 1130522262853320712) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 1153012773199069192) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3252619) (lf 118759604551736) (lf 1597579)) (node (lf 125905692598437) (lf 105559559241744) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228243487) (lf 963862685006020648) (lf 4228243487) (lf 4228243487)) (node (lf 15638257831) (lf 16845553686) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 774708756708950046) (lf 8560262135479863541828) (lf 1006739467)) (node (lf 1400875) (lf 864774696573861912) (lf 1400875) (lf 1400875)) (node (lf 1941701) (lf 105564793733166) (lf 1941701) (lf 1941701)) (node (lf 2007157) (lf 1107975678689460260) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 963870381587324982) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 7084369465202851627036) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 116561118134336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227907) (lf 140754334302278) (lf 3227907) (lf 3227907))) (node (node (lf 10330573028832560988168) (lf 810733698323546128) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288719513) (lf 810734800788160542) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376054863) (lf 698140415009931276) (lf 6376054863) (lf 6376054863)) (node (lf 3359031) (lf 91268860657676) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 86865915133968) (lf 17181491270) (lf 10000343173)) (node (lf 100617059377319) (lf 5829873772398985314328) (lf 100617059377319) (lf 100617059377319)) (node (lf 140750441906360) (lf 7896017206044386557996) (lf 140750441906360) (lf 140750441906360)) (node (lf 9224444023324234301610) (lf 1107970730551590934) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246859) (lf 878300894658461736) (lf 10537246859) (lf 10537246859)) (node (lf 59926403915789) (lf 10201333784) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 7084369478396991160372) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 1107976778201088038) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822122132367603810436) (lf 116561319460936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6936804533563976614036) (lf 954848888547295260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287234073) (lf 117654187327566) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 1130534364192292972) (lf 3178765) (lf 3178765))) (node (node (lf 972878684850667656) (lf 954849988058529808) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516123) (lf 10603790366) (lf 516123) (lf 516123)) (node (lf 1925349) (lf 1071941932861472780) (lf 1925349) (lf 1925349)) (node (lf 3227973) (lf 127552879132686) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764852231) (lf 138551552344080) (lf 135256305746036) (lf 4764852231)) (node (lf 22542605918217) (lf 6715371531134182948888) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276495052932) (lf 954857684640317484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16980484269) (lf 13288562758) (lf 16980484269) (lf 16980484269))) (node (node (lf 81604190059559036492267526) (lf 94568939372588) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 7084306414808068325404) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771093) (lf 12080234548) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986815065) (lf 1130538758749208632) (lf 7986815065) (lf 7986815065))) (node (node (lf 100615582834835) (lf 1135023665269669972) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669479) (lf 6715371534432717832222) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608356753915930) (lf 1130481580922486792) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326231) (lf 6051198663690790535176) (lf 3326231) (lf 3326231))) (node (node (lf 990895282651873428) (lf 819749693805658128) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056371) (lf 774711501327269928) (lf 2056371) (lf 2056371)) (node (lf 7047258181) (lf 1130512367651176462) (lf 7047258181) (lf 7047258181)) (node (lf 3539285) (lf 134150351650836) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 135250937036836) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 98961281417232) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 100066832859176) (lf 12685058221) (lf 12685058221)) (node (lf 7986815079) (lf 1130511268542185492) (lf 7986815079) (lf 7986815079))) (node (node (lf 79791760605864921497911300) (lf 13087473688) (lf 1153040263003439142) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 9297942723055982067736) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745161) (lf 819750794927980590) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941737) (lf 882795697320525860) (lf 1941737) (lf 1941737))) (node (node (lf 7748434236364146507923) (lf 98961281540148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 7895990175650529263644) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 12214599734) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224719085) (lf 1130522267014070342) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1253401) (lf 810731499300257808) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 7084333437505344225310) (lf 4362543157) (lf 4362543157)) (node (lf 6241820701) (lf 1130533257969762312) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 7969876220142187741192) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3449251) (lf 135252279214136) (lf 1089541)) (node (lf 125906229502117) (lf 116553870278672) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 117659019165736) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 1130511268676403222) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 864777994370547742) (lf 8560262136579375169606) (lf 13624254603)) (node (lf 15772000427) (lf 105563317338136) (lf 15772000427) (lf 15772000427)) (node (lf 15906611397) (lf 11677532206) (lf 15906611397) (lf 15906611397)) (node (lf 7852433461) (lf 1130511269750145062) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525670547) (lf 13087719478) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 100066027552796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401685) (lf 12885688384) (lf 5973401685) (lf 5973401685)) (node (lf 3416479) (lf 1130534362850115672) (lf 3416479) (lf 3416479))) (node (node (lf 119307280507029) (lf 85767141687312) (lf 119307280507029) (lf 119307280507029)) (node (lf 101716973658265) (lf 819742000042917918) (lf 101716973658265) (lf 101716973658265)) (node (lf 14967029918) (lf 1130493675819008012) (lf 14967029918) (lf 14967029918)) (node (lf 3391803) (lf 129751768203276) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 98960543219728) (lf 134154915053656) (lf 11074117765)) (node (lf 127005875314855) (lf 6641530511643681980440) (lf 127005875314855) (lf 127005875314855)) (node (lf 680003) (lf 7084369473998944649260) (lf 680003) (lf 680003)) (node (lf 1639370194860933164) (lf 16845668388) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11610988677) (lf 1134999476013858856) (lf 11610988677) (lf 11610988677)) (node (lf 1062952877763674276) (lf 6641539521041959993372) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972254741) (lf 100067638165556) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798700558169410289718) (lf 882806692436803640) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1237015) (lf 589891) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 954848889352650780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564376788) (lf 16912449614) (lf 14564376788) (lf 14564376788)) (node (lf 3211535) (lf 1130537662861443182) (lf 3211535) (lf 3211535))) (node (node (lf 1286299) (lf 774711497837576208) (lf 1286299) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 7896161313535881281566) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925351) (lf 1107970729880502284) (lf 1925351) (lf 1925351)) (node (lf 3162439) (lf 17181032462) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 878287699444989976) (lf 8560036937906308562980) (lf 9597689991)) (node (lf 31338833174537) (lf 756688306724732952) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 11543363628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 14496522328) (lf 15906676909) (lf 15906676909))) (node (node (lf 783713206178758790) (lf 1135001672419401772) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176664260750) (lf 756690505747988508) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834406036) (lf 117659824472116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852597305) (lf 1130512371275055172) (lf 7852597305) (lf 7852597305))) (node (node (lf 118208171548823) (lf 14227767363) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925158) (lf 7822176178857304195102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 9127813128) (lf 1810587) (lf 1810587)) (node (lf 3375389) (lf 91268592222216) (lf 3375389) (lf 3375389))) (node (node (lf 10551816850382935736334) (lf 954857684640038928) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150015983770) (lf 6715398561528040243240) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564549) (lf 1062934733740933134) (lf 7852564549) (lf 7852564549)) (node (lf 3391835) (lf 101165136543766) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 127554489745446) (lf 1335429)) (node (lf 29140078370853) (lf 864791188308672528) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091053) (lf 7896071247040891846696) (lf 16980091053) (lf 16980091053)) (node (lf 7449927751) (lf 1044920335634071572) (lf 7449927751) (lf 7449927751))) (node (node (lf 92919001325703) (lf 878296495806578716) (lf 1153030368606601272) (lf 92919001325703)) (node (lf 128105521160357) (lf 7822230218754297856024) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302214667) (lf 9297978763947629002798) (lf 5302214667) (lf 5302214667)) (node (lf 1990771) (lf 1130522264732368932) (lf 1990771) (lf 1990771))) (node (node (lf 46731190509587) (lf 107214464090164) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308936883) (lf 7084360458003596869660) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 12885491776) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513899808129212) (lf 1130533262130511942) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31337759301641) (lf 954846689523597328) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543145) (lf 7895990176750040891422) (lf 4362543145) (lf 4362543145)) (node (lf 14832803997) (lf 1130537656016338952) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 8560181037701221892104) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 127556503011396) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 638992) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047702584) (lf 6715398563727063498796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908841) (lf 1130522263792844822) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559947) (lf 1134993975838007326) (lf 1153049062452035672) (lf 15944059559947)) (node (lf 1417261) (lf 963853888912998424) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 11677581358) (lf 61028197523471) (lf 61028197523471)) (node (lf 134706483601589) (lf 1044926383417786406) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516071190661) (lf 963875879145439267) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 7896071240443822080028) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287348761) (lf 963886874261880904) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 1062977065811017832) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 756691601501437968) (lf 101715094446217) (lf 101715094446217)) (node (lf 833265998702641304) (lf 7822284265248361283614) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 193520556818524) (lf 1130511268005314572) (lf 193520556818524) (lf 193520556818524)) (node (lf 3350935) (lf 9002749775282748817420) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 10939334672) (lf 134155988795496) (lf 7231862348606289805445)) (node (lf 6715398561535624495238) (lf 702645111196188696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 864785691690139692) (lf 1728707) (lf 1728707)) (node (lf 1941739) (lf 12349300792) (lf 1941739) (lf 1941739))) (node (node (lf 25840603766799) (lf 783720904101576748) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062952877763625100) (lf 711654508266242076) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762089264516544363790356) (lf 9298023803242437673012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805928259766) (lf 1130522266074546232) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 30238650327059) (lf 117660831105102) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772698647) (lf 9298122869240100470812) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564376728) (lf 14227865684) (lf 14564376728) (lf 14564376728)) (node (lf 3522833) (lf 140754334629998) (lf 3522833) (lf 3522833))) (node (node (lf 1286173) (lf 864783491727163408) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 117658348077086) (lf 1548443) (lf 1548443)) (node (lf 1990891) (lf 1130485979371716622) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 82473304375316) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134610055) (lf 819738698689306648) (lf 1153022670682914852) (lf 10134610055)) (node (lf 2751766537) (lf 774702704026288152) (lf 2751766537) (lf 2751766537)) (node (lf 126457193447558) (lf 116559775957036) (lf 126457193447558) (lf 126457193447558)) (node (lf 1648378493627318318) (lf 15838961772) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 95668115988614) (lf 11543273516) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362461229) (lf 6715389547731715719196) (lf 4362461229) (lf 4362461229)) (node (lf 1761367) (lf 864791189248278582) (lf 1761367) (lf 1761367)) (node (lf 1693418338057388088) (lf 1130531062973005892) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 100615985488019) (lf 14362894422) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 92369580261406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 747682759421771784) (lf 1826971) (lf 1826971)) (node (lf 3522845) (lf 118756383326216) (lf 3522845) (lf 3522845))) (node (node (lf 105014031999119) (lf 819750793317302288) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575901) (lf 783718700582027304) (lf 4362575901) (lf 4362575901)) (node (lf 16443580645) (lf 1107970730014720014) (lf 16443580645) (lf 16443580645)) (node (lf 3408225) (lf 134150485868566) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 135251071254566) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 12214255632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592303) (lf 954855485617012776) (lf 4362592303) (lf 4362592303)) (node (lf 6912794663) (lf 1130537656821645332) (lf 6912794663) (lf 6912794663))) (node (node (lf 92368171745412) (lf 10940022812) (lf 1153055657374416952) (lf 92368171745412)) (node (lf 1044936279962468516) (lf 7084369463003828371480) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1941707) (lf 7822284274044454305838) (lf 1941707) (lf 1941707)) (node (lf 16443662515) (lf 1130533259848810532) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465157) (lf 12080144436) (lf 29139004465157) (lf 29139004465157)) (node (lf 8929043885775664726162) (lf 7896017197248293535772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 1135012667535769664) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 1130537660177088582) (lf 3162371) (lf 3162371))) (node (node (lf 48929945329673) (lf 711654505045000208) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719541) (lf 810734799177547806) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 140754333794312) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 1153049057083326472) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 118760544075846) (lf 2483200005)) (node (lf 88859811120685952419553314) (lf 14362001424) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620231151800) (lf 7822203208151649861676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241449) (lf 1071941933532561430) (lf 15638241449) (lf 15638241449))) (node (node (lf 24740957888517) (lf 774711505823563816) (lf 1153056759033544792) (lf 24740957888517)) (node (lf 4094009381) (lf 9298113859841822457880) (lf 4094009381) (lf 4094009381)) (node (lf 5839167571) (lf 117659421818926) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 1071947981182058534) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108525670533) (lf 1135014321366990912) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973625493) (lf 85767142047772) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332377) (lf 786504) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260681) (lf 1130537662458789992) (lf 3260681) (lf 3260681))) (node (node (lf 828746454143238280) (lf 819741997224149008) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499763) (lf 105563719991326) (lf 499763) (lf 499763)) (node (lf 843843) (lf 1044920335097200652) (lf 843843) (lf 843843)) (node (lf 3522881) (lf 91268994875406) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 116561319460880) (lf 135255768875116) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 711652309242986520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 9298023798844391161900) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980484325) (lf 13154607172) (lf 16980484325) (lf 16980484325))) (node (node (lf 43432789794827) (lf 819749701120606252) (lf 43432789794827) (lf 43432789794827)) (node (lf 7449468967) (lf 9297870667660967264284) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 12080185396) (lf 121510599237829) (lf 121510599237829)) (node (lf 1112522164304265398) (lf 1071957876786708536) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84023517546408279848181778) (lf 1597518) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 34638307581975) (lf 138548935098396) (lf 34638307581975) (lf 34638307581975)) (node (lf 761931) (lf 16912449632) (lf 761931) (lf 761931)) (node (lf 3162391) (lf 140754334695542) (lf 3162391) (lf 3162391))) (node (node (lf 10478164998020038606860) (lf 1134999473395925008) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564827) (lf 6715389554328785485864) (lf 1564827) (lf 1564827)) (node (lf 8929278100447367282850) (lf 1130494775464869902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342675) (lf 108861583835156) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355901063) (lf 107212584894488) (lf 1153055656032239652) (lf 13355901063)) (node (lf 57727112224777) (lf 9297933715856727310360) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 11543511084) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407344877742) (lf 16846323828) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1140973577) (lf 107214061289518) (lf 1140973577) (lf 1140973577)) (node (lf 4362461201) (lf 7895981168451274506268) (lf 4362461201) (lf 4362461201)) (node (lf 65426781003847) (lf 105565330604086) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072827) (lf 1130534361507938372) (lf 2072827) (lf 2072827))) (node (node (lf 118208171532423) (lf 16912769148) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813337) (lf 774706002561171486) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 882790748243132424) (lf 2056395) (lf 2056395)) (node (lf 3473695) (lf 17180983304) (lf 3473695) (lf 3473695))) (node (node (lf 999903581552459926) (lf 954858784151683088) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107765) (lf 810740298346299432) (lf 8389107765) (lf 8389107765)) (node (lf 15906676933) (lf 9932333076) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 91270471270436) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3211625) (lf 127554355527716) (lf 155655)) (node (lf 352291) (lf 819754091852234768) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 7896026211044618059816) (lf 12953559213) (lf 12953559213)) (node (lf 9003074085041038983332) (lf 1130494775867523092) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 40134926016521) (lf 10200834072) (lf 7969876236634862157862) (lf 40134926016521)) (node (lf 101716168335525) (lf 783709903281045528) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745221) (lf 98967723868206) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958121) (lf 2097307) (lf 1958121) (lf 1958121))) (node (node (lf 12013707411) (lf 864790088998453300) (lf 12013707411) (lf 12013707411)) (node (lf 1369129474180087848) (lf 783712101901647900) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 103367511432038939215052822) (lf 9298113876334496874550) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020088513050675216444) (lf 140750642962500) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7896026202252887867526) (lf 756688302966505488) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655849) (lf 94568603549726) (lf 3825655849) (lf 3825655849)) (node (lf 8389402717) (lf 1044920334828765192) (lf 8389402717) (lf 8389402717)) (node (lf 3260709) (lf 7969822176946659196936) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3309943) (lf 127555697705016) (lf 1335443)) (node (lf 99517145063557) (lf 1135012667535654928) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 92365419823144) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 747682760361295894) (lf 16577847527) (lf 16577847527))) (node (node (lf 80396297311661228071944203) (lf 774706001822973982) (lf 8707836088069808390212) (lf 80396297311661228071944203)) (node (lf 3154485291) (lf 7822284261949826400280) (lf 3154485291) (lf 3154485291)) (node (lf 1613965) (lf 95662746697774) (lf 1613965) (lf 1613965)) (node (lf 8389566579) (lf 140748495478820) (lf 8389566579) (lf 8389566579))) (node (node (lf 99516071190675) (lf 12214255651) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 7822239228152575868956) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 963875879816708160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 1044953871208480856) (lf 3260675) (lf 3260675))) (node (node (lf 10330573028832560971784) (lf 819740897712504848) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107875993) (lf 9297969747952281223198) (lf 101717107875993) (lf 101717107875993)) (node (lf 6376054815) (lf 10403020812) (lf 6376054815) (lf 6376054815)) (node (lf 3424567) (lf 101164465455116) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 94560953065488) (lf 127557845188696) (lf 11074084997)) (node (lf 96218610196615) (lf 6198808653873847435288) (lf 96218610196615) (lf 96218610196615)) (node (lf 565315) (lf 810742497369554988) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 1130538756467507222) (lf 1941613) (lf 1941613))) (node (node (lf 11610988683) (lf 92363808899107) (lf 11610988683) (lf 11610988683)) (node (lf 95119232770189) (lf 138548666662936) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 7822239241346715402292) (lf 14430134419) (lf 14430134419)) (node (lf 1135041811574325428) (lf 1130538757541249062) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7822230220957885309074) (lf 117653516124227) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759972) (lf 963856087936253980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288921) (lf 14362001486) (lf 6510288921) (lf 6510288921)) (node (lf 3195149) (lf 1130537662727225452) (lf 3195149) (lf 3195149))) (node (node (lf 972878684850651272) (lf 86867861291024) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1007679) (lf 963857187447881758) (lf 1007679) (lf 1007679)) (node (lf 1990885) (lf 1130534357749841932) (lf 1990885) (lf 1990885)) (node (lf 3260741) (lf 129751902421006) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617434119) (lf 1335312) (lf 17181868148) (lf 2617434119)) (node (lf 3825541159) (lf 7084306412609045069848) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 963864884029276204) (lf 1630279) (lf 1630279)) (node (lf 1941677) (lf 16845946950) (lf 1941677) (lf 1941677))) (node (node (lf 81605370723237347941498886) (lf 94568939520044) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 855780147877691534) (lf 756690504137375772) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 954862083492184116) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986815033) (lf 140749837656120) (lf 7986815033) (lf 7986815033))) (node (node (lf 118207768879251) (lf 1135023662652096579) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669463) (lf 7084306415907579953182) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 1130484879457419272) (lf 1827037) (lf 1827037)) (node (lf 3375385) (lf 6124985639985762959368) (lf 3375385) (lf 3375385))) (node (node (lf 990895282651873420) (lf 864785690750451728) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1400987) (lf 9297933724652820332584) (lf 1400987) (lf 1400987)) (node (lf 7047258149) (lf 972862741193359374) (lf 7047258149) (lf 7047258149)) (node (lf 3359063) (lf 135249863294996) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 17181212708) (lf 1106053)) (node (lf 1400995) (lf 954862082686615568) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 864783492264230952) (lf 12685058205) (lf 12685058205)) (node (lf 7047274567) (lf 891797948303196180) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760605869319544422404) (lf 878288799225069596) (lf 1153049059096592422) (lf 79791760605869319544422404)) (node (lf 128105521160359) (lf 95667712540696) (lf 128105521160359) (lf 128105521160359)) (node (lf 12101460469257547055112) (lf 7822239238048180518958) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2105581) (lf 1130511269615927332) (lf 2105581) (lf 2105581))) (node (node (lf 1220629) (lf 954862087988478004) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 783712103512260636) (lf 3691421747) (lf 3691421747)) (node (lf 135804653084887) (lf 138550679928886) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445872513900345131228) (lf 1044943975603830854) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 13745439023113) (lf 819738698689216528) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638497305) (lf 783713201413275678) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369885) (lf 1071941932593037320) (lf 8389369885) (lf 8389369885)) (node (lf 3211559) (lf 8560172030501967134728) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3187075) (lf 17181376568) (lf 872488965)) (node (lf 6641602578041397330052) (lf 138546787188752) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 1134999473396383784) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 891797948437413910) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 107212987498526) (lf 1153040265150922822) (lf 11476787339)) (node (lf 11745452171) (lf 963853888912949272) (lf 11745452171) (lf 11745452171)) (node (lf 15906414733) (lf 954858784151945262) (lf 15906414733) (lf 15906414733)) (node (lf 68727329169461) (lf 891803996086911014) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321931657349) (lf 107215269199936) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740197) (lf 864776895194464284) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603545) (lf 138551351017536) (lf 48934106603545) (lf 48934106603545)) (node (lf 3449251) (lf 1130537661385048152) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462601) (lf 954848888546885648) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288604825) (lf 100066161770526) (lf 106115288604825) (lf 106115288604825)) (node (lf 1585320401457348696) (lf 747682759690207244) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440955) (lf 134149814779916) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 107214463729680) (lf 135254426697816) (lf 11074183301)) (node (lf 100617059360903) (lf 6715317487938654404632) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 7896026213243641315372) (lf 1614019) (lf 1614019)) (node (lf 1639378441399517228) (lf 11141341222) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 11611119757) (lf 1135014319756378152) (lf 11611119757) (lf 11611119757)) (node (lf 1062944631225090188) (lf 6715326497336932417564) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610133) (lf 7822284277342989189172) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805995245751) (lf 1130511270958104632) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30238650343447) (lf 1597512) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 9298113862040845713436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374647448) (lf 9298122900026426048596) (lf 119311374647448) (lf 119311374647448)) (node (lf 3244303) (lf 1108016360619688046) (lf 3244303) (lf 3244303))) (node (node (lf 1302683) (lf 783718697226534928) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 9298113863140357341214) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 1130538755796418572) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 8560262105793049591822) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 756694357796782104) (lf 9002758795676143108132) (lf 10134560903)) (node (lf 57728185999399) (lf 9297915701458217795608) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 7896161321232462676012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484269) (lf 16846094424) (lf 16980484269) (lf 16980484269))) (node (node (lf 86871016292486) (lf 1135014320024813612) (lf 86871016292486) (lf 86871016292486)) (node (lf 1071961176664227982) (lf 9297915703657241051164) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9002984002601856041108) (lf 1135006070466150452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852466233) (lf 972885282054144068) (lf 7852466233) (lf 7852466233))) (node (node (lf 100615582834823) (lf 14228676692) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925142) (lf 7895963155152276619294) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 16845438984) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 101164197019656) (lf 3391773) (lf 3391773))) (node (node (lf 10551960965571011592206) (lf 1135001672419213328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548349) (lf 7084333443002902364200) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 1071941932995690510) (lf 7852564517) (lf 7852564517)) (node (lf 3539291) (lf 108861718052886) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 129753513033766) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 954863182198259728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091037) (lf 864783493874843688) (lf 16980091037) (lf 16980091037)) (node (lf 7449927719) (lf 1130531059751780372) (lf 7449927719) (lf 7449927719))) (node (node (lf 92919001325701) (lf 878297595318222876) (lf 8560262128882793775160) (lf 92919001325701)) (node (lf 128104447385737) (lf 7896017195049270280216) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925323) (lf 100067235512366) (lf 1925323) (lf 1925323)) (node (lf 7986913395) (lf 1044925283906158628) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004497941) (lf 1135006073083625524) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 810733699665920028) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 954868679756595264) (lf 135804250415255) (lf 135804250415255)) (node (lf 9335178535360133824700) (lf 1071965573368102982) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 48929945346057) (lf 963853888912556048) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543129) (lf 783713203023888414) (lf 4362543129) (lf 4362543129)) (node (lf 2072797) (lf 1107970729612066824) (lf 2072797) (lf 2072797)) (node (lf 3326247) (lf 1153030365385375752) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 134153572876356) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 116554675683344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 7084333445201925619756) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047028777) (lf 1044920335768289302) (lf 7047028777) (lf 7047028777))) (node (node (lf 24740957888523) (lf 1135014319085289502) (lf 1153051261475323992) (lf 24740957888523)) (node (lf 3020251173) (lf 10201186328) (lf 3020251173) (lf 3020251173)) (node (lf 12322848423038629232654) (lf 7896161322331974303790) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104664461525) (lf 1130531060959739942) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108257235077) (lf 963875879145463872) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573461) (lf 864776896805077020) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401625) (lf 1135023662652096584) (lf 5973401625) (lf 5973401625)) (node (lf 3383707) (lf 1130533264412213352) (lf 3383707) (lf 3383707))) (node (node (lf 119307280490633) (lf 774706000279355408) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495894168) (lf 7896071241543333707806) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 193520556818520) (lf 891797947766325260) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375425) (lf 8560262104693537964044) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 13086818320) (lf 135255500439656) (lf 1105927)) (node (lf 8486322024707362447522) (lf 9297861658262689251352) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 7822284272944942678060) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 12349038648) (lf 15906726061) (lf 15906726061))) (node (node (lf 43432789811215) (lf 878297596391964716) (lf 43432789811215) (lf 43432789811215)) (node (lf 1433647) (lf 7822131141761518780444) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 105565196386356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928128694) (lf 1044936279022436408) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 47830836371475) (lf 138546787237955) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508519) (lf 117658213859356) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564360344) (lf 138552693194836) (lf 14564360344) (lf 14564360344)) (node (lf 3178773) (lf 1130538762775740532) (lf 3178773) (lf 3178773))) (node (node (lf 10478020865789331144716) (lf 92363808899088) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056381) (lf 10603986974) (lf 2056381) (lf 2056381)) (node (lf 1925315) (lf 10403037198) (lf 1925315) (lf 1925315)) (node (lf 3457353) (lf 90169885884436) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208351879) (lf 878307490654584856) (lf 7969876235535350530084) (lf 11208351879)) (node (lf 7046766629) (lf 7822194189957278826520) (lf 7046766629) (lf 7046766629)) (node (lf 1035945575395639430) (lf 963864884700430380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503516619794991923246) (lf 16846258284) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 783713206178758790) (lf 13087637548) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3154485265) (lf 7084324429206577840156) (lf 3154485265) (lf 3154485265)) (node (lf 65426915254343) (lf 7822284278442500816950) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693417238545760312) (lf 1062957274601717828) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118208171532435) (lf 1335392) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 6420241643651337650206) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1130494775062216712) (lf 1728715) (lf 1728715)) (node (lf 3359007) (lf 127552476479496) (lf 3359007) (lf 3359007))) (node (node (lf 122606218043535) (lf 864786790262095888) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140541) (lf 9297942731852075089960) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 140747891392526) (lf 15638241477) (lf 15638241477)) (node (lf 3440993) (lf 135249997512726) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 17181229094) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 105557948629008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 963862685005971496) (lf 4362592287) (lf 4362592287)) (node (lf 16040927463) (lf 1130538756333289492) (lf 16040927463) (lf 16040927463))) (node (node (lf 756688309476966532) (lf 10469531676) (lf 7969885260326791331908) (lf 756688309476966532)) (node (lf 1044928033423917192) (lf 7822239225953552613400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663117) (lf 7896071250339426730030) (lf 1663117) (lf 1663117)) (node (lf 16577880275) (lf 1071946881670430756) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190509573) (lf 864791188308672547) (lf 46731190509573) (lf 46731190509573)) (node (lf 1482805) (lf 810733701276532764) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 12885540928) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3187075) (lf 1107994370387132486) (lf 3187075) (lf 3187075))) (node (node (lf 48932092846101) (lf 756690501989793808) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107974313) (lf 810734799580200990) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338135) (lf 698136016963354636) (lf 6510338135) (lf 6510338135)) (node (lf 3326257) (lf 78074720927756) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 127556637229126) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 138546787385360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231151800) (lf 7895990184446622285868) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108541542568) (lf 1130534358420930582) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 80999653353768227677749252) (lf 878296496611885096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 116558433779736) (lf 3020201997) (lf 3020201997)) (node (lf 102158438002440724053245970) (lf 1135002771931267118) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980628) (lf 1130534359494672422) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117110136348821) (lf 12886237248) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025317) (lf 954848888547246108) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385289) (lf 16912449608) (lf 5973385289) (lf 5973385289)) (node (lf 3293449) (lf 1108013062084804712) (lf 3293449) (lf 3293449))) (node (node (lf 972861642219094152) (lf 864777994168942608) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499739) (lf 86866653675550) (lf 499739) (lf 499739)) (node (lf 942147) (lf 1130531059214909452) (lf 942147) (lf 942147)) (node (lf 3547567) (lf 101164599672846) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 13087014928) (lf 17181802604) (lf 4764803079)) (node (lf 1384489) (lf 7822131139562495524888) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 105564659515436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941733) (lf 16845930564) (lf 1941733) (lf 1941733))) (node (node (lf 25840603750407) (lf 864785690750451747) (lf 25840603750407) (lf 25840603750407)) (node (lf 7449468943) (lf 86871887822876) (lf 7449468943) (lf 7449468943)) (node (lf 134705007239381) (lf 954862082686828596) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986913385) (lf 1130534360702631992) (lf 7986913385) (lf 7986913385))) (node (node (lf 84023517546404981246148614) (lf 963886874261880899) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 6346436652957855711262) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007709) (lf 698134917183275016) (lf 1007709) (lf 1007709)) (node (lf 3211543) (lf 76974940848136) (lf 3211543) (lf 3211543))) (node (node (lf 103914386137229) (lf 11274616848) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056383) (lf 7084324435803647606824) (lf 2056383) (lf 2056383)) (node (lf 1876069) (lf 882790748645785614) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 118757188632596) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13356032135) (lf 954870333587488792) (lf 7969822193439333613606) (lf 13356032135)) (node (lf 3825541129) (lf 94568200896536) (lf 3825541129) (lf 3825541129)) (node (lf 40136939708425) (lf 138550008840236) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960233) (lf 16509747227) (lf 16040960233) (lf 16040960233))) (node (node (lf 1140957193) (lf 1135002774548742190) (lf 1140957193) (lf 1140957193)) (node (lf 4362444841) (lf 9297933718055750565916) (lf 4362444841) (lf 4362444841)) (node (lf 65426780905495) (lf 12214403126) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 1098986071620747332) (lf 2056435) (lf 2056435))) (node (node (lf 118209782210711) (lf 16912449603) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 7822194193255813709854) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 1130511267736879112) (lf 1663131) (lf 1663131)) (node (lf 3522847) (lf 9002749773083725561864) (lf 3522847) (lf 3522847))) (node (node (lf 999903581552459918) (lf 963865983540641808) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094009373) (lf 98967321215016) (lf 4094009373) (lf 4094009373)) (node (lf 15906676901) (lf 10403086356) (lf 15906676901) (lf 15906676901)) (node (lf 3539297) (lf 101166076067876) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p30915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6430085dca42b133422e51b98c0213848dc50dd889e4372909c35f2411484630c84ff08dd483e404808f0e7f1fc439f4477836201bc04f43738c5a01cc23b437186e20f641b9520d8bea18fa8d2c2032349482610292088e9f20943a7520b8026003c0c052098c22019c120447188a211c2903c205020606441aa8241103f057c3c98761903e1d82902c29901410d3e03c847486970d3c1e8834aa28301fc8a0418982da16ac29041858312006c0c2427da40a09f48038279204d09f613e82851ffd48167bb8f6f04f63daa7f4d067201e0c9c7f45203841601341174fd59faa3f7c81281911fe13f569018fd903323f52901c19f03263fb2363c10502851b0e36385c70d85439601080c521c9480635586ad1a4547fe3028236a3fb02a406851fb8d321b028fcc42d06d547de082818290171ed4405421b840600e4162821aa3eb04140a451f3827e0d228f8c0a901e147a605480ec8db71bf438d46d78dae173c36d50ff839e43fc2c0412d825a47a212ec20d0c5e09728acc42922b147be1ed82cca3db0f4c1ed84408f670f343df87b28f4f20b43d351eb8d962a8a8f4c5952185479e36a86d306d2147a0f3c1cd03cd130e26186a2a3cb02a407751e3841e0aac01551c380be470a8f0d0cb075e050a8efc35704814776214843aa3b700742ee51d98c3a11b6224846ca3af1124035846ea3ab0c441f651d387aa0f9c16551d1841a18ac2ee51cf81ea1ce28e6d1cd14221aa450751cd8d561ab451c51cb811a1e0e3c191c990621cea3cec8250f39471e31c823f238b03d44024799905e1e628e1c44908da02343e6882f0e71470636f8e7ca37f006c01080eea37b0aa417351bb89a620e43f1c82d0fc546e622788358092119234fc5dd0dfe1a7c2c0421f840644cc10f472d906a1cb48dbc7f50b6546d61fa8434905720e4379872f8e5e20aa22dc44708b546ce41787cca36346c480a8261200d46c613b826b1ff946be101821a8e0b1be438251ad80de026a8d5c987072e275234dc6ff0d3546a67408e6b0dca39c28d3c7490f091a6e34d8580a34b0c842f3803d0439468e15480af01d9468635d8712a33f04140a2519d82da16ac10050df885e437a8cdc1cb0846053c0f851998396109407181f2a32f1adc35885dca32b1fec3fe87ba83fb073c0fe47158a0a11163f4877a8297165c38a4147828e004c0a544438416011c301833f052608d2051c445079e110a050c0a3001e0282391c4c70052006c290851f0c5a11d2390c00d0e461c8223cc07d08f11dae416876a88f3114428e862d08f1464e1068363051e096a8c8c5e70435463e2289176a31b13942a8518b8a2611da8c4c62504b51b661b486d8a30f0c641f6508388a2188c23b507fa0fe1b94841508b8de21b9c845518586220db28c1c05102911ea640f87a888e711442395181889e082c029802aa2ff13042c0475990621d6240cc82f103145f66f88def0b011f263f887c8a2f720c43c146d98d321b62239c51508e545e63119170a2ef145423b5175820e0fb289cc105009e0d0c0a4478b8a261b62395c72b0f1502c60e980b08eef44e43bb517388a211ca8b8c45108e945be314916d8c620ba28b3c45122cd45ae111802a8e6b1dfc2da87350ffd457e8af8776a2d312dc398877ca2cf18c423a5165841a09728b1c1050301458620981e48fb31f648afc83f0fe5457609e812d0055456e09481370055456615482ec83cb16540f251578b2213aa8aac45108f1454e228863108f144de0e69136a2a30834318825ca29f1304278514d8f8a1d264128748a297102c2205135839a44d28a4c83f0fb1451e09187c70eb7207c3ad4811904a20428a2c6fd0e29450e41887c2a28318c412d513f902220943e2513d8fe61f9e41f87e68fb71dbc3fa47318e621f6a89dd0d30fe944e641f88328fd31cbc3f4512b839a44aa89bc599226b10240f351338f921fc43c45131880e442a3b9c5990ee544be3d1882d0ee144ae2cd912aa25b073c0e980eea257105c0f351298d560ff4383512785520ba2336c2a90cda089416651258b861b52891d1230dd61bb48125123a04e1bbc8235121a05641343789054a23f1ccc41d511d8166191c885511b8c4e1b5288cd0d32209445e203843aa20b0fec8825115875e10ea889c3ab219144461ba83e105e1443e06581e6a21b083c10883eca2170aa416851098dfa10543378716a1c71be487151078dc21b7c82351058df2163c3558706a20743a421a51018f721dbe41b876e83ff03ac0ff50ff821607f287ec7b90f4320dc3d050fb88a611542c0485590ae215401550f9861e0cb287bc52d097a135a87ac0cd04560b4a879c387204943c608786a509d943be18890ed855210341f650eb8392163c0ed50e9a1a61ee2873c40f0262430a39bc7370fce1412872c1e703c6103c0a450e38b1e1c1a870c139038d437e0e7816b03f94376300846490031e0407ac82f0f1903ce079801901e91ef639a87bc8e3f1c7c40085c0a1b70e9c04a816f03894366082802aa1af073c0ff50d5898213b2869c837106943463db90cf907e1dda866c0b305a1432e1d490c9880a10ea863c40d05991dce0e680cf0826079a399c7330ee543162d085b483cb073409981e4a18707340f250c1839216241fa81da8b73072c2d1841f03e116de2dc85590b6d42fe32283e70b01) (ReplayFast.packedGroup 6 0x4afe3028232a57b01bc0d780988f0f1d6c3c352bb80920272603c37706e20d5460352b982624ade207859921854ad631c92b3900e450c22d528b8082117410e84c925154ac63088271047d48ee30e806b01ea48ec11f52af85ca18ac8b2508b85ca422a956c42f06dd49ee034927a8db318bc36c52ab874a10ea954c5b30f5a1fd23e8c06524560b7c3e852a786220d12952c2b10bb902ae05582b2a54710ac220514d8bd2029401d82c30182453422d52a189d2052294fc59924514a763b790c0a38f019c8e3529b868213a24cbc5470a66265a94cc5ed08b949de0a9846ea4b3179441b525785b608fa392c72501cd4916310863ea45310248615223885607e290bc42f03f141ce189810ca0db32c40ad8c8ca0d71884917474fa0da41cc135906a8e4b1d3c3925215a44611ba908c4e721b9479e0399172a10701cc84151c58c3e477a8d0c499016146467488e930b0144462169110a25344842f2803f100e450c22e4aaf8a66151c557512380c60b6c308823ea243179431c510f8c52455285fd22123fd41b6140826720d9422e3158258a0ff1d6c006483f8c5e479a41bc611238920c62f09244903f01ac40f482fa11641fa416c701217d208e89191209007016493b47fd80ba48a23fdc44f242d1fc622492108fdf01ac92b47ed840646423f5c6fd2341076e0e481da83db072c0f641f3839607ca3eec599221d1c2e37c870a8433080c10c42178406085a10ec203043907760e481dc83af07240eb41d98392076222cc44708b1117e223845e83e3072c0f841ef839607ba121c205048508ee102823a88df1124237423f840a08fa11ec205047907fe21881fe8faf1be489447078df21c1a384c6f90e111efe24392148eff1efc3bf47758f7e1dd23aac7bf0ea91ed63fe87fa8e531ed4394479f8f6a1e7a3a0c7b50e811f4e3f887d28ec71fc43b140a79046029a3d8c8230fad1d4e41187528f4720b43d147ad906e1eb2393c8370e4d1ebe41f87ae8f4b20fc3d2474790621d1a38ec82f0e39170640185c08acb1fbc2b247af8fd615923d6c7ed0ac912fe3ee84be879b1ebc1e647438f620f32393c7ad0799029e3a180a6801b1c9c00647258e4a003238ec71d00191ca6394800c8f3307343cc522b80ca4962902c1bb240947fe035922a86e711441b9434f88a20d3a8ecc20b23fd130e37f84c2843717ac10d51a580d647628cec1cf2339052e37e814aa33316a48cc427b84f6469288bc429222d11ce03e8472a31f01f48c7410d83a20432351c6ff0d450ace10782b284b3083412c4257841a095a0f0c1cd03c1078e0e681e283d307340f44237841608da11ac20b046908c610582308467082c1194255841a0952322c7010c891c4e37e87128e231bf4388470f8dfa1c3a18ec211063908be105822e83f7073c0fd4201839e08020fcc1cf03f11c5e37e8716a1c7100c871519380f6464a8a8c07f22a14a5e2cb9108a52b0f841ed836c85ab058c01542cf859e0f4c16a5215807e4852949c143004203428e2c26b23894a46039928f8c5245c2946c4510a260dca877c42d21dd4a2e18f8148a51301c414692368f2f1ed43cb5245850218e28e3c26f2489471610282dd238d20a68e286388ecb20a43b25287802203c2942c20d06ca18bc12b50e58b32439291bc20d246d4a0e3fa87e1906e1f82940c31f0245485622385e5242949ee224927aa4ff01fc8a9445d888e1172120c205048149161028611248949f607c808ca46717ec9195279841a49e293dc4f908dd4876102921ca28308341b29140a4f30d8c8a052778c2248a2056c0ad0b0149d62f2860b0c7149ce07f808ca46f18bc91b52718c5e1b4a8bbc4510c6245da405c741101618e2937c80b0e8149b63e1808ea4bf06d492f451ba39e022a28cc51b0a31481e0339206a4d7164427652698c4611d6228807308e9499e311845100fe11d2412c6410ced203e418880e8e9720bc3a5481d904a2072932c2c30bd2490a931c78d0611207e1af84ff103e48aa185c205061549860db925f808a027a410c6770f2e1ed4410522d8bee138c91647ab907e1eac1e6525d8206064c266803f024548a610282692451496e320864aa4b3185425a846ca4af0d549155255836e494e022809aa4a31a6436a524f841a4502926c1a9013d4626272855689e708348c444ef89de15a4279522580d64892232c44f08c9492e23687d181ce1d3c3e847998b2a078a185c23f06161e363cc878ca493109c1b583d10875491e312829123bd1d76417875ca48b0d54120433b86821394362433186760cc41f65225a44a4884049c2050125490e320864ca4830d040a3523f8206057a91ec5d10ba600aa91dc2d701e1488691087d28a3314642c0518b88a218848c552398c4a18fa414c7b51051096e106825aa3bf17dc31f40938c36477a048c0910002024a91bc36504b548d6223803508b948b6227922ca4671a6438686bea3930ac41f647c3a3921f0a918c035106948be34c86d2a45b0144232522b840a187412051938c4a464a914c2db047d489e16b80f6a44b112430c84f708dd1f363e68195105e1ce40475223a2861f3a910c7f10f29144631386dd0baa19f2285c5110a16160290fd1b31009487616e823e906b111c2f684cb08b9149622888348a47148c2b78524a2cf01fc8b3521b8a9648662608520a42f)) (q (ReplayFast.packedGroup 6 0x36dc6dd805122ee454c8a88da11b4a13d41a8805b031e48fa6e0c3d507ce0b440e981cf1b822f6a9f6c56d0afe235c9f4c04909614f9616f80fb06113bde3c6823e9d37144c1b748d79e26235a6e0c2df01ee367a6c5ce9b27ca370246bcd8b07aa0f9c168857f03a20f742b681d30962113c015820d05d23cd491388d71d363bdc6e04e9b857e0b0c74d5227a44e0b7c16d8ebca44f15fc2ba856d0af6376c8bec2dd22f93cd60e981cf01ed3c4e2bf81d10ada074c7894ef79b5e367c6d582db0582235a6f6c1d103a63bda6c5cd8b0afe07442b681d31bda0b041618dab1e2746042584ded8afe15b46f684b09def08cc10585c900553ae620f84349aeb3ae413082751ae93ae674582691ae137de6fb827704d63a2a6fbce9704c23ad26f6c3d507ce0b440e981d1089e00ac0e788a511ca0f7489693df11ae1a240718df69b174fa40e881d31b823ae46c5802b0416174c74d826122e23c4c6f6878f22f64c4c3438f349bdb074c0e7861d00d637b26c5c3d507ce0b449f48eb91b82074c0e7844f08a23bdc789803b0c3a01ac6c58e9b057e17c413091af27da1e026c5ceb908a23c4c035861d089e3bdc01d85c903a6073c119825f244e3cd414b8d8b01fe11fc046873927db03d46f6d2571bd9489e12f8eb908a23c4c2278ef7007611f42f2922727d71f2422d522780d618740e981cf0f2a448c6f6c23f244e37b29f4c57f03a215b40e9820d0056113c25853e784ee4b243f648d783a2074c46b88d500554f961608daaa7c705440f747eb8b2610443f54231867e08c232fc245074e0a8232ac6550cbe17722fec5fd0bf613a29f0c2490c654f7e107820d05cd4f762c49342a7b744ac02593a082fb05dc0be802a8ca7197432985dca7b31acc35c85dca7af10bc2d5817f03f94f562e785c30d894f4e2c493b4a7a310bc0b581f8a79f16ac0b681fca79b10bc0bd81f8a797198c25853c9848a47e415083e1278f1a1417453c58b124ed43ed85b2a78716849e0c589276a4efe3ed85b4a77b035c0f9915f0b6d1d563aa87fea777032c0f453b983e64ede8af85b2a74b152c9d253b587fe02ec0ee53b38b462ef2125c24b06e11c4e20b8712a76312f429784d6a6ef166c9bb53a18b364e829d7c13106954eb603c8526a757180c11b53a38b364e8a177c3a704960a6a175c2ef07b60baa9d4c1330f314e462079390a74f09141b853a5826613aa9d1c1312743105c8614d378d561ab469b539f8b0e1f5a9cec4c702194e6e2149114a28b102c8a2539980ee09529cbc47922a60db29cac6a9097a4dce9b98838a72710041ff8b40a72304c40f0538f8bfe08ca9a9c10f26a54e362149112a7170d043605389848e093c1da538786c601ec8b153858bfe08c29c1c24505d14e06187837f06554dfe38c80a2a6fb180c2ff8716a6f714ec26b5379842a0caa9bbc41722894d1e24f93468793105c0f242b787920adc1955375821e13529b9c7e309ad4dc612791f8a6df19849b6c6570bb94aae21392aaa6d720f499d5369874610ea9b3c31106914d8e1fe93628f4f1e9c3bd536580ee0bb2262c4c502191f963ba87e4a6c70cb43d188390e0d4d861d7809503894d7e201858f0c8e1c229aec13106914d6e11093590e1a0b329acc221068d4d5e2039336a6ab130428f53538d4a0d229a8c13906914d3e03b802aa69b0a4c997534b8b161f5a9a4c5330b6d4d1e34d86c4a68b02cc32382d0a687045c0ed534182a6141a99fd0d30fad4cf62c586a90e0d4cee35490e2a67304fc86153378852110299ac42905d9136e26d8580a667054c1b05331875e028a997c047013d11d63168474a65b180c11850c987fa1f5c08b883b0e66076a4c9c427073a43224c2c04f045d1d0e12282e6892b01f48b9446d884e0e9421f435d8be24b9a1adc9931316038c4c242bd808e08ca0acc05901fa022a053c20308921cec39c917b01ea46cc8d791ff08da11bc15e82b706ba0d6c0ac87430e42125405350d980ea4362995c61d047d472e97380ff23954ca601980ff23964c4a048c0ff01214c9e2f38638a64b01e4947529989a24a62991d143264300d497f508b80ee422a98fc40908754c760268232842f0c8410b53058c0a4c1298dc78304394bf602792fca51717c494553198b56435a18ec69d06394c5e03d836304b54c560278603068608d2989c5e725cd4c462139112a61f183c24280330bce4c0a986c035011d4c2e2ea85c50d894c262f3860b25924b9a93ec02f00b249f2983c28724f14c160298464a607202c04653018a1a14242c047878f0e087297fc5e508b54b1602992c4a423014490852c585164b1290ec61724394bf614a85f925f70cf411a52f98c2e1ff297bc5f108b5191624b8644a5eb0c441b752f38c460d3a3c3c78702451e4e3ad8792a5e302348e7823ea5df17e431f52ed8c620962975d28701354ba60d891aca47701b4054923aa5cf00e415f91aea5cb00fc190821ca5c7019c1aa8240a5c314548f352df8c0608d296ec311085a0dba96dc5c322e14b662e18232a5af103488550d58272435296ac16702194b4e2fc8232a59345ec96452d1808217c496683210f961cac10e52cf80d6187490e52cd899a1172965d1432593201c31c52c784ee121c2f891af22661172962c6250bf24b0e12d8259046a43bc11952c18c0a08d24c4c2f51311) (ReplayFast.packedGroup 6 0x3dc6d380fb01fe375c0368d6a81ef080c33382030afe129407b81d107ba074c309820b0bfe011c14b8237005611443c190cb1bf224bc18188e28f07114425281d103a637e442a46138406129472e8203094a03dc12f8da70076392c15f835d0f0a1d2446b912d1bad03de6cb8d7d07ce0f5407b820b041a0b2c6fb88bd0f86184c15f912d041a36bc1ee93df1b3e0b6c46046138ba6082c8b88e41119103de70783d507ce15fc3c180470596365c6be8e491b4e397415f85fd0f0a1e745f08613251e03dc73c93e51bad39260238e4a9c1f15fc3c180471b2e09dc72547839b2e074c0e8802b1c1e17242bf826b04ee0a043c1809e9c8311f474847838f06392c7278e55046a0e8412d4e0f88a235f44658df98c2639726f9c5fd0bce4b226f6c0471bd937466de82bf1d2d1f0e3e18db29b9b18942f9863e9b93392c1398e549b8337a416d8eb49b571e0c8b847c3857e3a3210bc20b008e00aa045c08b042d11663e184589b4b49142904d9b8d16366a28dc05d0a3648722bfc57f1b2f35f47384d8f83a20734027833d0372050a6c0c27f1dad35f634682029ae300bc01a8db29abf469c06049e99002487234ac033005e36aa2bfc2030afe1a54252928f1abe122c24289e89abf360423e8d7c8d2b15fc1018d971abe122c24286951ac639e407b8283094a3a346ef82bf2626361c9f24d63894a3baa6afcd970afe080c6af8d8f1ae20afc13b93130f0a1e749f28d6301ee360423e84a51af9365e2bf82031b2e074c0e891810406122c3478f0681ef0f9c1ee81d3039e03dc8b6834e9b4349d49158dde93d34a3c7754695894a36ca2fdd14325fd15fe6b585fb0afe03fc6d3457f84061a3c34182830afe15d42b6857b0d2a36844f4919126123c5a4f4c28313d23a9a6d0cdab1b6e27a602f930e8d2b080c341828303a2074c8c089e91b6637146db803524ea017c34a49e983a607448c082831b423bec78b860f13d136860e981d123020a0c3058e5d13d300bc89088090e7e023402f8e628bf735ac14185fb1cd6080c341912d07ce0f541ee83e305da36844eb89f9244e18c48b29153231e144c1b7828707460b2c50f82f513d1368607e80ff1b3d365e3478d9a9b2701ac41b47d1814a03ec25a87d09af3019492545fd84ee4c4a2fdc20303a2074c2fe85fb1abe35f48c08d7104ee4c246c786811b3517ee1418529040607440e986f10dd61b942fd91811b2635e46e48ee11d464ca4984805d00b23d2c7608df306ca4aba6c9c2831b9a3a94994930900ba01647a78ec51b8237d26bcc1d303a2460422782831af248cc6e88ea726524c2402e8f229af3074c0e891810506139c3478ee71ba23a9c6bc9177262535e60e881cf031a065c0ce8df906ce06022fdc56d0af63b3477f8f070bf63c0a2fec5290406115c37886eb0dca35e414185fc9af315b42bd8d791b26366c6cb85fb8bf648cc34c870d271613aa2fec6f11c1e36848a188072242080c3788e0f1b42450c40392750dca1bac22b85290ada15ec30786111c8213a42fe84eb1c9236947a78f531dba1a64386938a9c9315d42bd8f1f1d5e1a6441f4e418406390478d8da58d023d6c23c8da49c833d3c7a992331e95383e991873a9c0b017c2374da59c9245346e84da1850600d42f284570f7e117441a84c91caa368407f8091011a06346d2805d039a3b049208e049b4b368407f808d00be02440cb818d03a2074c106923d050e36947078055247136960e681cf1c8136860e68da11b920d040a3818d0356023c02d8da4a47b07340e780ff012202340c6819700be48f4720d387028e0d04720523d9c1e49e46fc523988a200aa791c5fb0d3248cc7a98ec90c86474278dcf1f1e4648cc78d518b83a207342b6857b028a4a6c0a1514d832e024279ac3650da93c4e11582ca9b63017c13c8db09da309b46d8c1a1011d1e0e0e881d3247917de2fb923881171e0c0454203840639d26c5c05b031e022a46bc0a501f60302101c8d70406362c6b546139cc611f473842039b4e184c46b802d01fe3c4c6d88203101644b46f4480b80be178414184850c1e4c0a101c05f089203fc161802d014a202c7688ef300a6014474b8e15040609d410d87810f0a1e2438e87490e7e02fc088808a9da303fc23f914c9017178414184850c1e202c93e4db1805a4a3c07f82c31e1e0a0c8c5873b0f1e1e6c18482d71b6201447078f351bc6448c0ac8eaf031e066c31591651c5e0d8c768518b8bc215fc0e885750ada15ec0e9914322f6086c8c891811dd6122c22d51778f121cfc0484f138d0e184a6e0c1d3039e0b9407b4dbba7d620526d8c57f0ada12c26c5c57f0ada4fa26c3d17b0f35184e30983e707ba44b4176482d8c620d3a309cf130c26392a3aec5a327711a56937808c8c274fb4789861304be35d413a827704b218946c346138c263c4c73c8d8b04361e143ce93e503a6073c07b8dd68c274fb41ea83e705a2235c7898e791b1615b42ba857f0af620b40168dab1abe17ac13a91af0f0203d46e086131b5e017490e46138c8236ac2f5802d04ea46bc8bd88070f121cfc3c0875d0406005400b91771b7a18941478db1247e36cc22386130e3e1a5431e85dc8c27184c30a8dcd1b6e462c9798dbb1b3e06840ac523f9b6236ac1ea83e300a236841a283218642312a8bbc60b0c72122c242848d1b66))) (q (q (ReplayFast.packedGroup 6 0x2541774e7589824e9272ec5a727c5362e0188d8a9cab165c9e54e49881e4d72722c3fb268538f620693589c6f00fc9664aaf8a862aba719c06324ad12fe22684be9b3f100c6cf4e2f80e63a8a715c04125ed389e035932a8463180c1184e23891248c270ac03f2531383e2ca93388db3145c36c4e0b84d6448a3f8c0690fe1209625a861505be20923eec1cd0fb907fe0e781fe9bef10240f242c98bfe0b22083c337020d37d602992be8e27166c3894def80a647626f6c42b279d37a62c483fb0a8e16cc3ed93dc9bcf430c0f380a922b9378e201858f0ede434c0ed935321c5377e2c581190806076a6edc24523f1375e2c693b49ba737442ee86ff062a43b26e8c2490cf6449a282c5a30a66056c28285b90ab64eda6e6c59f1b9316242d947158e2a07c26e2c3cf0599370620781e48c27029401b86129b7b169c0a881f09b6f14d42db4db38e32452a3a1c42d0e8536be0b5842f06d536ae1f083d11b4f08841664da585d20bb4054934e9b430fdc99e4d9f8b1e0772256c66f02950b2602682c9046d128625084ad0b01150601a85e50c1e1504047873b0e72450c8d9845d0a5a38122a0c60f006a17942a08537242a117218ec6410ce9041e083831c9b3701749584d8fa28645ec9454d81808217c422e4d7180de04140d481869a7715242a385371a751f0e0e881d30f85358e28986d6905320a411f4c91875e0a6a073cc9101ce01cc7628daa925f053c7114203813602740dd829c81cf039c6b5892f1cea0f9c1ee84a50956080c07b807100da0b9c6b1806d1bad358e0388df91c9e0b6c4fc4c9181ce35aa4fdc0410be246ba497ce750d163a1a101c4ab0405232603c912c9183074c0e782e500ee03b2401c01f23b5039e73a868d01cd1ff62f892e48fa31f444c6811913491f46090811b13051f0e105804d00551d3607e808c8c87046c10e45758bca0f8e3088638842f179495940e781ce12ac73a40e781ce085c07b83e707ba01dc17481cf01e5039e1f185751e1e085c6db8de31cea3c5c3a68e7501ce49f439f880924ea358a2bace7501ee015c10180e70c8612143078575005e02348e1873b0e721cfc8a191b310121f443e18def094a36823e1c6710f851f4625a87c3a5fe39d425286831df515d624280e71cea367c2ba873b228612946b892ff1b651a5630e87fc8c8739d46f48dbd0d2a1f44321474d8916358a34ac48508fe129477943e3810203dc03f83e3053e0f7403c83e705ce015c0738e750d06129434a8eb51d1636bc3a68eaa8d2b03dc02b86951e723a7c6e28efb0e9b122c99446958d2a474c07b8057040648743ca873f011a23041708bdb0f86122c6e843e381ee01e403f807d00ae080c0408e7507c60a8434184a501ce1d344018def1bd2376c92c8dde900715d439c873f01ea2024464880325f23ce2464ceb51d7a49d4755474d81ce39d42528d7111821d342458e0f1d5638ac6c788031c161e5439f8d8a8e9b23046b88dbd1c6e3ad46e08ef3014a12243a648c19bd2122c6ef474d81ca3c9c39c8d8f1b1638522bad27d1b4d0f8e07b83dd00f20f9c03f82e70406039c10b9227139d085e4608e7481cf39d412f89fb042e23241f1857f01ee01fc12f89fb042e0f8c2bf80f71922232403b807b07ce15d41ee857b05063c3c71b8de90e9a039c49782ed1e72149c79f82df1d811d3678784b50c871a0c79c43e3850609d474b4217842e35aa073c64313f6097c1f1857b1192324414182751e1e37a474b805f01fa17fc2bf80f71b7a007c007802f014a474411a8233067e0ad4351928505ae039c3a6874711ad32461418d8093f727ec12f85f3248927ee6cd821704be32442bf8d6b01ee01ec03e80750cfe39246d289fb04d23aba6d2c2691bb527ee07b807507ba01ec1f382e7040612d491389fa9b371a2c10b8d6b1b36189472e4d9b9922097c2bf80f7001e4b4c2f98235003e085c6b583dd07c6366c1b78da50d1639726d2c3e707ba01dc12b867f05d9366e10585f307c615ec19f86a326d915fe026857e9923085c6cd82750d163a9a497c3e707ba4a149b292368f0f05cc0e0457f8bfe0b2411942178afe393c038821704be03dc6f68dc88aff085c1338e54842f097c3c381bb1922085c91b8dcd2351085e3c381af0376097c2ba857b0afe085c2f98da52105085e648857f08a2085c6fb457f992244b43c3825f125e17cc0d785750af606ec28f83e707ba0f8c2bf4c918f0e06bc0dd825f00da01c4039892f0aea15ec28f83e707ba0f8c2f9857f8cfe491417883750afe393c6e98de31e3e3c5c78582e106be13ec6484dd39cf2073c5c88de71bea13e41af8d0a97230b8425a906d172115fe2ba83e707ba0bc42bd851f1c66374c7138e2f1c7a391427b82e10afd3b26021809e9bdb0b246f64ec5801e010c07b4ec189fe32c23c3c25f01410c9e2f783270f0d3a9613482db032a0d540ac91cf04753a8e021809c9d230994046421783a2074c10b474b867a13b2072c2050e9603d411f823b01ca16f40aa871c9d1b178413886389cd7163c20187089cbb09a47644e4984d23af2720d0d10869383e245848d1ddd365e03f92ec9b0f163c3844d7d850639c2497ce7104d6393a464c26905063ad2460c6811d0d0c262fe8d870611215616e926324391e0e1b5826706aa2fb2309d07f024515fe25a8cb08407) (ReplayFast.packedGroup 6 0x13c8cf5423809a012c1a254219a1a507e3658d58a83b10a46d95279875a49e2896c411225a1c5aa02d19f2809506e022829aa8330bb4174807723c9505e012801701a1503620886bb0b261c5a9fac4630282455a9acc43126b115de2c884b10aee13c2987c40f261d4d669ac80eb00de07e29c8c30318f54dc6a02804706894c3e09893f52721482e0428f748c9f4c3c9b883a90c9e50328d6d20b23594dc63279371282b31f41818d2ca6e34dc4a09c40523b93e161378f84a8230abc06291a0a81f17e42fa834aa81b30c41808c7ca8170c0460b5409841e083417454078c0212c2a02c34527e608ca124c24905d5472638091c8a80705ec0ba802aa4f30c4493c540188463c2a793c6ff1e4d45fe2c8917ea7ff003c078471f8d4e1c7a8edc599081e476a9fec76f27694cce3659332a50b131c2c0413b881e04ec94253fb8ef64fe63b581a2a0db4f5c2a84e799c1e103c0e6859925721f7473c906d1d814fde352810f27614fd69f9931d06894fce1a2860306913b3609f919106960c54766512d868e17fc89653f188024cf28b2c29d054601c48b253ef8b2e198c38b53ed8b2e1c5a9f5c07503014fa60368098a7c716ac10053dfa1d2438a9e5c42b21ad4ce608c9338a77b16ac0bf8200a77718b436a5371a6e20bdc66053a58e32052a9c5c62f0da947668ec8ed6a6e3193c63e535d8856444a385c7750e154d6e2b384eaa68b15e42b584eaa6534ca47b7901104e2409a98bc14d03454b968808434a47f1b2c25e87158b4e1c5279cc58d1e7143b62cd93a106821c5a841c58d07ea3ce608c81da9da301b403882e68c9f193c9874d7d82de4dc219ac3e1066a0b325facbf5182e0bec650464f881a35f432783a908760ea420683d907b64d6c051464f8c9e36cc6be4da782324ec2327cda71afa0f6c21b8665081a193c3884da7a22e4d726beced11afa369c2148d2c816315c406180b09e27100c8754da79afa0f6c2068da726b935f67688d2d27164d1415492e527160ea41d593a5268a0aa46be82530c4a3c4c6188ac5010635ac8764d7d881a4d1479c938b08820e741d493a5041a0aa46ae825b1ea6007c038923f21061a146be8d6a9e734d149d2938b0752073c1ce83ab055230c479c82530c4a3c4c8768083158943b66b78f7721da09dc1978f6a9e2710347648f129e734c5c79c81f8a47f2dc46048aed184e108c2018f0b247e1de2789cf1301314e969a29127081a1a24220538ba22e4d129c3c31106d54dee042854903494d169a2930ea563100c95852418806163c920470b907a1c2a9b6c1fd00ea435a9b5c40d027603240f0535981323b2402281e0a68b33049a283a926b14d966bd82811b114d769ac8cc0a3d31afc1a351a3a34647a4168535985f630c29a9c3e105954d167689344a69f1c6c8285345881a10ec69653438086026a9a0c6210da94ce620190eb0eea4daa995c01101d947c603691f09ffb4cac13c826d1ff94cae7b682631ed54ca6994826f04da3dda994d015050a3db2991d0851f0a09e4838531380de061a91ec40324794c3e7688d2ca613010c165530384a20ba297cc2ed05ce18ac038825aa1073af433c867b21063aba97bc4292195420e37f9082a5db133c38352e5881a48dc067833d05953af63308ebca59b05340fe52c990322032963c0850a92069a95fc0cf25313b762ca8edc9dff165477f52b388360e0421a52b1a1d6438c087907ea55f0fdc38352ad8e3640ba952c6db1d11194615484110cca1c5c327c33f059916ee32885bb0c9d4a6e059929984420b3a947c3a10f0d4a2e33382cea50b089c1a2527d8822052a93cc2451b5d369e3338da68297198c0a5526f883e3c2a931d30524b315a42bb84b09da33b4492bc30318f9492e10890e4a4831c2488f8d9ea47f434c3b7858f1b3e1c24059864725ad3b463338ed0a47b434c3b7840d0b1e378c6cf870907c24d1216ac58321cd0ab638082ad07d905a60b482d4a47301b404e5237819e0782919c163098948ae23484b6a44f10940f9521583a20c4c87651f38b1e100c8ec81daa29703ac8a551db82764eea8ecd11f21c5474e86b80a91e3d44fe35f83488c9b44fc32651cb825604ec01551a98d7e0d2a8d3c34b1bea13ba8c8c40f23e545de86881f2a2db054c0d151538166367a8a6c3e107a60f9c7a5514b81d200aa87fc1fd21fe061a896c3470692448e0278232a1cb0c4c0155083881a43b488683150bb941fe352834ca0db04ac0154f5b860a0c0c5f24f5385d23ce41764f4f8d964d027a5d10d254a0fb279fd0d31b413ce603b825a9e4f0c541f6481190221e12783c40d1e0d3c8e720919a9e3f07f486b8f1b80ea03c278bc021030d2fd618282fd17e93c3e03882549e17035c2d481f29e0f0b34781c32f07d93bfe09f81e89df710342cc80cf03d20cf41674de78b2a379a779c2ad0c893bbe20d91029dd7104c06782d09dcf08846d583449c1f103c7074ee182b6169c0f84edd881a04fc06781e89daf163c9da4ed1860a0bf41818c31198231f411082a9218d3b3611485dc9d8b0c449564ec1881e430a75ec40d045a3ad615482cc9d5f19e433d85dc9d5709d48e5454188fa150228dc2690a353a9602e8ea49d1b18447464ea78b424ef274fc05d1da136c62418db09d2f16149bd42b787f20ada745c041258d39e600890e485df)) (q (ReplayFast.packedGroup 6 0x354a5355078b46272aa82c41f1b7947de03d91f6aa071dbc6cf80b3081a0b441f08de2a36b378c6cf83e1219927fe20f91b4937327fc4dc522781aa489a00cc019001e0342a60d4c10b69540631885dca9ff168c9df54eb8fea16d2a64d4c91ec203fc7cf54a38a8e150c5584f99a9d6528a7c9d09f1f1b3e347c98f98a9fb0ffc0ed54fb85ee317aa7cc2fd29ef0c0c6204be797ce0c0c4ee54f587b20f3c1a354f397be4f1457254a584165292a78c59b0e2d02be05783eca9df161c2c48b409ea70f841888f52a9a3100c62e4eff881e3bfa4c8c5430a8e264218ac31529a153b6332940ca947528c4c85365a6ca09fc1418ed8a9a7472c86154ab88aa17642e886d50a4d42b61fa81dca13f427c852847f2159529610782cc9f2711f47c9509f890a122c84f49b5a95626d418294d2936b52944da54eb8a8a14e44ca4313898e0c4a583c543160d53a62a18ae6a12f05cc9c34f879f0e09fc1408f989f0f3e1c1419096a9cf17d42fc8346a1db104487654e587521c6aa71c5870b0a348aa70cb510a7a2962a6fd3c518bd53764f88a0505ea28a2a6dc427085245425e6c5330a762f3219ac40d06695366299853b1aa1276620893d90e2d261e4cf89dd130e4ce44ec524b881e492c1a483470416472aa6bd4c71d71533610594cca5ab0c0c17e88d4857b17fc15e431386264b524ffc9f51dc227faa6ac6bd068d534e4db82ff2955534635a84c289bf37d4275834309d1136e26f84daa99f1f8426954998b0e16242c28b4ea9235264a4854cd841a0a6aa65c37708692eae5d5839507062d92a64c0fd01f63d7aa63c3f507e60fdc57f4ab98a8e2ae2a62c0732987011c04e54c1a2be07c29dbc5a3276e07c28bbc41f22ed2ae6299853b15713c0e023923886730ce478154bf989a28549e28b2494cf167c2d94a6594ca0e0c53354bd8a8e150c53453b9a9624ee2a5dc07500ee4e1aa52c30316bd2fbe17b8c9e939f273c5f750e5a21a43941f6549585be0b6c80c4a2d8a76150c51653b996f62e3417b89be97df2fbca4a93b917bd2fbe61b8bef060227da4e7d4a5139d52e62e785c30d7d47a6105821123d1297e2a3853b14bd52de29d8bcea96b18dc37b54b3a96a52cc17e830516c152d64dc89bf05f226d2a59cb8d05f62d9a8f4c5db0b9647a2881cda107ee440aa58d4b116ee0bf44db54b185ea0c0c4dc54af8b46107ca56c5b522be07caa55cb6716f60c044df4aa78a8e2a9aa54ce4103e5529e212875c97572d9c1c38baa96f30e0c5bc4d118a8614ec68853b985e60bdc4ea4aa78a762a9a89fc5a3083e4ee234cc3490d324fcc89f54978f6a16da4e7d49713c20bfc4e754a586060bf41828bdaa94714f451654a187e60fdc4f7549f8a8a0214247549d8b3e1402a4dcc370802328a78bc0191e2d526660c840117bd525e17a82f91399525617d82f313cd5246609933d183151c62ec85c90d89361e20f8bd68f4f100c3b790d31b3e361c05987a6a85b1ab4a165385a40626140f04d538c061b02677d3851aa633ba9c2c6ab270939d62ca8e74a7d751c4a4885dca65701b4995809a81db03b49f5412f819204bc0f053ff80224ffaa49c011001e03ba989d42b262503b6010801b01d95246401802501d9523e1d68227012e0a6a1b0c42306c152368359248a917164c27441e38b3204bc0f1544982ca512291bc413246d519608b9464a43316ac90c53858d52339a996d32d270a1c42a44c3f106590ca608782130651078e06581e2a90f0fdc3845485a4a21a64a1b54838982455a34fc62d0d3d52061d7937ea8ff108c68652a388124a8a382c6ab0e0951f63338eeaa8f71e841965479a7424f6c0a45477882e4a8aa3ac41507d936be12283a71b5d44661fd9118a8e718043625435816650d2a16c3fb285a50f2a38c023003a03b28b6c021003603c26a9c6ad1aa51e9e32382ce8abf14dc8b643cd822e0fec0e487a70652157c1e647a787f6045c3d38e44a89b51c4a268cd2a8e30e341bf8cf8a8df0c641b6546d861e0caaa35c245085a449aa34c0ff1ef9519e355870aa6d33f3407e8f7c86371bfc18d83eca6c71abc2c5811b26c505861be832882bb109c9b4400782c2001c0ae44ad882a12b2a32c11b1699518ea1e911f269551861c592e51c89517e105820d053950b6090942ca8bb088c06682cea22b10ac88a545b885651662038440a193163c86454578cc61c3aa0bc44f08a6505c72a5249853a49241505455809a08daa29c42926d144be89781d6887b109c1d1843ca8a3188c2ee544f87a20dbaa26c38319914ef621793bc8f471a649ea86d4879b1e8c1e65111848a44426edc74307c2376a9fcd3f90ee1446688c87b928970e3421a529380964a4a875c40321d5512618b8ddaa88f0ba41e9843aa88b034c3a15249808e4eaa08ec16b2491044e089811d0e51510e12782e6a88317e411a47778eee1f5a875c76f21a643ac19290e28c0f1184303543f84260b3aa1ec3fb0b1a04840ed543b883610d288ec4030b1e1dbc869911c9dc3108c77054398d564762a1bc5c30d8144766cf911d0e1150d615282d0a8671dbc0ed52c180a64b023d3c7710f460ca21b0c15b0b4e0d843d381f0a86317d4360542f885210f2a16d12f065950ae009801b01311c2e2c784030e16367aa14c2d1059a509e02692dea84b115422784e8a33f) (ReplayFast.packedGroup 6 0x12246c1423b8dfe4d02049c25f05120a4c049823b08f2178c23a823d07ca0f7c1b585730af2389e28f86d69be33b542408ed2847b011c1eb83e5251a37c430293052372138c1a48237251a37c427191b92ab20f941ef836b07d20f5c36b84f51c4e553c323823c9c4f1bb47618e1d240e390a6f8d55907ca0f7c1b58df108fa38b47568ecf0dfe1bf437686d50dae3c042e184f50d7e481c2728e0c9be355641f283df06d61bfc37e8ed31d6238c436b84f5240e384437686d51e3a170c27286be9bbb1bb47ab4dd58a42479a2f1c23b052639643738e848bbf3ba43738f5c88f3178c23982930bc611e411d85df0bc60a4c23c954b047520be36d86928bc7024c11d85e30a23144473345e3808e4ba22efcf551da9147628e847d09023bc228ecf0d090e3bb2288c4811cdd08f625382d084770a5c7394093852e08f411d80931e2108ee11e829704be558407a82891d6e46cc0358e2723fe475c90e82d706a2559427a85111e75024e11e829704be558407a82931db20a2475b85df1c721bfc2f18deb05b6018c719823b012618241a8851d1e81178e14b8289052608f412f956101ea3b6475b85df1c72011c1f483df264a0ba46ee45df8e02019c9718355243a182411d85e31e7508f6ab091b301ea0a4c144825f0e020f7c1f285df06d64a843088e0b1be220bc37f85730af238a46ea806d047a391c8878e310a3e01ac36e921d0c4e38fa887c62d069d08f671a85730af21b241ab92250a4208f471882dd221e38fa6f8ce0b0c2237c47148dd52aa6391c1ab91ff047a38c416e93251c7d554e9468e3100d6389c8eb921d05ae13d42888e3e9be31844380882f80ce4b8c909823f243a3b7c77282d72ab9177e12f829705120a4c2ef8807228620bc30486111be25562417c25f2ac203d437f882f254209041a895652aa618b428ec51d0db9554e8d9825f01ea48741208351047e0b5c36b870109ea11bcaa955658526396412f956101ea024c74252a18512394a6f8c3e507be0a24149847906da114402387010dfe15ac2bc820b2aaa1774756860304523b0c70a8e071ae206a40828515254120be41784791be1554eaae8f189be30a246f8482f85120a4c4178c8b2aa601ac3738f209be3399c0358e5299173b4c0358ea8905f0a241498c8b25c220bc9708df12ac63b926f8d2e106ae1bc47984ddd80de03cc04d93cf0929322e1f283df05120a4c1b6956101ea1c041f4956505ce322c6ee8e0b05ba559c6f84ddd8e02377416f95671d7d55961f283df05120a4c1b683e92aca322c99282e8aacb0a2438082d72aca3b1c16e8f512acf18a433e556585264b84ab1c6e70dca3b52ab0c2970512097c14988050bbe39caaaec6270cf9555638086ff0416113c30285dc8bc70b5c33e45df8e0215f41f585730ad6082c2ef84510aea181434f85e28aeb555475485751d9d555622887010afa1bfc1f585730ad6082caaa869f0bba18a4aae955f8dce3c12aaed2752ab71b9c7a855579e8a49d477c55558bfe180caaa86110dda3b0aaaac8310dda3d1a2efc20b0bbe5554aac955722423b3aaacc60f0c223ac2aabc83122423be43408f08aaab1c0437f820b089e18142ee86270bc5554e3738ec68bc7178caa5c6f10dca3b922f1c5e31daa3b948dc86df1dc5178e37685e31eab1b9c79845e3a3721b9c7ab45df8bbe3b4c78c92750dda1bc47768f1d23723c322efc60f0bbe3b7c4188f450d1e3d522efc60f24ea18e42ef85e10bc6552caa8cef90d1e3c22aa5c7010dfe0f7c1f2844f0bba18ccaa5806b243a1e543e991d709ea1b5c1b5954f0de255340d88554aa9f129476d554d894a3caaaa5cea91d861bc48dc8eb2aa933c4477a847f1b11551e2f285e31e01200630e82611c6620044fd554580e20a3404e5543858246baaa0c071008e0a2404e41e188120782414c611105154fe2d18587295954f606b94aeaa6f0e0ca1d553382323c4c3ed9536a84f053c8cd837d27f5493601a85e908b9087e2f8821e9d930a24764520f867e509a851c035050a183c90791209f2f01bc022924c9f233e448518f96a64738cc46b87490f21098e991826d04c63e02851d0a3091242ba7c8cf911f3611fc8554f9188f6120c7c8478d80d60b7490e878d060d2056a998814a4e701b404d402f805e09a49394e9180663a42a9dc05d04d202328ebc61d23ad36ee01d8dbb24c954e67ff901104ca3dbaa9bc52b1b9954d61e783d108f249fc1b5401980323a8aa99c7c908bd54c62c884e8843f087c22f5133a266117aa97c5470b6d54b694185b0aa57053c21193b6aa53163c2d7913b21c54d4618883a126a1549e41592aeaa4b101c9555523886a46542db55218b1226ca9d2c40b274919669eb89a68c8b1964322551f8cd21adc38b551d87e2512aa8dc59f0a6616ca9b9d34b0d5e4dcaa8cc3fb03b504761d2811c8a83017c2a04db1806636c24b0c3f512c151261d39448a46704a491953dd87f64f721eac3e701ce191c1ea82d0814f01ac0534da5a8123692072c06101c9301e0a68c068a0b1b2c28253c9885a4f229cbc07d272d54361fa950c8637074418d5517a6722f42a8ac41d0836325aa89c4010e0d54461ff81dcaa1f1dbc85654d18b462dd24b0c3ff29a125264b089490a5625124b0c5310a722582a86d2e503b90c4e0938312aa17168c2cf8bd4aa13)))) (q (q (q (ReplayFast.packedGroup 6 0x35ecaaa862f240d0b26017828b0126085c6c4828707ae0f9423e84811afe361430c9304842f119c01782870516024c1eb83e5042e0b242419549260a3ca430cc4e109c60d24482445987ae0f7c21d86da86d31a247a142c9805e0a2c10b87010dfe0b2430486190c2a3d0479d86d5048a19f2164c02f05160a1c10b8ed900be097c16486030c0a3cf477a86e30dde00d47a08f29223613d428b8e050f9a38e2164c02f05160a1c10b8ed900be119c12f86ff0ae615e41648ef5006a0da479e86e31e82446c27a8e050faa1d04047883f0a2e065471c4369806a00bc14582871db2097c37f86fd1aa61afc1a184c91c2e066c22c808e859300bc14582871db21bfc37e95550c5e1ba47a04217805e085caaa862f05921bb437886e71e624a347ab42c9805e085caaa862f050e3d747724217890a183c017828704be0b247679121006a085a164cf55005e097c164854106d23cbc36e81951c861b9c7ab851722351b76242805f21450da602f802f04be1bfc37e860306d20d0c36e8ddd0e76450c35f84c91b9d1b762a0819b032a384c6fd86d90dce387a1b4c6ff0dfa354a164cf551e020b240c681a1033606547788e0d1c5a139489c42c99eaa3c04242860f00be097c16483691c090b263ea87d30e8220240478091106200c46da8ef91c1a0d0c164436989ea00bc24287f11c5a557c37f862f06d21b723f8c4f50dfe1fc49388f049eab00bc1438f550dda3b3a7aac02f050e3d542429320a2371bfc9384f55890a183c37f87c12366381436f86ed09ea49c477243e387c63acca288ec31ac61b7c7634d638dfe3c6a1f1c4510e0215f41f585730ad6082c3728ec70d3e180c1f144ed8dbe3b0a1f1c6eb1d8500be0178e5286cf1bfc9dd423b88fa3852017c3e3100a03d4049823b005e3d5412f94511b2a1b7c3758d991b0a13b41a88367241235a2276c6ff1ac6446c6c192cf1b210f8e049823b005e1bf41f18d7f1b3a539448243e3812600bc7aa861107c636543758d850dfe1b7c6cc84ed08fa360c78dc62d0a261b4a276c25f22410f8ea28823a805f08eca288f5507c603d440284ed090a097c01786112a8e18e2017cf5507c61e5439f80f5100a13b424287d323ae13d402e802f1d1a24147aa823b073e3c6c36b86df105f129482e44ed87c603d44028f550476097c41784ed28a21844910848b2241488678086eb1de1373e2f2848b246913b637f86fd1b9e12941f483d70ad615e498284a709da0b44910482f9eaa08ec14a94512a96555448284a5075220bc85f86272ac1552e11d945107c61e5439f878f228601747aa954704be552c24592351bba13240c68556aa971bf47768f010dbe3c247828d6307461c6a1f1c05d1eaa08ec12f83e309161214a28954f04525574776921d2a955576227861100ba09041a886ff04164874aae90bf2236558678e86df1e415576380857d07d615cc2b58f4d1e321a7caa9c6df1ea1553e90e89051dda552e85f8efc920b37bc319c3e907ae24121f1c23b0dfe1bf46e78e7d04763d54319805d07c6202439f88072286551c6cd825f243a184412083510dfa1b7caa78035246a54ec35686a905fa552a1f1d54704be0f8aaa7c6ff1e0a446c77e554b9a5e0ea467954518dfe1bf46e74f1b867e3d1c2578dca9b9f0cfc6a9463384be017490e8f551c1655546cd82d70c66202439f802f28a218a43138dcf1bca3c846dc921301523c6c7184dcfaaaa097c7aa861100ba4874319880510121cfc01794510c4e46cc12091d7094e1b2c6e75451894e371a319c25f00ba4874aaa8f5504760a5474686330c4e5142319ce8d00ba4874aaa94510c5218caa28c4a51e8918ceaaa86330d121a0c7468f48a4430cf46f750bf8e020fa41ef8629264a0b9c33e4f5584760a547394905894e1294168463b8c76129c6df463baaaa18a479d82b500ba0d5e07f8854847b1bfc36986d509ea0d441ab423b8476024c150423b8c76082c2fc930d1eaa241411d80930e021bfcaaa85dd047a24b63488f24847b08f423f894e86af42fc8eb423d84be1bfc756861d06ae3c1436986d509ea145c1a8823d23fe488470243579d5a0f7c1f286c906ae0db44964f559eaa024c6c493418d223672986c7010dfe1144a2852a18e0215f41f585730ad63c1477684510d3d49b69369234a51b181437f86fd1cb148963768d94a40f1b9c6cc4f5d8dfa1b7cab18ee309c252e2482c9051d9e55547aa863b1db1241604982a1012635ec7ae8ed308fe3aa41f483df041617e4482861f05d23b7c16e8cac920b3aa438083e90dfe0f7c2ee920705d23b7c16e8904a40f1a147744f5d8e021bfc10584511eaa3b642fc94509eab024c31a82a08dd31b8c3748f3d1e52396627086be9bbb122c986478b80ba114438086ff041655542ee86030f16377436e85130dfe15cc2bc86d50a411e2e3c586ff1c723d0477a8f3d032a1b7401a808f0a261cec79491431c451e2e37f878b1e823bd436e84890a263ca23c5c6ff091a122c782878b1de1391e242848b1dd9178e79484851b0908ee04982a10c7608ea23ccf0908fe367211dc20b07ca0f7c1b58093054217e411d87010dfe55542ee845107ca0f7c1b5894f08f2178c6cc8f2108fe3c122f1c92d06ae0d7c71444799aee3ac423f8eac847b08f46c28f0d08fe3bc211ec23d1afe120c776423d88f6) (ReplayFast.packedGroup 6 0x15ac2bc8ef508b213a479e84cb1839116611d85290b81081613784591dea08ec294822d0ad61bf42bc85c109d23cf469b86ef09961b8466d8ed91e820cf41028e1688b3116411d852908ce1bfc2b985790dd61b942e08d951eae09c441f8ec288b308ec29485c1047614a4137856b0af213a422c8ef51e7a19cc3778ed88ce7132c2f6852908ce08b42b986fd0af211dc70b8e370f8e1d6c339851f1c7213e492e86ab1a9d19ce023802f2579116611d85290af215ac2748047045a00bc307954708b23c04339927b1c864af436ac4590bbe08ea339c22d0f9e450c71b8e1d08ee177e3788ee288ef00bc4e744598dd608ea121c35109ea35c211dc477048608ec2ef823b08b1177e3768ee888ef09bc739424384de39cc12185e50bc25542121c8cb1cfa08b40178c23005e4c54301860f0476177c11686ff0dfa0a047728ecf1c1200fc35f84c908ba1f048d982430db2446c71484f500d211ba121c60f08ce08b401783df07ca322c754846f04e213d46bd86d708ee0daa11dc5df04de08b4a28823b1e7a3d5c30795470f063b0c12188051721090e3c18ec300d6183c37f91b308de13d436986271b263d3211dc5df1d0a2414a28826f045a00bc3c1823b1d6e081470b874b0372170c050823d04d23622102cef50bda1e0c75b806b0c3a0814224856b0dfa15e408784d11c2a13c43e080f523661b548eb91a50c4e13d479d86d706a2090c339871f1aad08ee11d8e530f071bfc3178f3484775144aa3822d005e1e0c3448c8d04d6364c11e8efd0b8608ec3a58e1a991b183c8a18807172309ac31c4783a8a208b45c8878323ae13d436b8351191a09ac8ff47838f061f3a646c78f0f07450c3c146d58dfe1b4c36a84f506ca475c75b4b9184de08b4017874b067a06e42e183b506ca02845c88d891d6e09a411e4b919b3a3b2c138823c920b177c13784671e523cc430794511e5e3bc4794822d172224147098c8d1b092e4637f85730af22e4441f8eb2991b08b4017856b0dfa15e498a833d09d23cbc1418c05984230743578bfa920b3bc4116802f0ad615e40238443251213a47978eb3172224147094b9189a209ac89449cf808e241619e81b5285605222efc5df04de39cca2891c091973cbc2e0c6030b811ba66dd8dbe8bbf177c13784591e85177e374826f10621b9c2ef85e5045a1a249b28edf1b2655047544831845a00bc61146e984de1fc477a4477808e11da2efc6c90dd251442ef47839eb23c2411d8e208e97013c97d46e99e861b7c7ac45c1805e1bfc37e93150b8118867a693151c3517e67848f3324623d62137c6210dd200bc2fc8687045a1c041f486ff07be082c348826f1196177431282e90e831a5c765426f8d2209bc31282691d951ba63438e7a8d2f0b745f84621a68217e4233802f0e020fa437f857307be0f942bc80470d0e3c0c04e806f2a820bc440186210e8117069a286be84df00bc977422d84de08b42538696845b09bc2e0822d125911e63488440845b08b4137869108f11a5e017857d0ad61a5c6fa868d09611a5e1f483d70cce0b42137c26f1ce518ee7238d8308fa35fa1aac68f088109be116826f090a11f4374426f8b8208b46c1848b0c323bb2116c5c1005e011c31d822d28824b041aa8f110a3a0284038806f1c623ac40368de50ae60f7c1f281bb04de3b4a1aac02f045a4b0402394410c7601b403780710142397c1ef83e905ce11f423d8deb1d6e3ca416d81bb0d2d08b601780a107be18ec036857300de0804038801f0b821c041f486ff07ca082c1168de51d6238c41aa8f110bf21774173862105b60dd4790835f191a27d406b8b8a86ab18ec03785c11c6201c4758806d1bca00bc2b983df07ca09bc76981bb0e9509be100837704de0d541b589d316ca035c602422d8c760f7c0378071005e0f94116848108fa20c41bb836b139e24141eb83e51c6a1e0c71649cf87ae0f947598ead0f0706dc3c1490586aa09bc606483187ae0f943a581bb036e3b3c3c1d1b906911d2e2e0856b0af214746f8930508861d2a116c63b07be01b42b9806f00e217041f483e50af20b9c1168e730c42187c3a0c3750a4e0f7c2b982011ca6376473d8b911c491a5e71c8eb707be0f943c18ed8845b0f7c1f4863b00da01c4173801f005e1c0437f820b0bba08b488989ce8c7700bca6145c18b821a5c3a045c18b821b744188ef50dba082c30282171d6e00bc6fa82690c7520c62e0848d0c321bfc77887f11e363c123f8c6e70dbe3b3ca288f008f9b1b7c7a647418b821ba630c8d7e8c671b7c6ca4619805e18cc6fa45c18dd2122c10585c1042e121c34b8d770dfe1c0422885dd0c5215cc2b5857d07d61a7c6cc8d85005e0f7c1f284731ad20dd41af8d911aee0fa41ef82e904d6186234bc02f298917063748487091601fe30185ff0b861794223834f25b6015c03e807f00e635a46bb8d851b1a36546b28611217e364432082e10b82358c6cc45c1840a1a5c1af85c10f2e090a374ce730dbb082c2fc930c8c330b745f642c9a49e3a6c93f428b8d123c92049c05b032a3772017c02f22ce024c73342178e021bfc22895008127085c04986191afe0b24017828b1b12183c1438d7b04be1bfc37e86dd0dda36546a986bf068613248948d668dbb00bc1458093042e36241438d7b0c06489230cc02f0516024c10b8d89050e)) (q (ReplayFast.packedGroup 6 0xb0485844dba50613521b2c44f08a20d9422c86911f21116684f8483091a1224850436586ca1a4426d8451089e11642bfc47b09023e3a10fc041043d15d64b486ad1231136e228844f1f19117e2278455291511667c583e3890e3e521b2c451089e3e42178c5a308465302048c6410c9900ee4a78451089e01fc01d9031206a12142408f71206602442db87f521a6438c17881bb0dda4082178c01f002e026a048c3e30076113c2289031129e01fc81a8481206612147b881d50e060c7c1788fdb022e024444181bb20410bc60148017036e050a048c31f0b92176422783250d8240da01dc94f00fe007c048847f08f611f48238f7708b2409c01d80b31b3e49543b787751fc21fd441e85b721c60c941f1403b929e024423e807f08f6411c23f8f7708b2409c00f80171f5600ec92a92e901363f847f9818d02060bc43fa85b707c60c7ca31836512c50bc617890eb228e434c17890e30bda117a22cc01f002e1162048c94f00fe114400f8017207e122c2438f73207a024481184598376026a048c94f08a201fc81f8487207a399c2278df90e06172422985d901221afc26d86e72086143c22c4091929e114403f8091207d01fe228807f0d22411203fc57508fe1a447be85c90ba218fc346825f05320a5c148868720be40bc807901f20c617a4020806b13d201fa2bac44f0d2240ea27dc06b05ba208490e44f79022490a1b2c7030b9217643608453089e11542c884f10962043c32383651e25132e1d0909688ef081c104872688e71aa4a9444598ba2176436943e390be193c48a43698b42167c4aa4365a23e39aa178c76f21a63c4c26890e285c3191c0599240859301c492f42bd81ea46cc93b8240851717ac407917b0c960864381831f0d8109be260935b26a908ee80282751ee908c67ba80fd1f8508b635d9350842f10246f342058bd208ea05fc0bf1fde13ec82140bf89f213dc7fb409f813e3f6c2658fe4813f133c26690368127411c140902481231bb4820408d8082117203fc2c104e646ba002c619000900be0dd809e800b0814116802f000a01fc04680911e223bd46c485e91c5e1ba405f40918dba360c34380931e31023603f8205011a3c44102892c811b01fc04886dd011a3cec116802f07d20f7c8b38eb705d21a5a048c6dd04d2459c75b408d80fe1b741b4407f80fe023477e86891e11023603f8091011a02fc6c886891b3902fe9488e7a812301fc048820505163c62048c07f000a1784116802f0122514405f8f4d0dfa085c75f82711d1a201c8a1826f2499085e92783652aa502fe38086290cfa0b5c8b38283045a0f8c02e8828812301fc04883eb0c6a08b401783df07ca3b7c14280bf231e0b241b58e3f1d7e300c1ac878a817f18b4aad409188a201fc38086ff0416024430485dd0c06116476a86ed1195024631a808126ca00142f0822d259618d4040936508a200142f0822d0e021bfc105863910121cfc0488f2d0c52177430186890bf1024611680351c461efc05f8e9f1cfa00bc1058603262a024205fc02f1d9e3b5477187bf262a3822049c0470ce208b401783e90ae60f7caa09239013a3ac46f282f100de0b8465389f90402035c5c7407f805e0234a62808d0c1600142f0822d00fe35fc1418639100a03d404991671d59024e16e8d9a80ff023400285e1045a00bc6dd8093017e35849078d9500fe450c4039275045e1b7c3c18d9880ff08b40178e151ace1d2c03f88350dbe00046cc8837228235da05fc22d0bc236ec323802f050649d44039143249a132405f920f1cfa08b470a8e01045a00bc37e833d180902fe116802f07d20f5c16882311b9638546d1833d1309024e31a93651061024610b8e06811b08147334005840a024c77680051e29016e36f8f1c800b00bc0028d83057a0ad42bf8db900761a34788822d25fe1f143a488d71e063792002c02f0afe36e43468f11045a0a0c07f800524ea1a0c78c40058bca00bc2bf8db9007608b4403880922861d1c39f847308ba024404682b509920634002805b017e38c40ea8119233e3842049c22d005e1c0437f820b08a21b740498ef51e6e15fc2ff8dbf042e177401d8eb70c1218a479d82dd08b653146c4445b84d203fc02e92f08127114438086ff0416024c31485dd0bfe1a247a443eba2ce42fa049c09322ce08be1358e528127116c1f5822d005e024c7a2857f057a371c6c880ff13ad024e116802f24ea201c40491430e7e11cc0498035007636347178dc2812711cc2f2822d005e117423b8233045e170c3018f471c2a20d470c8f2b067a463c76d807f012638ea23bc22d005e0f5c2b58047009e01346c68e1903d2370c048811915cd11ce116802f271e00b497f445b840a082c77c85ff0fe24a821f5c451045a1c042be83eb0ae615ac105845b2aae49d42ff82170d3e15d47a894510f99116e40280f5100e450c228822d005e1c042be83eb0ae615ac105845b1e8a15fc2ff8dc7042e1a7c01d8ebf1ea2484c71f84731e5a1efc41a862088b7201407a9167005e0fa41eb83df05d2116c34782d11d7638bc16e8d9b1b19116e116802f0e8109be3548c20847700ec22d4205847614a42e0826f047614a4910823b0a5215e42b584e904de0814116802f0a82177c60e84cb099a365423b8e1c8bbf1b5413744598dd6177a137c205047614a4137822d005e) (ReplayFast.packedGroup 6 0x117c35d814288a721ac2fc801f007616243fa876f276a114c4708877127a4f74a76890888a716243fa876f089f0fd40ee80b303aa114c2278e55111d1d3e2c484b08bf322342ba88210b1217e486046d5a53a1fd22ebc3f1071610d22bac01f12850cee213833a89d30e748c2401f803e177c3f2401f89d225ec2ba801f0f8e1d3c2c485d70fea1dbc9ee87cd109e21241ff81db1e72043c36a885c8f9b25ec2c485d70fea1dbc9da88f68f8f21cc4368841278621f23a7c01f111d175e4bd85b709f714a427d459d8fea54ba274c01f114111561ff8f3886770e7497a401f8676115400f8575107e25ec2e485d90d7e252c4a288210d52413222ac01f0aea155a048c6a92a25007e2ca84090aea25ec2e4801f002e17648618e0f021e08dc048809908aa0cec34886c1284a14a444b85b70fee1dac274827d06ee16744398301108116760d380890106215a274c8c50d56233a22ad2a308121152048c40901224a8c22ad3370bad02462ca8e0f0b9217642278455012213a419d86c0812316540e6809121f6383c89a84ab0d221024861810f09ca1c5c2948575002e007c04d85c9046e16744bd8451089e15542d582a30b6e0e8c3fa87cd21a6260447b858708021c241609003200211f480345d1a7fa1fd2139c74f04e609dc13090808aeb005c2e485d104661f946fb88950f8e20a42ba8897802e172411990672016216434888bf04ee415242cd06720161a3c160905a90530eac9d747e5911e1c6441440ef81de0baa2e8c7e5116e17442e48017257208dc1d7835501461a448b245d78ba2175c2ec85c927d601fc2289063208a21647e648959bee1024895859b274612aca388716906314cc9e247e5916e20c4a40842b0fca25ea418c8b7075e20c421d485f8b0e210e3eb85330e5920c6205897b10861f946f6885f106200ec2cf89708fcb210c3f285a31062217e44b82f7112920c62c4803b277e20c2421c85f108522de1d780a308520ebc38c931f111d182e0dd81af0a4517e63b787f5096324142d94479a89e4aaa1aac4092555024627d847907ae0f7c1aa800507ae0f7c2b58451003e005c229844f0962232c45b8005089e024474782c111c50246002807f08a2024447e8f191d26182c2fc40918bd2001479d8e991c560b0404848fd803e183c2f480050bf223f495a825f05063a8c6b948fd800a00d401f8d7324aa380a465c00500fe11442278f151e8a3a7477c8f3704ee185402085f108fa4ad223cc3d707be11e245bc8b70406551421d48b187d2232a446c88d12dd216625a88b111fa035442c488d82322232485c3a5222d24162d0895c91df47bca2c46dd889e115409986dc8bff17fc9ee407f8d1201fc4a748d7880e44522fcc5e5008209dc95a45758bf215d2465c005059922de31d9548915f0ffc16181dc911f260401d88a0910b00141f483d70599220e299905090ff54148688eb890f705447fc4865910a00ec436407f889e01fc81d485f8076219241fc557004920d68ca8434906321949e988ee905312b4a0b48218a8e14ec43f47e58fca223a40dc5af10234cfc3fa47f1a0fa098484847eb873a10fa3f2c03b116d1f36490890b115e21ec2a3942686771c6438985c90bb24e84051833b09f51f1e2e485d90d82383c35f47c5800a4b0a3cfc4510b5605b49eb94aa8f171ab487b474b882e052a388c4150cca1c423a4d43d0fca135a2efc453089e199c2ef47418b261c7e38c866522891c2e3328eb48e031c643f546e9882e1b02373c3a901451b8620b81e88dbb1654278464d880a193236cc41106911b5622784550d76164c278469fa0463dbc24290268d2f11fc7bb4361861e0dfc36583608d2741bc1348f7e8cfb0eac0514677889e11542c984ea8ce736ac71e45f98d5217e2326c311073a0d22325c3f725651866188839d084e0daa03fc451208a01fc23e90588bff1f6c2db45f98d5624422f6cffd2a71177e2cc80cf096117063fa90d3269513ee012894e89ef10ac98c4365885246f2012c02509f6120427b8365089e1a4481a44fb889e13dc228903089ef009423d848708a201fc81f4365804a1144822844f08f640ea16fc5eb2a850a4615f870a804b13dc2ef8365004a0a5c83d85ed052201ac27b85df004a186412f844f215642dc16f878101ea487434390b8852313dc1b285df004a0a4484644f78d22009216fc2c113f5009630c85ed0bbe0d9422780250bfe42947e790b10bd217e434490b30c2a12d416f84fa85cb10c49e74025802e007c1b2809b0c3217b42ef825f089e009407780f105ae0b9423e90a70bc213dc34990a90b820a34144909320ee0b0492188170e561e7c10c838d060d170685486410bc2183c16b843104be421c174806b047e0f4c3c79115101e1924381871a89ef1a2485542e5804a007c07885ed09ee185430e90b305ca422227bc619004a007c07880ef09ee1a2485a44f7889e429485885e905ae10c400b801f06ca026c2f685df04be172485984fb08d613dcaa09089224e08fc11b878f2572203c8fe92651f6d13de85885e920f2170427b89fa89f742c4320825f09f619dc844881b0512203c2e0924289f7185427d46218ace430a30cc5ff0d1a1a3c85a45ff8bda11f422790328bf342d42f6847d089e42aa2f6c4512079177e228903d0ba2172431f844f208e11f481945c1a0f2))) (q (q (ReplayFast.packedGroup 6 0x6d436088cb06023fa446c48cb802a008c068889511952466051868b123124562048015004603442028915122e517c48cc5db04163eb48149009116e50c446c832320b5245e2048405002a009c10583af23c23eb47f188b71125245600a801d0d1a517c1d7809a91371aac44d40f7802a007401181cd01a203da430c8610d56212a488c66f082a5292487c27504c23e0a484c4070cce5292482d34b21d2175a2d3c5a702a2202247ed04f09fe3fc247bc3fb28c123ae7d183231f4d238e2c3951a91c3236435588ea9127236443881171125233e08b8fa09197230c46685cb0bb61b043558fae918b1aac80548bf91861aac46648bb8b4616a46a548b785860afc80448b1802a007404d48a1922e1ab44b248978d52243a44ac8bd01762242447c6bb21a92236122918488e714ec239487f8afe3e2a43ec2ed281218ea43bc52d247d21ce72081f086930c441d0834890db19bc77546e5a05a409437290268977169423484ba8fa71f4c3b6464585621912435c1510a6a4eda432c09b1edd217629a85b290af435c9b6860c909f167c3c64849821e1ab426b48418a6a373241fc469091d20a629584bd0b624a0c26b4821a19e16e2404c41f0fcb4fec0f847d58ede434c78990f10e0d1f4e86791988f9b0fd41cb92e51e711d262c681210e911f1e134921c81830b0c06047c38152012c00b479fa1ae0f3c0f3474d869637d42bb464385523714893408d807a450c8bd86430119016602c874c8f2f01e48b941599c16473c0ac478d8b0a16ca309cf130c26367a3c1c3f7267a43a43254017802e436210bc017042d1d3e00b94d28dd3005c92546df802e276236ec01721c91b6e00b91ca8cef005ca014169802e05a232ac0171cf1194e00b8ecc8c77005c8a54633802e3d2a313c0172299183600b8de68bc7005c6d245dd802e374a2ecc01726dd15f600b8eae82fb005c0be4579802e456a2bac0170ca5147600b86548a2f005c9ec4511802e457227dc01723c513b600b91d088eb005c8cb43eb802e1772015c01700550f5e2c59372835304140d480451b1d0d9e2b9857906ce389a02dc3df0dfa3a2402d83d708761c6a11ecd3f16863374a318d3880b7016c27d8e72845f10cc185405b89f63a24002805b047a020414f83eb045e308a1f5c48509160fac344868f1cce0fa41ef82e9045e358c23a84ed1d8d11d623a82dd1cf511d600283e907ae0b345ed8e4d058239da1f5c48d1cdd0c2602e8e90847b08f474484fb00b60fac18483e907be0ba4117800507ae35dc14f8d9105ba1a3c16685d917b50c2602d85730af211d418481af03763752184c3e907be0fac174851100e64d0c0028e531b5239346ec857d0611144603992ea847b14447428e89047a016c1178e6709021a2423e84fb0c4e1b5c2ba85170bc6147403781af0092026a2bac3e907be0ba42b9857903fa147c34786db086618340dd8e7b1ca601ac3c6921d0aea1e44253881d26563be44128de08c4f3a2402d822f1cce1a241eb868f0db610cc95583a3014218366bb8d910bb21e32300c5a11bd11446744823d0c76016c1f483df0c1a189c28886010d120ba478c82dd188118060028e9305820afc78a84ab1b7114463648e890ae615e424085110c0206ec3194601800a3a5416086008c770f5c34788b08c671a3c2aa85750a4e01bc9a14601aa9a1472288c47d1d12016c313822f0dbe144434486db08661e347a686011df9189e758848108fa3acc276cead0c0213b211ec05b047a399c729806b00b655641178e89000a189c36591d70faa1f4c3cb8809243a1a249938ea08c4f3a2402d822f19fe308c1d186da847b08bc0028e851ca608f42f385e50bc23a3c2528e9c847b399c11e8d930c4e39ea02dc6dd00b635ba306c6331b05016e8b386dd0f06016c3c1860d09ea3a14733867709fe38940d985548c1b1b743748783000a39347428e670c1a4c9c90f8e0480b71234242863b1e1a3c84300805a8c6718ec2408d850c0218ca374c00504ee0a0c6b946dd8f060a3405081bb0cef3a143728e6e8c031bfc37e86011cb117e661d89e101ae2dda2bec57d0ae615ac2bc82db22f9177e30793268bb300146b982c11b1915d600285d90aea3a722ecc2c1057e370a2e4c5e900820b049f34575858636b227dc6911d1113462688ce8861303ec18444b387ea1624a7f81dc89630e2c43f445f802e0b4416680a922d50f5600b842d05520c44877921503a60f54a11802b2976510a145c2c10515113e1f083d306890c2613b82bf061100ee25794730e2d00a600b87c301ed000e6bc8003238500960128f7704d24052012c28304d63db200fc3a125b9005e4a780250a5215d400b88bb083e25ec4ae8ea710d5005e4bd845f007626042ba845f09f6162401484b10fea1dbc860810f002e19dc2a5897508be13ec2c4801f089d117e450801f803e00a2227c8a112f6113c3ed8dcc889f2284227857488a31ef41b4c3f52a6d01fe217816b07424bd2014c029002e25ec3cf845100fe252481e407f802e1e7c4ba897b005225bc00b879f06d201fc2c2852b097a412c7368e69255212cc4ae4029802e1e7c2a6401f9c1e005c2e485d903ca1ba436e401792f6007c4a18017114200a44354453883e3a9a014c3030bbe23da00bc1d50bf2005c229874e802f14a400b854710c9005e01480170cee) (ReplayFast.packedGroup 6 0x41747d8821b0d2a1e020d4c0a706123dec23382610fde06a48168299035e0282184c0a700d61f047d8803901fe17ac184905d0cfe41823e0c0a704c2129c81c87c90f8238aa3e4c06b0d2b03d490e82bd8d0e4182053d057057a187449680a6857b415c30e8261042608e4242847d09023dec81c904f014e012410185fd00da1e047e580f51c65029e82b8fb1014e11f42539038814f3ec42f3861d00d6098473f8e830ffa3dec01987c901ea1a546cd8fcb05ae02a407880751fee0af4053808e8f93179c3e447fd8bce187413085530f93201431c455381ea48ec7058fca84874844832424185be19fc82e41a983523f9c3fe92d10f021e2482791b30f92475c6c084f5099206c42a941a98c3a01ac0d4878f0f9e090412191d68fdf410c13087ef0532481482789438a4602fc60f47ef9fee098481687ef0f1e450c71543098612473c3e3493d8dda40b2378c6f1205920ae2c386ab10561f5a26cc41729e1128e1d286d688cb1194251849b09b2160249cc03524d924ce009800f030d24be08183590322057a496c2771be524869ee87db1081246e1c6883492330fd43db87b9219e1dbc2dc819303b5245e2ae89de911f152c447486f884621ba258c3f1096115fe241857e922b1784921490f80e23b22484c00525891f1e02e87c689d3109c274422d882208b2164c28d059124162cb951e920317d48fd462787b6189a32dc65b1de5029e13080a691ff4db487f45dd9d7a177247dc239180d1d3e207874e91f30f647a948e787124cca2afc3890abd16962d2922a807300e47554339800a0ce2313c3e90c4d1cc62138db28abb30a447293a51836035c47c88e511ce15642ae841f1d4e3c2ca5e877d026645843a98731087212dc05981010606120c5f048e791ca162457488e729d2114a47cc585185523ae98a82ce91cf4e9457248e58b0e30ca470c5471d4d2376154947c906b20d42d948d98dfa51d2107c20f127e2424479420f91e6083c1fa820b0cce0b3c05989770b1207743b789590fea4312107c20f0416227420980cf059508461d6821091ab00e46af91ae919f525446748cb80ce4874830921320a51c2e1308277211d0b161628099127d14861bc830f29110b1618182c5082e23cc33294a4858b082c16282d30132232c49c830311cd0b4e20a870a858b148404c82d3058a235406c92d511f52356499830311c90b16169801d0416008c33180f11f8e3eec7cf82c511e50b4e107820b082a1994169409992120262467cfbd119b0b747e448cb91e622749e1895891871dcc04c4521802a008c48880d0828b06bc0dd8520804f172c00a80270bb6082c0a291a8917b12f43a4488d873e2232108c211041622f245fcd9f058639aa296c58b0d5214b4a9348bd868a04e48f448b18b0e21dc452d13b2a35228629993b6913722dc7d6889985860b047d14897920a0f0c9b14895861e4d8a449c2bf1d1522462d1919a90ef161c9574871a7be10d2437c15b10ed218629d878c9097434c9cf47f18b46151c370c5870b651a4e05d81d6888314f43c644398b361b8204cc099085223cc48082f710cd09ce2d1922681ef1aac48d409980b64e9422088b1088209cc21c8409080a218407b80990b96176c0dd86c10d26212c3f884ee8d27172c2ed86c1002a082c01186928fe309cc1d78441003a4aea21cc0f70132083c10883ed04160b0472540f784e6083c00e8027042203dc1d58993080a21c446e83ed039e22940c0892e81ef09cc220820f042210e407b83ec8873172c2ed840908721b0447088610fe222f41d7889090c3005401381b502851fc6106820b0fe109ce479843b10c2082c106827304be21ba430c099080a102446985db28be50c400a820b0046218444c889b0d270344349486192360054105802301a21a4c43080bb11d51a4e16182c11f69110604c86930882028c2048405112622542e5820d0bb6082c3608291117a0b0483e4895841a082c47088bf05823e0413490709127172c00a80270bb6082c48a91e10d82224c47082c1201d224e105907d11263faa220c6930881224e16088928d27026410782110d260fb4349843b041608346ba81cd0b96005401385db1c960b0445e90cb122a478447086c11123224c7f2469388721a4c105820d04e65334437c5d30b9618fa425c8a10d56225a349c439299a234a148c90f0d250266073910d01321014148820d041e082c8d8884b11b221bc804867f05e60ba447c486f91b2082c10691b1002a083c0138261057e0bcc80b8fa511f219fc2f1484b841608348d885cb041e176c360884b0d56238410a90090cfe0bcc17488fe90970834105901b04c2402a148c409080a172c2ed820b1096224446188cd117a1b04355829090971024202884b002a008c465945e909710242028015004e10e48f0886f10950a46148900a90df172c2ed86c104163fa204cc0e7221a10242028015004e008c068809911aa050c48c8917112a224446188cf10dd245e04c8409002a008c068820d04160a6c14f868d122d2466013801502860834105830110e2224c0418f6504c23d9a46ac20d041e082c48a892106020bec46a82e90d0e46c248ac20d0416324204cc409080a08341058915013224641398921912a224446194671199246600a80231197034448c4099802a007404c8409080a172c2ed820b0872)) (q (ReplayFast.packedGroup 6 0x4074038803320ae000c0238281005e40b48278443257a0b2405f84ef013e148c69a40a784ee00bc023900c811f00cc82b80032072010c02280471f623f9c80684cd112501f6000805280eb0c5c9ce40018066415c135807520ba00cc82b80032072179400090431b26185a000c07d00023f2a03ec003207200cc82b85e500c620dc07240018066415c3088003207217949929061106e000495a407580724034023820b0066415c30880032072179431c8807100a450c07a82051f6201d482194c5052640b470591c71f963fdc3e192e91fce1efc8274075800640e401990570c22179431c8807228608147d88553100901ae03a80af01d900ce3489068800700cc7bd807d20ae000c923901c800701ac001807d20ae48b482780331ef6023c7cb80bf0a463fdc01c900d25fa40b413388fa811f01f482b80331ef60a5c053406b80663dec934807d20ad00ce001807d20ae48b4019900d25fa413c81692110dde4192019c07d20ae00cc821926700d500ce13a800300fa415c916904f0906017c01980c11fee065c047873b0e7245ec8d9927b0c2a0902060c039203a000c03e9057245a413c8c9902d048617bc0198db1064609e498d40a78072403203ec00324224194376902d0006484483280a700fa138c2ab407d8006484403e9064814f06e403ec6eb209d01ae01c901c80a7459c80e400380fa029c806805300063f2c0359057018246e48328159247100be12f8281005d063e01b812282b30a4c49e40af81e207d405740c180d6415c03e904f014e40340ac8443018105660ac905681831bac832407d814e40340018fcb00d6415c7f38e811d0a3dec01880c100fa410c0c7848d260a413c26e849b26021e5a0c7d01d1ef6415c1a7818f0c52418203ecf7b00d6415c7f38031094a01f482e418f8c22017416e883708b6178423340c180d6415c7f38031094a4174060904300fb202c07f807c8183000c4168fca814f000c7e5806b20ae3f9c01e80a7031e4174060880722f617f42578fb081833dec82b827703360304821419b807220b480e418f9ef600e480e905704ee00f416f917b100e03044169042818312142ef40a78072407482b8277009203048bd8807105a410c053902d051a48e2060c27708f5029e30793270902029a001c003201a01ac82b807d04ee179c07d80a5057e2352001cfe7000600dc03ec4a71f61000e0018f7b2a8201ac82b901d1c161e3c3a384a5094e41747d880fb014a0302001c60500a601ac82b8fe71d023a1407e828300fa066c0c7819d205a3fdc8278003203a382c3ca873f2a76121423290430a1a1252001c363050e4c1c03d825504b6410c16b86090c56121400184b520c10566378904e80fb0a0c0ac901d01fa459c821880b105d01ae7f3806b1f96068482192691ef600c407e9267203a00e4134900d00a645e4982807d09923fdc0c781031d4a362c816873b052a1d649409440834301ac7e58fe7094e3ec401b84a71f62029407d84a520ba03043a288190d0e2094830408ba5921922035cfe700d601d403680771fee3dec80e8039201a00c4081818f00ae003c134930509920684816829523be510430f831f20c2048c3c9921c80d73f9c740808b201a242480e806b052e0a547bd902d034300c40d084a71f6203fc28d82bc80d7022c80680530352413c7408909203a45e4821806b25a60ad48e29061035e129c91c8fb106ae3dea0d7c26704d23dec017c02f205906a68bc9043011640340d48f7b1d02242480e82691fce0674018805d0906023c39c80f50f8e0af20d4c053052e48e2045cfe70072407425392f31f62410c15f803d248e3dec13a80ff00be17dc147902d011606860d0819b209e48b47f340a7a09e46e43769064807300e47bd80a7208606a481c926920ae179c94884a520c2417416081af1f96382c3c7880f248506be01c8f7b014e410c9489061035240e4252905d0c8249a4024807304c2084c11c9239069e0a74101809b23ce173c2e181b5035e14947fb84c1119649ac145878e835306a47e5804100723dec053904304c24bcc948905720c2086c3f6878122f603d440388cb24ea3fdc24392e1209d086e16082bf095506a602080391ef606a47d88063014e410c130929120c248743c7917b05b506a603180391ef6029c821826106ba1e0407a921d01cb4a448304039814e410c01981a9207219fc82b862300721224827918f25e63fdc7e5821b01fa03947d840398cfe415c0d490390be200cc02e80a7208600e47d8821b061119fe0d490390be20174308848b0b9220dc82e86178d0641820d4c05d014e410c13081a920ae185c90e8e0b20c24c947e5461780661e3c8bd847b8bfa0b7c233cfb1095e4172184d2f31f95090612090608437029c821826104360b6e16f846684370b6c02e8e811d0a1e043c480f50e7e08fc02c86090912413c24f847109524c02072c04105b609841ae80a501ca1e020d4c0a720864bcc7e5826124d2129c7bd8fb100660afc15e86172645029e130806b014e06a410d8f7b08fe40e42538fb1057e03fc343885520c1086e0d480a70c3a01ac130821b207201042f8847b209e481481683090f1e45ec97382df09573ec4233c4ab20b90c2611f8e3325c60b5c7e58ff700da4a1c974421b814e01ac130821a8353029c0358261035240e410dc4a5094e) (q (ReplayFast.packedGroup 6 0xf562c58482878b4e944bc8941078a0efe1df896c878b0f2402943bf8b3e111c226858510c2122403b87f50dc6533a029c88b00a6227a03bc44d089616cc03b87f307820efc3d74053899a05444bc859f07aa13d40298941095625b445c8153029a25fc49583c5242d12ae223844d08961be42c383f7255201dc2558e5b1cd206442718dfc891b1134224844b25521e5c73043c5882e4e840ce807909cd0d8e2c388a50fad092e20b866306060bf447a8903019e442a106c6a5252d01de226844b106a0f141e392a880a710240a8814d00a6430c2ca84751165014e0a6815100ee102409e804b1166079c215805280ef043c0a68151081210cc0a9859f00ee488c459884511561654707812d226a22a4062802b041a16cc2c384b51169083622684490fe61fdc3f3876b293a0d8c36488a30746092a03bc4490896034c03b820d12a212342db4077829a006c03c807709ce052430c892289cf111c224903109c640f226ec4e7206513364bc8449089a167c28187e90fee16da25ad3a5115903960728798842f10242158216895f07d46b844ab8a9e39a223ac42b00a648a21eac89f08ea25fc1ea8978891b1f6425b4489889a1124a4e913d109d0f562cf878d0fea1f841ea4475888e11342cd841712f2167c2c2952d08e90f56223844d07a9119e2338972888b056c77084450a05117e45a845f12ad121e887851e8907111c226934b0d5e46ea23dc47b12d9117e06b845e89031ab4826447b8a7e253223ad375218511be356874888cf24ac04fc6d7013d117e224844b0b5245a40f9445d8396113422585650efe07c222dc3f71d71110e326892a87d7111c22686a90b1646ec6d043d58d52162c269438f8b564d521b1c083071e069a1abc40523a90d360d082008647151c55243098d4a1bda16ec31126ce0d341cf931c85b7426c7ce826d211d0b2615483d1062e0b34885804d00550b161c6889685830c4436c42bf81ae07bc15ed15f26910a2e225844d0f5909ee1f8811725ca075a135c53d26960f5c41d85610f6a1102133c38307120dfc5494265a042409c23e902284c70fdc77792ae84c307d40fe42598e060c7c35586c3205509562db82438b6a168c29d8bd08483199c8984239aa1e1fd210ed08d06be3fea10dc2770439005600a87c2842f005442b4211802a0f52107c01508bd005e00a8016841b005410b420b802a1d3a102c0150dbd080e00a86da83eb005433b4169802a05a20d7c0150ca906a600a86528343005431d419d802a18320cdc0150bb9065e00a85d882fb00542be4159802a05f2089c0150af103de00a857481eb005428e40ed802a145a072c0150a21030600a87fa817f005423a40af802a0faa015c0150055014e2b381fc802b005412f85d30b960834105863f2361008e2cb9456803b161c2a185a11035005601188d3002a230c05780531c1e25f400e839f127e2224494878312d502be00a88c30bb625f42e586c101ee026638d9066802b026400a40a78982152c9354023858a219a00ac89d014e24444798023122202bc00a40238416198c45b4015802a082c01180d11f4502be488801500460afc160866301a23eb2053c20b0e3625f4807820f057e0b04920409f8d960002047c263210a41d41328f88804f1c2c807401d8b96005400e85db00461afc3748026811b161c862407d8b0e1cb49a54065861e1c9a02fc5430b6d0166867827280a7103c108403f8862236201cc2251d6900ce1508047053900be37d86cc800701840528724800300bc0199057000640e4000848b1ef611f48218073090e029c827402f8066415c00190390002122c7bd847d20864a44830802f00e600e4806803f0f1e1e44407881d20d21a3c82e92651f623a8c144901d05ba0c7201fc03320ae000c81c800109163dec23e9043007240349488487209e00fc28a8ff71196550480e403f8066415c00190390002122c7bd847d23ce410a01cc03f205a000400190390066415c23e9043005e121c827848b1ef600e40d881b71fee3f9c13d878101ea4b8c02940398002000c81c803320ae11f4821848b1ef601cc9a18fb10066415c00190390002122c7bd847d20864a4483085e5007100fe0199057000640e4000848b1ef611f4821929120c201cc243904f0bca06ec9a18fb1269a403401cd2e700720afc3c2901d0f3a18c49f2834f1f9500d631081fc805f00cc82b861100a500060199057000640e40008f7b006a17ec40387cf0e76000c81c80011ef600d40199057050649d402c90611f964c94821854100be183c827846f1bba13d40c685548003000c81c803320ae17942238001203a01c403e90430c1e00bc047809f118e49847f3803f011a1f3c403927520c23a8c315908b1f62096c12c8fcb00ca029423784f50a9a155426493a9037606c422e8ae725ba1f2c0898bfa811b000c81c808f00024074038809f24c23f9c01f802f0066415c2f2880f228645ec22e8e1509924194057902d0376110c534808d201902be0388003207200cc82b85e51d0209ec8069069008e180c11987c5056a18aca5c90610e061c3492d905c813f000480e807d208600cc82b860f000640e4144900d0b9241743479068811f00cc82b8001203a413c047828d0de1023e827808f005e00cc82b807d12864af4378402f8066415c0178277201900be12f807d0002) (ReplayFast.packedGroup 6 0x3112286c42b2196110a269c587197a2d5c26990c919da100c3fa876f21a63b5c6cf870918f202cc32392990a130bec61645038b42351a269c08d1a8d112e51e844b09a62b046938bd30c9e33ac20f85d70f6e433c7858d4489b70e0479144d39ab6161c51e8bd509a654f46a344d3889634a2266c273219e1fcc0468d18895712cc246c0fb295d11361818bee8897356451e844b17aa2b0c2268d5a88f71f5c58e4467a23a167222fd11d0fe911465ca82f71701112e51e8ac317aa356c65e844b04e511362d1844d185a020c2288d0b029e466c1c2877b0ed6151c0d244518b0e1fc43fa90d30fae1444676444d8b0e151ca9587f11a161fd41d190d30fae504c676444ba19e1fcc3f844498b0e20443f844478fae320a222c5470b0e206a221c443187e0c045f9444385ee0bec5f143eb832e0b221e5c42707464c7a1e3c59b0e3d0f162a184b4878308843d341878212061a1dfd3a1024a44ac9ed8489018a05a21acc39710690a2e99e913b10c1061e03d818681f31edc3f98833086a1b84377887680ef0e0c41a40538d4a49aa017c8af1cd5002e154886c801325e422f800908f603e44a0896d07d625fc281891d00a625e42c48447089a21841e280770fea043c1bb83830fc224ac26684d2801325e400583c112e6130400485ab06b200bc02980f912820fd44bc85890392113422592a90b6601dc14583c7077e1ffa1e0c359005e014c07c894107ea25e42c481c9089a112c299951b255201dc3ff83c7072e0efe1c187bd0a36222a1afd1952a6d0d6622f8978805f25fc4bc845f00a61be44bc8589039200ba004c0091171051622887fe81f303e400488b91bda25cc246805312f216240e4844d0892112c299846725524f443cb8e6481f325e426d897900a61624226844b01f225fc37c81c908be4aa207cc0f900a625e4445814512da046422f83c4828b002445c8979028a16ac260845f0517164c00488b9039e1bf402989790b120724226844b0b664aa46f487f5078224743b781db281a1aec08784a109e1051602989790b120724226844b091a25cc2d992a91bd21fcc3fa83c707820f2c48e87a50ede076c35d88e7021e110a07cc4db12f1002600489790b46014c2c481c912fe1be4017c28b29d500264bc85a300a616241df8009005e12ac2d983c707821fcc3fa93b7219e1dbc0ed810f01f2152c4458e452336064448e892b00ee1aec326894081f3014c4bc8589005e39b4255402f92f2002e2a1894c8013014c4bc8589005e00241e0800a805f014c4bc8589078e002e23d84aa801311ec1df89790b46014c2c48449095616cc3ae93b70fea1dbc0ee81db1cda399428685130a12155c27a8e83005e395c2248e65001600240c681451ada03e41ac815f06be459c7284359889239942df85bd0ec61d84413873d0d9a362c1a8835f04be493c728402f801216f41ac892f0eca00ba1dfc51d088a0efa266c6a505810efe4bc84cd12820efc4b9444592f2168c28e80530b12133425583c7276e05342d987f30fce11342248973088a5274364896d1256140c19d891c8a3b014c4bc85890a3a149425585551cd914964bc85470a66220228ec9790b46014c2c4851d0a4a24dc29f80770a86251a29fc383071a249411689128a4b14744bc85a30a661114029858909560f1c1e0951b0ffe1ef428dc9411256512c28d451d92f2168c4b98533088a145c495451b845a247228bc40b2555123624689788a2b164c05f870e8a230e74a09450380a6113423744e7822e0e4c87c405380a625e2241c4e70d89077e21585ab090613da09ec09728920254015401583be04f40568015033a01e41c744d58b560564100405380a6227a22ec3f12a6d014e22e84d500a513be06280cb0055139e2fa85f309b113760f283cf279d117622e805309b60f244bf445d80a6117426dc5470a8621e222ec05308ba135629d896c899b14cc266445d9bee25040f283ef0266161c37c8529089a112c26a81cb0b46107c22e87af029a1edca6581c089ab07941e784d5279e22e2246c59f091913562998972899b14ec4af40ad8b5613042ca81cd03f6435c3cf815907be02b225bc54b269d0f16223844d0b0a136c3c6424b89ca1372029c89f00a60f144bf93a51282092c4344483802a07f21e2c97312f20f1445c85ab0b0e12dc4a08217085625b49b68483035e247225bc3eb096e25b4707891c896f161c3eb84b5a92e20ea255c44d0896072c2d192a8891b16844a9445f8b42256a1eac4c702ee04ac83943c58b46117a029c89f00a60f144bc859f091a0f5422fc1cb09550f5624681eb07aa37dc431893b083e117a246c97f07aa45846fb89790b3e13d437c858710d212344568303114d12360f281e327520f3c0628169091a07e21eac9790b3e12d426684b710b64ae41ea884c896f25b44bc859f096a13342c3859f0b32111c226844908961dcc95c81e309aa0f5448388a9245244d408780c5096e243226ac58709060c0c46d44cd916a259c431877311da1334181893a899b078c2c28599088e1134224844b245244d408780c512ae12de26a81690fbe488c8a480d3096d12d64bc84b512ce13344314445889a112422244cd8b0a072c2cf84cd078e16c43f990cf1e16255a266c5850b3e113422592a8896b072c2cf84ab8896113437c85872551122621881a103f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f445d48bd90c2a298a341c76f21a61a0c37489b1147250f4508471d944626bc1b48a168e1f26cc509946314851c361fa89b08d2f1c34387847d0d2d1c3e81f848b1ee51c368189035090a3dc2385c1bb28d11bfe0e892848df7051c37d469f8d3e012413246fb9f321bc47ef460f8c1e031c01546f18fa226bc4ca8117141d1bbe4fb919914411bb650a8a07137a1bae20f951c8dd3473495746d98766099c81246c18b4652b2133c6d904ce1b02371c2731936500464446d984ce1b6236fc3b3205d1b6e11090c68db30e5c1c68a908d9b1f5c1fb86a92a6e331a360ca9d0726331235fd20119aa1aa4667469586f220d2341ca23144e4d2c504467f8b4228d233bc53b1445195e38d855720a119564e289bf1b422722329c53b138909ae4cd8a3b1426046c4cd8a43147609ac509460f8c1e00aa325c5870b0a28e231dc8dd01e518e636886cf100516f62de82da8c630c1417d8ca48c57347c06c8ca489af1aa426b46238c2e2a8c1bc8a9a8c43335c9cf8d2e8c3f4d2c55f461999723684661434d88620d3230bc3810716333230ac11b04d5184e8628d1e8c1f13ec8d0460d808a10e2302c7bd2a3914260b885088bfb14ec68b45f78cca442a2f7c547156d177e29d8547157d17662a3853b1565174e18b88d88b7f199426c459587b64db427d454f8b5610c486b81fd02ee0682131c3790d5e098a28dc6a90d562e82284c16700550f5e2b083d6866316ac21581fd02ee4db40e7936b09f6474c89a81e10ad60cc2269c37d1129052600d800f0291133655c8d58898701649d2844c896705341228374830f061c173444d9ab211342ca8d28891b14ec637444d80b2198c6948a3d082a1dcc2a7910b089a11ee94b82d30c061054331910b009a0aa40e782e108624b7c46c8dd10d3a05f432d80ae889b02cc5ab84b317a9111e0af87610019016602c8d5a878310b49c1412f861e0dfca1640599ab228f4064812f0782016428d84092736110e63c83011859016602c8c7705ee32ea02cc44700b2110c21590cb089a1764586444d85ee31e2223c4430812445402c43c19ab21dcc09780c907824e342038d4709a611ea1e0c773025e032451e8447089a0f045ea444d91ae111a1e0ccbd16ae09cc2e983c10ef1111e2848cbc8337168403e412f947a04bc0cd848d089a0c0c57e8b81088e31da246c12f033628f426184cd091a2d4c5e98d450c9e107c6758f0b0ef2433c3db857587ee43ac75c448d860a161c2ba953d091a53fc6cf8b468aeb2b645b78bc7011a16fc3fa44cd9a4e2cd468c8587011a1fd4869911d081a15d2261ca3d0986349c64f84cd176d130e17e8b0d19762e54223c58f0955066e0978a3d033634a41818b8118ee319c2c3953c833723742fe412f819228f4097844703361134181830515fa31dc5f18c67011a1fd43ff90d30f7a44141b48c4524f217ba226cd2718b22cd49e18d18833711341828d59055210c40e78b570336199c616945d1a8e02343fa90d3223a1e9c43b83d1044a1a942fb8daf24661b5c43e84c302f9066e18f840d09a6066a23dc587168e11ec89d90c4889b177c6934447889a111c61f82fd18b1111e30282fd060a2c3465d8bf30b1e32c486287f521a6111c3d34605993e2cd417d8c151a4e34642c390c50fea434c3d38221220a3342097ca3d025e0c0c694412f819217f463c80b188620aa4209812f006a12240d081690162435a01ac163024a00d22fec54f147917ee1fd81dc826f04dc0e045f799da1abc6a845f58f6a43122f9c63d027a197a2f7cd012786313a097c413025d150627791368a37161c21491130a821fd43b790d308f63b5c28d45e58b3244dc0f19229018a04940b484888bbf161c1708d1919a2177640890c48bb743148af94008bb330fca1c8c8280b301645ca8c3f0b4610041458cb71bee2c349e284518a8632a202cc5870bb2114402c45d996ae4ae42e9c58717aa33b43bb82728b971dbc8da45c988564c7a228c5a308a101662da93c10fe601645c044478442111a2dfd0d30f4e44141108ba28b7b0a147c245a988020a2a2cec5a30e6a09ca2caca3d060631e2248c4570921002637f918680070024001457d8012184a006c0090019154e00487288a7f002438e444b80121c82170c431039e199c20682a91d7a4b5c7938885019a05f490a887c819335645618d5b0aa6112c1708a3d060628f429f830518f210c42c381cf08260aa42a087f50ffe434c3de94870c96191c8858885185a342c06483ed0e860c5c0d0453f8a7e28f2170c2e11a5115e60d094108aeb1f5c6684565819e4a2a2a9cd5b05c228f42a98aa914a60bf45458ab52786023453c87f521a64474882840d152d154e6ad82e1147a14345ab854f1a8e02343fa876f223a4f742068cec83373384612840d0336088432b8eb48a9f14fc6944541a18a351a29fc2fd197914362868b5685c30b846ac4525a83e000228ec6c32099134e88e87f501190b861708ac288cf03ac0ce42e189a6356c22582e10ee6161c2a385b70fea434c3eb8ced254616dc3fa90d30b0e383c4c985510dae413c34891072a2631e2170ca3d0856073c5ab82e10a3a101c233451d9a8e4f0c8648c4485c3101428682a928260ce416682e1059514366a393c318f1134e6ad844b147a2b0c26985470ee6161c2db850d0fea4cfc676451b8fae) (ReplayFast.packedGroup 6 0x8ac72a83710c1e125c31c471d8e36001ca76855704311c364d689a323322672385c52900ed1bb694c86db07b6474a13bc277072a46aa13bd4b31d72116c3864219843e1c2c003821906261dcc10f95210e3653b413b950701e628b42d987f50ede1b640b983a10f0e40940e2810f026a0e54860860f012a267a36cd507095754842554277a9da1bb210cc773043e5484003831f056a1b64333871b0e0653b494b8f990d4a41242dd88170e561c74a8380f30b663f0c3fb835b0e5e0e5c37b90250bc20cfc802827704311c76003821f0db21c6ca768f990ee601de9eb951500ed12ae25585b28e174144377c54314611bb69eb9515145a01da36cc99120a11866a76871a80ef54844d98a35143a0fd42d0807689571ffc3de84aa899f103477344ab93660da450e421f800e10343b984ab29da199c35f821f05524b5c16680b304420c14a6888e50b6a1fd43b790ad0c31087e00384ab0ee61afca7680f30e363f3410f854329de133a10fc4c9063e0ad4828854b01f603f47d98f7d094e028481d8221043d1afe00392a50cce1644260840d039e16ac170858109323c7c1ed849f05a1087e10f900e8c332b7c302d53d169112ae003840d0c0a162425586190d7e0aa433392d7059a02cc11090ad0ede1fd4862830516d51b3620d8bae8d7f1864302858909560fd4003840d0d7e0bf45c99537060a2e2c5b08311073e088471e83450d4a043c86087710ede1f8c3fa8e970ac3158443046bf8c0a16243dd87b5218a1afa30cc00705c218141fa85890d9a43143ff87bd05fa1fd43b790ad0166001c20686672532186494b830505a20b3c1ed82ab04560cfca9b84d501e252ec5f646198b12431417e87f521a61862366c00705c21afe17e8cb48c0b1dcc121860516a21614a9e8ade8c0b001c3b982e10c091a0e1c18b2a8cb314ec56b82731615188656f82731625181617e8b128a3716145a244d18b2e0812240c53b16890f1629d89ae869b14ec41a4325a67614ec25a42438ee62d2204cc41b11ed001e3b980072a42026450489a914420fec2d085b50fe61fd4867876f21a60774a1e80b314464e7c5138415048626fc2fb86ee8487016c36640998ee6001ca9080990b46107c2da87ff0f7a5474a9085a30b6a1ffc3de94af01a6107c0f58a0b134a28342a1872507ea038c41a86ed13e60e54154874313a1026600389cb04861dcc003809900b60c943668773145a16dc3fa87ff0ede1ef4a1e93d70e390c96a9083250b4216d43fa87ff0ede1a0c3de93dd098211741a683c50a96121a1e2d3d7131d0d369de8a1c864b28cc51583c52209090e3b980070132282c4dd85430b6e1ffc3de836927ae281a04cd521134a26744d589ad07e20e342a185a1106a106c32c40078ee6026400385a30486105459d85890b6a1fcc3fa90cf0ede09cc19283fb03ba02cc2fb8ca4864b026466b42438b46090c2c485b504ab1fd4869862084872c5459c819b1661001e04c8007177902663b98099083e08f412185b71d4e1ffc3028b18848708f420f8543167a2c5c78590d12a3902663b980070132105456f858907ea090c2db87f50ffe1dbc3de81dd016617dc5d4944b083a2e6a121c5431789026604c8773000e090c2c482550b6e1fd43b790c10e3641442a58ba9022e1afa12ac58904aa43143fa90d3064a150c8828bc2864b150c5ce42558a862efa121cadd159a2b540cdd39f2276023204cc773069a1dcc04c819b047b1624255419b883e2d24a9e8ea70b0a150c59f409981321dcc0038665082a2b7c2c482550fea1dbc85680b322160bf45cd40998d8602643b980070e361b64a4c82550fea1dbc33386c320ce066c3918243215a430411e80b30e160b3c8179305064a134481d42438d86090ca5b8bcf09022e9a121c6c30486146c82642438e46438c41d87b50485066e56b8ad315ba2b54566853903351c8ea5b86a90a862f0238fc5870b122ce236cc6d90dcb161c2c48b5c8db3168ca9e85b519ca353438f8b488d7f2adca9e8a628aeb16242c28b32899f2f14a9e8d32847b16dc3ff87bd0fea1dbca4c86e9047a133c2d1953d0aea01f45a244cf8dd254f4672418981aa326a003c007098216ac0e7805b0d9a133c2a5816d090e06241c793bd0c5a494435f46cd898216ac0e785930b02105433285ab093e11ec24c82d107b63c7a35fc5912a62126c2c044cf8e361b621a6cd110b6e1fd43b782679a4a335ca1e8b3a800f001c13392970b2e105433285ab039e0d341ed93ce869b0b341688603268d099e00385570db24f5c34883b304ce4a5c3d186e4800f1b0c00380998d7e0262003c0070a5216dc3fa90d30ede1dcca4c823d255e36843558ce8847b33cc6ab943d16b9001e36180071a221afc38d90ba800f1dcc267816d031a52640f582b509ea199c1a6871b047a16dc85b8ffb0fea1ffc86987bd0d9a0d44003875f101e16ec6d082fd1971133e2ab93d7099d0d360b686670b5610c48ce84870e461ca4066834c8e53498c167448782da16ac2438188807f0aa401f4725aa3a0da44d247218a86287a11ec54304791bee2ab86fa8db34f5c1d98267205d1b36a8a86cd1b42547439044cf8d86051c1d982670db23f648158547099e2a543558abc8e432c841b48cca8d9b1b345a783691a0d1b3636692ae8e3f1fd43ff87bd0ae91c3e3878a3a8dd3)) (q (ReplayFast.packedGroup 6 0x4d5c0c041898b221184275418185b60f7c02e8007080e028423686670302062216dc2db01e601749b443df8cce0b6c0798007080e017405191ed059a0a4c9b442db80ba0b6a1eec6650e22483c86341898146101c0c488ee8543093c150802907d90c6e154866d048e05f418d860e85974f5c163405d800e01743339131019a0aa4214854f058f1a24a0c42b584a20b1a150c31904a20faa137d38b0a4d097608981c6846b0ce41654177a65e46c2063ca4714de4cec53540638cde23ac94b405d800e101c02e80f322da4ffc2d5842b0cce474c2ca82d080bb018c003840700ba02846f686670ee61c64348818125563c3c0bb91b1031210ec20c80c70a520bec5cd81939d4e32d20c4c0470756182c11a85c7224905de203817707560622063c2fb195a2e6c2a18cb50c6e035c7e7405d80c6001ca6480cf094e199c38c86910d1201740128d970d2e0bec656405d89ee101c21982b511ca05dc0c48bf9018e264c1d5859d02f21a5c02e823083132394a68817717f216d42ce87f516e6172c56441819c5e53141674177a9a223942da87f521a605dc9cf8bf70b3a2dca0bbcbeb0b3a2d8a0b3c5890aba2b22063cbf10b3a2da2031c007080e018c21d83db018e088433390c6818f059c0038063080e10ec1ec83db0856109c9bf8181010210dc34786910d123bac16882cd018e129c05982890326006c04a807302860624294830702ee52542c385891621062613794990bbe06220c9c0f30136183c9ce81b702261b0c411418182ce001c031840708760f6c215842726fe03cca64868f0d2202cc2538eeb05420334a6d869729de05dc294825d26c2064c00d81432905059e0038063080e10ec1ed816704421a3c8634167800e018c203843b07b610ac21380f3030210dc03791ad02ce183a0c0c00700c6101c21d83db0856109c07983df07ba53243478691094e12a477582a1019a031c24f807b0a12142c0c091630b7a131c275443784464c22183c5b70eaa0402163c6d106e105e62a38a6282ef16dc3f987f5219e1dbc310407582f201d2031c00704be101c21982b5075e0e8c1d48437058e14a431884c100b61c6434786910d1216dc3fc875302ee1dcc2c8945d01e6018c040828d0526026c16782cd00ae02cc24f83e702021604a4a850f060e00043cd8523101e406480b89152029018e29485b70fea1dbc3f990cf04be532405984a700ba1a5ca77862080bb144c8a8800100c63d847de805d0a45018e07e8f6d00c6148a310c6211b3e07741fd8cf28c630b1c00383af0aad05de20385ab09ee4db40fe817727fe186627d820e858f001c21b87730c321a3c34883a3075e101c16380f3110a073c2d5936d03fa05dc107806b87c201aa163c885080e0ea41d183af28ba0b1c149809b059e006c0378073094e478413742c789825324253953122ae041c363918b02860fb400d82c704ba0a7a0c9c4f70325186600384370d1e101ca2e861901e645b42d5936d0b2a083a30cc0070ee61a3ca2e83a9075e0ad427b85bd051a0a4c04d82cf00e6177c253903d1f8640148098801206516f60c985bb8b1207662c28b50832708c4a648a5f0166168c2ce85b50fe61fd4867876f0cb207740ec83bb07f607c40c98a808a47186c2918ef7060d148ea4a88cc831306242ce86e88313062454741958a4603540ca4523979603645cd40218042004c8b684d485b7516c003427185b616f47c48271210912b61548ed1013a011c984439b83a245d212ed15104ba148a192ca8f01aa036452e41898b6e1fcc86781890b46466c6408c8f0c2a32520c4c18917250a0654485391509065606b8cb483132e645c4861514b501dea1f832a800f0e6c19284c109920a0403b8007081a199c2c88e891d0e417c25681890552442c87786db059a129c24f903b0bd216ec2a5850b26020edc0508ff9208a40bc7be806904fe065423f89388b7754c41a19156895b1afc19244ab8a8e2ab21cdc07714510c963b98281095a01dc6928b3b064a34ba0c4c0f303123f32140c0070c3201dc5148281055201dc003840d1d7a199c17092d70db609dc8638885018e1c6c2cb92970ca21acc1a1821102fa196ca0c80af083234442db87f3219e0e6c2ab83130a1200ac0de825324720baa1cdd0250d222eac0498f0b18210a06003861900ee28a438d80070cca1c0c255818d00ee0c7c15a8d110b6e1fcc867863101e606247e386910b763f1440987a90db20d441d08fbf05020e6a36cc6e3177918c62d580770c62001a31cc0f30c1d12ae003861900ee28a403b8aa70aae199c03b8007095616ac318c6ed0c62306a255c0f303123f0a1adc4410fb6377a10fc75d01c6288210cc593111d062610c81891765086606b80d9171901de0038773043e01dc10c8e871d1243bc17095070dde12aa13bc40d21e9086603b821f000e10343b992a50e3653b4169822b0a9e541c2cb8651042228b425540778c7212b431c82190a521dcc10f9521000e103403b95070db216cc18887f30fea1ffc867876f0f7a1c34860810f04ee152c0b983a10d320dc41a29541037909de0798fcd06b609dc1cb839f205d01de10c85290ee6087c03b4639843214a43b9821f2a42001c206871b252e1ae438e83130e16541c36c80f30b660c440b983a10fe61fd4867876f0e1a42b486080b3021e06f41a291b92a82) (ReplayFast.packedGroup 6 0x199c94c89dc8f034ae43c8841d05ea1e044f585a106351e46a50841d146626642d0879105951e5e18d899a8f23383c325466185fa290c1fb9521083a1e4c230840d0b3e0be43308461000e167c20683f72a42265c37083310fea0ddc3c8479388665372330c28b2a3614cc3fa833121a60ddc1c18877046a19843529351135d1e4611a82cb13051e2663a8ed716a108de0cf8237158d1e1e5ae831b14b11e165ae808d16911b1e55786c68f072d7463f93d3148516c611a87f4897716c43ec84ba833f0fdc0cf4345844210341a28e3d021e1a941ee46cd8cce4afa1c0c59f08360fdc2c383810d991e0617e89888eff15142db425d8a9609723bbc3d102191dc6677909c899b06342664767801e050a1edc3db07c20e9c1b547658dae49442a5862d071d1d862c986b1221119ae2c9866a8eb74e94696424d874e093494a475588224fbc35986b90cc605f415a864509a119f638c867c8e9f02fc9f744c5862e04a426247499bde0a8a392c11703461bec3928766899b14dc26644db8836136a292c6d70a4a3432334c251245d111e08a8446899f19a42684025882e166c9be802485df0e8436d8221099e0bbc15582088e8f0e843a2437986f251b23a2c311261d1cfe2a681c08413049c09a802a801b00340914207840e08243d5473d948a056c527473b8806100452444d7897a135a115c22b00551ce61c893788e6f2a1c541940113151c5e20187d48c5318a4238409f813e130a335c4150e2e5034a144039882a19ac01c46298f2e18a22e9c2a9085a174a39acf9308b221fa314c62922ce0baa032c3fd00c91ca6081857c8df71bec72247258ab61cda391c6350ab654aa38ec6cb10551c462c394868d1706147ea463588461b2c38a424f8c6a1a2c127470d8e3251da385c4050fd51bee08b93f880d710bc20981cf055201aa376c59f10b91ba61cf93868dcf0c4436c46e3883a175a13ac27520f51b66869876f2561185e30b867328760c0c62946d5855e0c22366c535106919ce1f983f118951946188839f04420d149fb8e3c8adb124c95442118dfa43bc108856d0ca1198686983f710ee1c2441a86a50c8e0ddc339950315c501ae03580090cc2065c0be930280d70aa42178413039a442c1668885018601ac1f682e701d60b22363c55520a1020e0a980828d7f4f6c8fa93a08cdb0f646f145038b3e140a1c2c42510d506662c2883483230fd42c485a3083e06642d9883503224eda041c083070a069232ec84b0fe917462e885b68cb30fcc1f889e28c634b1c68a46218b42347a291c3a9285d092633d8248861310b48ea42dd86362e12127c30909b1080e002806a819b1bf40e68417085a0c441f682af2392166c128824f040a03b406682030cba0b720cfc3f318fd06661fa819f0a463ae43b681991041067e86083f50a46067c75c461d876e2eac817460fa8f61fd2306c5430b5d17de3ed8dc88bdf168463645b18b4216c22e5c5470a7629da2dec547149116568cc85ee8b03151c2a18a848abb2d248cc8ade8a4f046465c419183221b5210bc195042d09ee1c5827a8a47162448c43dd8b3e0f72273c3fb09cd143e295884e8a171c0c064421b8bce086a1abc42706ad131e20f86cc895310542fb4461800e130a21bc2a90e850fae216888c87bf0fd443843dd8b0a20a21dac41f10e50d964428f06864f00f41934211881a08421acc41d083e2e6a18dc58706350cf62a38397083e0cc62c383f710690c6e1fb82ca86170fd4165c54706b10b1e2c483f510690a862d08bca801b1d6c00642378a8e0e5ca914177a9f2039ea7d8ca4819b080c21c405d81fe3dba012c237009e013421c402180861832003c00700424d5c003802100ba0092035c2a9054101766f68241055210a41634025800e008421482a904820b2c00380210cce221412080cd08520aa416b805d086601ac073941305c20ea4783941923ca4fa446088c91c9e398c3428057004a187418540e7800e017401088dd0e3205da035c4070552199c166888504820334214915906ca1a1418d890f249e445c1da8f07067a039c7388d6b1cc637fc018880a8043017400380211bda01ac6fb9521140a272c10b86ef294d085e50289cb01c628d2010c00700d61d0402e82170042264c4c88a430b0e0cc2010c2170042001a11ad0d307d5008621580210b56073c20384f726da10ec8e993ff09f608d210bc00700d61d0402e82171336272c52183c78892284a198c99b139609aea958a1c842f0174003806b0e8216ac10b81779336290c50990c9136501ae003806b02ee19f402e800702ee01ac135840708da0f1c51d8a13136604bc50e426b80ba001c0bb8ded066105de0358007080e516405183db04d61b9c0bb866507ba0b420bbc05d000e01aca2c8427085605da135c00700ba09ac1e386fa84d70174135406b800e01ac02e8ded0e320cc6a83864b145a10da035c05d000e1c64230806b132605de32583df139501ae23084a9000e1c6402e8407039e16ac21584f727ae07f49b6843b27320cc44c381770d1622140358f0682ef05dc01244a9800e1c64203846107520884865899307b653d416694b90d164592230c05d000e1c6413544378b6628143f990cf146a46644e54269a02609a47ba43eba6be172a1efca1d13363e64a9542db8d9e51ba0c0ca13287a26ca02ec00700ba))) (q (q (ReplayFast.packedGroup 6 0x10ee0ad8634864b14ec65c419987e60662041cc8700c6020c2938325095e10ea192d3a50a4e2a344c58b9b0ada29cc0038edd0c7648dc37385650aa22a2419283430d523f422b6d3a5151a168c200828b151204fc2c085870b4616cc3f987f5219e434ca8986a50c9a1cda293cb9b0a4e12bc2a384a28a4f2e6c29387f10fe6433c2b68461042e39722b6c5270fe21fd486985a30ada0c441ce858718821004a89828b0d4a464465c456d8a4e151c2c3952b192d149e9d28cc2897f05442a38722895f001c4c987108947168c251446b842e1d72140cb8d0b4612ba041c0630502001c36380630e360a042308083000e53b42a8846a850316042938e0f050216dc3f987f50ffe433c3b787bd0aa60d649dc84bf0b4617e40f9455393ee30dc6518ed71609149e14085b70fe61ffc9dc90cf0f7a168c257841f03e617e425fc3f3060610d41cb898a895f3274651949b05150a063c084af0a8e0a02257c7810aae11ae07982171f850ea647e903c819313fc000408389ea1b9a031c06301060324643935d194907569e18cae8193020c1d48c87274a330c5478587274a11ac06481d50dda1fd425786671626540c1ce8710895f14d42cf84a3962628149e28c4083ab06bc0ea871088d710140ef80071626281462093c3196910ee4c58a4b14e64f0c54343a98106018c652433585860c1a179c5cf286d020e1798007066a020c0318cd70856101c261843b2556128c00086cb19990bce179808314250bce1d493a5066a0ea46f680590b3e0bcc0418b232782312a179c3350752020c2e483af05e62ffa1d4c08300c6335a19ac08300c60cd4509877308c22a6c3338cd716464e942c4884119e61fd43fc933908061dbc86987b119d207740ed90e30166043c352857719ca337422b8469293d0cd6041833506cb284c6258b23278633921a2cb21278a312219ac0831536284c031808319ae10240ef84c30a6a44dc2cc87dd018a48a419a85552416337219ac4af23e2488a179c2f305f6278a156c22929a9039e96985ec8107020c031935d01cd0aae2cf8533278a149a073ca2929f6039c23085892a361fd43f9840d039e347c31582ab19fa10bc18883a102d63b149c382ad1bc618bc697866509a10aae3f391490a661b2c68a84690b4a158ca4e4243989a14ec9e240e7a6ba4ae459d40d98d522baa041c08300c6039c9d280d881cf036459d87811a4a28a420893ef0cc60bec60d80e71df60cd41a28460846b161c2c28e0f1a45036606c8b3b14520bec60d86cd01cd036606c840514b22b1c70785df046a077c06442358b0e383c55f86a90ee6166453f8ec12a26043c9ca41d588560e74a5d93cc81b3075411a80070cce1dcc02c89b30a6a036417d8af1253202cc1218306846b1684202836503be0aac11a43658b4210ac02c82ab046a1664914810f06ca432c17b82f313bd0d9663f8c750d520f72155ce0f13660a9e17b8b00848702145a14235846a2c020eac243080a07545a481df8b3248a40ef81e6846b2d742d48b5083ab01642cf81d51a9a350c2d48c6c83ab383c5a441c98b42183205cd33b153d02d6869876f0806367c78987090166043c323874c8107018c04180b501724e9451440b9816a02e4088d3a5155902e605a82f70b1243143fa87e108224e949f7878118be1a946928da708c102d605a899b148628a42d0835b1476100c2c485470b661fcc3fa87e70ede434c6cf8f130e121c1c059810f0c8e1a942bb864d1462287421080b908c211a47a740b9880a100c37c81c913e20a9c393830d1bc61b641d48df4816b162417b90c50fea02d453f8aad158e199ca8183a905f629c205ac589218a1fd417b80b508c2199c29a80b90e36044469f80d9010a0c1c17d80b3253230ca088c42b08c214d433380070b12073c0ea95030b220d942aa82ab0e2e15bc78f40b9800e1b1a05ac589218a1fe43d887f521a61dbc2d081c9039e31fc47886f908060d6c6cf8f130e121c1c2a38c75016602e405a810f0222191c35286a70aee016c6318457293e11a423580c90aa616ac8bf84bf0ad9020e0318a351a3e2adc9d28d4d046a14d40414235956e28d42308c6d27a61dbc3fa877f1a65020e202859f10824f143fa87f718da1dac11a839d075234140418c2883ab37343fa876f03aa377c3d387891a4a0ea491e47a7880616246e687f521a61c1c352876f1e26043c3fb876b2a66349451d8c2b0c9a020c684479f8a6a14c4558452d870614b23cec543058d15162a285b28e231b5c0008c970d9632f2373c5470a662a2a330c5330a762d2a293cc790d96314a185c5a11691018e1858c870616018c5024221915e1c42031c30b044253dc23080632746199458985330b1237343fa876f215a0c14059929917f1018ea7b806308c253b458985331b9a1fd43b790c10a4e2a3a110c30b29ee11842cf82211626330c1fb828b1dba32e2110c533081a37343fa87ff0f7a0c141b48cc317f2325c11086e68a5b1b2c296430b86160bf4509430b85fa198418587930866001c22693a32a421994a8d87f50ede0be44d989df0f374a6c856430b8f2610740318007086611342cf952113360c2c4d947998866033e299844c80c7199406792372532018a3cbc3f316011e462a1853b1a711e0620886bb27dd198617e86610f024ae400380590b3e10743cb80cf05f2) (ReplayFast.packedGroup 6 0xe741888591080a073477f813f23220314953800506ae0acc2e68555245e0cec274807b0306129c08584ea80634e9411a85350b3e17e476e85270dda1fcc3fa87f70f4a1f9c3b790d30ed61cbc5ec8baf15be054c1c48d9f034a03fc210815307121b2c473855f034a141c37a83bd0062202c38442358a6a4e9408f86ed0fea1f845ec859f0c6a2f4414584d70802043c91b8b86811303e40ea8089046a018c53182dd05b22b1c3c082dd89ea2ae416e8585157d0b76a84899a85b30fdc2c386f90992072c20e859f0a6622c4a8d8331227e4edc35287f506ee0e5417a82d901be055c3b784770e4e15f41869191149238f45234235955a02260ea80f900c60c8c0448235070a06442c382f911ca0b7470782fd13610b761c285fd0d9a526211ac323011210742cf82dd1c1e149c37687f50ede0be411a866706362dcc3cd8adc85bb0c8c044841d0a6a167c08f86ed0fea1dbc3f082f9046a1dcc16e8bcf014e2b5a16ec40d21062b7456483810ca22b3a11ac32301120bd420e859f05b902260448385046a1c7a044c5351776161c37687f50ff21dbc86987b108a2199c1ad8bb51dba2b448718d9f1e261a94059810f17664a642bb8bb116ce115c044883e86b7167c1ad877315a1114629a8b7b0e2a383c2288ad08e2b10042cf828b17690c8e20893ef0d761c543a6877306460e140c881d886471c5420e83228e9b10449f786bb0e2a1d341c2858505ea31d23a6c41127de1aec38a841d064610449f786bb0e2a13d42a886630a6a43b41cb90248e2b2ef41c286a78b0a34922fec4251b7a433c3f983850a1e161c35394e282a3043c212859f09ea0e140a8855b0fca1c541bb86c925ea47dc8c241d583aa130a2cecc7f0e9a2c020eac59d01f217f40ea8063084a4ae49d287850b12085c36047858b4626cc91390cf0fe61e123a6c47318e91cde4d889af0b522682394cb510b522c022cec59d0bf91c462c48b488b3b075403180f9274a1674521858713221c422ced3a50b46489c86787f30b3a161c56387238efe34fa135c26b13351c46212846a8dc326dc4e295070b5116f64e485bd170918d6531951715bd18364578ade8bfb03e403180070bf32e1c17b89ca8b7b2b749e18bc88b2b100c2d1875d276e16cc3ed856c8aa7279c2d48a22814f0b1c1bb80a683ab11342a981d501f217f4230859525721b822cac5f90c1a1b6426085910c6a16f42ca45f99c1e17e2370c6d90dc21c4417a854318c11c4607194ae8dcf14ec4f646e18dc213042c8854b0b4644fc2d980e30fea0bd457c871718d51b862d19499227e16cc17a80e30fea31ac79f8c648b7b14a43bc82f50b7a064438b8a7c8db3161c2c482f515fd183636c860d05ea172a36cc5870b0a1a9e17a8c728c1b10942d1913f01c60bd453a831b18d517f62cb87810bfa439c2dd860d08c20bd431dc53b18e91836a84860c8c6b0bd489f862f81c631b2306c0070f2517f63c085f9800e177c2fc858505fa28ea2fcd5090f25154e0ea80f900c617e438d85fd0c1a152c21280f30aa61c842e780d52a7d154e2a98fd30b0e038c68e460d81f2383c255871f0aa517f669294e30a76154a2fcc4250f0234942c2853b043d173e2a18d128b631c7c21285a30eba16cc9db80e30fea2cc468e89310ede25842b645819a3a345c2d48c548aa7109410fd509043d075603181d517a9149e2c3858915b912be29d8b7e88a32dec20185872766111e2d987f50ede434c4578708864b10049d9828a86472b7c53187cd17a107565de80072961047e2c38585179d045624082190a8e2942070c323043217f206ec5870b0a3502001c3f50b12107c2d1853b10c2000c89f8835276e1fd407080dd07061dbc22381dc816f107c2c485a30a76218489f82c7276e1fd403083830ede02da07cc083190d029e20685b10dc1000e2c4841f0b461fcc3fa90cf0ede16e40f990c1215a047c08a8002810703e4257806301060c9407c8b9b075610140ea8df70a4e2bcc05385431871029e20181390b46161c2d987f30fea433c8698de30e0e0c4435280a708a1149e5cd81d50756101438185270aa614a4299854300b213044fc813900a647622a9c4010b46072c2c386f90b664f143fa876f21a6378c0ee8709061a0c4415d89f508461c9a293cdf71736168c2c389a30a4e2c1c2d945279bee10142c387f30fea433c86995130d4a4d445819401161107562d181d5187a278429d828b07763a9c61d41d58b46100414589fd2572075458542818a66016207cc06317360a0407c8543195903e619283f70b46107c07c90cf0b7207cc145858703961be4041818d0b660cc43fa837707061dbc86984770ada21dc3528b13081e04c49b38dc1191d0a06140854319310a060318083064a2e6c2d187030b0e16cc3f987f5219e1dbc8698281160a438c99d86a5193a154c20693510a4d0a066e081310e0648dc140456d80c21ca40ed452788c23b840038b03137208f4644432581060c9433e8cc289474aac38844518b4626e49e28c3f1dc230d2192c0830946330c22882190649128e0318b9b0946330a006c0370019128e04184a327461e042b644a3994a107c2d180830b661ffc3de93a30b02128c3328c9705de2c4c2938bf88b030da4589456d8b12161458540b787fe544405b844783b600dc22344518a661142293c395058d)) (q (ReplayFast.packedGroup 6 0x383c62f80911a4900be0fa80cd0fe21fd4869876f00ae161c62f802f167503360fa85a3063e00c406683970416103c70792b7021e169c404814d029e086c2c28d5727de34246a883410ea9086e2d18397083e16cc165913f0fee0fcc3b581a701fa27c2105c0cd072e07d420f81910b461e5c41a81d90f021e1a066c1f500ae0c7c018820b1c1e4adc35385a32a5616cc3fa87e11a5e043c20781cd0dfa4fbc0ac8cfd1a4a1a943598337068210b406693b10c660db43688d288417015c10585891675082e02b81f50b4616cc3fa876f04161e04697420b80ae317c59d84551a4907de5bd8325176907d602b8033177a2e1c0d4c3031395015e2a3899303ea161c02b81f703523bfc059820a81a305f4068420baa5609ac6828cff01ae021418341a98b0e54ac2d181839a1216a46294057841607dc0fa8033170e00cc4e58eff0166161c9d2831f006210a41508bc50b660c0404287f516ea0c1c869818329ca034ca89805704921a942ea81a8841707d40198b8708022f44150828a840b2f449f88b8683ef151c4c981f503ee168c2c385b30fea434c3b7952b165a22fc62941f78a8e07d42c38033054216cc3fa90d30ede00cc0fa858715be2e1c3068e6a83eb07d44c993a50a8e343c2118a431d4e35320fad3a500662f620d7c4231545061e2d08b7c830b2c9410d8c4c82b3170c2e284ce82a3061443d809282831b844e440f581ce4ca2068d33505d6094c31340c79bea138c1a540afa8661fd2050cf930e6a11642bf83e280ab01ec279403380aa13d401986c6812713d436b91eb000101be124840f00de0b9c176867909da1af40d4408984ea3e6a019c0330112264c049408980660224049c7810e3502260198591063e00c402a859f09ea10c40e7871925ee1b5c000808901d203ac0498aaf00b618a40508e691cda40f427f84fd1fe207dc0a888ff05c6124c13488e52551024e02a84f50aa9022602a831f00620b8421890d703f215bc27a8f171266383c2c8931301a253244cb89df0aaa137c11d4057880a092402b80f500de0b9c176867909da1af4114860680df0f84156862680af1014342933505d60f84158862529ce02ba019c31f0062015c074843100de0224122839f0dd207d40ac93c700650226037899300aa13d418f803100ae03ac0d78ab90aa21a442db86290142411c3fa903d1eea1dbc1418485030d01be02a84f5063e00c403780890d1e1a4434486290e36165c32286d727c20812044c06f063e00c402b80eb035e015427a8ab90aa20edc34885b70c5202848238f870fea40f47ba84850ede061a037c05509ea0c7c018805701d606bc55c855105c21c6497b8691018d015e049831f006250448ed8599081e015427a8ab90aa210c40e782d703f2082c0fa805700f601bc04486d705d6404c13482312392000430d822f0cf61a04268871a81270c7c01882e100aa13d421881f901261c6c20893ef0d721acc0be82ed05d6189c12482510281024e55c8551063e00c497b89930e324c4c7ba869101260a0c823408f84e24b4c047421b87fe16240ed41a5873e376a0a0c3b70281061e5348c0f183a420c5734159844e506c2274151880a1b741ab8932828324cca02808987c2061a02ac4c301120c7c01892f7063e00c40d28151011202840e785ab00b645fc2c884310936127c0fe80e9080a05648ee814100aa453a0a8c089063e00c42029337063e00c404492f702a107fe6cf951113dd05460448007080a077c0a893a50d22155c063c0a10126411c1418f74812716dc3fa90d30ede5264063809315e1069627b808880ab0cfc02a4183880a148a049c093023230aa049caf103b60ffc5f44089863e00c422680070112153c0c180930a52042c0a8cf990b9617649e194e081270c7c01880890b5610c486b854f27ae07fc0748093254a02e401680d3000e073c38d90510b6e1fcc3fa914921a6155c55b84c922fe16440a084630b42124c8a7903b09721a9411b873b0e0d024e3c085df0cc60c7c018878108224fbc35c86b302fa155c93e87030026412482581510c82192440b872b005a0c7c34890470436401419f8227012629948124183889a151c18f80310112060c2a793d7000e195c2c8814108c6453c35281a4846f08d424e905e846b17a432088150c9106960d284b521c621dc59d41a59a1e34bc20d823683070c7c01885ab0862435c07481ff0a9e151c20893ef063e00c435c86b302fa191407686090f02198c381801305ae155c824904b0c820544324880d103219d20a8c5e90bd640cc8c0900481171a442ab90472092412c2f0831d0c82022a085c4c127e9022621883d523b60684a0884d4806302244c980308173161c2c48a56806300c404481d509ea03e403181850306298c2128ac70b0e054405c84c90215054627a8e0f0aa22ae40a88ff0830713d436b81850e021c642a88ab91ff642f427f90af22a20874551415182b62a8a085c10b02b6228209fc2bd1dc1042e43a8aa1149e14cc2c38594817313d455c810b29324edc3fa873d02b6434c05c8aa08217143c2cf84f5157216cc2c38abc8063075404480f900c614d420284f500620e142c38589027e109c1ce815126ce060c35d8b5d1dba042a0c1c5850b12160c9148b50827f00c409f8e0f070a162425f8b2c827f0e142c284bf1a1100c64c980308217) (q (ReplayFast.packedGroup 6 0x8844e64055809a08f4182830315c101362198054802700bc00983ab009a04d410c8115035a19dc093802f00260eac1d0804d026a086408a81ad01ba108c9d1857501de03820d6c02f00260eac08a8a29005e004c1d581352746045409385a329be2cea08ac1270b4600bc026813504324e8c00983a107560ddc20f81510a52045437383f3086a0ed43dc814d0ede06fc08790c107890456093802f009a04d410c93a3047a07640098377005e0eac1d0804d026a4e8c0938151047a54f408a4151883e168c16381511342056617f899e82a3168c20f82c7005e0864753851b0b6620d43ff83f30f7a0c140764135805e4ae409a8529005e004c1d083ab06ee049c2d18151027206fc0a681590e4200bc09c81bf029a1c7c0b382f103332c949e18cf482cf31342ed8c5482b3531c1da4151824e168c09a802f00260e841d583772932054406e8423012603bc2c04151a932168c29494c729ae0ed43dc814d0ede06fc08790c10e6e54f42404135805e4ae409a408f8b4616cc3ff87bd011e116c5f34135809a00bc00983ab096e049c2d1802f00260e841d58377293216cc3fa87ff21a61ef4a6b80572921049e01780130756015602389b4809b00bc00983ab008e113402a8533005e4e8c1d5844d0b3e0e841bb8127009a04d40b394be826b04d4770877b0fd21412026c59f009a53cc4ea4127875626d207ac59f01ea26d409385750b661fcc8678ee119ee054450a412782b204d202ac02f00260eac1d08377008e0a04226859f00aa383c4da81270e3e16cc3f990cf1dc252fa093c59f298e107c1da8331058e056c59540f58b3e049c07a41678846056c21d855b276d056620f859f02b64edc1da858507e60c144f64135860a0bfc4f24127809a30044378c12809b167c48b841f276e20d40ad804c81eb2d9c5b68b5f16ca106c0cc40ef81ae1b0206ec53b19ed015e02b85a30b661fcc3fa90cf21a6023c2c0809301233a9ca0083bb19ee4cf467d408f8b46107c41a83052941015602c8533136a015402bd4e30c96114c06e40558b3e26d42d987f30fea433c8698ee100aa33dc67d80911899015620f833100ad01361f98bdc8027011c017804d038a071c093813501de01540c586fd082201ec009817101ea096c2e18625224609f202ac0ef005e01340e38135038a41447be902f011e06b4142805481df00bc02681c7008e06bc37e841100f600bc0e3813101de43840b394d102b216ca0d7c047005e01340e3813121c2062c0b39050835b10b40b9870b019d062ea09871a82cf534429d89df17d24f0457541598fe6433c0d740ef82ce5482073c53b16d9031e38c942e80f70c446be810d0411004e0c5801300f6039a05cc473142d013629480472826031c077927d005e074c0d6814d008e14a4a0980c701de4e8c0ac854b02e2013405c41f58b460a82026c02f008e504c07793a3009a503c342863f0c4a17b4175949325a5013613e932903ea096c2e18233009a524ca649521143e270426393b683a7011c2949413018e03bc93e802f037a04d409c80470a52504c06380ef2746056405c841103a61a1496985ed0c4a23e4a73863e83a709f4994834322460ccc927912d0b8e15a42b3826e81df00bc38d8f7d205e2eac07781bd029a074c1368285203e015602a905883a723949db8423181903be2d1802f021e04e409a8131293216cc3fa87ff0ede434c3de80ef050a09e482c92d3201d03be2d1949101da43041818736818f504c9528047005e0c446be80c70822043410482c1254e4fcc359817d085a00a4319825101dd04360e986d4818f00bc3a28311085a14a4023871b1efa40bc10581390a96031c0de950b272e40ec0a6904508fe53bc2d987f3219e04341368285203e4164128940f0c7d082e38d8f7d005e1d14294804729321c6c81789b504fe168c2d987f521a62bc4619933b185506be5ba8c0d13be5004614401384fa4ca403d818b04b6004c96c40c789c2031a086cb690b72303a049c553144d01fe571838315c9011e0498431005e011c9d1840f03ca4f3c226871b11064f3c2a64047886200bc0d7831102d601fc1d08d7d23f209449e790df27a215bc0748209037a04342448047245e0d2a0fac27d265237d49278696835f024c218802f279e0566045844c82a3090c59240ed97be2f741b48ae0819b14ec62b40b98f2216dc3fa876f17d2277c9e98af0812710c4889802e81171b5c00086cb165a0aac50e402f805e0c7c018808b254a024c8778e8704221c6a049c02f08c200cc049408b805e1184019831f006214440494033805e103418f8031055200cc3338461000e1b6c13b910b218e221404580b90e363a1c18481510c3902e675e82a90852504c288921506720cfc19786d70bc615ec351817c81170aa433390c7081a4fbca768211067e0d0c2a8868a805f528c066808b0f0200bc076831f0992383c05c8ac7155a221c52c841f0b2903b6066808b0f0200bc07681590b0e2b1a0acc39d062210142d185b30fea434c5638a7f2a26378c352919114b103b60d7899b1d4e2ada066c02f0199022e017808b0066298c2d18ac714fe16a455f408b88224fbc18f80310d6605640be864501da1824331927d0e060b5c04540cd8066298a02bca1b18a20c04605402f8a8e07d42d180cd067a07d406687f10fea434c2c38057005e) (ReplayFast.packedGroup 6 0x296188869907d5027604a81c280af13bc0f440558b4631d463f819f0515009e01793a3003f011c02a8b8700aa007c013809c806f14cc246402780aa007c29982d7005e0634013823d01a1009e02a801f00ae00ba00fc05516020154013841101b20fd42d185890b661ffc3de8eb906ee1fd43b790c1215a00dc89f80a50fe6433c2dc8103021e0534030802f031a051406e84f5003e314a06ec15f0ebe23c422540d980aa023e0d68c5e80ab023c06c808f004e037402380550606194a014c02f08220e8437e807b06921acc18893f3254e35f42168173056a00a431940dd808e0a849e289ca80ab00bc02a8bbc81b3011c56f40b7808e00bc9c68bbc811f023c05b80cd860626ca05bc027005e015459d408f811e02dc11e8a3a816f023c013853b047a107c1ff85890b461044017818d0b6644fc41a93b70fea0bfc0698377029a1dbca7e810f0706033405b84f5143a007e188842d0692007c334836a819b23440d28926811f009c01780551a2200bc02a85a3278a28a200cc42d0031009e0238027011e2dfc0238b85030e011c2398aca811f009c08a407f88061dbc86992ed03b5015e9c680cc804f009c3c8804700ae01fc5e88f3f0fea0a843c6407f805e4e3402b8027008e07da02bc027008e2f62013c791293200bc0138057271a10042d1807f05162cca03fc5a30b661fd486984010e12544c37c87f3219e072c20f913f066216e417f82b901a6053406c87ab034a0d4c09340578b4616cc3ff87bd0fe6433c017938d16720fcc89f85b905fe034c0a68aef034a54dc59540278f22009ca4c83ff0b46111a013d4990f22009c2d185b307fe1fcc867913f0b720bfc069814d06be343c0d28c32804f00bc9c68d2e8033091426540138b4616cc3fa81cb0df2100c14584770b29000e017801300321bf42088027000608642c984c321ce022a001c07f005e00649d18a2d0032000c01780558822015a001c07f2a4200bc00980190dfa1044013804705ae0634047805509ea037400181591351000e27a85a30b661ffc3de82d7005e063400183691451000e50a8a1710a2000a06ec9e7134203464f6884700050156a9085a30b661fcc8678a3d00aa3b8450a82ff13a5023e03f8047139501fe0178019274600bc00c841100ae00bc03f808f0026006437e8411004e14ec06e842301a215d40778d1681a301fc047830301a1037606e823d164d0346066823d013b14ec57d408f80fe011c257830101cd01fe0178019274600bc03f83ab00321044063407f813a168c06893c5005e023c00980190dfa1044013807f02a252fc2118ea71661034604e8b010b4608f4a6f409d805e0064208804700ae2e1c1818bbc811f00bc00980190dfa10440138047011e168c04e93c500ae113407a807f80fe0e541c394be813b023c017801300321bf42088027008e015402bc3ab018d015622680f500aa37342878afa80ab168c3f987ff219e1ef477080ed072a52fa013c311074205c200cc013005e015c09c80270032015407080590e420eac29491a70d6a1af4294810b013a48e406840e18a66006202ac0571c1e015205ac5330985015602b8019004e015405a81ad005e04e42948281251e1c7c2d18199084603bc9e08b30816b01540178057027200642948027008e02d41d591a70d4a149c2de951323b220ec2fa8ad4816b2b449e18bb280ab00bc02b81390032009c02a81ad016902e62c3858915fd02d6294802f0e3e14cc02c928f02cd015602b8027008e00bc2938b7b15962e141d580550fea43145be4057835a00640138d108033009c0238019016a06b47078056816b00640138047017203840d695210b4616cc3fa90d309920c7c017818d1352289c42990e30b2a1a9421180b507422852070c02f2a4227244ce89bf075601543fa95070b6502e600c9521004e011c0178057080a0eac07085a30b661fd43ff8a430b461cdca90876f03fe434c0e586f90806378c735830d062204d415d87b3084602e209ad33b13d9038602380190281015e04985a3137d006602b8e0f00ae009c0098047035a0062040c047170d015686980550d4a02d200cc02f0272020438f80e10b4604d42d987f50ff2434c3d8818908024f14a89870915ca1a943238019165e15dc31b84908313168c2d987f521a6132418f802f031a237c57b859521c6108c35294bf074202d2070cb7b15a24ecc9e24057804e004c017808f01c206240d6818b19f630641c38056835b4e34017418b811e168c2c385b30fea434c3f990cf005e004c0708189004e02460488580831304c4207831107424dc2070c027011e168c0708135085200bc1d58405031610fa0b8c07b26e104d659c93c518b9038604785a3293216cc3fa90d3004e004c0708135278a1ca209ac135005e0eac20285a3293216cc3fa81711bc64dc457081b721e505c61f083512932108c3ae80d308524be209ac02f075610142d194990b661fd48698115278a544c3528127062219341a3800500f5049e3548b26822b168c2ce40e181c24f14a8986a91665038662b933b15ed023e023802f271a26d202ad0e32a262b2a013c027009b4ae401740278866004c017804d0a5201543cc8a2d0272130408585910312137c04e817100e601c40e0860b0e36277c9228026809b0154a90804d0b46023c2d987f50ede434c1ca89dd133e))))) (q (q (q (ReplayFast.packedGroup 6 0x28ea01bcb51004f009c0298003006e1dbc3fa850f0b0a130c6f686128107335c6f68cec80a7009c2c28003006e1dbc3fa8053218a0c0c63640538cfe28b43c64037a87a284c6eb8c4a804f009c001830b167637b4330803701162d5a013c02700a610745894081874e4e9a013c00300c2009c59d406f874a11e2013c2e50a061984a0e802680c30334580405380c60fc41858585008f0e341a640378a2e009a014c003164500662998018804f2c8c00fc07d16b900661bf871c801b0eac8ee4003806e0064013831f0006018c00f800d0a4e0754041951b0fea1dbc17a802917762b4476b89be80530c7c0018063001a2b7c18f802f0756101400181d500c6007c00685272a361fd4889866d17b1009e006806e803f0c7c00180630102003618f800303aa14cc00640199b8200ba006c02f006e37040068027003e0c7c00180830db21c7a006c037005e370418f800303aa167c2d987f50ede020c21293b702ae1fcc3ae80df01b6038c013801f006e1324017818d0052109418f802f031a2be44b0801903b60774474800c80530bd42d84027863e000c0ea8533063e00bc01b8df7003e000c0ea84f5004e161c2c493110051009e18f800303aa167c2d987f521a6020c212875d01c654240178405006e37dc00f84c9031a009c9a886a5008e544c519404793de26844238594804f10949db815b2a12286c04888510b29007e18f800303aa009c299801e804f0c7c01780371b82014c11680030106075427a8589004e0bd409f8af4803f0c7c01780371b82014c11680030106109426481d50b3e13d40c6875d0b664edc06d87f30fea056c867876f008e0bd459281852a2202f400f4047805e00dc6e0822d008e2bd2029c701006f0c7c0018063005e07542cf8037013a014c95c8ad7159616a456e405380c2027418f800303aa13d404180930502014a049d4e305fa192a029c31f005e000c04181d500c2014c1d08311013a00dc2cf95090e6e024c72482f50d4a22c44f74061863e000c0ea8533063e00bc04e80a50006020c212803703aa167c27a85b3276e1fd40a6815b0fc20184087813126222cac26b8b26814b0b54a4c405380a6161409f8a1705fa33da029c425276e5424029815b05ea285204ec003006e00bc9d181d9063e075404184f50cc2167c03185b30fe6433c2ae4091884a4edca84815b134d00de18f800303aa13d40318037179a37343fa90d3012208145ec4091863e000c03180370103020c03782f5177a19f4017406f863e000c0318b86806f0c7c00181d50a660c7c01780370b12000c0ea8dcd0fea1dbca7e810f09ea020c21293b7029a018417a821e80c30eac39f4037863e000c0ea84f5006e020c21285890c5e1d72023c31f0006075404184250b12011a009c5330025014e21284f5006e011ea8493b702b62792001c0610006011c0d4805280c3000c05b405380060202014cb2b027e2d52013cb25027e2cd200fc1f303e2018408181230eae14fc48f815b1269006686786f9039607cc103856c8007009c261934900a6107c00c8027098600bc00f8139000601541d680290b461fcc3fa90cf21a63b840f980d30dae0c5403783d91c921a9443b8c510606286a029c019004e130c017801f0272000c02a8df70052014c048855b0b0e33ec05a843a8123546c26140538032009c261802f003e04e400180551bee1fcc8678ee119f9009e00f8019005e02440014019800600a400f802700a6433c00c8059013a02e41819520813b1fcca8d4019804e00a400f800300a6433c3db94d7005e006404e85870b121a0a04ec003003e00a40138053219e1fcc2d185b3013a0c0c377409d8b460272029c02f083e10cc1d685a3027216e405281f3029a034c0e081bd0492152c04a915500b21c6c36b80c92089009e01486e5004e168c2da4027804e000c01485a3005e1fcc3fa90cf0ede434c02980591dc202940678533297d033e01480cf01b102961d680a481b300bc014801f080a1e0ca8986a526a22cb49e98a1c80a71fd43b780270052014c067c5870f05014e00f84c1005e152c3fa90d30ede00a409c878300a6544a013c0290172168c013809d8b66150c6314027800600bc1d680290b461fcc867809d00b2009c052c311085a0914a248d7d06d6523c015814d055e51140f7409d8052000c18f802f003e063400c8c7f0992314c3fa876f0fe6433c2d1842303e207cc4788b0100c205542be4091875a152c04e4055881e0eb40488005254d00a63c0801e804f3b84629401f808e00a4013811f00aa00bc00f8131081e000c1d680a5175e106c06e80cf01b22f3453384c281bb011c00f802900aa009c00180e1081e00bc09883ad014a106c06e80ce81c300bc1d685290139037606c811f0b660c0ca8340d988661fd486983030ca9033e5c28b7f16f2440a048c3ad081e0c44a24810d1afa04ec01540558052011c0178027271a07dc5dd4029804e000c97b8029019e1c6c2a69050805300a402a87910b0a28ec20f808f9d4e350a02ac7910006015401485a30b660c0c017801907e60d7c50e40298b46000c97b8029012600bc00c801f05aa4bdc3c885a30b661fcc3fa90cf21a60242014c00300524bdc67e92f71a22108c97b8d1f1d4e28a202ac02700aa023a068c9f12a7a31b204ec3130262103c8ed859903d2031427785090139) (ReplayFast.packedGroup 6 0x330a062c3fb0b12031206dd10113fd029e5d480a70b3e00a206cc3ab2479029e5de8bd917520d6405340d38cca19aa03dc3a100f501fe2c7807e81930fc41bc405582620152063c41f01b102e620580c6811310240ef405f83a2174a01fc1cf007d00de07c8c84806706340194031863e00c2014c31f03a9007e01b8c630052007c2c8803700be036c02c84c10a9616242f785430b661fd438b8c7e80bf017c0148037274a162400180c9189501f69e18d4c806f000c03e803714624f0c9e98775107a036c044910519b1022651793c31a6100de01b807d000602242d193c10b12284c2a1872d2209022601b85a300fa4f0406d8a4280fb01f42c380370b46017c00f8df7000616d43fa90d30fae2c8a03ec05f003e37dc03e8b5d2902017a03ec05f003e37dc06d89b106022bba014c05f003e37dc5a1805f01b600a403e801f003a37dc5a4407d80be007c6fb8b5c8053017c00f8df7005100de0138bc501b6009c0018ba917b200745e5401f803e31d405c801f00fa00dc2d180d318fd00de00f863b0172017c20580030e324cc499680a308da507400f803716024e8438981b9036a06ac9ea87a30112095c85e821d17b9034e1fe828a8173007c05c40af87f602ba05bc391296901f605b801f8006017c00f80d301b6037467485a30d8601f41d783551aae060c1bf825880fb102400193851aae01f446240dd803e009c5e840d3803e017c00180d3274a03749e18d412872337a06ed49916362d3c2ee8b4481a7007c51d407d99d20854615401f8b0a017c013801f0812034c03e80db0a762f142d1950910c21fd486993f119564e6c1808c2080fb034c02f801f08121614001853901b61b0c03e85a32a1216bc3fa87a121a64fc467983f90d5a21641aa8213270a4e049cd8c9480fb000c06d805f003e009c06e807d021e4a7a03ec53900fa2f6206ec585174e100499e883b0f6a07245cf407d87ae01f2069ca310a76009c00180db01c2034c2d1807d1485034e2c28a11239a544c41d87b50392283200fc53b004e000c06d80dd003e4e4c06985a3278a0a2c5a0401f81ba036c2c285d101ce168c00f80030b520d12073c02700062b74566801d15a903864dd89c9003a270a057c585024202ba06ec02700061614a8385b30fea1dbc0c040d381a62e72057c5a3015e16ca06dd3a500bd034e5698bc328c62f02067c3f9042a036a023c41f008d03162cf85331235017e06e8c5f004e03749d9800300be09542da85b70b0e173a02fc0dd018a017c68a40c58006009c06780dd145203849d987f3219e489c65280c501a604cc73a84a70871034e06e8d1f01ba34942c28003019e009c51480e127661fcc8679227194a031466b83f90fea1e8420b93ef0d4a03bca0083c319fa039c39c8c1a818b1d2c226813f19fa034c09980d1087213bc062830102de306c1d3813d2791034e226813f19fa105c9f793d5245e347c06980810602306a073c42d074e091416d8483249103860138bbd01bb0374070805f18c5038607080dd13e1038606e80270fe61ffc3de8b87219e107c93780dd0006547462140dd8606037400180e101c71bbc2db40e18ffe1ef420f951d1425037e2e0850e81bb009c0d440db86f651b206cc4251949034e2d1814d02e60afc22640d182ca1312023c5a3008d033e0678b3b1452347c9e18c5e819f009c0308589019e03445c340cf80c2033c00180d3047a107c2d183f50b121bbc48d40d3847a284a067c061004e033c9e18bca819f009c4e540cd81f232b41c6879c817b1624a8d40b7804e2e1a05ad25922ad024e2a584c10b5605b428f921b0c5a073c37e917f092e02fca98848709424f8c1e793ec804f009c05b8df7016a024c05b8ded0a1902de049844d27ae009c049844d0b5605b490d854b0982147c2c881cf0eca0d9ca98849b0a3102d60138093147a152c2608ded1452000c509838d016a121c9de40b58cfe37b426e89b31452287420d86ef058d024e01380931bee0f2401a8063016a167c42f8c7e816b0294181859f10be34ba049c0b70b1202d404993a5017a03262cf884318fd02f605a80b98006312a049c0b70b12167c04985b50ffe1ef405a8003189613d462f8369060a0bf4a8e8c5317d2310420c816b1b5e091404083db0d421b4c33d82e8816f2c0405ac0b5274a024c2cf80031062167c591885f16b902d6049859f27820c0c59d409393e254840018093274a167c50988431485024e00180272a4226cc5098093014b0d8c52140939452024ca8d8a1d05ea1fd40b590df140a1dbc26284890ae2544423180b31ca9024e2c4951b0ffe1ef422e8a28803300645ae4083891204a40e040278126020c0138cb905ee31d2049c0831475009e013803583c600d40b1857902d100d6218848903fa049401a856f0eed020e2c280270006166404980a509ea37b49e793d7010634443108c5f079e33f435683f921860c3c1bf85af021e183a052c093004e16642c280030986140ca6c80b500c602e405280b7245102e600180b500c616149d080b7821e46dc3f0878a8127024c21994f929b9024e013843300060efc361871b012602743579066816b17941df8cd7014b01f4697409d98fe0c0c52140938006284c048c3031895014e941878a806f50f43b787f50a7615842374027806e009c029808b98ea4f0c6a14053804e)) (q (ReplayFast.packedGroup 6 0x4fc50e4027803a19fc4cd80530061007600e816913350076009899b147628a400f858507e202c402389ca802701f403b8027003a004c0318b132192330a03bc07700260224261801d00c6037403ed3a500ef01dc013801d0026018c5898601196901de00e807708c205dc5024077804e00740098063194a28141f8838b1b6e1fd43ff87a10f7a175c1e181770aca0ca491b4027804e00c400e8a8e8063118400f4027803a13d40138a8f003a007c20384a2804f009c009801d00c62a3c652801f01ba0074589801300c6162465a90c50fea1dbc2fd80b30cce1e841f8859f252e0334352838d078601da013c01d004e05a45474027803a004c0318cb90b0a037c28784bd0a56039c661401d8026018c00e8031004e01f41b18461054e4f743b787f50efe0234699407d8026018c018807d004e02bc009806306c600c2013c01300c600c400e80270b0e19fc4d993dd0ede1fd42a28a30804f004c0318031004e01f60448363098500c600e801300c600c404780b7274a2d74490846100f902de3b993a5018901f603e8c7e811f00c4057808f00620074009806312420bf459d408f8062023c057c46102ed023e018801d0026018c04786e30f761ed46db408f8026018c1c993490fee1dac0bb9237021e18c2026c11b07b900c60138029a74a290a013c01d0026018c51486e30f761ed4071401d8052009c009801d00c500a60098063004e056400f4027804e00a40188aad083a2ab452c85890026018ca8e8ab70f7616843da94a30b6500c601380f50053004c031831f003e11840148433083a0bf40474029803e004c018804d11ae00a405782fb186502be3a0801e809b007c230859f0026018c59d8d2f1452162420a866f252e1a9405785330fe61fd43fb8d1f0c5645243f3876f0e5e17ec0598d15025211a405b85a50ce2306c2b1865b0a0202fc16886c9049a048a018c01f08c2167c009806300624e945ae8d570a560512018c01f08c234bc10681268053007c51487411485009e01381690ee629fc17b899a804f004c031802702ce2afc06f8ac301122ab417a877314fd009e0138169158e266c17e8110804f004c013816705fa266a013c063063e1dcc0138ac7155a51e435f916d2445004e0148013173500a60098029009a00c456f80a794c62ea49ee876f0fea1dfc5e2404d809a00a40098adf0026007c23085870e0614cc1b1951b014e2ea406c87f480ff167c145404d8026272c5ec93a505fa2ef2014c02900261dcc17b8b868053272c009c5a30052004c05e804d00fe118458993c1188101fe07c8b1312422a3a026c04d00fe00a400980bd04e6433c3f987790ede1644063846100b21e0c2608587011a54245a485290e2d031e06385870f3e5422063c42501c102f6009803100fe031a009c07f003e118405e8013003e1184014807f04e6433c3f9842511c603865ae858901de3532009c01f08c201fc009815501f1004e014807f084a007c230818d148626cc1b180128053013403f802902d203e45478449198502f606e80f8805301fc05e802908c2038413990cf0fe61de4869801f084a01fc08687f111c23532086cac7273e2a6a070c01f018f290c1e3899a817b1dcc00f800300fe02f413990cf0fe6007c00180c715361fc467940c7803e03b41c28587018b0bdc63f40bd80fe0294086407f80fe02f49d28a05162608f465240bd80fe02f49d2801f084a528ca6e95091d4e1c4205ec07f009a11843a094ed084a023c13990cf0fe60bf4057c0bd1675023e4d98a29018a284a03fc04d00fe05a45028a8f274a151c06381928083010411a407f80fe4e943b9817680ff109402685a302d200c44cd8a13274a0e4c3b98a290ce6085ca54404d809a023c03f80e1162501fe057804d011e526413995090ef201fca4c950904e61de43b78b5127a631d400394d880ff434c295853d0052118400f8ac700fe4d2c52640af809a023c3878a051366290c18f803300521094009408f809a023c05780f9198632e406f861508c2007c54740af884a09cc86787f302ce02bc6ab808d1a8502be2d18585088203bc55b408f809a28ec52181670062266c30a8a12809b013404793a502ee16ec9d280c708c2001ca6c950901f22c4c0628ca4811f4e940269521140a26cc0578a290322266a026c04d274a198c26c86a5011e007c06385df02ae1614235415799720bf4692404da74a013433184d90d4a023c06385a3003e266c51d8a290b0a1964165408f818e11840039237021e0f7451d94d9011d02be212801f0cca10542308a3b136614ac05793b71426056c50e82ef13be0be4514871908d9014e6fb859b245228ec0878052821b055c4c6407b881a0e84086807b06224a9c6be822a815f14ac0574169a2c2007a0b3c773003d05967ec8fdf20da0eca0b1c58507e2110441a87f507861e84a4440538b0a014c430415986c61182009c5870025055e4dd8a110b0e0e120aac363140505461b189c8829b00bc4c641458bee50f20a0c4ef03cd04eea00926f19f904e69eb8058824f2cec0938d24826b4ed4a1e8c7482670d8450e41298a6212ea093c52b1179049625e853308dd048e3658cfc823f45cc24a807903f10456490810b967612c456f40f5a74a2b1a00ecab7003a2ac2076c363158d039e3fa93a10fc22122070c0f91972518c66140dd86c6) (ReplayFast.packedGroup 6 0x660018d2c8027000c68d40078b3644240358107007d000e00c800700260b840014007803200bc018801300061034003801d223a1fd40148dcc803b001c2c38019005e004c9c6801d13662b7c3028b3a800f0064001802f00264e34018859f000e00cc2c48041003e53b436b84a929b2000405985b30472048a020c033003200bc009938d14862f6411e8d2e806700640178031000600740098b5d15be007c09f8b2c803f1bf402f807a8033007c00c801d06c9007e01980470026507400f8019153601046794047803e007400c801314262c8c66b823d175233949e18c4b000e11ec38d86c6803f011c009801f283a00cc00c8cf300520132023c0330b12004c00f80310032284c66b83f519ca43143fa87f90ede434c3d890ad218202cc08784a90cce33cc87186a5008e33a42bb8cdd08ae14c423480ff091d011e03f80308083118429a804c8067007459180198066528c00c4033803200a62998030804b15447ef4019804a00a400c80470066006600c8589006237343fa876f0bf602cc00f8013048200640188dcd0ffe1ef41b18d2f08ba343a00cc031003a00645964029804a00a40238040809b004c230840708be3732023c04d008e1184864899b287229fa026c5ff158d01060148025006700745ae801d14b20c2c2224029805200ca01cc137010500ce012803300720104023846100b201349eb823d014d011e49080ec8083266c5148053124204e201cc0250072007c00380130e3600c41b18d2f071a0c146198d3f0c5235341d38469212900e60528030806700745ae8b3b02b20182012d3a5004a00e4019858900820134023830314fe026462940478b12266c04c8a1c8073009401c93a500820134023844d27ae014c11e806280a7266c0c889ca808f167c490899b278a29fa020c01308c224844cd8aad047a11ec5314039804a00ce009801f0b1200c46e687f50ede17ec05984a8804b00949d2801d006629644d98b3b00ae0074009846108f6042a019c01d003e16dc3ff80330f7a2cb422e8741167500ce019801f003a26cc00e8013060a2bc401c946b0ec205f2019c013003e00744858b3a804b00940298033006204941b18d5680670094029801d0e1e00cc2308047008216843ba883d00ee353430a808a80ef187c5634053803a2d445ae861501be00c452c404788c200c400e85890b661fd43b793dd2a3250f437893c514ed009600e85bb008e0fc4029802500621184311807700821dbc3dc845d013e2a8a03bc01d165a106c1858834804b0fc400e85bb0b3e009420d869480a7011c219801d0b76014c230844d27ae0184020876f0fea16cc2d1950700c70c0c5c3405786062c02029c04708660074029814700662d4452c811b022a0e2c0b24033924200ca029c01d0b76167c2d987f50ede011c009801f082a0aa43378053219a17ea029c01f003a16ec2cf85b30ffe1ef4009847b0dd62b7a026c01d167628a462f86212789011e00e85bb008e1dbc3fa85b3274a1882023c01d274a099a020c461006200742dd93dd026a266a019c125157d00a6009890b003d009600e8b2d024a342200ec01d0026237401280331426312c014830319ad00a60128029003a004c0198ce50b42237462593a5011233cc261808d080214d43fb828b0ed601dc6744029804a00740198ba90052004c00e80250066010446e80908083009400e803319ae151c00e8033002623740128c4b274a33cc20085870b4600a42d987f521a61c246728cdd01ae018a014c025003a00cc5094025803a00942c3865d0efe431469940258026009446e809d0051009600e803300262374012841727de198c3818053003a063420b93ef0d4a023c01485df008e16dc00e8041082e4fbc352801311ba00a41f8838b0b321fd43ff87a10f7a10d405783c3277a5224075810f00ad011e1c58bd103ea046c0b14041882e00749f786a50066004c46e80250cc61c0c01484c30a6a011c48286b102fa0102023c04d008e0c0c63a40afa566027e01986171439023e00e802907160fc475c87bb0f6a54ba03ec4170e9d01de2048599245217243ee812d021e0ddc98b848880af01d402b4063810a0cd2029c9050d6205f42a38041a7421394264824b200a4124020904a808f013451d4029803a0634014804706c6142c044801d0b0e06340fa844902f2206a023c0290336347a014c02900a64e940318d0f008e2f64044809e80c7004c46e93a518fe0c041e58c3280a700746978393031a12ac20b93ef0d4a004c46e8c5f07f200cc012874b0b6e1fd43fb87a10e5e093c0298cfd07660c3c067832d1836043c14e82a30872091c9a14053803a063469784ab0726105c9f786a50b6e1fdc39786f30d92004c46e8c5f0052004c21685b70fee1dac3fa87a107f200749d0810f06020cb40d18c1b061a12ca023c01d1122433c3f98722805300a4514401d82ce00740178ac7021a20ec3da808d156d00760b3801d0026002c53f93a506062ab2002c1cd02620e8495380050611009e154842d001205f4154842d0012449c1288203032e0b3200ec99b004e004c00e8047271a284a023c013003e02c41548413006207345098a431452011c09888b107ca001483f401d8026007c0588031004e054400e890b0265009e013814d082e1bf40e68013003e00c415480b1008f004c50989cb0612))) (q (q (ReplayFast.packedGroup 6 0x14e06f815906c204fa018c033003e018400380310d56018a018c031003e001c381871b01220184029871b0316027483385ab02da521490d40918336007c03086de8063014c00f842b013e024403581252192023401885ab259a0dfc04980b78a9200d2049c11707f6068c3b4876f0f42075c27380bb0d4a4a5c041403186fe130c0188153021102466f6818a80a7027c03d8053003e01840318185117607cc3bc90d3220a001a029c01f01ae0072014c58d11ed001e003802902490106020812707ea037a020c3f107f60382014c029011a007c0208047860a022a014c08d003e0034014847b01060c0c020402981224e94030818b01260584097400d803e02349d280990cc6011c05b80530d4a524c0308019017a0b4c1098029017e003409d4029805204e205fc0c921fa117205ed1fd2756226c041405380c24e949f783ef0032060c3db90cf00a502de9d28597016e442402b40b784924e940cd80bd0d221a2401a82eb0c8a459c05f80b6817b09249d2819b0cc6052c1e783d305da19e428a868705ce091c0d28035016f02dc14694c9094e1a5a05bc2650d3e4372056c16100310246a408098811f044417b8168800f001c00f406b80c2018a003c08d026a02dc003805700320c1417e809100d604ec0ad808f01d902460308139006e03e4047c09105a501ae20d8665082a023c109806b027e036405e80918446153c0c5408f8836199416982cf017a02cc13d406b861e0df41fd83cd286a01aa003c00700af015c00c40158122049a003c59b22121a940568015011e001c9d0408f80c200da00ac31f0b3644240c693a12256062c047800722da51e42728014815b04dc09d84c72742018408781390a4243f42eb408f83364e840c683b3011e113401886d7231a14dc84c408fa7b616ac05686bf03f50136047804c826b4e9404640b7826a0234a0e801f016e053c01940b78066108c0aa81ed2802035405b415587121dec3b5937b006904d609a81990336063436f413583d604d40d4815502e2131c03081570bae1edc867926f018d06a600c801f00c2018c1f888bb09b504d638c808c825304a409a412b80c204aa0d2d16f22e10686179922e833f067c1c98391020d067e07c8399025905be206841505e504a60938133029a134c0aa4037806e0bf40934119823204a200bc2f7002d058e37c808c82c30bf4017412f824e03840aa812f029901fe38d807e819f06040b1816f05f2033a095c12701c20534a318132821314dc39285590df502a620f911881130854031406b822e44bc0b040058112001200bc2fb01e900160c584c3000a10ac204819f244611d40fe8567226a012c054870d034a01ac23381a128a64d6400b812b24060b8c0c486c30522042408341a5803e0f2c01782fb0115067e0ba817b0a8104262a884cd0312147200bc42b081207340cf93cb03fa042400b83ed0ad648a20cfc42b0812159c2b9839b24510586187811702c1027638d809c833700640cc838d00c50666030801e832f10b4122816b1b5e376c1ed831901d24e0c2f9817c8307131c0c1843483270f449a941918162004c3e98f128007000ca32418b800614920c4c00319dd061e0018d86830b000ca3f4183800651320c0c00317e905e60018a6082e7000c53d4171800628620b7c003140105a60018b9682cf000c65f416580062d620b1c0031449056e0018c9282b3000c5944157800633220aac00319f105460018aba829b000c69041458006355209fc00315b504ee0018bac8273000c5d2413780062ee209ac003155504ce0018d2a8263000c623412d80062a62094c00319cd049e0018cd2824b000c56241238006295208ac00318f504460018b82821b000c634410b800631c2083c00314d903e60018bfc81eb000c5f240ef80062dc2076c0031811039e0018c1681c7000c61740e180062cda06fc003163d03760018b4c81b3000c57640cf8006276a066c0031a91031e0018d02818b000c61340bd80062c3a05bc003196502c60018ca0815f000c67140a787fe1a4a02ec05d1f4d02960018d0d06fe33c204fc00316b502760018cef0d86419a04cc77300b1023e0018f5a80ff000c361877080a7000c02940598006505400f40578006495a02ac17729b9014e5eb813b1a9501360018c5b2816289201ac0031a7900a60018cf1001b000c03f86ea800b00d42078029001a000c01a840f005200140f2804d00a6193c02b4053800600d4002808f063e014c9c88a3e809b01543a34005800600d42078029055202c4002864f063e013402c408fa74600d6031800309ea00d4292408d80063572045c003186101ee0018bd6806b0d5401488dd006a006403d801f0606000c5c1838d08b61edc867926f18d1020e0018c7c80f700a401a8003003e01eca0a407f8f6e433c9378d4a80f7000c01481cd08260aa46ae8bd70b7e199416984a906c250a411280c3004e343203bc00319f20d845dc40578006289402b8a3680c7000c67840618006193a02cc0031c1e28da029c0031a564e8c669404d80a6013202bc0030a5a2862029c0030c9e271c4378a18809b000c664886f174900a60018029198100ce0018d0c805300a401940478006330400f82fd00063574020c0030eb500ce00c800309ea0d54292403180065082017c003198100a617e801f8006290200ec0031a95) (ReplayFast.packedGroup 6 0x436c1d380d1038e025c31c4023801a0582009c0210002003402a818102c2026409b80e1016203540c88133000e105433290db074e066c8d18fbe801b0264018800d0336066400080d10026436c1d38245255a00ac3318023006a0f4c157929527da04f412e948c806b1a241e040238296008c1e986b10d6e05f41e04013801a066404c8021009a0aa4069808d00260c1406c80ef015203e2009c04d001a0aa406980990072039a006c19b0042066401a800d026e0534093942d287a0f0c3b690cf1e16004a006c035033600840cc804700a60034263870303120f7a029c3030332000486d9449013a020c015c2a9005610da01ac19b0042026400080e101ba04fc1818305083e2c0406c91030552001c0b2874321b6017c015c4150cca083a000c02b0a9606640008091006a0e941aa87310312016c02991d9013d016e08a82f702ce02e404640538262042ca318b00806b00ac2a58035007b066400387030d860624052902a806b001c381802b0a96066400081bb075e01bc03a402b800200ac1d2818a805700d400080a3033202440c592ab084e0f441b6836f24fe06c401e86910e9200aa01ec0c9011500d60c58001255654d420580a30a9a066404881a10d221a3c00a902b00d2416c27184a71bde22647f283212015005603186ab0119000600a802101be066404c825f007a06340cd805b00ba0e9c0d981b9000e1c0c01a8f691ec6040c0008f7300e23ddc8b38f6d00ce184403a84c90a961134029858f00ee0bf4263823f0f1e1d6488c818f2a1901de03b812680eb0624078400183663da40dc8f63074e001c3818199031a00047bb80ab1ee201d414384a7094a0b3a03acf7701563dc46b5829f0446089498284650a9616b2000c10304be0a3c14a8f6d1ed6207c00089011ef201e40c4403581be00f401080150336017407f803500ea0a3c14a868d0d0e190c07988cf005d01e6264832680eb048c25380be806b03f400a802101be00f4038807529923f1401a84a71f8101d61a7807901e6524c8df8dd10cce0f3c30c407181be00f40cd805d051e4bcc34388cf05d600ba02ecf6f00ba03f47df84a7204202f401a902325e6409a00ac0df007a00840cc801500aa02640cd801906062c04088841f2232001c1d382450cbe017414d863d28a901be043808a80d340dc82080ab20a900f601e81bb0042033c02682a900d202642a5844d01a6066402680cf00de0c1407780e301f202a406c406f8336066409380e700ee04cc35580a1085a40ac81384ad02de4832034c03d009a033c0cc8099033601c420a84ad085a00c201ec03d033601ba01ec54b033600f40cc8070807b066c27a825f037606c40db818d0e063fb47ec800d02060d4403a807f0da2144c367902300d203dc0af90290ebe1d8c8bd879523fe40441448fff007a0b7a03fc097012a02041b880550512105433284fb05990036010800c80e306ec03f406f837606dc7ec81b11fda040c0cc818d089a01bc2a684c904be0dcc81180710126409c14b8fff064e41ac8154093815640848dc902b064e3ffc6f79297015e1aac066406f800213fc8f381bb0336408a010c02100de00bc17e8091003101be010803f81060bdc01740398332049c070819b011a04ac88286ab107220ec8f9872f0e66043c3338d9f014202cc37b82cf0a524b0405a402185ca00e4010818a80730b940c5811302d64f4407580e900de00fc060803880df05ac08982e503320244a0e83a500de04742218039034249fc0c48092807f0664026809d0cca0b2401f4113823200849e880e901d6437c2b3856f02d60b940cc84310a9a047c08980d1091204b40dd83a5089a022c1828087002601c47b9412d837a3c0c021804909e204b4026941d034201ba096c19305a606841b740bf817e40d405e903e817f02fc01a903082473ea405f8faa82330b940c54109a3320432082c19900c503c63618f78812741340498ff481db01c481e40c181820e9400f80df808e0062060c01f0182032e045809101930c0404140c180c20ec201ac48b0069021e0438034817f121401a40bd88fe00d2055c47d0069028631b803480f7001403d406f885a01ba00dc01b0ecd0216154840708520fb203ec085006901c6234803480db10b4a23403ba74a01ac864808c80571a5c01a4021874e065a004c703000e10bc20b859b039e06649f7814b00fa4f549858021029205ec21c9237093e00ac01d80c10d3a00241b78375271202aa015c703000e1bf400f86910d12155c015807100da0bac0bb402b806a007c050804d02ee11c428c8079222100860cc841727de01f49ea8703000e10bc09286fd017a15c424c802b245e02fc21c80210736041418b820106ea0b8c07840bf885e032c130402b8e064f5c00340218872105c9f793d5029600ac8c180210d2200d42ab9171014102f6331841727de166c0e781990dfa02f42d586ff0d3613bca0386c4817b066420b93ef27aa130c2a884cd245e1afc8aa83a880fb105c38180070b3601f40bd8175028101f603e8417024a007c05e819d00da00d469d8555241502f63819217000d01f620b93ef0e06001c0e786fd277a05fc2d584c122fe02f424b918900fa10e403a86d1275a13ba05ec17f277a0e3c88792188007000c091812d02420542001c0030232037a049c4f9208102463b995250061)) (q (ReplayFast.packedGroup 5 0x49cc04d8fe11f7201cc07d8fdd1f4202ac2538fda803b000c2648001024a027c030800707720074016800f04be009c03e8f6305260a649a180491fae3f847d08fdb0bce44cc1ae401d805a097c025804500a2013c03e8f5f1ee23dac05d85f1226627ea003c001024a009c0cd8fd9000e011403e8f6e800f0004030819b024a009c7ec801b00fa2192002c005000e1c0c00080610766066c9564019a37e050a005c66300160b5c02a4017a256166c20b81cd003e030c88480210159005600f800d003e041400a87510ed2007409280d700fa02dc1c98101034e02cc00b4015a74a00540464017821e07840134015a1a60ff400c83e107ce0fa400b8425002a0214017401987fa1dbc0128023002b1e843b7802903324e9400f83c3084a00bc0928083002a00641c9832b0812514c01a40238ede0094011802907fa434c3b7801f0062049404183cb0031008e00f807d0249005e014801f07a6005c043807d0045005e01483d3003e00ac018843d0d12005c01f403187fa066400f819f0066035c785877d0ef61d4c3978101006203d4161870480630c040b980b70d5600c2019c10d06020312015c3d307d20f9c00f8085005e0bec045815d005306649d281631176007c0e58007030a049401587790ede00a401282a500c601940194029803e22ec0c2812500561de4014808280573c2c8cd80c68053001c200818503324e940b181cb00521c9c031830f006500a609280070f42066403183930d560ada012c667080e51f41689153013d002638d8f7c800b002401b8005013e007c01d81248033027c0138692801300240c6842f27ae113400e80b7023e15540764009803e003409240038332018c00c8037024a051401480370332000c08d8009028e4f5c226852f00490026001802b006e0024046402b828a00dc1628124805300cc0038029028a162c1314029800e1c0c0cc80370251000e0cc809d0072007c0cd800d0082027c0018019030e00ac5e88179005204e2015c0db014e076c0eb85590b1a02cc08584a9032a00aa01cc019013a007c33182fd001500de006801e806b020c044808a804f009c04f403181421bda015d17713fd009e08b806a8017007c9bb800b0e32015a011c15d020d00861698603004d002e005802e802f0e8c122806c802710b41548ed0801b00040658001075e0034009802f08524c7c01840138332000404883550e62027c00a808d23b2020a006c0010122005c1d7802105ae023c17b81090ef200345808df706aa00f2006c2f70002024486993a5022a02440cc91050261000600080210332003404c8055006e0604009810f00460384090814d0062) (q (ReplayFast.packedGroup 2 0x392004c19b000a4ab43b9800a800f00040308125033601f47b783b30012001400b800a800b00040028061024a009c00383b307720074010801b00325324949843700fa06547b040198002018400e8125000a009c00383b90032008200dc001024a009c003806107720074010801b24a5008603e8f630532) (ReplayFast.packedGroup 1 0x1f001a000400181250076027a001c001002a01ec000c00100c2001c00483b3000602b40098058800700040038003000a026c008800f0086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30915 : (runProg 6 (evenMask 217) (s30915,get4 s30915 0) p30915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h100 h102 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R (R Z7401 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z776,(R (R Z4821 u72 72) u112 112),Z776,Z776⟩,⟨(R u29 Z1509 29),Z5352,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2556 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z141,Z4099,Z7582,Z141⟩,⟨(R u24 Z1007 24),Z4966,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1826,Z5509,Z1826,Z1826⟩,⟨(R u120 Z2868 120),(R (R Z6342 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4418 u63 63) u127 127),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u24 Z1213 24),(R (R Z5101 u63 63) u127 127),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2210,(R Z5681 u103 103),Z2210,Z2210⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6560,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z559,(R (R Z4732 u63 63) u127 127),Z559,Z559⟩,⟨Z1419,Z5216,Z1419,Z1419⟩,⟨(R u109 Z2328 109),Z5994,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3488,(R Z6805 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R (R Z7434 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z920,(R (R Z4851 u72 72) u103 103),Z920,Z920⟩,⟨(R u29 Z1564 29),(R Z5380 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),(R Z6232 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z4188 u63 63) u127 127),Z7735,(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1040 u88 88),Z5000,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u102 Z1956 102),(R Z5537 u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2934 113),Z6388,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,(R Z4476 u100 100),Z478,Z478⟩,⟨Z1321,Z5125,Z1321,Z1321⟩,⟨Z2238,(R Z5733 u112 112),Z2238,Z2238⟩,⟨Z3319,Z6596,Z3319,Z3319⟩⟩,⟨⟨Z585,(R Z4753 u72 72),Z585,Z585⟩,⟨Z1442,Z5240,Z1442,Z1442⟩,⟨(R u45 Z2384 45),Z6034,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3564,(R (R Z6902 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3976 u72 72),(R (R Z7458 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z960,(R (R (R (R Z4897 u63 63) u72 72) u112 112) u127 127),Z960,Z960⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5430 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2682 49),Z6282,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z270 u38 38),Z4258,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1108 24),(R Z5042 u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2110 109),(R (R (R Z5580 u63 63) u112 112) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2994 u124 124),Z6438,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z505,(R (R Z4551 u63 63) u127 127),Z505,Z505⟩,⟨Z1349,(R Z5155 u100 100),Z1349,Z1349⟩,⟨(R u60 Z2258 60),(R Z5821 u103 103),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3359,Z6668,Z3359,Z3359⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4774 u72 72) u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1472 29),(R Z5270 u100 100),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2505 49),Z6082,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3632,(R (R Z7072 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4042 u72 72),(R (R Z7484 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u24 Z990 24),(R Z4932 u112 112),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u102 Z1755 102),(R (R Z5465 u100 100) u103 103),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 Z2773 120),(R (R Z6313 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z318,Z4328,Z318,Z318⟩,⟨Z1167,Z5073,Z1167,Z1167⟩,⟨Z2176,(R Z5626 u103 103),Z2176,Z2176⟩,⟨(R u60 Z3055 60),Z6522,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z537,Z4652,Z537,Z537⟩,⟨Z1383,Z5194,Z1383,Z1383⟩,⟨(R u45 Z2302 45),Z5956,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3427,(R (R Z6733 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z718 u80 80),(R Z4799 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5317 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2523 49),Z6132,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3708,(R (R Z7196 u16 16) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R (R Z7406 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4827 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1529 93),(R Z5358 u112 112),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2575,Z6192,Z2575,Z2575⟩⟩,⟨⟨Z161,(R (R Z4118 u63 63) u127 127),Z7612,Z161⟩,⟨Z1018,Z4972,Z1018,Z1018⟩,⟨Z1833,Z5521,Z1833,Z1833⟩,⟨(R u120 (R u104 Z2874 104) 120),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4428,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z5107 u103 103),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2217,(R (R Z5692 u63 63) u127 127),Z2217,Z2217⟩,⟨(R Z3182 u64 64),(R Z6568 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z563,(R Z4736 u72 72),Z563,Z563⟩,⟨(R u60 Z1423 60),Z5222,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2333 45),Z6008,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3495,(R Z6838 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3857,(R (R Z7439 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z924,(R (R (R Z4858 u63 63) u72 72) u127 127),Z924,Z924⟩,⟨(R u93 Z1581 93),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),Z6252,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4203,Z7750,(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),Z5006,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5545 u100 100),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u60 Z2958 60),Z6408,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z489,(R (R Z4510 u63 63) u127 127),Z489,Z489⟩,⟨Z1328,(R Z5133 u112 112),Z1328,Z1328⟩,⟨Z2242,(R (R Z5742 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3327,Z6632,Z3327,Z3327⟩⟩,⟨⟨Z593,(R Z4757 u72 72),Z593,Z593⟩,⟨Z1450,(R (R Z5246 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u45 Z2397 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3585,(R (R Z6937 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3992 u72 72),(R (R Z7469 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z969,Z4906,Z969,Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5441,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2755 u38 38) u56 56),(R Z6290 u64 64),(R (R Z2755 u38 38) u56 56),(R (R Z2755 u38 38) u56 56)⟩⟩,⟨⟨Z290,(R Z4274 u100 100),Z290,Z290⟩,⟨Z1140,Z5057,Z1140,Z1140⟩,⟨Z2136,(R Z5593 u112 112),Z2136,Z2136⟩,⟨Z2999,(R Z6446 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z509,(R Z4568 u100 100),Z509,Z509⟩,⟨Z1356,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1356,Z1356⟩,⟨(R u60 Z2262 60),(R (R Z5830 u103 103) u112 112),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3375,(R Z6688 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4782 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5290 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),Z6090,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3639,(R (R Z7078 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4047 u63 63) u72 72) u127 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨(R u24 Z995 24),(R Z4942 u100 100),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1770,(R (R Z5483 u103 103) u112 112),Z1770,Z1770⟩,⟨(R u102 Z2777 102),(R (R Z6321 u16 16) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z340,Z4361,Z340,Z340⟩,⟨(R Z1196 u88 88),(R Z5080 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2183,(R (R Z5637 u63 63) u127 127),Z2183,Z2183⟩,⟨(R u60 Z3062 60),(R Z6532 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z543,Z4668,Z543,Z543⟩,⟨Z1406,(R Z5198 u100 100),Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z5968,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3433,(R (R Z6764 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z722,(R (R Z4803 u72 72) u100 100),Z722,Z722⟩,⟨(R u93 Z1497 93),(R (R Z5326 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2528 49),Z6146,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3719,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R (R Z7412 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4836 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5365 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2579 49),Z6200,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z166,Z4126,(R Z7631 u64 64),Z166⟩,⟨Z1025,Z4979,Z1025,Z1025⟩,⟨(R Z1844 u40 40),Z5526,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6366,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z460,Z4444,Z460,Z460⟩,⟨(R u93 Z1281 93),Z5113,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2222,(R Z5710 u100 100),Z2222,Z2222⟩,⟨Z3206,Z6580,Z3206,Z3206⟩⟩,⟨⟨Z568,(R (R Z4741 u72 72) u100 100),Z568,Z568⟩,⟨(R u60 Z1428 60),(R Z5227 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6016,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3501,(R Z6847 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R (R Z7444 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z931,(R (R (R (R Z4867 u63 63) u72 72) u100 100) u127 127),Z931,Z931⟩,⟨(R u93 Z1593 93),(R (R (R Z5411 u63 63) u112 112) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2617 113),Z6260,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,(R Z4224 u103 103),Z7818,Z244⟩,⟨(R u93 Z1083 93),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1975 102),(R Z5560 u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2978,Z6416,Z2978,Z2978⟩⟩,⟨⟨Z497,(R Z4521 u103 103),Z497,Z497⟩,⟨Z1336,(R Z5140 u103 103),Z1336,Z1336⟩,⟨Z2247,(R (R Z5766 u100 100) u103 103),Z2247,Z2247⟩,⟨Z3335,Z6648,Z3335,Z3335⟩⟩,⟨⟨Z600,(R Z4766 u72 72),Z600,Z600⟩,⟨(R Z1461 u124 124),(R Z5258 u100 100),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6058,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3594,(R (R Z6944 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4001 u72 72),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨Z980,(R Z4913 u103 103),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5452,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2760 u38 38) u56 56),(R (R Z6299 u16 16) u80 80),(R (R Z2760 u38 38) u56 56),(R (R Z2760 u38 38) u56 56)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4309 u63 63) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1145 u88 88),Z5062,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2156,Z5602,Z2156,Z2156⟩,⟨Z3045,Z6498,Z3045,Z3045⟩⟩,⟨⟨Z519,(R Z4623 u103 103),Z519,Z519⟩,⟨Z1360,(R (R Z5177 u63 63) u127 127),Z1360,Z1360⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z5842 u63 63) u127 127),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3393,Z6696,Z3393,Z3393⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4786 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2513 113),(R Z6098 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3645,Z7155,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R Z7500 u64 64),(R u65 Z117 65)⟩,⟨Z999,(R (R Z4951 u63 63) u127 127),Z999,Z999⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5489 u112 112),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2787,(R (R Z6326 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4365 u63 63) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1200,(R (R Z5087 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2187,(R (R (R Z5646 u63 63) u112 112) u127 127),Z2187,Z2187⟩,⟨(R u60 Z3072 60),Z6544,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z547,Z4688,Z547,Z547⟩,⟨Z1410,(R Z5203 u112 112),Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z5974,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3454,(R (R Z6783 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4812 u63 63) u72 72) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5330 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2532 49),Z6156,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3756,(R (R Z7300 u16 16) u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,(R (R Z7419 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z905,(R (R Z4844 u72 72) u112 112),Z905,Z905⟩,⟨Z1553,Z5371,Z1553,Z1553⟩,⟨(R u49 Z2589 49),Z6216,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z188 u72 72),Z4138,Z7716,(R Z188 u72 72)⟩,⟨Z1035,(R Z4986 u112 112),Z1035,Z1035⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z5532 u100 100),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u113 Z2921 113),Z6380,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z472,Z4464,Z472,Z472⟩,⟨(R u93 Z1293 93),(R Z5119 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2229,(R Z5726 u103 103),Z2229,Z2229⟩,⟨(R u120 Z3305 120),Z6588,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z575,(R Z4749 u72 72),Z575,Z575⟩,⟨(R u60 Z1433 60),Z5233,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6024,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3545,Z6863,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R (R Z7451 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z936,(R Z4887 u72 72),Z936,Z936⟩,⟨Z1645,(R Z5421 u100 100),Z1645,Z1645⟩,⟨(R Z2651 u56 56),Z6272,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z258,(R (R Z4251 u63 63) u127 127),(R Z7829 u64 64),Z258⟩,⟨(R u24 Z1099 24),Z5036,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z2001 u40 40),(R (R Z5571 u63 63) u127 127),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2990,Z6430,Z2990,Z2990⟩⟩,⟨⟨Z501,(R Z4534 u112 112),Z501,Z501⟩,⟨Z1344,Z5146,Z1344,Z1344⟩,⟨Z2253,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2253,Z2253⟩,⟨Z3351,Z6658,Z3351,Z3351⟩⟩,⟨⟨Z607,(R Z4770 u72 72),Z607,Z607⟩,⟨(R Z1465 u124 124),(R Z5263 u112 112),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6068,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3615,(R (R Z7038 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4020 u72 72) u103 103),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z985,(R (R Z4920 u63 63) u127 127),Z985,Z985⟩,⟨(R Z1734 u38 38),Z5458,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u102 Z2768 102),(R (R Z6308 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z310,Z4318,Z310,Z310⟩,⟨(R u24 Z1151 24),Z5067,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2164,(R (R Z5609 u100 100) u103 103),Z2164,Z2164⟩,⟨(R Z3049 u124 124),Z6512,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z528,(R (R (R Z4646 u63 63) u103 103) u127 127),Z528,Z528⟩,⟨Z1370,(R Z5185 u112 112),Z1370,Z1370⟩,⟨(R u45 Z2297 45),(R (R (R Z5856 u63 63) u112 112) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3413,(R Z6708 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z693 u16 16),(R Z4792 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2518 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3680,(R (R Z7191 u16 16) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4083 u100 100),Z7546,(R u65 Z127 65)⟩,⟨Z1003,Z4960,Z1003,Z1003⟩,⟨(R Z1817 u103 103),(R (R Z5498 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2817 120),(R (R Z6334 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z354,Z4370,Z354,Z354⟩,⟨(R u24 Z1206 24),(R Z5094 u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2198,(R Z5658 u112 112),Z2198,Z2198⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6552,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z554,(R (R (R Z4707 u63 63) u112 112) u127 127),Z554,Z554⟩,⟨Z1414,Z5210,Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z5986,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3462,(R (R Z6790 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4816 u72 72) u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5339 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2552 113),Z6170,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3761,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R (R Z7402 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4824 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),(R Z5353 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2557 113),Z6180,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z158,(R Z4104 u112 112),Z7586,Z158⟩,⟨(R u24 Z1008 24),Z4967,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1827,Z5515,Z1827,Z1827⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z6343 u16 16) u80 80),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4419 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1215 24),Z5103,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2211,(R (R Z5682 u103 103) u112 112),Z2211,Z2211⟩,⟨Z3158,Z6562,Z3158,Z3158⟩⟩,⟨⟨Z560,(R Z4733 u72 72),Z560,Z560⟩,⟨(R u60 Z1420 60),(R Z5217 u112 112),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2329,Z5996,Z2329,Z2329⟩,⟨Z3489,Z6815,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R (R Z7435 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z921,(R Z4852 u72 72),Z921,Z921⟩,⟨(R u29 Z1565 29),(R (R (R Z5381 u63 63) u100 100) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2604 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z4191,(R Z7740 u64 64),(R (R Z193 u72 72) u100 100)⟩,⟨(R Z1041 u88 88),(R (R Z5001 u63 63) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5540,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2942,Z6390,Z2942,Z2942⟩⟩,⟨⟨Z483,Z4487,Z483,Z483⟩,⟨Z1322,(R (R Z5126 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2239,Z5736,Z2239,Z2239⟩,⟨Z3320,(R Z6598 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z588 u16 16),(R Z4754 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1444,Z5241,Z1444,Z1444⟩,⟨(R u45 Z2386 45),Z6036,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3566,(R (R Z6932 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3980 u72 72),(R (R Z7459 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z962,(R (R (R Z4903 u63 63) u72 72) u127 127),Z962,Z962⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5435 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2708 113),Z6284,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z281,Z4262,Z281,Z281⟩,⟨(R u24 Z1111 24),(R (R Z5046 u63 63) u127 127),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2115 109),(R (R Z5586 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2995 u124 124),Z6440,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z506,(R (R Z4552 u63 63) u127 127),Z506,Z506⟩,⟨Z1353,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1353,Z1353⟩,⟨(R u60 Z2259 60),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3366,(R Z6672 u64 64),Z3366,Z3366⟩⟩,⟨⟨Z615,(R (R Z4776 u72 72) u103 103),Z615,Z615⟩,⟨(R u29 Z1473 29),(R Z5275 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),Z6084,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3633,(R (R Z7075 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4043 u72 72),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z991,(R (R Z4936 u63 63) u127 127),Z991,Z991⟩,⟨(R u102 Z1756 102),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 (R u102 Z2774 102) 120),(R (R Z6314 u16 16) u80 80),(R u120 (R u102 Z2774 102) 120),(R u120 (R u102 Z2774 102) 120)⟩⟩,⟨⟨Z320,(R Z4332 u100 100),Z320,Z320⟩,⟨Z1186,Z5076,Z1186,Z1186⟩,⟨Z2177,(R (R Z5627 u103 103) u112 112),Z2177,Z2177⟩,⟨(R u60 Z3056 60),Z6524,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z539,(R Z4656 u112 112),Z539,Z539⟩,⟨Z1394,Z5195,Z1394,Z1394⟩,⟨(R u45 Z2306 45),Z5958,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3428,(R (R Z6749 u16 16) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z719 u80 80),(R Z4800 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),Z5321,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2524 49),Z6134,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3710,(R (R Z7197 u16 16) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3800,(R (R Z7408 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4828 u72 72) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),Z5361,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2576 49),Z6194,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z162,(R (R Z4119 u63 63) u127 127),Z7616,Z162⟩,⟨Z1019,Z4973,Z1019,Z1019⟩,⟨Z1834,(R Z5522 u100 100),Z1834,Z1834⟩,⟨(R u120 Z2877 120),Z6350,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4432 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u24 Z1226 24) u56 56),Z5108,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2219,(R (R Z5697 u63 63) u127 127),Z2219,Z2219⟩,⟨Z3183,Z6574,Z3183,Z3183⟩⟩,⟨⟨Z564,(R Z4737 u72 72),Z564,Z564⟩,⟨Z1425,Z5223,Z1425,Z1425⟩,⟨(R u45 Z2335 45),Z6010,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3496,Z6839,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R (R Z7441 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z926,(R (R (R Z4860 u72 72) u100 100) u103 103),Z926,Z926⟩,⟨(R u93 Z1582 93),(R (R Z5402 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),Z6254,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4207,(R Z7753 u64 64),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),(R Z5007 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5549 u100 100),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u60 Z2959 60),Z6410,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z491,(R (R Z4511 u63 63) u127 127),Z491,Z491⟩,⟨Z1329,Z5136,Z1329,Z1329⟩,⟨Z2243,(R Z5745 u112 112),Z2243,Z2243⟩,⟨Z3328,Z6636,Z3328,Z3328⟩⟩,⟨⟨Z594,(R (R Z4758 u72 72) u100 100),Z594,Z594⟩,⟨Z1451,Z5247,Z1451,Z1451⟩,⟨(R u109 Z2421 109),Z6046,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3589,(R (R Z6940 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3998 u72 72),(R (R Z7470 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z970,Z4907,Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5442 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2756 u56 56),(R (R Z6294 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4276 u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1142 u88 88),Z5058,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2150,Z5596,Z2150,Z2150⟩,⟨(R u60 Z3009 60),(R Z6448 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z511,(R Z4584 u100 100),Z511,Z511⟩,⟨Z1357,Z5172,Z1357,Z1357⟩,⟨Z2272,(R (R (R (R Z5831 u63 63) u103 103) u112 112) u127 127),Z2272,Z2272⟩,⟨Z3382,Z6690,Z3382,Z3382⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1479 29),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u113 Z2510 113),Z6092,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3641,(R (R Z7080 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4048 u63 63) u72 72) u127 127),Z7490,(R u1 Z104 1)⟩,⟨(R u24 Z996 24),Z4945,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1772,(R Z5486 u103 103),Z1772,Z1772⟩,⟨Z2778,(R (R Z6322 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z343,Z4362,Z343,Z343⟩,⟨(R Z1197 u88 88),Z5081,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2184,(R Z5638 u112 112),Z2184,Z2184⟩,⟨(R u60 Z3066 60),Z6534,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z544,(R (R Z4670 u63 63) u127 127),Z544,Z544⟩,⟨Z1407,(R Z5200 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2316 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3434,(R (R Z6779 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z724,(R (R Z4805 u72 72) u103 103),Z724,Z724⟩,⟨(R u93 Z1498 93),Z5327,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2529 49),Z6148,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3733,(R Z7291 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R (R Z7416 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z883,(R (R (R Z4837 u63 63) u72 72) u127 127),Z883,Z883⟩,⟨(R u93 Z1534 93),Z5366,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2586 49),Z6208,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z167,Z4130,Z7690,Z167⟩,⟨Z1029,Z4980,Z1029,Z1029⟩,⟨Z1871,(R Z5527 u112 112),Z1871,Z1871⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6368,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z465,Z4447,Z465,Z465⟩,⟨(R u93 Z1286 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,(R Z5715 u100 100),Z2223,Z2223⟩,⟨Z3207,Z6582,Z3207,Z3207⟩⟩,⟨⟨Z569,(R (R Z4743 u72 72) u103 103),Z569,Z569⟩,⟨(R u60 Z1429 60),Z5228,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2361 109),Z6018,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3503,Z6849,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R (R Z7446 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z932,(R (R Z4881 u72 72) u103 103),Z932,Z932⟩,⟨Z1606,(R (R Z5417 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2626,Z6266,Z2626,Z2626⟩⟩,⟨⟨Z247,Z4227,Z7819,Z247⟩,⟨Z1091,(R Z5029 u103 103),Z1091,Z1091⟩,⟨Z1989,(R (R Z5561 u103 103) u112 112),Z1989,Z1989⟩,⟨Z2979,Z6424,Z2979,Z2979⟩⟩,⟨⟨Z498,(R Z4522 u103 103),Z498,Z498⟩,⟨Z1341,Z5141,Z1341,Z1341⟩,⟨(R u60 Z2248 60),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3337,(R Z6652 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z601,(R (R (R Z4767 u63 63) u72 72) u127 127),Z601,Z601⟩,⟨(R Z1462 u124 124),(R Z5260 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6062,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3596,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4005 u72 72),(R (R Z7475 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z981,Z4915,Z981,Z981⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5453 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2762 120),(R (R Z6300 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z300,(R (R Z4310 u63 63) u127 127),Z300,Z300⟩,⟨Z1146,(R Z5063 u100 100),Z1146,Z1146⟩,⟨Z2157,(R Z5603 u112 112),Z2157,Z2157⟩,⟨(R (R Z3046 u124 124) u127 127),Z6500,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z522,(R Z4627 u103 103),Z522,Z522⟩,⟨Z1363,(R Z5178 u112 112),Z1363,Z1363⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5845 u112 112),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3395,(R Z6698 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4787 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),(R Z5298 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2514 113),Z6106,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3649,(R Z7157 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4064,Z7516,(R u65 Z118 65)⟩,⟨(R u24 Z1000 24),Z4952,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5492,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2803,(R (R Z6328 u16 16) u80 80),Z2803,Z2803⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4366 u63 63) u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u24 Z1202 24),Z5088,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2188,(R (R Z5652 u63 63) u127 127),Z2188,Z2188⟩,⟨(R (R u60 Z3075 60) u64 64),Z6546,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4691 u63 63) u127 127),Z548,Z548⟩,⟨Z1411,Z5206,Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z5976,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3456,(R (R Z6784 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z748 u16 16),(R Z4813 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),Z5334,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2549 113),Z6158,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3758,(R (R Z7301 u16 16) u80 80),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R (R Z7420 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z906,(R Z4847 u72 72),Z906,Z906⟩,⟨(R u29 Z1554 29),(R (R Z5372 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2590 49),Z6220,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z4182,(R Z7722 u64 64),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1036 u88 88),(R (R Z4990 u63 63) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5534 u103 103),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2927 113),Z6382,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z475,(R (R Z4466 u63 63) u127 127),Z475,Z475⟩,⟨(R u93 Z1299 93),Z5120,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2232,(R (R Z5727 u103 103) u112 112),Z2232,Z2232⟩,⟨(R (R (R Z3313 u112 112) u124 124) u127 127),Z6590,(R (R (R Z3313 u112 112) u124 124) u127 127),(R (R (R Z3313 u112 112) u124 124) u127 127)⟩⟩,⟨⟨Z579,(R (R (R Z4750 u63 63) u72 72) u127 127),Z579,Z579⟩,⟨Z1434,(R (R Z5234 u63 63) u127 127),Z1434,Z1434⟩,⟨(R u109 Z2365 109),(R Z6026 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3546,(R Z6868 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z957,(R (R (R Z4888 u63 63) u72 72) u127 127),Z957,Z957⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5423 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u120 Z2661 120),Z6276,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z261,(R (R Z4252 u63 63) u127 127),(R Z7831 u64 64),Z261⟩,⟨Z1105,(R Z5037 u112 112),Z1105,Z1105⟩,⟨(R Z2002 u40 40),(R Z5572 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2991,Z6432,Z2991,Z2991⟩⟩,⟨⟨Z502,Z4547,Z502,Z502⟩,⟨Z1345,(R (R Z5147 u63 63) u127 127),Z1345,Z1345⟩,⟨(R u60 Z2254 60),(R (R Z5774 u100 100) u112 112),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3352,Z6660,Z3352,Z3352⟩⟩,⟨⟨Z611,(R Z4771 u72 72),Z611,Z611⟩,⟨(R u29 Z1468 29),Z5266,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2491 49),Z6074,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3618,(R (R Z7068 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4023 u72 72),(R (R Z7480 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z986,Z4923,Z986,Z986⟩,⟨(R Z1735 u38 38),(R Z5459 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u102 Z2770 102),(R (R Z6309 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z314,Z4319,Z314,Z314⟩,⟨(R u24 Z1154 24),(R Z5068 u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2165,(R Z5610 u100 100),Z2165,Z2165⟩,⟨(R (R Z3050 u124 124) u127 127),Z6516,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z531,(R (R (R Z4647 u63 63) u103 103) u127 127),Z531,Z531⟩,⟨Z1374,(R (R (R Z5186 u63 63) u112 112) u127 127),Z1374,Z1374⟩,⟨(R u45 Z2298 45),(R (R Z5862 u63 63) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3417,(R Z6710 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4794 u72 72) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1490 93),Z5313,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),Z6118,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3684,(R (R Z7192 u16 16) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4084 u100 100),(R Z7551 u64 64),(R u65 Z128 65)⟩,⟨Z1004,(R Z4961 u112 112),Z1004,Z1004⟩,⟨Z1820,(R Z5501 u112 112),Z1820,Z1820⟩,⟨(R u120 Z2820 120),(R (R Z6336 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u24 Z356 24),Z4378,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1207 24),Z5095,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2199,Z5661,Z2199,Z2199⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6554,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z555,(R (R (R Z4708 u63 63) u112 112) u127 127),Z555,Z555⟩,⟨Z1415,Z5211,Z1415,Z1415⟩,⟨(R u109 Z2324 109),Z5988,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3463,(R (R Z6791 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4818 u72 72) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5342 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2553 113),Z6172,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3762,(R Z7382 u64 64),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R (R Z7404 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5355 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2558 113),Z6182,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z159,Z4116,(R Z7587 u64 64),Z159⟩,⟨Z1009,(R Z4969 u100 100),Z1009,Z1009⟩,⟨Z1828,(R Z5516 u112 112),Z1828,Z1828⟩,⟨(R u120 Z2871 120),(R (R Z6344 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4420 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1218 24),Z5104,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2212,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2212,Z2212⟩,⟨(R Z3180 u64 64),Z6564,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z561,(R Z4734 u72 72),Z561,Z561⟩,⟨Z1421,Z5220,Z1421,Z1421⟩,⟨(R u45 Z2330 45),Z6004,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3491,(R Z6817 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R (R Z7437 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z922,(R (R Z4854 u72 72) u112 112),Z922,Z922⟩,⟨(R u29 Z1567 29),(R Z5391 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2605 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4194,Z7748,(R u1 Z195 1)⟩,⟨Z1042,(R Z5004 u103 103),Z1042,Z1042⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5541 u63 63) u127 127),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2946,Z6394,Z2946,Z2946⟩⟩,⟨⟨Z486,Z4491,Z486,Z486⟩,⟨Z1323,Z5127,Z1323,Z1323⟩,⟨Z2240,(R (R Z5737 u63 63) u127 127),Z2240,Z2240⟩,⟨Z3321,(R Z6600 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z590 u16 16),(R Z4755 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1445,(R Z5242 u112 112),Z1445,Z1445⟩,⟨(R u45 Z2393 45),Z6038,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3572,(R (R Z6933 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3983 u72 72),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨Z967,Z4904,Z967,Z967⟩,⟨(R (R Z1658 u80 80) u88 88),Z5437,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2731,Z6286,Z2731,Z2731⟩⟩,⟨⟨(R u102 Z282 102),Z4264,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1114,(R (R (R Z5050 u63 63) u112 112) u127 127),Z1114,Z1114⟩,⟨(R u109 Z2116 109),Z5587,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2996 u124 124),Z6442,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z507,(R Z4564 u100 100),Z507,Z507⟩,⟨Z1354,(R Z5165 u103 103),Z1354,Z1354⟩,⟨Z2260,(R (R Z5823 u103 103) u112 112),Z2260,Z2260⟩,⟨Z3372,Z6676,Z3372,Z3372⟩⟩,⟨⟨(R Z616 u80 80),(R Z4777 u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1475 29),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2507 113),Z6086,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3635,(R (R Z7076 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4044 u72 72),(R (R Z7486 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z992,Z4940,Z992,Z992⟩,⟨(R Z1762 u100 100),(R Z5481 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2775 120),(R (R Z6315 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z321,(R Z4338 u103 103),Z321,Z321⟩,⟨Z1193,Z5077,Z1193,Z1193⟩,⟨Z2178,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2178,Z2178⟩,⟨(R u60 Z3060 60),Z6528,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z541,Z4666,Z541,Z541⟩,⟨Z1395,Z5196,Z1395,Z1395⟩,⟨(R u45 Z2312 45),Z5960,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3430,Z6750,Z3430,Z3430⟩⟩,⟨⟨(R Z720 u80 80),(R Z4801 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5322 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2525 49),Z6136,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3715,(R (R Z7199 u16 16) u80 80),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R (R Z7409 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4830 u72 72) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5362 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2577 49),Z6196,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z164,(R (R Z4120 u63 63) u127 127),(R Z7617 u64 64),Z164⟩,⟨Z1023,Z4977,Z1023,Z1023⟩,⟨Z1838,(R Z5524 u103 103),Z1838,Z1838⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6362,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z455,(R Z4439 u103 103),Z455,Z455⟩,⟨Z1254,Z5109,Z1254,Z1254⟩,⟨Z2220,(R (R (R Z5701 u63 63) u112 112) u127 127),Z2220,Z2220⟩,⟨Z3195,Z6576,Z3195,Z3195⟩⟩,⟨⟨Z565,(R Z4738 u72 72),Z565,Z565⟩,⟨(R u60 Z1426 60),Z5224,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2336 45),Z6012,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,Z6841,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R (R Z7442 u16 16) u80 80),Z35⟩,⟨Z927,(R (R Z4861 u72 72) u100 100),Z927,Z927⟩,⟨(R u93 Z1590 93),(R (R Z5407 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2615 113),Z6256,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4211,Z7776,(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R (R Z5011 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1967 102),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u60 Z2962 60),Z6412,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z492,(R (R Z4512 u63 63) u127 127),Z492,Z492⟩,⟨Z1330,(R (R Z5137 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u60 Z2245 60),(R (R (R Z5746 u63 63) u112 112) u127 127),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3331,Z6640,Z3331,Z3331⟩⟩,⟨⟨Z595,(R (R Z4760 u72 72) u103 103),Z595,Z595⟩,⟨Z1453,(R Z5253 u112 112),Z1453,Z1453⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),Z6048,(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩,⟨Z3591,(R (R Z6941 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3999 u72 72),(R (R Z7471 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z971,Z4908,Z971,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5443,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z6296 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u102 Z292 102),Z4306,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1143 u88 88),Z5060,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2151,(R (R Z5597 u63 63) u127 127),Z2151,Z2151⟩,⟨(R Z3025 u63 63),Z6494,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z512,(R (R (R Z4587 u63 63) u100 100) u127 127),Z512,Z512⟩,⟨Z1358,(R Z5173 u112 112),Z1358,Z1358⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z5837 u63 63) u103 103) u127 127),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3384,Z6692,Z3384,Z3384⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4784 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),Z5292,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2511 113),Z6094,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3642,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4052,Z7495,(R u65 Z115 65)⟩,⟨Z997,(R Z4947 u112 112),Z997,Z997⟩,⟨Z1788,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1788,Z1788⟩,⟨(R u102 Z2779 102),(R (R Z6323 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z347 u72 72),Z4363,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1198 u88 88),(R Z5083 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2185,(R (R Z5642 u63 63) u127 127),Z2185,Z2185⟩,⟨(R u60 Z3067 60),Z6536,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z545,(R (R Z4671 u63 63) u127 127),Z545,Z545⟩,⟨Z1408,Z5201,Z1408,Z1408⟩,⟨(R u109 Z2317 109),(R (R Z5971 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3451,(R (R Z6780 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z745 u16 16),(R Z4806 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1499 93),Z5328,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2530 49),Z6150,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3735,(R (R Z7296 u16 16) u80 80),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R (R Z7417 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z894,(R Z4838 u72 72),Z894,Z894⟩,⟨(R u93 Z1535 93),Z5367,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2587 49),Z6210,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z175,Z4132,(R Z7704 u64 64),Z175⟩,⟨Z1030,Z4984,Z1030,Z1030⟩,⟨(R u45 Z1886 45),Z5530,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2893,Z6376,Z2893,Z2893⟩⟩,⟨⟨Z466,(R Z4452 u112 112),Z466,Z466⟩,⟨(R u93 Z1287 93),Z5116,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,(R (R (R Z5716 u63 63) u100 100) u127 127),Z2224,Z2224⟩,⟨Z3208,Z6584,Z3208,Z3208⟩⟩,⟨⟨Z573,(R Z4744 u72 72),Z573,Z573⟩,⟨(R u60 Z1431 60),Z5229,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2362 109),Z6020,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3505,Z6850,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R (R Z7447 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z933,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z933,Z933⟩,⟨(R (R Z1629 u16 16) u64 64),Z5419,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2628,Z6268,Z2628,Z2628⟩⟩,⟨⟨Z249,Z4247,(R Z7822 u64 64),Z249⟩,⟨Z1095,(R Z5030 u103 103),Z1095,Z1095⟩,⟨Z1996,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1996,Z1996⟩,⟨Z2982,Z6426,Z2982,Z2982⟩⟩,⟨⟨Z499,Z4529,Z499,Z499⟩,⟨Z1342,Z5142,Z1342,Z1342⟩,⟨Z2249,(R Z5768 u100 100),Z2249,Z2249⟩,⟨Z3339,Z6654,Z3339,Z3339⟩⟩,⟨⟨Z605,(R Z4768 u72 72),Z605,Z605⟩,⟨(R Z1463 u124 124),Z5261,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6064,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3613,Z6956,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4010 u72 72) u100 100),(R (R Z7476 u16 16) u80 80),Z87⟩,⟨Z983,(R Z4916 u112 112),Z983,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5456 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 (R u102 Z2763 102) 120),(R (R Z6306 u16 16) u80 80),(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨Z308,Z4314,Z308,Z308⟩,⟨(R Z1147 u88 88),(R Z5065 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2158,Z5606,Z2158,Z2158⟩,⟨(R (R Z3047 u124 124) u127 127),Z6508,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z524,(R Z4628 u103 103),Z524,Z524⟩,⟨Z1368,Z5181,Z1368,Z1368⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z5846 u63 63) u112 112) u127 127),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3399,(R Z6700 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z671,(R Z4788 u72 72),Z671,Z671⟩,⟨(R u93 Z1487 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2515 113),Z6108,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,(R (R Z7173 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4073,(R Z7521 u64 64),(R u65 Z125 65)⟩,⟨(R u24 Z1001 24),(R Z4958 u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5493 u63 63) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z6330 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4367 u63 63) u127 127),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u24 Z1203 24),Z5090,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2189,(R Z5655 u103 103),Z2189,Z2189⟩,⟨(R (R u60 Z3077 60) u64 64),Z6548,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z550,(R (R Z4692 u63 63) u127 127),Z550,Z550⟩,⟨Z1412,(R (R Z5207 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z5978,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3458,(R (R Z6786 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z767,(R Z4814 u72 72),Z767,Z767⟩,⟨(R u29 Z1503 29),(R Z5335 u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2550 113),Z6162,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3759,(R (R Z7304 u16 16) u80 80),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R (R Z7421 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z907,(R (R (R Z4848 u63 63) u72 72) u127 127),Z907,Z907⟩,⟨(R u29 Z1555 29),(R Z5375 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2591 49),Z6224,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4186 u63 63) u127 127),(R Z7731 u64 64),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1037 u88 88),Z4991,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5535,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2928 113),Z6384,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z476,(R (R Z4467 u63 63) u127 127),Z476,Z476⟩,⟨Z1304,Z5121,Z1304,Z1304⟩,⟨Z2235,(R Z5730 u103 103),Z2235,Z2235⟩,⟨Z3317,Z6592,Z3317,Z3317⟩⟩,⟨⟨Z580,(R Z4751 u72 72),Z580,Z580⟩,⟨Z1440,(R Z5237 u100 100),Z1440,Z1440⟩,⟨Z2382,(R Z6028 u64 64),Z2382,Z2382⟩,⟨Z3547,(R Z6873 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R (R Z7454 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z958,(R (R (R Z4893 u63 63) u72 72) u127 127),Z958,Z958⟩,⟨(R Z1654 u88 88),Z5424,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u120 Z2667 120),Z6278,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z264,Z4254,(R Z7832 u64 64),Z264⟩,⟨(R u24 Z1106 24),Z5040,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u45 Z2084 45),(R (R Z5576 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2992,Z6434,Z2992,Z2992⟩⟩,⟨⟨Z503,Z4548,Z503,Z503⟩,⟨Z1347,(R (R Z5149 u100 100) u103 103),Z1347,Z1347⟩,⟨Z2255,(R (R (R (R Z5782 u63 63) u100 100) u112 112) u127 127),Z2255,Z2255⟩,⟨Z3355,Z6664,Z3355,Z3355⟩⟩,⟨⟨(R Z612 u80 80),(R Z4772 u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2497 49),Z6078,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3619,(R (R Z7069 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4024 u72 72),(R (R Z7481 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z988,(R Z4929 u103 103),Z988,Z988⟩,⟨Z1736,Z5462,Z1736,Z1736⟩,⟨(R u120 Z2771 120),(R (R Z6310 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z315,Z4322,Z315,Z315⟩,⟨(R u24 Z1155 24),Z5071,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2173,(R (R (R Z5616 u63 63) u100 100) u127 127),Z2173,Z2173⟩,⟨(R Z3051 u127 127),Z6518,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z535,(R (R (R Z4648 u63 63) u103 103) u127 127),Z535,Z535⟩,⟨Z1377,(R (R Z5192 u63 63) u127 127),Z1377,Z1377⟩,⟨(R u45 Z2299 45),(R (R (R Z5868 u63 63) u112 112) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3422,(R Z6712 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R Z695 u16 16),(R Z4797 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1491 93),Z5315,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2521 113),Z6120,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3706,(R (R Z7193 u16 16) u80 80),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4092 u103 103),(R Z7565 u64 64),(R u65 Z129 65)⟩,⟨Z1005,Z4964,Z1005,Z1005⟩,⟨Z1821,(R (R (R Z5502 u63 63) u112 112) u127 127),Z1821,Z1821⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6340 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4392 u103 103),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1209 24),Z5096,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2203,(R (R Z5662 u63 63) u127 127),Z2203,Z2203⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6556,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z556,(R (R Z4730 u63 63) u127 127),Z556,Z556⟩,⟨Z1416,(R Z5214 u103 103),Z1416,Z1416⟩,⟨(R u109 Z2325 109),Z5990,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3464,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z773 u80 80),(R Z4819 u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5347 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2554 113),(R (R Z6173 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3763,(R (R Z7398 u16 16) u80 80),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R (R Z7405 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4826 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),Z5357,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2574,Z6184,Z2574,Z2574⟩⟩,⟨⟨Z160,(R (R Z4117 u63 63) u127 127),Z7590,Z160⟩,⟨Z1017,(R Z4971 u103 103),Z1017,Z1017⟩,⟨Z1832,(R (R Z5520 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4427,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z5105 u100 100),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2214,Z5691,Z2214,Z2214⟩,⟨(R Z3181 u64 64),(R Z6566 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z562,(R Z4735 u72 72),Z562,Z562⟩,⟨(R u60 Z1422 60),(R (R Z5221 u63 63) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2332 45),Z6006,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3493,Z6832,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3856,(R (R Z7438 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z923,(R Z4857 u72 72),Z923,Z923⟩,⟨(R u93 Z1580 93),(R (R Z5392 u103 103) u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),Z6242,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z218,Z4195,Z7749,Z218⟩,⟨(R u29 Z1044 29),Z5005,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5543 u100 100) u103 103),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u60 Z2947 60),(R Z6398 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z488,(R (R Z4509 u63 63) u127 127),Z488,Z488⟩,⟨Z1327,Z5131,Z1327,Z1327⟩,⟨Z2241,(R Z5738 u112 112),Z2241,Z2241⟩,⟨Z3323,Z6630,Z3323,Z3323⟩⟩,⟨⟨(R Z591 u16 16),(R Z4756 u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1447,Z5245,Z1447,Z1447⟩,⟨(R u45 Z2395 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3575,(R (R Z6935 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3989 u72 72),(R (R Z7468 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z968,Z4905,Z968,Z968⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5438 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2734,Z6288,Z2734,Z2734⟩⟩,⟨⟨(R u102 Z283 102),(R Z4273 u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1127,(R (R Z5056 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u109 Z2122 109),Z5591,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2998 u124 124),Z6444,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z508,(R Z4567 u100 100),Z508,Z508⟩,⟨Z1355,(R Z5166 u103 103),Z1355,Z1355⟩,⟨(R u60 Z2261 60),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3373,Z6680,Z3373,Z3373⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4779 u72 72) u112 112),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1476 29),(R Z5286 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2508 113),Z6088,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3637,(R (R Z7077 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4046 u63 63) u72 72) u127 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨(R u24 Z994 24),Z4941,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1765,(R Z5482 u103 103),Z1765,Z1765⟩,⟨(R u120 (R u102 Z2776 102) 120),(R (R Z6316 u16 16) u80 80),(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨Z323,(R Z4350 u112 112),Z323,Z323⟩,⟨(R Z1195 u88 88),(R Z5078 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2182,(R Z5633 u112 112),Z2182,Z2182⟩,⟨(R u60 Z3061 60),(R Z6530 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z542,Z4667,Z542,Z542⟩,⟨Z1396,Z5197,Z1396,Z1396⟩,⟨(R u109 Z2313 109),Z5964,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3432,Z6751,Z3432,Z3432⟩⟩,⟨⟨(R Z721 u80 80),(R Z4802 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),Z5325,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2526 49),Z6142,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3716,(R (R Z7200 u16 16) u80 80),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4831 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5363 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2578 49),Z6198,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z165,Z4124,(R Z7622 u64 64),Z165⟩,⟨Z1024,(R (R Z4978 u63 63) u127 127),Z1024,Z1024⟩,⟨(R Z1840 u40 40),Z5525,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6364,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z459,Z4442,Z459,Z459⟩,⟨(R u29 Z1255 29),(R Z5110 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2221,(R (R Z5707 u63 63) u127 127),Z2221,Z2221⟩,⟨Z3205,Z6578,Z3205,Z3205⟩⟩,⟨⟨Z567,(R Z4739 u72 72),Z567,Z567⟩,⟨Z1427,(R Z5225 u100 100),Z1427,Z1427⟩,⟨(R u45 Z2339 45),Z6014,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3500,Z6842,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z930,(R (R Z4866 u72 72) u100 100),Z930,Z930⟩,⟨(R u93 Z1591 93),(R Z5410 u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2616 113),Z6258,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4216 u100 100),(R Z7781 u64 64),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R Z5015 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1969 102),(R Z5559 u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2965,Z6414,Z2965,Z2965⟩⟩,⟨⟨Z496,(R Z4516 u100 100),Z496,Z496⟩,⟨Z1335,(R Z5138 u100 100),Z1335,Z1335⟩,⟨Z2246,(R (R Z5752 u63 63) u127 127),Z2246,Z2246⟩,⟨Z3333,Z6644,Z3333,Z3333⟩⟩,⟨⟨Z599,(R Z4761 u72 72),Z599,Z599⟩,⟨Z1456,(R (R Z5257 u63 63) u127 127),Z1456,Z1456⟩,⟨(R (R Z2456 u40 40) u64 64),Z6050,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3593,(R (R Z6943 u16 16) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4000 u72 72),(R (R Z7472 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z979,Z4909,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5448,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2758 u38 38) u56 56),(R (R Z6298 u16 16) u80 80),(R (R Z2758 u38 38) u56 56),(R (R Z2758 u38 38) u56 56)⟩⟩,⟨⟨(R u102 Z293 102),Z4308,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1144 u88 88),Z5061,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2152,Z5601,Z2152,Z2152⟩,⟨Z3041,Z6496,Z3041,Z3041⟩⟩,⟨⟨Z518,(R (R (R Z4588 u63 63) u100 100) u127 127),Z518,Z518⟩,⟨Z1359,Z5176,Z1359,Z1359⟩,⟨(R (R Z2290 u100 100) u112 112),Z5841,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3385,Z6694,Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4785 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),Z5296,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2512 113),Z6096,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,Z7152,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4058,Z7498,(R u65 Z116 65)⟩,⟨Z998,Z4950,Z998,Z998⟩,⟨Z1789,Z5488,Z1789,Z1789⟩,⟨(R u102 Z2780 102),(R (R Z6324 u16 16) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4364,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1199 u88 88),Z5086,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2186,(R Z5645 u112 112),Z2186,Z2186⟩,⟨(R u60 Z3068 60),Z6542,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z546,(R (R Z4672 u63 63) u127 127),Z546,Z546⟩,⟨Z1409,Z5202,Z1409,Z1409⟩,⟨(R u109 Z2318 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3452,(R (R Z6782 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z746 u16 16),(R Z4811 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,Z5329,Z1500,Z1500⟩,⟨(R u49 Z2531 49),Z6154,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3741,(R (R Z7298 u16 16) u80 80),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R (R Z7418 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z904,(R Z4842 u72 72),Z904,Z904⟩,⟨(R u93 Z1536 93),(R Z5368 u112 112),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2588 49),Z6212,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z181,Z4136,Z7712,Z181⟩,⟨Z1031,Z4985,Z1031,Z1031⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5531 u63 63) u127 127),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u49 Z2895 49),Z6378,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z471,Z4462,Z471,Z471⟩,⟨(R u93 Z1292 93),(R Z5117 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2225,(R Z5725 u103 103),Z2225,Z2225⟩,⟨Z3209,Z6586,Z3209,Z3209⟩⟩,⟨⟨Z574,(R Z4745 u72 72),Z574,Z574⟩,⟨(R u60 Z1432 60),(R Z5230 u112 112),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6022,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3506,(R Z6855 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R (R Z7450 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z934,(R (R Z4884 u72 72) u112 112),Z934,Z934⟩,⟨Z1639,Z5420,Z1639,Z1639⟩,⟨(R u60 Z2648 60),Z6270,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z255,Z4248,(R Z7826 u64 64),Z255⟩,⟨(R u24 Z1096 24),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1999 u40 40),Z5566,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2989,Z6428,Z2989,Z2989⟩⟩,⟨⟨Z500,Z4531,Z500,Z500⟩,⟨Z1343,(R Z5143 u112 112),Z1343,Z1343⟩,⟨(R u60 Z2252 60),(R Z5772 u100 100),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3341,Z6656,Z3341,Z3341⟩⟩,⟨⟨Z606,(R Z4769 u72 72),Z606,Z606⟩,⟨(R Z1464 u124 124),Z5262,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6066,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3614,Z7016,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4012 u72 72) u100 100),(R (R Z7477 u16 16) u80 80),Z88⟩,⟨Z984,Z4919,Z984,Z984⟩,⟨Z1712,Z5457,Z1712,Z1712⟩,⟨(R u120 Z2764 120),(R (R Z6307 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z309,Z4316,Z309,Z309⟩,⟨Z1148,Z5066,Z1148,Z1148⟩,⟨Z2159,(R (R Z5607 u63 63) u127 127),Z2159,Z2159⟩,⟨(R (R Z3048 u124 124) u127 127),Z6510,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z525,(R Z4643 u103 103),Z525,Z525⟩,⟨Z1369,(R (R Z5182 u63 63) u127 127),Z1369,Z1369⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R Z5852 u63 63) u127 127),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3412,Z6704,Z3412,Z3412⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4789 u72 72) u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1488 93),(R (R (R Z5306 u63 63) u112 112) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2516 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3656,(R (R Z7188 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4080,Z7524,(R u65 Z126 65)⟩,⟨(R u24 Z1002 24),Z4959,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1815 u100 100),(R Z5494 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2810 u56 56),(R (R Z6332 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4368 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1204 24),Z5091,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2197,Z5656,Z2197,Z2197⟩,⟨(R (R u60 Z3078 60) u64 64),Z6550,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z551,(R (R (R Z4706 u63 63) u112 112) u127 127),Z551,Z551⟩,⟨Z1413,Z5208,Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z5980,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3460,(R (R Z6787 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z768,(R Z4815 u72 72),Z768,Z768⟩,⟨(R u29 Z1504 29),Z5338,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2551 113),(R Z6166 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3760,(R (R Z7305 u16 16) u80 80),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z908,(R (R Z4849 u72 72) u100 100),Z908,Z908⟩,⟨(R u29 Z1556 29),(R Z5376 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2602 113),Z6228,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4187 u63 63) u127 127),Z7734,(R Z191 u100 100)⟩,⟨(R Z1038 u88 88),Z4995,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5536,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2933 113),Z6386,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z477,Z4469,Z477,Z477⟩,⟨Z1307,(R Z5122 u112 112),Z1307,Z1307⟩,⟨Z2237,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2237,Z2237⟩,⟨Z3318,Z6594,Z3318,Z3318⟩⟩,⟨⟨Z581,(R Z4752 u72 72),Z581,Z581⟩,⟨Z1441,(R Z5239 u103 103),Z1441,Z1441⟩,⟨(R u45 Z2383 45),Z6030,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3551,(R (R Z6886 u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R (R Z7455 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z959,(R (R Z4896 u72 72) u112 112),Z959,Z959⟩,⟨(R Z1655 u80 80),Z5425,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6280,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z268,Z4256,Z268,Z268⟩,⟨(R u24 Z1107 24),(R (R Z5041 u63 63) u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2107,(R Z5579 u112 112),Z2107,Z2107⟩,⟨(R Z2993 u124 124),Z6436,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z504,(R (R Z4550 u63 63) u127 127),Z504,Z504⟩,⟨Z1348,(R Z5150 u100 100),Z1348,Z1348⟩,⟨(R u60 Z2256 60),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3357,Z6666,Z3357,Z3357⟩⟩,⟨⟨(R Z613 u80 80),(R Z4773 u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1471 29),(R (R Z5269 u100 100) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2502 49),Z6080,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3620,(R (R Z7071 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4032 u72 72) u112 112),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z989,Z4930,Z989,Z989⟩,⟨(R Z1737 u38 38),(R (R Z5463 u63 63) u127 127),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 (R u102 Z2772 102) 120),(R (R Z6312 u16 16) u80 80),(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨Z317,Z4325,Z317,Z317⟩,⟨(R u24 Z1158 24),(R (R Z5072 u63 63) u127 127),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2174,(R Z5625 u103 103),Z2174,Z2174⟩,⟨(R u60 Z3054 60),Z6520,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z536,Z4651,Z536,Z536⟩,⟨Z1380,Z5193,Z1380,Z1380⟩,⟨(R u45 Z2300 45),Z5954,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3424,(R (R Z6716 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z714,(R (R (R Z4798 u63 63) u72 72) u127 127),Z714,Z714⟩,⟨(R u93 Z1492 93),Z5316,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2522,Z6130,Z2522,Z2522⟩,⟨Z3707,(R (R Z7195 u16 16) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,Z7581,(R u65 Z130 65)⟩,⟨(R u24 Z1006 24),(R (R Z4965 u63 63) u127 127),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1822,(R (R Z5508 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u120 Z2867 120),(R (R Z6341 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u24 Z365 24),Z4414,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1212 24),Z5100,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2209,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6558,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z557,(R (R Z4731 u63 63) u127 127),Z557,Z557⟩,⟨(R u60 Z1417 60),Z5215,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2326 109),Z5992,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3467,Z6803,Z3467,Z3467⟩⟩,⟨⟨(R Z774 u80 80),(R Z4820 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5351 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2555 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3764,(R (R Z7400 u16 16) u80 80),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30915 ok30915)
