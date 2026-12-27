import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s25302 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 846763051944411276) (lf 1130537656016338952) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026937276964864197) (lf 1153003977911222292) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16577781959)) (node (node (lf 79791760605869319544422404) (lf 98966247473176) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342749833) (lf 2097403) (lf 11342749833) (lf 11342749833)) (node (lf 130305886871749) (lf 114360350015526) (lf 130305886871749) (lf 130305886871749)) (lf 13651122103080490516530)) (node (node (lf 25840603766799) (lf 7379517371482252951582) (lf 25840603766799) (lf 25840603766799)) (node (lf 1089971177462849682) (lf 140754334629998) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16577650839) (lf 8560172045895129923620) (lf 16577650839) (lf 16577650839)) (lf 17249042656)) (node (node (lf 117110136283269) (lf 1474612) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825541145) (lf 8781587002582412951560) (lf 3825541145) (lf 3825541145)) (node (lf 6376054815) (lf 9076734941847163109446) (lf 6376054815) (lf 6376054815)) (lf 3391803))) (node (node (node (lf 1409392645) (lf 6715326490739862650896) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923201055662084) (lf 1130511268139532302) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 44535120453701) (lf 9002839851673342902292) (lf 44535120453701) (lf 44535120453701)) (lf 1049465172316979368)) (node (node (lf 110512261177481) (lf 6346391615862070296604) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 1130533259983028262) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 127556503011396) (lf 1712209) (lf 1712209)) (lf 139104664330421)) (node (node (lf 783713206245908614) (lf 7822230227550390878248) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103916265447589) (lf 1153002877594271752) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159665246360) (lf 8560118003799113007142) (lf 123159665246360) (lf 123159665246360)) (lf 3178761)) (node (node (lf 100615582834835) (lf 109963377180726) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564861) (lf 90169349013516) (lf 1564861) (lf 1564861)) (node (lf 17248821457) (lf 1153055658985029712) (lf 17248821457) (lf 17248821457)) (lf 3440973))) (node (node (node (lf 7231862348606289805445) (lf 112159850332176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 1130494776001740822) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035271) (lf 130851950936086) (lf 128107132035271) (lf 128107132035271)) (lf 110016824868412175078228012)) (node (node (lf 24740957888523) (lf 7895981168451274506268) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739076749) (lf 1130517868833275972) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229187940496) (lf 135253889826896) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 135805122822326)) (node (node (lf 936828446616682632) (lf 98967589650476) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772698647) (lf 6125057697579801018376) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 7674737348549831868472) (lf 1826971) (lf 1826971)) (lf 3408153)) (node (node (lf 7895918115861830975622) (lf 1736788) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 9002749775282748817420) (lf 4094074925) (lf 4094074925)) (lf 7315693637) (lf 3490145))) (node (node (node (lf 10134610055) (lf 7895909108658213191704) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241161) (lf 16845930564) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 8707908120375079010326) (lf 15772262603) (lf 15772262603)) (lf 909359)) (node (node (lf 112709673787525) (lf 112160655638556) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745468585) (lf 1130534362313244752) (lf 11745468585) (lf 11745468585)) (node (lf 14295916741) (lf 7231871364596804927524) (lf 14295916741) (lf 14295916741)) (lf 1711436585662906428)) (node (node (lf 83418980840614172431630340) (lf 98967723868206) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 8781478916191355863048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241755165) (lf 1153055657374416952) (lf 6241755165) (lf 6241755165)) (lf 3211559)) (node (node (lf 12416393367) (lf 10402988040) (lf 12416393367) (lf 12416393367)) (node (lf 4228243487) (lf 6125057700878335901710) (lf 4228243487) (lf 4228243487)) (lf 7449944167) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 6198790635077291409424) (lf 1106053) (lf 1106053)) (node (lf 8117414155484147122316) (lf 10403020812) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276964839556) (lf 127553281785876) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1908841)) (node (node (lf 92918464454791) (lf 112160387203096) (lf 92918464454791) (lf 92918464454791)) (node (lf 12416524425) (lf 1044925283906158628) (lf 12416524425) (lf 12416524425)) (node (lf 130306155323589) (lf 17181229094) (lf 130306155323589) (lf 130306155323589)) (lf 16577880275)) (node (node (lf 9961448974183116652550) (lf 116558836432926) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538930286629) (lf 76974940848136) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430150857) (lf 8781541981979301953572) (lf 14430150857) (lf 14430150857)) (lf 3187075)) (node (node (lf 7822230220957683957892) (lf 109963242962996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107875993) (lf 8707908112678497615880) (lf 101717107875993) (lf 101717107875993)) (node (lf 14967038111) (lf 1153049061244076102) (lf 14967038111) (lf 14967038111)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 7379454313390888255504) (lf 4630683653) (lf 4630683653)) (node (lf 99517145063557) (lf 1130531059349127182) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453641) (lf 8560172037099036901396) (lf 44535120453641) (lf 44535120453641)) (lf 16040960235)) (node (node (lf 7379454313395251101828) (lf 7822131141761518780444) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 1130511270958104632) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395921) (lf 17181474884) (lf 53331750395921) (lf 53331750395921)) (lf 1103514964915290292)) (node (node (lf 44531361898509) (lf 7896026211044618059816) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 1153003977105915912) (lf 134702591025317) (lf 134702591025317)) (node (lf 761931) (lf 7674728331454972461094) (lf 761931) (lf 761931)) (lf 3178765)) (node (node (lf 118208171548823) (lf 116560447045686) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056381) (lf 127552744914956) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 9076870068527682142312) (lf 1892581) (lf 1892581)) (lf 3375445))) (node (node (node (lf 2617319431) (lf 7527172381168909221904) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 1130517865746268182) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 6789140491931134230550) (lf 128106595147913) (lf 128106595147913)) (lf 139104127590605)) (node (node (lf 24740957888517) (lf 7896017197248293535772) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026049777679) (lf 1130534361507938372) (lf 61026049777679) (lf 61026049777679)) (node (lf 1008921229187940496) (lf 17181769832) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7986815033)) (node (node (lf 12013707411) (lf 100067101294636) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 1153011673687425032) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 8560226100085774745656) (lf 2056395) (lf 2056395)) (lf 3490077)) (node (node (lf 7896026205551422750854) (lf 117661971955796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107757) (lf 1153022669072302092) (lf 8389107757) (lf 8389107757)) (lf 6778560549) (lf 3309923))) (node (node (node (lf 13355901063) (lf 6641584554839210524696) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999369) (lf 16846028880) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162629) (lf 101166076067876) (lf 59928820162629) (lf 59928820162629)) (lf 16040935598)) (node (node (lf 95118293049477) (lf 116558702215196) (lf 95118293049477) (lf 95118293049477)) (node (lf 95669055717520) (lf 140754334384208) (lf 95669055717520) (lf 95669055717520)) (node (lf 16443416725) (lf 8781397866791225835556) (lf 16443416725) (lf 16443416725)) (lf 141304224653501)) (node (node (lf 99516339626131) (lf 112161863598126) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 7674728314962298044424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 8560226106682844512324) (lf 16980386013) (lf 16980386013)) (lf 3326247)) (node (node (lf 12416393353) (lf 747682759421771784) (lf 12416393353) (lf 12416393353)) (node (lf 12819292319) (lf 7674674275065304383502) (lf 12819292319) (lf 12819292319)) (lf 7449927751) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (node (lf 105014031999119) (lf 1130504670935449612) (lf 105014031999119) (lf 105014031999119)) (node (lf 1468229559387742214) (lf 17181081620) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 860233)) (node (node (lf 110512261111943) (lf 138548666662936) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118005452542083208) (lf 828753601303609382) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121509793800333) (lf 127555697705016) (lf 121509793800333) (lf 121509793800333)) (lf 8389566549)) (node (node (lf 96216999387271) (lf 7896107270340352737310) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864341) (lf 78074452492296) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430052505) (lf 8707908128071660404772) (lf 14430052505) (lf 14430052505)) (lf 3260675)) (node (node (lf 30238650343447) (lf 123157382692916) (lf 30238650343447) (lf 30238650343447)) (node (lf 833265998702641304) (lf 1153051256106614792) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 193520556818524) (lf 1153056757825585222) (lf 193520556818524) (lf 193520556818524)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 94567664025616) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284316102788) (lf 1130504671472320532) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729259970569) (lf 8707908119275567382548) (lf 57729259970569) (lf 57729259970569)) (lf 9224444023324234301610)) (node (node (lf 1006739467) (lf 92369446043676) (lf 1006739467) (lf 1006739467)) (node (lf 11611234445) (lf 1044936279022436408) (lf 11611234445) (lf 11611234445)) (node (lf 5436416017) (lf 130855172161606) (lf 5436416017) (lf 5436416017)) (lf 974935)) (node (node (lf 1225023080250834952) (lf 117659019165736) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702322458773) (lf 107761266884616) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 9076734924254977064998) (lf 1827037) (lf 1827037)) (lf 3244303)) (node (node (lf 100615985488019) (lf 1638472) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 17181016076) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 1153052362329145452) (lf 1990887) (lf 1990887)) (lf 3539285))) (node (node (node (lf 4764852231) (lf 117657408552976) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981128999046) (lf 11007123492) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638012101) (lf 9076536757075279380502) (lf 15638012101) (lf 15638012101)) (lf 1135037413930598604)) (node (node (lf 86321394720907) (lf 7896026204447548293148) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745452175) (lf 1130517868967493702) (lf 11745452175) (lf 11745452175)) (node (lf 14430134419) (lf 17181802604) (lf 14430134419) (lf 14430134419)) (lf 206716105818168)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 8560036922513145774088) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321749) (lf 9076734934150581715000) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 31337759301641) (lf 117661166649416) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091061) (lf 7674521152677973508110) (lf 16980091061) (lf 16980091061)) (lf 15638241445) (lf 3375473))) (node (node (node (lf 40134925950981) (lf 7895963151853741735960) (lf 40134925950981) (lf 40134925950981)) (node (lf 128104447402149) (lf 16846258284) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947140) (lf 127554355527716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449976913)) (node (node (lf 6346382602072256233604) (lf 94568603549726) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11678318736) (lf 1130537662458789992) (lf 11678318736) (lf 11678318736)) (node (lf 65426780905495) (lf 7231952429390097743908) (lf 65426780905495) (lf 65426780905495)) (lf 9445872513899808129212)) (node (node (lf 99516339658901) (lf 138550143057966) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813337) (lf 1153029265873731592) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832803997) (lf 1153035866970128452) (lf 14832803997) (lf 14832803997)) (lf 3522861)) (node (node (lf 1286299) (lf 1130511267736879112) (lf 1286299) (lf 1286299)) (node (lf 11953868503918762827780) (lf 8707800029585975410702) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 6912794663) (lf 3441021)))) (node (node (node (node (lf 872488965) (lf 85771570872336) (lf 872488965) (lf 872488965)) (node (lf 999903581552459918) (lf 1130533258238197772) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 126457260597382) (lf 8560027921910960783380) (lf 126457260597382) (lf 126457260597382)) (lf 128108474212521)) (node (node (lf 92919001325701) (lf 9298077831044803428376) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772000427) (lf 936839992360697894) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 135252279214136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727329169461)) (node (node (lf 6420178585566483398790) (lf 7527046293573482151976) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593222676) (lf 7231790284410349322248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101141145) (lf 1153055656032239652) (lf 15101141145) (lf 15101141145)) (lf 3449251)) (node (node (lf 47832447049751) (lf 1490998) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 1153056753664835592) (lf 516147) (lf 516147)) (node (lf 15101321425) (lf 1153049061915164752) (lf 15101321425) (lf 15101321425)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 7822230214356251344912) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012546469894) (lf 1130533258775068692) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 13490512069) (lf 101165136543766) (lf 13490512069) (lf 13490512069)) (lf 8389501005)) (node (node (lf 13624270987) (lf 6715389547731715719196) (lf 13624270987) (lf 13624270987)) (node (lf 15906218149) (lf 1130537659237564472) (lf 15906218149) (lf 15906218149)) (node (lf 114912724066449) (lf 127557308317776) (lf 114912724066449) (lf 114912724066449)) (lf 135805928259798)) (node (node (lf 9731940489) (lf 9298059825442386935848) (lf 9731940489) (lf 9731940489)) (node (lf 9002839869819446395028) (lf 129751499767816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810587) (lf 7305793459875714990136) (lf 1810587) (lf 1810587)) (lf 3277077)) (node (node (lf 118208171532423) (lf 1671244) (lf 118208171532423) (lf 118208171532423)) (node (lf 1400987) (lf 7305649320498383061004) (lf 1400987) (lf 1400987)) (lf 7315726437) (lf 3375457))) (node (node (node (lf 9597689991) (lf 6715317487938654404632) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 12348489755) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399305) (lf 1153022669743390742) (lf 14027399305) (lf 14027399305)) (lf 9298226494919463764140)) (node (node (lf 112710479093899) (lf 1277980) (lf 112710479093899) (lf 112710479093899)) (node (lf 16040452263) (lf 1130538759688732742) (lf 16040452263) (lf 16040452263)) (node (lf 64327135043605) (lf 135256305746036) (lf 64327135043605) (lf 64327135043605)) (lf 2056435)) (node (node (lf 46731190542357) (lf 116559775957036) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 7305739390291907379208) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241820749) (lf 9003056044246666379320) (lf 6241820749) (lf 6241820749)) (lf 3260709)) (node (node (lf 84122774184073) (lf 698136016694919176) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 114358739402766) (lf 1564735) (lf 1564735)) (lf 16443547845) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 7895981166252251250712) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335497) (lf 16509747227) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114897932) (lf 135250937036836) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 202317522370640)) (node (node (lf 7527046286980976582788) (lf 95668115193886) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12148170899) (lf 1130534364192292972) (lf 12148170899) (lf 12148170899)) (node (lf 14967038151) (lf 9002839860469435924516) (lf 14967038151) (lf 14967038151)) (lf 210014103650366)) (node (node (lf 117110136316053) (lf 100067638165556) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655833) (lf 9002902895471056437256) (lf 3825655833) (lf 3825655833)) (node (lf 6510338135) (lf 1153056757691367492) (lf 6510338135) (lf 6510338135)) (lf 3391797)) (node (node (lf 1286173) (lf 1130531058946473992) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 1153049057485979662) (lf 117111747322053) (lf 117111747322053)) (lf 15638257831) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 990878240020267148) (lf 1130538755527983112) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 954875284611965060) (lf 90169885884436) (lf 954875284611965060) (lf 954875284611965060)) (lf 16577781927)) (node (node (lf 79791760605869320014209030) (lf 100065759117336) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15637749925) (lf 747687708499165220) (lf 15637749925) (lf 15637749925)) (node (lf 112713566560397) (lf 127554489745446) (lf 112713566560397) (lf 112713566560397)) (lf 16577896691)) (node (node (lf 25840603750411) (lf 109961766567966) (lf 25840603750411) (lf 25840603750411)) (node (lf 1482805) (lf 1130538762775740532) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1153029267752779812) (lf 135804116066455) (lf 135804116066455)) (lf 2105568)) (node (node (lf 7822122132367603810436) (lf 116560312827956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11511025036863824265240) (lf 9002947931467330224136) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778271) (lf 1153035867104346182) (lf 778271) (lf 778271)) (lf 3522875))) (node (node (node (lf 2483134469) (lf 86871082516496) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927599102173188) (lf 936833944174329870) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 57729259987013) (lf 1153022669609173012) (lf 57729259987013) (lf 57729259987013)) (lf 128108541313192)) (node (node (lf 110512261243017) (lf 6641539521041959993372) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403964965) (lf 1130537658029604902) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395977) (lf 129755526299716) (lf 53331750395977) (lf 53331750395977)) (lf 1135041812513980628)) (node (node (lf 783713206178758790) (lf 9297969753449839362088) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447573) (lf 6124994647185017716744) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159531028632) (lf 8707691956389057855526) (lf 123159531028632) (lf 123159531028632)) (lf 3211529)) (node (node (lf 118207768879251) (lf 7896107283534492270646) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 101164465455116) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942032) (lf 1153056758496673872) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457357))) (node (node (node (lf 1105927) (lf 1179664) (lf 1105927) (lf 1105927)) (node (lf 96218610196615) (lf 1130504671606538262) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455614601) (lf 135249997512726) (lf 114912455614601) (lf 114912455614601)) (lf 139104127639757)) (node (node (lf 24740957921293) (lf 95667980976156) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 1044942876092203076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912656949392) (lf 17181573200) (lf 114912656949392) (lf 114912656949392)) (lf 1112522164304265398)) (node (node (lf 1204243) (lf 7527082324569524437036) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 6789140484234552836104) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728715) (lf 8560181064089500958776) (lf 1728715) (lf 1728715)) (lf 3424537)) (node (node (lf 7896026205551489900690) (lf 1753174) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074909) (lf 9076536751577721241612) (lf 4094074909) (lf 4094074909)) (lf 7315693605) (lf 3514795))) (node (node (node (lf 11208351879) (lf 86871619387416) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 13288824902) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 1153049058022850582) (lf 13758980235) (lf 13758980235)) (lf 16040935654)) (node (node (lf 95118293082253) (lf 7822338307344378200092) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745468561) (lf 1130537660848177232) (lf 11745468561) (lf 11745468561)) (node (lf 14832804037) (lf 7305658340891777351716) (lf 14832804037) (lf 14832804037)) (lf 1711436585126035516)) (node (node (lf 86321931657363) (lf 100067235512366) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 9002839845076273135624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 8560181070686570725444) (lf 8389369885) (lf 8389369885)) (lf 3227943)) (node (node (lf 101715094446217) (lf 16845438984) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 6789140487533087719438) (lf 516143) (lf 516143)) (lf 7047274567) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 6641512492847125954576) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 16845471756) (lf 1302559) (lf 1302559)) (node (lf 1468220762355195910) (lf 129752305074196) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 860263)) (node (node (lf 110510650499207) (lf 1245208) (lf 110510650499207) (lf 110510650499207)) (node (lf 15637881001) (lf 1130531060825522212) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 107764488110136) (lf 114912724033677) (lf 114912724033677)) (lf 16309182643)) (node (node (lf 87420906365067) (lf 117658348077086) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325524332597) (lf 6789032397843495747592) (lf 64325524332597) (lf 64325524332597)) (node (lf 14430150809) (lf 9002902910864219226148) (lf 14430150809) (lf 14430150809)) (lf 3195139)) (node (node (lf 7822230220957885309060) (lf 112162266251316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973658265) (lf 8781695088973470040072) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843297) (lf 9076870049835984470086) (lf 1843297) (lf 1843297)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 92368640737296) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 1130533258372415502) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 7674737328758622568468) (lf 57729259986953) (lf 57729259986953)) (lf 15906726091)) (node (node (lf 7379454317793297612932) (lf 9297870667660967264284) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11068532865973856059428) (lf 1130512370469748792) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5436448785) (lf 114362497499206) (lf 5436448785) (lf 5436448785)) (lf 1135041811574325428)) (node (node (lf 44531361898505) (lf 109962437656616) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025301) (lf 90169080578056) (lf 134702591025301) (lf 134702591025301)) (node (lf 778323) (lf 7674737338654227218470) (lf 778323) (lf 778323)) (lf 3195149)) (node (node (lf 100615582834823) (lf 117659958689846) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564851) (lf 129751768203276) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 1153052362060709992) (lf 1925349) (lf 1925349)) (lf 3391829))) (node (node (node (lf 4764803079) (lf 109960827043856) (lf 4764803079) (lf 4764803079)) (node (lf 819750800968704134) (lf 1130531059885998102) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027399365) (lf 7305649325995941199894) (lf 14027399365) (lf 14027399365)) (lf 139104127590573)) (node (node (lf 42334217805837) (lf 100066027552796) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142112669538808283150) (lf 1130537660042870852) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839167571) (lf 130857722298476) (lf 5839167571) (lf 5839167571)) (lf 7852597305)) (node (node (lf 14161191059) (lf 7896026213243641315372) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 6789149491433807593480) (lf 101717107957911) (lf 101717107957911)) (node (lf 1663131) (lf 8707800052675719594040) (lf 1663131) (lf 1663131)) (lf 3522845)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 8707908114877520871436) (lf 8389107741) (lf 8389107741)) (lf 15906709733) (lf 3342691))) (node (node (node (lf 13356032135) (lf 6715371531134182948888) (lf 13356032135) (lf 13356032135)) (node (lf 11342766245) (lf 15570526312) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 107763145932836) (lf 44535388872717) (lf 44535388872717)) (lf 16040902830)) (node (node (lf 112710479093893) (lf 138548935098396) (lf 112710479093893) (lf 112710479093893)) (node (lf 11678351528) (lf 1130533264412213352) (lf 11678351528) (lf 11678351528)) (node (lf 134704470204565) (lf 9002758795676143108132) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513900345131228)) (node (node (lf 117108525670547) (lf 1425454) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 8560172030501967134728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 8707800059272789360708) (lf 15101304989) (lf 15101304989)) (lf 3391789)) (node (node (lf 828746454143238280) (lf 1130494775062216712) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819226783) (lf 1153022669206519822) (lf 12819226783) (lf 12819226783)) (lf 7449927719) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 7822104113566684741648) (lf 1204363) (lf 1204363)) (node (lf 855771350710796430) (lf 936833944040112140) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 118210990497927) (lf 6789140490831622602772) (lf 118210990497927) (lf 118210990497927)) (lf 860201)) (node (node (lf 84122371432581) (lf 109961363914776) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154485291) (lf 1130504672680280102) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 129754720993336) (lf 130305886822541) (lf 130305886822541)) (lf 8389566517)) (node (node (lf 96217938927759) (lf 116558836432926) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 6789041405042750504968) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101239497) (lf 1153049058962374692) (lf 15101239497) (lf 15101239497)) (lf 3326211)) (node (node (lf 47830836387863) (lf 138550545711156) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717040758936) (lf 9076870015751124008968) (lf 101717040758936) (lf 101717040758936)) (node (lf 1585320401457348688) (lf 8707908152260916215888) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 95667175669776) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682362613892) (lf 1130512368053829652) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729796874249) (lf 1153049057888632852) (lf 57729796874249) (lf 57729796874249)) (lf 1941613)) (node (node (lf 9597722763) (lf 7379454319987958022172) (lf 9597722763) (lf 9597722763)) (node (lf 15906218155) (lf 1130531062167699512) (lf 15906218155) (lf 15906218155)) (node (lf 6510223377) (lf 134153707094086) (lf 6510223377) (lf 6510223377)) (lf 974903)) (node (node (lf 9731956877) (lf 138549740404776) (lf 9731956877) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 108860778528776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 1153035864956862502) (lf 1810643) (lf 1810643)) (lf 3375377)) (node (node (lf 118208171532435) (lf 116561655005256) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 6125057699778824273932) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 1153055660864077932) (lf 1990891) (lf 1990891)) (lf 3359063))) (node (node (node (lf 2617434119) (lf 138548129792016) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981531652230) (lf 16845668388) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490495625) (lf 7305658333195195957270) (lf 13490495625) (lf 13490495625)) (lf 1135037413930598572)) (node (node (lf 95117487743115) (lf 9297978754052024352796) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040452267) (lf 1130531063107223622) (lf 16040452267) (lf 16040452267)) (node (lf 16309182611) (lf 134156391448686) (lf 16309182611) (lf 16309182611)) (lf 206716105719864)) (node (node (lf 29139004465171) (lf 117659287601196) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802505339063) (lf 8707610875103090622472) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321741) (lf 1153035866164822072) (lf 6510321741) (lf 6510321741)) (lf 3178789)) (node (node (lf 31337759285257) (lf 138552156323916) (lf 31337759285257) (lf 31337759285257)) (node (lf 12684992669) (lf 90169483231246) (lf 12684992669) (lf 12684992669)) (lf 16443613413) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 94568200896536) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524455) (lf 15973179502) (lf 12416524455) (lf 12416524455)) (node (lf 100344237589254090412032012) (lf 129753378816036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449944145)) (node (node (lf 7527046280383705464964) (lf 94568603549726) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11544101008) (lf 1130538761970434152) (lf 11544101008) (lf 11544101008)) (node (lf 12618104422856248672278) (lf 7305739405685070168100) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9335178535360133824700)) (node (node (lf 117108525703317) (lf 112161863598126) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825655861) (lf 7674737322161552801800) (lf 3825655861) (lf 3825655861)) (node (lf 16980353229) (lf 1153049061109858372) (lf 16980353229) (lf 16980353229)) (lf 3359023)) (node (node (lf 1302683) (lf 1130512367248523272) (lf 1302683) (lf 1302683)) (node (lf 11953940561512800755716) (lf 8781587005880947834894) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16040927463) (lf 3473789)))) (node (node (node (node (lf 1409359877) (lf 85771570872336) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 1130538755796418572) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575462789254) (lf 7674674278363839266836) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 128108541542600)) (node (node (lf 110512261111941) (lf 117657945423896) (lf 110512261111941) (lf 110512261111941)) (node (lf 11745452171) (lf 1130517866820010022) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 17181376568) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576213)) (node (node (lf 711647915559436422) (lf 95668786282536) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740197) (lf 7305577260705321746440) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008923978503880856) (lf 1153056755543883812) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3482023)) (node (node (lf 84022336846697872777953286) (lf 117659958689846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 516139) (lf 78074720927756) (lf 516139) (lf 516139)) (node (lf 17248821471) (lf 9003074071839315427408) (lf 17248821471) (lf 17248821471)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 9297969740255699828752) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794660253702) (lf 1130538756333289492) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 128106595147973) (lf 108861718052886) (lf 128106595147973) (lf 128106595147973)) (lf 8389500973)) (node (node (lf 7453250302387237781643) (lf 94568469331996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684992653) (lf 1130538758749208632) (lf 12684992653) (lf 12684992653)) (node (lf 123709085556881) (lf 129756331606096) (lf 123709085556881) (lf 123709085556881)) (lf 135805928259766)) (node (node (lf 114908697043081) (lf 138549740404776) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857884217955877012) (lf 130851011411976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827027) (lf 7674728341350577111096) (lf 1827027) (lf 1827027)) (lf 3162391)) (node (node (lf 118209782210711) (lf 116561923440716) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 8560027917512914272268) (lf 2056363) (lf 2056363)) (lf 7852597349) (lf 3408225))) (node (node (node (lf 10134560903) (lf 85772107743256) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241189) (lf 12349300792) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 7674728322658879438870) (lf 128107132035209) (lf 128107132035209)) (lf 1135037413527748780)) (node (node (lf 112711552835723) (lf 116558702215196) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040583343) (lf 140754334302278) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879364) (lf 17181868148) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2056427)) (node (node (lf 46732801155093) (lf 117659287601196) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 7674674271766769500168) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369941) (lf 1153049060304551992) (lf 8389369941) (lf 8389369941)) (lf 3309861)) (node (node (lf 10268893333) (lf 1130481580922486792) (lf 10268893333) (lf 10268893333)) (node (lf 4228309039) (lf 130851414065166) (lf 4228309039) (lf 4228309039)) (lf 16443547813) (lf 3375481))) (node (node (node (lf 79790579942186610048679940) (lf 95667712540696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160359) (lf 16510050422) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724082885) (lf 17181212708) (lf 114912724082885) (lf 114912724082885)) (lf 202317522337872)) (node (node (lf 1171471) (lf 95668115193886) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 1130537662727225452) (lf 12282388627) (lf 12282388627)) (node (lf 14967038103) (lf 9076626836764408348708) (lf 14967038103) (lf 14967038103)) (lf 17249042656)) (node (node (lf 99516339626117) (lf 100067638165556) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638497305) (lf 1153030365385375752) (lf 31339638497305) (lf 31339638497305)) (node (lf 794719) (lf 8707800060372300988486) (lf 794719) (lf 794719)) (lf 3522869)) (node (node (lf 10478164980977407000588) (lf 1130533257969762312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840344261) (lf 1153052356020912142) (lf 125907840344261) (lf 125907840344261)) (lf 16577847527) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 990895282651873428) (lf 140747891343368) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026932878649892996) (lf 101165002326036) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15503777959)) (node (node (lf 79791760605869320014209028) (lf 7527091320773662916632) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128105521160357) (lf 1130494776941264932) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871693) (lf 130853024677926) (lf 130305886871693) (lf 130305886871693)) (lf 16443662547)) (node (node (lf 81604190059559036492267526) (lf 112160789856286) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638579237) (lf 140754334679156) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 8560181053094384680996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249042656)) (node (node (lf 7822230220957885309074) (lf 117659824472116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107974313) (lf 9076734907762302648328) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321431) (lf 8707908146763358076998) (lf 15101321431) (lf 15101321431)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 86871082516496) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927599370608644) (lf 1130517865209397262) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 40136939708425) (lf 7305793440084505690132) (lf 40136939708425) (lf 40136939708425)) (lf 128108407095464)) (node (node (lf 6198790635083801870468) (lf 86871887822876) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124849165) (lf 1130538757541249062) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436448841) (lf 130855037943876) (lf 5436448841) (lf 5436448841)) (lf 1135041812513980596)) (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (node (lf 134702859493557) (lf 7305586267904576503816) (lf 134702859493557) (lf 134702859493557)) (node (lf 778333) (lf 9002839861568947552294) (lf 778333) (lf 778333)) (lf 3293449)) (node (node (lf 87421443301511) (lf 112162400469046) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548459) (lf 107761535320076) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 8781713156148537688168) (lf 843877) (lf 843877)) (lf 3490125))) (node (node (node (lf 1006706695) (lf 116557896908816) (lf 1006706695) (lf 1006706695)) (node (lf 127005875314855) (lf 1130511268676403222) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012103) (lf 17181098006) (lf 15638012103) (lf 15638012103)) (lf 139104127639725)) (node (node (lf 42333143965709) (lf 7895990175650529263644) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 1130531062973005892) (lf 1433647) (lf 1433647)) (node (lf 123159329734800) (lf 130857453863016) (lf 123159329734800) (lf 123159329734800)) (lf 7986913385)) (node (node (lf 1543675923) (lf 9297969755648862617644) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 8560027915313891016712) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 8781541992974418231352) (lf 2056403) (lf 2056403)) (lf 3375389)) (node (node (lf 7896026202252887867526) (lf 1835104) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107765) (lf 1153011673955860492) (lf 8389107765) (lf 8389107765)) (lf 7852564549) (lf 3539297))) (node (node (node (lf 13355835527) (lf 86871619387416) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999397) (lf 16845946950) (lf 57728185999397) (lf 57728185999397)) (node (lf 128656552321162) (lf 1153052356557783062) (lf 128656552321162) (lf 128656552321162)) (lf 131407344877742)) (node (node (lf 112710479126669) (lf 7896125283639350624284) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745435793) (lf 1130538760359821392) (lf 11745435793) (lf 11745435793)) (node (lf 16443416773) (lf 8560036937906308562980) (lf 16443416773) (lf 16443416773)) (lf 141304224719085)) (node (node (lf 99516071190675) (lf 7896026214343152943150) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 1153022668803866632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 9002902928456405270596) (lf 15101305045) (lf 15101305045)) (lf 3260711)) (node (node (lf 10268876937) (lf 738675560167014408) (lf 10268876937) (lf 10268876937)) (node (lf 516127) (lf 7305649321597894688782) (lf 516127) (lf 516127)) (lf 7047274535) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 83572547584016) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399830) (lf 1130494775330652172) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1468229558448218118) (lf 130851816718356) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 7047274537)) (node (node (lf 92919001325703) (lf 116558433779736) (lf 92919001325703) (lf 92919001325703)) (node (lf 15637749897) (lf 1071946881670430756) (lf 15637749897) (lf 15637749897)) (node (lf 130306155323533) (lf 108863999754296) (lf 130306155323533) (lf 130306155323533)) (lf 2007157)) (node (node (lf 96216999387275) (lf 138549069316126) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638464533) (lf 8707493781512778776584) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101255881) (lf 9076689887159191650340) (lf 15101255881) (lf 15101255881)) (lf 3219847)) (node (node (lf 1237015) (lf 7822338320538517733428) (lf 1237015) (lf 1237015)) (node (lf 833265998702641304) (lf 1153049057083326472) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1585320401457348688) (lf 1153052359779008582) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 9297915697060171284496) (lf 9463472261) (lf 9463472261)) (node (lf 810742502202318980) (lf 10403086356) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729796874309) (lf 8560226080294565445652) (lf 57729796874309) (lf 57729796874309)) (lf 15906726059)) (node (node (lf 7379454317793767399558) (lf 6346436651858344083484) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11068532865973856059404) (lf 936849887965347896) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510223433) (lf 127556637229126) (lf 6510223433) (lf 6510223433)) (lf 2023543)) (node (node (lf 44531361882121) (lf 1376296) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996881045) (lf 91268592222216) (lf 103915996881045) (lf 103915996881045)) (node (lf 778315) (lf 8707800042780114944038) (lf 778315) (lf 778315)) (lf 3244301)) (node (node (lf 118207768879239) (lf 138550679928886) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564843) (lf 130851279847436) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 1153055660595642472) (lf 1990885) (lf 1990885)) (lf 3424597))) (node (node (node (lf 1543626759) (lf 112159850332176) (lf 1543626759) (lf 1543626759)) (node (lf 1035927981531660455) (lf 1130537656955863062) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107132035269) (lf 8560027923010472411158) (lf 128107132035269) (lf 128107132035269)) (lf 130307497500845)) (node (node (lf 81000833945388945089052676) (lf 7527091322972686172188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11142328850567594852366) (lf 1130538759554515012) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430150867) (lf 134156257230956) (lf 14430150867) (lf 14430150867)) (lf 206716105818216)) (node (node (lf 14161207443) (lf 112161729380396) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 7305658325498614562824) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956932425629850) (lf 8781587028970692018232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359007)) (node (node (lf 13745439023113) (lf 138552827412566) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 1153049057351761932) (lf 12685058221) (lf 12685058221)) (lf 16443580645) (lf 3244397))) (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 16846225512) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162573) (lf 108862657576996) (lf 59928820162573) (lf 59928820162573)) (lf 131407344877742)) (node (node (lf 112711552835717) (lf 9298113862040845713436) (lf 112711552835717) (lf 112711552835717)) (node (lf 95669055717520) (lf 1071984265065775208) (lf 95669055717520) (lf 95669055717520)) (node (lf 9003002017000365523092) (lf 9076545771971115532324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445872513900345131196)) (node (node (lf 117110136283283) (lf 116559910174766) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 8707745983091911983112) (lf 1515577) (lf 1515577)) (node (lf 14832804045) (lf 9002947964452679057476) (lf 14832804045) (lf 14832804045)) (lf 3457325)) (node (node (lf 237595) (lf 828747552714588168) (lf 237595) (lf 237595)) (node (lf 1613893) (lf 1153029266276384782) (lf 1613893) (lf 1613893)) (lf 7986798663) (lf 3391869)))) (node (node (node (node (lf 80273610948740) (lf 6198808649475800924176) (lf 80273610948740) (lf 80273610948740)) (node (lf 999886538786652302) (lf 1044920335097200652) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 126458200129735) (lf 7231862348601457147924) (lf 126458200129735) (lf 126458200129735)) (lf 7047028777)) (node (node (lf 92918464454789) (lf 112160387203096) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745468587) (lf 1130511269750145062) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 130854232637496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852564533)) (node (node (lf 96217938911371) (lf 9298113863140357341214) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 8707502788712033533960) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101239449) (lf 9076861023945032040484) (lf 15101239449) (lf 15101239449)) (lf 3350935)) (node (node (lf 47832447000599) (lf 109963377180726) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716906541208) (lf 1153052355618258952) (lf 101716906541208) (lf 101716906541208)) (node (lf 193520556818512) (lf 8781695128555888640080) (lf 193520556818512) (lf 193520556818512)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 98965710602256) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049348) (lf 1044920335634071572) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12101532530700077006856) (lf 90170020102166) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 59930564993069)) (node (node (lf 13624254603) (lf 7527028272577902870556) (lf 13624254603) (lf 13624254603)) (node (lf 12684992677) (lf 1130533261190987832) (lf 12684992677) (lf 12684992677)) (node (lf 12396644407632368042000) (lf 135253218738246) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7986667575)) (node (node (lf 9731956873) (lf 109962437656616) (lf 9731956873) (lf 9731956873)) (node (lf 9002857885867424759972) (lf 114358336749576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810635) (lf 8707908129171172032550) (lf 1810635) (lf 1810635)) (lf 3408145)) (node (node (lf 118209782145171) (lf 117661166649416) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 6789140486433576091660) (lf 1466523) (lf 1466523)) (node (lf 133056612319460) (lf 1153056760509939822) (lf 133056612319460) (lf 133056612319460)) (lf 3424599))) (node (node (node (lf 4764917767) (lf 9298113855443775946768) (lf 4764917767) (lf 4764917767)) (node (lf 1384489) (lf 11141341222) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 7674674279463350894614) (lf 128106595131529) (lf 128106595131529)) (lf 1067481769849749676)) (node (node (lf 112709673787531) (lf 109961632350236) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819226791) (lf 1130533262130511942) (lf 12819226791) (lf 12819226791)) (node (lf 1089988771796639890) (lf 135255903092846) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 206715971502136)) (node (node (lf 46731190509587) (lf 138550008840236) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 1153012773199069192) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402717) (lf 8707908139066776682552) (lf 8389402717) (lf 8389402717)) (lf 3195173)) (node (node (lf 1261038683667218452) (lf 9298113888429124780108) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16980091053) (lf 101164599672846) (lf 16980091053) (lf 16980091053)) (lf 15906676933) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 94568200896536) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342766217) (lf 16846274670) (lf 11342766217) (lf 11342766217)) (node (lf 100344827885064449117683724) (lf 130852890460196) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7315726417)) (node (node (lf 7527046286980976582794) (lf 7822194193255813709854) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 140753058881640) (lf 3691421747) (lf 3691421747)) (node (lf 14430134471) (lf 8560118002699601379364) (lf 14430134471) (lf 14430134471)) (lf 210014640652382)) (node (node (lf 99516071190661) (lf 117659421818926) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 8560181037701221892104) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832738461) (lf 9076870048736472842308) (lf 14832738461) (lf 14832738461)) (lf 3408175)) (node (node (lf 1269907) (lf 936833943771676680) (lf 1269907) (lf 1269907)) (node (lf 11953940565910847266820) (lf 8707908115977032499214) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16577798375) (lf 3506557)))) (node (node (node (node (lf 2483101701) (lf 7822122127965194256400) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 10403037198) (lf 29140078370853) (lf 29140078370853)) (node (lf 126458200121478) (lf 8560117993903508357140) (lf 126458200121478) (lf 126458200121478)) (lf 128108541542568)) (node (node (lf 92919001391241) (lf 138548666662936) (lf 92919001391241) (lf 92919001391241)) (node (lf 15772016811) (lf 1044926383417786406) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 108864805060676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664576181)) (node (node (lf 783705509597364358) (lf 98967321215016) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 99517816152213) (lf 7674512142180183867400) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159665344664) (lf 7305739406784581795878) (lf 123159665344664) (lf 123159665344664)) (lf 3514795)) (node (node (lf 84023517546404981246148614) (lf 138550679928886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417835) (lf 6789041407241773760524) (lf 417835) (lf 417835)) (node (lf 15101305041) (lf 9076870055333542608976) (lf 15101305041) (lf 15101305041)) (lf 3457353))) (node (node (node (lf 13221666949) (lf 100065222246416) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192706764806) (lf 10403102742) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 110514274869385) (lf 114359276273686) (lf 110514274869385) (lf 110514274869385)) (lf 7315497005)) (node (node (lf 1155085) (lf 94568469331996) (lf 1155085) (lf 1155085)) (node (lf 15906349229) (lf 140754334187576) (lf 15906349229) (lf 15906349229)) (node (lf 123709085524113) (lf 130855843250256) (lf 123709085524113) (lf 123709085524113)) (lf 135805928128694)) (node (node (lf 14026940557) (lf 9298113868637915480104) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424645268) (lf 135249057988616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827019) (lf 8560172056890246201400) (lf 1827019) (lf 1827019)) (lf 3211543)) (node (node (lf 118209782145159) (lf 117661435084876) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056347) (lf 8707601870102859120652) (lf 2056347) (lf 2056347)) (lf 7047258181) (lf 3440993))) (node (node (node (lf 11208302727) (lf 7526974227183351070744) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174537) (lf 16845832248) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012041) (lf 7674737329858134196246) (lf 15638012041) (lf 15638012041)) (lf 1957999)) (node (node (lf 86321394720901) (lf 117658213859356) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452239) (lf 1044949473161969744) (lf 16040452239) (lf 16040452239)) (node (lf 12544200348022960848916) (lf 17181884534) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2072701)) (node (node (lf 29139004465157) (lf 138550008840236) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642742935) (lf 8560117987306438590472) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 8781713129760258621496) (lf 6241820701) (lf 6241820701)) (lf 3326245)) (node (node (lf 101715094462601) (lf 1130484879457419272) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309023) (lf 135249460641806) (lf 4228309023) (lf 4228309023)) (lf 15369543845) (lf 3408249))) (node (node (node (lf 79791760533807327459983364) (lf 95667712540696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402121) (lf 16846340214) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323595) (lf 101166210285606) (lf 130306155323595) (lf 130306155323595)) (lf 202317388120144)) (node (node (lf 25839664226315) (lf 98966650126366) (lf 25839664226315) (lf 25839664226315)) (node (lf 16308953267) (lf 140754334613612) (lf 16308953267) (lf 16308953267)) (node (lf 16577650887) (lf 1153022670682914852) (lf 16577650887) (lf 16577650887)) (lf 2105596)) (node (node (lf 117108525670533) (lf 109963242962996) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825639465) (lf 8560226073697495678984) (lf 3825639465) (lf 3825639465)) (node (lf 6510338079) (lf 8781587036667273412678) (lf 6510338079) (lf 6510338079)) (lf 3424567)) (node (node (lf 10478164998020038606868) (lf 1071941932593037320) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 112713432342661) (lf 1153055654555844622) (lf 112713432342661) (lf 112713432342661)) (lf 16040911047) (lf 3408255))))) (node (node (node (node (node (lf 1161938600137375748) (lf 5756068777307456864272) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 990895282651873420) (lf 698136016963354636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276696404100) (lf 114359142055956) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 9076870068535266164902)) (node (node (lf 84122371432583) (lf 100065759117336) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447385737) (lf 828752501791981604) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301381) (lf 135251071254566) (lf 121510062301381) (lf 121510062301381)) (lf 16443662515)) (node (node (lf 9961376916589078724614) (lf 1294366) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64325255864371) (lf 140754334695542) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101255893) (lf 8707755005684329529380) (lf 15101255893) (lf 15101255893)) (lf 3162371)) (node (node (lf 7822230218758660702340) (lf 138550545711156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107974297) (lf 1153035862943596552) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321375) (lf 8781695123058330501190) (lf 15101321375) (lf 15101321375)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 6346436645261274316816) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 1044920335231418382) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874311) (lf 7674728321559367811092) (lf 57729796874311) (lf 57729796874311)) (lf 7449976939)) (node (node (lf 7379382255801213173892) (lf 7526983236581629083676) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723173) (lf 140748629696550) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510223437) (lf 135253084520516) (lf 6510223437) (lf 6510223437)) (lf 1135041812513849524)) (node (node (lf 9346855575561) (lf 100066832859176) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 7674521149379438624776) (lf 101716973625493) (lf 101716973625493)) (node (lf 761939) (lf 1153022670817132582) (lf 761939) (lf 761939)) (lf 3326217)) (node (node (lf 100615985504407) (lf 7896125297933001785398) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548443) (lf 114358605185036) (lf 1548443) (lf 1548443)) (node (lf 1594336947366314084) (lf 1153051262549065832) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3178833))) (node (node (node (lf 1543577607) (lf 138548129792016) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 1130512368188047382) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512009) (lf 6125057705276382412822) (lf 13490512009) (lf 13490512009)) (lf 130307900154029)) (node (node (lf 42334217707533) (lf 98966515908636) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770711055) (lf 1130533261996294212) (lf 34637770711055) (lf 34637770711055)) (node (lf 123159329702032) (lf 135255500439656) (lf 123159329702032) (lf 123159329702032)) (lf 7986913337)) (node (node (lf 10134659219) (lf 100067101294636) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 8707601867903835865096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 1153030368606601272) (lf 1728667) (lf 1728667)) (lf 3391773)) (node (node (lf 7896026205551489900678) (lf 2064508) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094009373) (lf 7674674273965792755724) (lf 4094009373) (lf 4094009373)) (lf 7852564517) (lf 3162467))) (node (node (node (lf 11208417415) (lf 7895918115857467949080) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 13959913552) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 91270471270436) (lf 1679437) (lf 1679437)) (lf 131407344877742)) (node (node (lf 112711552868493) (lf 9298077833243826683932) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611218065) (lf 140751448268880) (lf 11611218065) (lf 11611218065)) (node (lf 14295802005) (lf 8707610890496253411364) (lf 14295802005) (lf 14295802005)) (lf 141304224653533)) (node (node (lf 117108257235091) (lf 109962840309806) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 7305793433487435923464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 1153030369411907652) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 12416393365) (lf 1130493675550572552) (lf 12416393365) (lf 12416393365)) (node (lf 12819292335) (lf 8560027918612425900046) (lf 12819292335) (lf 12819292335)) (lf 7986864231) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 7526956208386795044880) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399822) (lf 828747552983023628) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12027736550504451858438) (lf 135249863294996) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 860261)) (node (node (lf 110511187370119) (lf 117657945423896) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160329) (lf 140748495478820) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306960629957) (lf 114361557975096) (lf 130306960629957) (lf 130306960629957)) (lf 7852679221)) (node (node (lf 87420906365063) (lf 109961766567966) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 1152998479547695112) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101255833) (lf 1153030367264423972) (lf 15101255833) (lf 15101255833)) (lf 3227907)) (node (node (lf 30238247673875) (lf 9298077846437966217268) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717040857240) (lf 8781713103371979554824) (lf 101717040857240) (lf 101717040857240)) (node (lf 1585320401457348688) (lf 1153055658313941062) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293509))) (node (node (node (lf 10000343173) (lf 94567664025616) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631073957) (lf 1130494775867523092) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 44535120437257) (lf 1153035863748902932) (lf 44535120437257) (lf 44535120437257)) (lf 15772246187)) (node (node (lf 7379454317793767399556) (lf 6641584557038233780252) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611234469) (lf 1130517868027969592) (lf 11611234469) (lf 11611234469)) (node (lf 53331750363153) (lf 129755660517446) (lf 53331750363153) (lf 53331750363153)) (lf 974963)) (node (node (lf 1225023080250851340) (lf 116559507521576) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702859460757) (lf 101164197019656) (lf 134702859460757) (lf 134702859460757)) (node (lf 680011) (lf 9002947947960004640806) (lf 680011) (lf 680011)) (lf 3162383)) (node (node (lf 118209782161559) (lf 112163608428616) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564827) (lf 135249326424076) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 1153056760107286632) (lf 1925351) (lf 1925351)) (lf 3490133))) (node (node (node (lf 2617368583) (lf 116557896908816) (lf 2617368583) (lf 2617368583)) (node (lf 1035923583082487942) (lf 1130538756467507222) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912455598217) (lf 8781388851895389683734) (lf 114912455598217) (lf 114912455598217)) (lf 139104127393965)) (node (node (lf 81000834017446539126980612) (lf 100066027552796) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 140750642962500) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 135255768875116) (lf 14295916691) (lf 14295916691)) (lf 1693418338862825528)) (node (node (lf 7748434236364146507923) (lf 1409068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 7674593206973476683784) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 9002947957855609290808) (lf 1810525) (lf 1810525)) (lf 3440927)) (node (node (lf 31337759301653) (lf 112163608428616) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 82472901722126) (lf 12685058205) (lf 12685058205)) (lf 15638241477) (lf 3285391))) (node (node (node (lf 40133315338245) (lf 7379454317788934766616) (lf 40133315338245) (lf 40133315338245)) (node (lf 92919941079177) (lf 15838961772) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 114360215797796) (lf 59928551661581) (lf 59928551661581)) (lf 7449976937)) (node (node (lf 112711552966797) (lf 92369580261406) (lf 112711552966797) (lf 112711552966797)) (node (lf 11678351504) (lf 1130534363923857512) (lf 11678351504) (lf 11678351504)) (node (lf 1761367) (lf 1153012775078117412) (lf 1761367) (lf 1761367)) (lf 9445872513900345000124)) (node (node (lf 86321931657349) (lf 117659421818926) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813353) (lf 9002893888271801679880) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353237) (lf 9076734940747651481668) (lf 16980353237) (lf 16980353237)) (lf 3506477)) (node (node (lf 253979) (lf 1130504670667014152) (lf 253979) (lf 253979)) (node (lf 46734412161093) (lf 1153030365788028942) (lf 46734412161093) (lf 46734412161093)) (lf 7986798631) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 6641530507245635469328) (lf 1089541) (lf 1089541)) (node (lf 999903581552459926) (lf 1130531059214909452) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117661167575174) (lf 7305649324896429572116) (lf 117661167575174) (lf 117661167575174)) (lf 7047028777)) (node (node (lf 110510650499205) (lf 7896125281440327368728) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611234443) (lf 1130512369261789222) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 134152767569976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852433461)) (node (node (lf 96217938911367) (lf 7379472340983537303592) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 1152999579059339272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295834777) (lf 9076897052742051069988) (lf 14295834777) (lf 14295834777)) (lf 3416479)) (node (node (lf 47830836371475) (lf 112162400469046) (lf 47830836371475) (lf 47830836371475)) (node (lf 516157) (lf 1153055654153191432) (lf 516157) (lf 516157)) (node (lf 193520556802128) (lf 9003056057440805912656) (lf 193520556802128) (lf 193520556802128)) (lf 3227975))) (node (node (node (lf 11074117765) (lf 98965710602256) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1130531059751780372) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 91269531746326) (lf 114912455614661) (lf 114912455614661)) (lf 7315693645)) (node (node (lf 11476787339) (lf 7822176177757792567324) (lf 11476787339) (lf 11476787339)) (node (lf 11611185293) (lf 1130534360702631992) (lf 11611185293) (lf 11611185293)) (node (lf 123709085556937) (lf 17181491270) (lf 123709085556937) (lf 123709085556937)) (lf 7986667575)) (node (node (lf 14026940559) (lf 7822320299542938452008) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 127552476479496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056413) (lf 1153049059096592422) (lf 2056413) (lf 2056413)) (lf 3522833)) (node (node (lf 100615985488007) (lf 138551887888456) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056371) (lf 7231862344203410636812) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 1153056760912593012) (lf 1876069) (lf 1876069)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 5829873772398985314328) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174565) (lf 16845684774) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638077641) (lf 9076626829067826954262) (lf 15638077641) (lf 15638077641)) (lf 1135037413930401964)) (node (node (lf 95118293049483) (lf 112160655638556) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745419407) (lf 1130534361642156102) (lf 11745419407) (lf 11745419407)) (node (lf 1744981) (lf 17181818990) (lf 1744981) (lf 1744981)) (lf 2072827)) (node (node (lf 29139004497941) (lf 112161729380396) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 7231952413996934955016) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321693) (lf 8781695115361749106744) (lf 6510321693) (lf 6510321693)) (lf 3227941)) (node (node (lf 1261038683667202056) (lf 698134917183275016) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 16980091037) (lf 108861181181966) (lf 16980091037) (lf 16980091037)) (lf 15906676901) (lf 3539315))) (node (node (node (lf 40134926016521) (lf 7822194189957278826520) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637749927) (lf 16375832692) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947084) (lf 134151425392676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 202317522370664)) (node (node (lf 7527046286980775231620) (lf 9297933719155262193694) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 140754334580840) (lf 12282405043) (lf 12282405043)) (node (lf 14430134423) (lf 8707691955289546227748) (lf 14430134423) (lf 14430134423)) (lf 210014640521278)) (node (node (lf 117108257235077) (lf 138550143057966) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655849) (lf 8707754990291166740488) (lf 3825655849) (lf 3825655849)) (node (lf 16980353181) (lf 1153055658179723332) (lf 16980353181) (lf 16980353181)) (lf 3457327)) (node (node (lf 1269899) (lf 1044920334828765192) (lf 1269899) (lf 1269899)) (node (lf 11953940565911115702276) (lf 9076842997451894620174) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15638257863) (lf 3539325)))) (node (node (node (node (lf 4630585349) (lf 6420178585559972954128) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418941878276) (lf 828747553117241358) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1646665) (lf 8781478922788425629716) (lf 1646665) (lf 1646665)) (lf 1049465172316979368)) (node (node (lf 110511187435657) (lf 9298122867041077215256) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053937981860438154) (lf 1130531060959739942) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8707854109071898083468) (lf 114362363281476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104664461493)) (node (node (lf 783713206245908618) (lf 7379508369780556333096) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322573461) (lf 8559955857719852957704) (lf 134702322573461) (lf 134702322573461)) (node (lf 117661972889752) (lf 7674674288259443916838) (lf 117661972889752) (lf 117661972889752)) (lf 3547567)) (node (node (lf 87421443301523) (lf 7527172402059630149686) (lf 87421443301523) (lf 87421443301523)) (node (lf 11584834534455200006170) (lf 6051198665889813790732) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17248821469) (lf 1153052360450097232) (lf 17248821469) (lf 17248821469)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 100065222246416) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 16845553686) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027399367) (lf 127553416003606) (lf 14027399367) (lf 14027399367)) (lf 68726792233005)) (node (node (lf 15944059559947) (lf 7822194192156302082076) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906218125) (lf 1130512371275055172) (lf 15906218125) (lf 15906218125)) (node (lf 123159329734856) (lf 134154378182736) (lf 123159329734856) (lf 123159329734856)) (lf 1112522164304265398)) (node (node (lf 14026940553) (lf 95669054717996) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 17180983304) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 1153029269094957112) (lf 2056415) (lf 2056415)) (lf 3277079)) (node (node (lf 6715326495144419672198) (lf 138552156323916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150015983770) (lf 8781388846397831544844) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7047258149) (lf 3473761))) (node (node (node (lf 13355786375) (lf 85772107743256) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999399) (lf 13154607172) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 1153035863883120662) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 909419)) (node (node (lf 95117487743109) (lf 138548935098396) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 1130531063778312272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262509879316) (lf 6789149506826970382372) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1711436585663037500)) (node (node (lf 46732801187861) (lf 9298113870836938735660) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 8707691939896383438856) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 9076870042139403075640) (lf 8389369933) (lf 8389369933)) (lf 3162407)) (node (node (lf 10268893321) (lf 1130485978969063432) (lf 10268893321) (lf 10268893321)) (node (lf 516151) (lf 17181032462) (lf 516151) (lf 516151)) (lf 1892455) (lf 3424633))) (node (node (node (lf 79791760605864921497911300) (lf 7895990173451506008088) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416524453) (lf 2097307) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 108862791794726) (lf 114912724082829) (lf 114912724082829)) (lf 7986913395)) (node (node (lf 17043571204103) (lf 100066161770526) (lf 17043571204103) (lf 17043571204103)) (node (lf 16308920467) (lf 1130537662861443182) (lf 16308920467) (lf 16308920467)) (node (lf 14430036119) (lf 7305793448880598712356) (lf 14430036119) (lf 14430036119)) (lf 17249042656)) (node (node (lf 117110136348821) (lf 112162266251316) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 8707800026287440527368) (lf 3825639449) (lf 3825639449)) (node (lf 778327) (lf 9002947965552190685254) (lf 778327) (lf 778327)) (lf 3277113)) (node (node (lf 10478164998020038606860) (lf 1130534357481406472) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111747289221) (lf 1153056754067488782) (lf 117111747289221) (lf 117111747289221)) (lf 16040911015) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p25302 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94e2fc82529dc33b842074ee788a2101a332c5f10fa61af42d984ef0cca103c1628ee58f323b5c11d4ee383d20a240564ee189de1af276fc0090bb2139420342bb89ce060a158c2bb05620efa76ece0f0f2913ee27d87689db700240088ed989d20cac0c34ed78f6e1d9a3c9c7930f113b5615f849301e53b4e39384fb8f0a1e6c20644f789f613dc2a64ed18ca63b3e2d986a29c4701ac7114ecd8bb2139473a4005808e067400280809d730d1475c4ecb8bda13c42074ec981021c963db87249d8f077c02d80aa86d3180402f841a86cf0d9c1d583688fb3173431047638ec61cc63ec87309d8b13fc20d4ec3801a00240df4ec18012070275fc25d047639f40404ebd8b620b5c75dc063049d3ae62f2805304793ade0a281cf068208f43e7c19d0eca1cfe3e7873e867b019420c4339867a0e8c19c4e0d80d6383275ac4fd08293ace22685cf0c35071e01680a5001e03ca0e1c1c70022070a758ceb11d6631c41318c909d67099c1348c689d632cdc597826516553abe01b822c86df0dec1b788828d570e0444046a78d5616b4353465b802603646ea46578cb616ac32b4ead896e159c24f4eab8fe61db63ea876c9d531a4c34b89ca8ee31fdc6f087870ee13a9e2ee82349d4b18a43324ea3816603c210cc3a70742161c10c4ea186a60d341df4e9f87ce0d8274ec14703813a6e2d485ab0cc93a666a48d4d0cde352a3c9c7e70f26103274bc0230552088274ac147030d201605980f28d831b5c37f46bd8d7a16c436047e18aca159c2044783900a1df61cf87870f050d1e1a387ff0fc21df2103c1f1040d3a4e14b80148ff7012c3fd46638be6198a748c34304793a3e16286669d1b17c42064e8b85b217fc3334e898bfa198a743c057081d3a1616e86689d070bdc1df4e8186760e5273fc03d030539f633587209cf7053427b84d490ab0e9c2a6483b90aa20ec348883890ab1a4c34b88549cf301fc3aac7551cef1fa439147a79cd21e9a3fdc40d00fe1fe63c987e70e411ea63fc87fb0f511eb63f087ac9ceb114c739c033080d39c62da86d90d121532737c4510c3539b62f9861c9cd7001c3a987e70e0d1fb670382248fbf144c38247178fda1c5c3dd85908e331c643ef4e698fce1e4a733c05b014d39961e286de9cc717cc30d4e61868a21aa72dc6d91cb5397e37286fc9cbb16f421683f29cb71a142a64e59861a16fc01382229caf1a8437740f9828e060a07ac0f5001603e26e8c3e91ba139562b683f9092d1bd60f783dd03220832294c6b10de911e61e4863f0dc5085e0f9821688eb11d429484789ca715442c646f189e61ed43a7418b8ae61bc20c2c6d70dde1bc434185d30b6902be0c2800d031502b605780090159394601e84028e1b004c008858902351c2e003870d0e1511fe05a847f01e5393e2c98e3d8df231fe6de87b88e871f843a14bd78b9e1002129c35504f60942090c0470092012c022804302422f5c61d8c7f05ae392c65682530c0632d43648c8d04e60d7e1aa824a84a7392c6568e4f04a632341af86c9196930de2df8220824304940238049008a010c71e8a3d179e30dc16b86050242107470a858907d2085a71ec12d009201140218e3d17b2320416b86051c9638547278cb906be323c3648cc09c9f09cc1aa82509c9b13a428e4e4b8bf209dc1274e4985fa0efa723c56d0935391617b83629c8700f40c34e418026070271fc2a105dd1dfe3e7877e9c7b010c7174e3b807e005271cc4cd0a9938de2ea848f081138d624484c29c67177401f84048f1f1edc3c74e318fd21d52717c4ff087e105a716c4411c5717dc20c4e2982920efa713c03b0662061a3aec4fd0d7d1c5638a875c9c4b005405dc1f70175387e16a82cf077d1d3670f874c9c47181420c47498ad61d22710c3d30409387e3fd87b89c3b05f40b5801482ef059c0bb8014840b15c41024e1b8c02107270cce090b25385e302841c9c2b1814129472d8fb21cb239cc7cf0e711f363ec87cc8ef7159c24b471f8e3e1dea709c56907a2384636b86f09c1f1fa43c54e0d8c0a09423d9c7fb0f65382e3a387ba8ed71fbc3b54e099b861eea3dac7190f69380e0f88e029c0f1e3c3db875a9b7315d46dc4e038aee380a702c1f303ee046a701c3d7040d38061f189669bff1a4c1e286e08cf31f4433c4dfd8bea186a312c5a90d75188e31185a90c4937ee2d485ab0cc537e638e87f48fa717ec35d47d18ff21fec3e8471b8e361f4a6efc3c71bbd37de37b8df59b7a1faa6f9c7fd1b8637a61e18de89be30dac1d982de8ebf1d7c3f387889bdf118c2a64ded8dae0f5432786f29bd7096c63c4de98ac61a4c37047478fde1d1a3bcc7ef0ef1379e26584de9bcb132c2794de381da08ac1614de18c760ab26efc5630c761b8a6eec2f71bb70a541e683be9bb307b42b181fc9baf0f3c0b885969bab081c10183cf030d374e2b186e09ba307cc0d382169b9f173430d4dcd8bb2101a3e3c7530cd71f9c3af46698cd216bc335411f823e003c09047098e121f1c2d347778df20b3440087d50eed372e2c186f88ee71fec3b94dc9828e00526e3c1f30431371611482909b871fbc3f64dc18ff61d326dfc8030ea31f0c3a84dbd8ff61fe26ddc39b055936e60f880ef0e930f4c103471d8e3a1d2239ac7470fde1cd2102c1f102e608122cbc1f1040916562cb85250b29) (q (ReplayFast.packedGroup 6 0x13c05881291d1a3e643cb833f0e62070c10581069edf111c0cb4f1793461e243358707047a050c449c33f0389065e7c681971ede224c61a49d182da053a4d1c0251f2d268668586838d063d8a488c5c507e9224e4d08892920324044888191134524060ca8193120126864e881950326268478b890e9f6706542074c4f89ce101a626cc4d0ce6313a7d8c3a106d51c3e38781089f1b3ec43118f8c9f630a347c64faf8a7a168a78cc5e50be23412188c5f50c41065e7d08311032e3dbc78c8f2b851a188a78cc02d1e3204e402e827501513c660f48c6d186a31a46388c670682097c7cc4f1787d2084a78ac3411f31264617c814e862331bc1888fae931317d478c497b92ea06644b144af8bea3bb2188c1e5032e00b47b78c6f03d23b3419c8f8d0b9e101c28a8f17186a300c6348c6718ee0d04188899112f612bc1b388370bea027478a419797a62e846378f6f131207947d78f9d1f4231ac61a80b1004a11ac02689d11096024c0438e25121e065c63687070e261e243cd8f2a9f5f3e84636842118d51c3e398870e9f5b150c24b4793804a3e5c2f187929f5709d402e8eea9f27178c02880250f263e5a628cc4d18921b2462849899f2607940f48ecd067226247d58c689c4b085429d8e249f57300c1888c769f53161c10a4fa7809e300c5d08c35028a00847d2c0b10e153e8e2758dcc9f43017c20b4e25842608541d583ad0a7a053c7124f939f1a0a340f48ecd1e2a17d46348c790d8e31da7c6cc6f1f26017c7c64f939f2631ba7cfc463017537c61f38df086870d041a18c509f2b11ac1f94f2b9e560fca7b7c05b1f2a00340ef81c1038a0fa47b78dc69f3b2f4c0948ba09f37178c2064f9598de3e541468ec69f333a3476b8ee89f2b3e544d84f9788d639727cac05b1f27105c7c64f919dca3a327c7c5d508093e36638842718d93e2e1d083629f13034400a4f7b9bf6398a7aec1471d3a07141f48f518b0e371a7a0c56b079e081a793c56b04053c2e084876304753bae16c85ff049d3b6639c80069d7f181420d4e6f8bee106a72bc1030e1519962fd86649bc3155c2c847df8ba61f7a6eac2731eb91fbe0248ebe8fd307c46ea47e78bd23d423ebc3c91bc11f5602c8f7a8f97079c76c47c98be63d023e1c5cb1dd51f0602b8f0a8f6f015c79347af8dae395a294c57f0a511e1e2e78e6e83fb07b40fe420f83de083a0ffc1ed03fd07ee0f681fa841b07bc106474b8f0e1d2a39bc7870e6d1e963e187c08f471f0c3d747858f861e92389c7850e251c9e3c287268f331edc3cc479f8faa1e8a3cec7d50f390e7e3f7839e8f031fbc3cf472b8fd21caa383c7e70e0d1a063eb86808b4f1f2c2d347118f92169a1cfc781073d001e38880068e1f1c3c00347078e0e001a389c713000d3b4637285d31da13e1e2d986529e3707c478d4f858bfa1052782c0511e093b6e0f38eda9dd3015c7744e978b863a5a746c0571d19062e36b818a9cb3099472c4e2f80d238ba3a4c1f10e91053e0fa814e840307c4100420383e2080a104c1f1041118c636d86308ddf1b5c37746ed8dae1bb2375c6d70dd508560f98214843707cc10d421383e6084a379c6d70de5374e1e58dd28a071804281425380ce094a787c0631e1d38560358e149bdb15cc6f64f83891610127c0c19f00293dfe09c80a49efb0c7c1df4f7b851204d40524f79826a3b8a7bbc05f1eeb17f420c4369888e13f41b444fb89f63ba27b9c4e91ced3c262ea8f089ee30bc46ed82f29edf161c2904f6d87ce37727b5c303030d3da602e827906ad1da63c287689eaf097c7ab4f6788c6126a7b2c349077d3d8e2fd86b89ec300cc2298ec69ebf02e408e4e4f8af6393a7aec251049e0d2470f465b8aea196a75ac6011d693d6e3dd87ab8fde1eaa7a6c2731e99053672d854d029a135270bc06b1c2d3d66164823a9eaf17947894f038c5a3c0a7aac3d1077d3d4e139835507253d4678282c91dc93b4e2f18ed29e9f049c03f4e778ba639da7a6c3551c193d2e03081c49e930cfc35e43578c060d5a7a3c6831e8b180c35c4f438f16020279cc1e31e713b160348ec48a0701a4281841a9d6f014c75b4f41851a187a79fc05f08313cf610581c08e5f1f9c3974105816204123e7c04b039a05141a284f10f9e3ba279dc1e51e7300bc0554f3789ca147a773c5cf09ce3b9a77bc5f71ded3cd62d7861c9e670ac40a0434d867e0d3411f82e9858a0ba278ecf1d1e093cc6794807c9e5f0a340564f2d8b96020a795c5a508193ca639387850f36102a793c3411dd13c960f2802f014d3c8e2fb844908313c861648f1f881a3c7608487310f2d3c6e2b882029e3318842d686b89e2f17e413e8f1588aa3bea39dc7e70e753c4e1a0823c9e1300e47844353865613a4354434d869a0d4c1584f11828a0672762c5f7088a3b12787c2d71c953c36162811c9e170d147658ee91daf3b5c3cc4f0989261012783c4910906153277bc5cf1ded3c162f4840c9e070b441598f01816e0a7a3efc6e50fbe1a8a77fc5f50c393bf62fb843b1df7173c3104ef9816604cc08e4e91809202162f78e90810718a432a4001810600040424ef78876186a1abc35704a13bd600f83f49de717cc3334ef19d9e194273bc6830dca1a8a3c5ce770f153bbe2f7834504793bb634186b89dcf00f47734eeb84ee1872774c5f10479) (ReplayFast.packedGroup 6 0xe7e2df801d0e461c84718866b186e088c24f83c105260e7a090c081024200021cfc5e50092127c11e82f507b60b361cf877505993c662558f189ed301947ba491189b2244227dc33f09f53d762ee844b1a153d5e2e88e6c9e9f0c0c1114f498b661aa279ec28b19c1124601c84910809395e01b82308e271c8439d866b0e460d040a282391cae1c4a78cc09107e51f2e22587ca9d3b177474e4d09807634223cbc5c90f2d1a1e3438300977b177401f8bbc9e2f00ec2ed833104653c5601c8402989f10e46274f138bba00fc2044f0d803e020277cc5b30b561aa2772c019008a3d3a76dc4ff08723afa74ec03f080d39f623d84871cef13e427a854c8e731ce41114e678592127a70dc1cd0101346e13982f29a2f139c7284d158b9e11346854d0d807a3e8a685c0391f052f061388bc09a130a142e88d07864e08ca67fc30f19fd34160348e2a9a0317241f944418bee110267fc5c7044533ee2e48f9499e317a46784cf7889a187a678c019025a1fea318c4610c6133b62fb861e99d70bdc1b247398e720582674c5eb0475338e2f5804902560b2403f8e7d0475338622b86228883110419e46218bee11143104c77826e0472639cc6d1baa16a4119823106360abc70f83bf069e092a636c2b5064208b2635c605049d314615783be8ff3011478287f900f9313602e80aa98971c1c624c729019d311e0ef8e66986b00a418682229833014c7894c178b42131a60ac5db0465304e17b83e706c9300e2d4841897cf039c24c41a38346053a0eec05b03ba02aa143c287006201745e04be58ba208c25e9c7910e2a088a5e2cee5081d2f062fc85d1177b094412782331eda08c25dcc5dd0465113e019844f01512ede2ee823097670adc1184ba19c620dcc1114b9f80ba09d40524a539c62088a4d0c05f1e451d6623384c28e731ce43ac489380661154054480982e20f3c2ba85968f97122c26447a785ba3be23cbc02b07ea088c26b8f6a893f1794130823a8933126429a849e8f2719ac3988ee90026224a398c5f100ae19ac786823a8e2705140e7819a8007000c5e9419785ee0cca07ec603049d000e001819718de03f4389845d00a2107c7b48c790bda10343ca8e0f04f20174638845303d231ac4d189a117411c4e001819708ba31a463886c90d9631e47a38c768ccb1e9c206434d9dba3c120e3c4eb0811050e6fd8e6c820f17cc5f140918f1239a4746400397a6065c22e8091032e000c07e810718ce31c40cb8453083e31bc746879b0ed21e542f88051028604940948f9d18d630d40e3802d13423d5c0088c690f960d320a1c19708a6107c6378e8d0f2a383c63589a3028604e45d04143832e107c6378e8d0f2a383c028879b0ed2114c63589a30be2050c6348665005e029476d834d94a2294c5d08c770d8a0d3463c466598de071e7078fa7180600a472e846708d2071a1a1c4691cb9050e12f8f9906f22022083cc6700a2107c746879b0ed207a41a18c7081fb065c2238c6c800702440cb841f18de016c0ef89a11f3a03f40288bb7000633943c98bb28007065c1f6805118de016c4d08f9d083e17c474687950f2e1e6c70787310ed21c4c0a185bd0cca041c0018e5d07ea11a426b8bbd0a3a3d745cf84d9178a397c5e04bb7976e114c6704bb780a2016c4d0841f0be23a343ca87970f361cc43b4871308a62edc0a18be481fb03f42238ce281fb03f40ef805b009e111c6828665177103f622380fc97cb02c408341c798e60afc0e34be38b9618721a6c34d07252eee7b683928287383c027820b0382070c74e8143067e08fc081870b17762edc0148b9e9777268c0108c148e27016c4d08bbb0162041c10581c11d3a050c60c80210e252f862b486ea97870e941034bb580a63d5a332c0b1134600943328788934300b47bf46658e5e1c1c08381431e790d0e6348f5718690246146809081fb114c67f4091832e095420f8289012203f46728cf51e2a111c68240fd81220a2412a8197083e03f45f08be306823e642238be481fb02440cb8c6f01fa0a2460b40fd8512095420f80fd088e33cc3e08f991e9233ea07ec04d083e3d5c3b387991d1a111c36486731a1a1b2c4d08d0881230a240cb8255083e02445f08be717c6111c5f286c91a2a3e62048c28904aa065c20f8c6f01fa311c624804f0122312c7cc8c4d067e19941a140918512024470d8c5081fb0a240cb80910146028404d8255083e2ed47b78bc3182634146728cf51a0201447468f191f321e543cd833f0ed2071411d8143028e3064014870b01fa0de44084c1398de304c60bccdf0ce61b243658ce919da1a0c6754c1384aa31bc78c8c1719e633c474685bd1f321e5419f8e0f038a004c0a38675182633dc01482bf1a2d305e027825518de346c0e2833f047a1d9c60b87991d1a1b2433a8d0d0d96343c6838f731a15346e027825518de051c60b823d010a345619f8d149a2f0fcc23380f29a2b1b2c63786750d7a346c68a8e5f1a2d305e3b087671c1e1e647468cff182e16f401486c90cea0fd468686cb1a1e341c26b8e771a152f0e2298196977f159c24a4bb58512065c04880a304aa107c6378f6f1f2e2ed42298bbf1e2e338c7c98ce0977f2ee45d980510fce3e645df86c9067e19945e14f178162013c78c8f8d19fe009478b4bb599e6337c7c68bb49f2f34146728bbb1f1b))) (q (ReplayFast.packedGroup 6 0x296c535826509b1022e0f4808a8f8717e43e144d989b229422a3c2c912f623ea045c25509b2022c0fa81f3147a016c0df835514a2025c84844d9806213aa04bc45d0c45022e12a808b002e00cc018802d005e025c2d585af09b20a8432386451412294452f85c91446299c2358547044a1d6c3c78d011346107c30f8a6a8a8f28b418183131ee629da26cc08b005a00bc018803304aa288c2a58539092e195c1d383b50a8e28245288a5f145a299c2358a7f0dca0cec27684d914ed288e09f900e943b172c32a45418b9633b204bc08b04aa025c056841f001200b417882c51412111c22e845914c629ac7028a6700aa178c50e81291e3d025e045802d005e00c401982550a96150429c813f012e125c51185a90ca23a0437285a3072a1ebc2914e81874e0ed47404a23811600bc0188255074e0ed451185d31d01288e1d383b50ca23a0434f83948117022c82f47d5874e14e432b86550ba61bba045c255011602b420f87d5211a017484783b9075e424c08382df05da0afc533805f00ba288c50481291439022e02e908f04aa022c311909394a2424652a825b14d5423e12a84eaa11b04fc12a900f88b202b2275c2b9201d062627581888e73171c1898738a1171744141861ea1131d5472c50698bb241a2843c7c704414216212840c827704ec841c02d0151398e21d8e62a10317240158e799cf20882635c2d718d5263612c807e89b30c4c26c898c9e170b242f58f0aa0ff14642878414a0fb160c1074f218012048a635c1f703e62bb6031812295332b741308a98951b158c1e586e2944728745048a6314e6295405885e900a23c82509c06b18d5281e546826715d9276640d8831019621324ebc9d913ae049c09489f493af275c0958a1293b32764503812d144541ee1b58392857707d40f882ba9db3160c7f28dbf0de933c62148cf082c33b640b050798b96187a83bc5e300a23c7a779c6291de541d62fc861ca0e7383c385815507e141c63c583f0a0d3112c834427b8bf209ea837c5e90ff509ee13d861c9f7b172c7de8654a0db17e48365029807640a278fc0b11e3d41b6138861ca0cf1754833506b88961224834c4e50801419e24480829d1f3a3c11d50658096103a0c4c331031141862ea9060a0c7175422590618912101282fc1f503ee00520e4c2c912e507060fa83af076a07cc0e081c903c20d8a82cd0591d2d3dd621f8f74a0bb011c0e6807aa0b711bc21883f2a0b31d6c3928120897f168425f4eb38be63aca81bc57d206d415e277833f1e23011c0e68f10a0ab17e4127505389fa0d923d7c56f07a21eba5dec60500d62ef2828c329045d413e06581fea09b155c7df504b9c0600d467341b9836606e400a5029866240a234fc69d0d3e16d2824c57b1f2a31fc2c8504787d216240dd8216a08b16c42d486a8a0870fa40d38212a08316240d48214a07f16240d48216a07b0fa40db82128f8b155c8198e0b0b2104be2ca812f0e6f1cdc3e2503b8bb23434203903981d6082281bc20f206b1d342c85033878e030c0ff5031884210bc5ac502f885e10b45c6502d9ae22dc42198d72a05718ac232501b87ae1bba801c5772005339e2bb901a968f2d1c688826119cd40a62ed8234a03f15dc80f502782e63c6a808c3cf202111e62a98e1908f13fce2c08ff2a04b1ac46f250238ad6375a810c7ff0ded407e0b8901aa03b0394701501b87ae165a80cc3d71c0612340c5501781ca080a80ac4d1029d404e031824a8a07140c75f83629fff3ffc3f84dcb87ca372a155c37d05551c7e38f86d486330f0410e837d063140460b882008cf3129c33c500f8bae08c27a4c5d31e9219522afc55f0dc5403635982f50f061bda344c68909a9402e35890098da23e7437b500780ce092a1cec5d7045d0c5623b852d0b190aae10e82ab073a0c52802c5db0bae1bca156c2930559400e1eb8e10a003157c23c47e587ae08121ccc399062d1c7e38f87e49fff1eb426f4ffd848e3a7a7edc57f1fb51fde3fb8fb49f2b15ec7ca4ffb8d661b427fcc3d301c608040b1816f1efe14d404380151d263fde09a80ba8f53132c35884df0f521bda7fac5811b7a3fce1f28fda9bef16041f286b11bee3ed27f7c0df1fdd3fc633086f89fdf034c00a4fed85ee0cda7f5c53d09353fa624b8fe78baa101a7f2c5831f293f8e2b486ee9fc315ac3a48597006a035c0b180149fbf15ac2cb4fd987a63f623f1c4cb0aba1a5c0af86d509be1e8e3d187e29fbb133c0a747b18e961ec27edc6b10ded3f662b58f7e9faf184c33e4fd59c0615dc15f8e109fa7038c7014fd181c608020bcc179066d3f3e30986ce9f9b198433c4fcb8f4a16327e4c55b1bfd19e633c86f89f8f161c6e84f9387d63e4a7e2c3e50dee36fc1074fc38c0210527e0ce5b0d513efe0ab81fc9f7b16bc30d4fbb8ffa3ee66e18dfe9d873b0c7634fb78ab61a443704fb58d22374a7d3c17f0b2d3e8e3688f9d8e321ffa7cbc6b70ded3e561ef86b30ded3e4e0898f509f1b11942a64f838fe61e7c23b4f7f81c6081a3a0c7470e813dce2e986a50b661942629c18d0d5a0d925a6c56b040d2c9603484169647314c592805700aa2c8a592cc53169a014c5924c53808e01240258c529edf00c4118400183a630d43aa80009b9301846e44f6b8be208ea7aac6a90d460bdc7aa4e2782920c023bac4e91c4d) (q (ReplayFast.packedGroup 6 0x5a40bd8014a11f1a34368505188c64142846c3b3074a0cd2842c115002941ee0b28014a0f30be400a50758aea0822830c59720c2081a836c03717c941ae01b8ea2a0c300d4079505f840e165c01a8804a0bb040410746bf8b5a16a435f50599f2e0cea828c2171b8e413e030811c98a30f3418d8c50a07700e4204503380260712246c57519861234103501b898a330a807c05d04953f8618d83be9fab05fc1044e058ae23812318c2990c613f161f483be976700dc5d94ec9879e3b227dfc1990b0208322afc6390abd3e9e2b190329f2f0ecc1614f9185860a541784f7f879e165a389c0530e253c661f18fcc98e712c478c426d84da31ca42ac57310a93c2e0278f0a9ee7008c82c4f1d80a23c7232dc00b0cb52ac62ec8ab0943b0f8c7f845c78b8e2872731c5cf1cc53dae02590849e6b006c82e4f1f8b063f1277fc3d51fa93bc61e18fbe824300640904cf78b9e33da733c0491ccd33ee0118cfa9dab00e476a4e3b878e38ea635c58318d52b0e1ef8ac294c70f2c5314d018056340226cc27709b13b6e02b8f6a922300a44884ecb87a63dfa764c5711f4d313e01e8c4e98db09fc6364ebf80d23b6a343c0551d950c7e18f8686838f17640e34bb7807e2eda753c57720353a960358ebe9d1f00fc75348558dae122423d88551c213a062a984a70b2538ee2b0904e9c33081c82580f29c0b165c10380b31c3937860be820898d70f9437b4c358ab605641e581fc95bb090474f4ac38afe3e5a558c4010aea40ea528c56114a12ab61e98fe0954f038c8084a9d81ca409a54cc5791bc11bc6378820c95230f3c1024a8f816200840b04a898b02064c1064a878b222a0e63f86f694d7069c1f4836094c7158c0ff4a5f8aea081a52ac64f0315294606281fe947b00c414084ea946b1204247854c8d0f0524343449f8092127a516ce0f1c621e5a0e3c03d038d289e01585c907e9288e2e98ef0943f168437d4a1d8626088a50ac5d520d5283e164834512c528260048418940f3b7c20c49fd84fe0cda4fbc061024527d62e4802b13e9205e02b88168fcf015c3f349f592220c4c5e949ed8be2015c3358e8e93d300ac2e4822084e309c4160480b9016074c764875a902f17c47c840018b920002405c5c91869201e403880b02b2205a403c15f02b6201a4f2c7530e7606724ecc7c7186d25ee2de83f2886f10dc83048fb9c321b8a160c037058114e6528825914a90d5e01f84ea86a729bc045c08b04aa152c29c835306ae23ec2eb84eb057200dc01f8497143a275c635897a93af28244fb89e904be27b24bdc35311f60954275803f006e005c004803b05720d5c0458eeb12f627d44eb8aad04d22b724ebc9d7144e09a450f49d793ae152c29c849703e201144ec8ab1142a2b0c51a80b108d610bc0e988e100fa41cc39149d993ae152c29c849703e209a4507814113b125ee2eb906c91f70d5c045825513ca23ec4f6897b13fa27da47dc25501160d5c4f288fb13fa297a47dc25501160d5c4f288fb13fb172c83a49e5950627944f4825713d90d5e0458255075e0ed44fe8a0706ae172c77f86230c3a041c2fc8a2d20be288c030836b072614643818a86944709541dc83af144528b61dc83af00123814511c2df05e1281e12a8a9093fb0954516800909d60d4c04589fd057e281c2e58eff0c4618742fc8a87075e0ed438181410a32018483d4a0793fa0afc12a8a2d001213ac1a9808b147a288a4fec255145a002427583530116298c5118ced13ea281c5358c6f04ce2b724fac9f513ee19cc4fe4a6394c609541a9854b07720ebc29c85cb020e188c30e84510bf2125c09982df05d52a1e5028a8f04b22a9a531c255145a00242758353011607c40fb80f7147a288c2e58a1c947b018c0a04a2d86a6022c12a81f503ee28f453184eb057200dc71d8a2d143a1954314814118d6278454c8a7314d719cc5354a1d9e6a2872531ca3d06a6022c12a81f703e6298c311861d08a216bc82f8a2d0caa0b8c15f8a778246050215dc03d0575298e0458356947b022c2e585d706ad288e51e8a2313ed28b62a5853901c2125a3eac03502810d5e53189e086a709545448a9d1d020d5c22b84b9097a28b451e83530b5216ac12782e30e061f521a9ce8104aa0d5c22b8a9d145a28f404588fb14be2a2425e84b9089604f41d3853914ee0b8c12785b10b5e417c1a9865094ef3a041ab8457153a28b404588fb14be2a2425e84b9089604f40fa83a70a7207dc32a8657002a16cc1a9c04106a629da516ca8906ae12f425c8457153a09541d385390bae0ae432b8a2d20a229de38186ee86af3a0454e8255150e175c15c8ce104aa29ac130826914aa296c1ab905114f61b1453b4a87953a298c54e8255150d3a0654e8255001213ac7408a63150f3cf45434e81953a095400484eb08ae298a676c5ff05b23a9254ec08b13c12a2604589e104aa2a24548c2b905e528b652d826914d528265048a2c951309545318f3d08ae2a1e26c8a83950e098c12e8a82950f2a4412c8a8694c729441338a6a94bf2ac41338a8691f709a447d4a3d947a2a7412c8a88947b09841338a82945b2ac41308a90944727a412d89e4941309a412e8a9c92f7099413489e491f727dc1318a8889b317e483c42c18bae0b04118408b91f6022c3e18a548117022c52d825504ae136247dc08b04aa) (ReplayFast.packedGroup 6 0x171a8c6c5cd04f541361e1904ca3170074637439f84c20e7a3c9c0610f251ea62bf87a8a01b0f7c80642ab87820aaa47dc55511f5140e0348502a17b07c419390bd19bd46261f1891a9c7b15ec71e8590a30f13fc8ba5185866a3434199518387921b828c0c3c703fd45761e3915ca2ff2b0c47f40f7801e002407b517da092251a8bdce3b128d068e0b281a2a2b3173c8ac51798bb210228bbc4e5066d44ee080913a9bf337e4800517580d2106a8b9c00f001203c28b8c6050b6945be4a3909d12a545b6219882899eb124c67a5147a28e100a8a6d14d09d945ae1e381fca2d30f443794fcb9f96200a541ca830b25459e1d583a1066903ce009800d01e545962378ba6a2c7052c0c151618aee1bca8afc45f07f616d205bc0b7077d45761e589549fab0f3c7ea42f9899e0be27e2c1f31f89456e74e82b7093142468488596a2b300e420351578aa615444dd41a389a2068a849c1af2171134e26990929d9f38cc2008e510bb20ce270cc5771c0602cc70c46598ba63b3c32c51558b9e101a8a9c5550aa2272a8a8c03d0671238e2ab85530aa2238a8a3c03f228d234635988d0a29f0f4434f86f2950f15ec54346d59f3a1b528a6ce330671452e4788e3b11492746070801485f30be44e84f6f8bae3dba0d1c2f9034543168628c68a0f715542ab855111d940ee01a907aa06b1d1c71d4fe198d20aa46494d218baa100267ac5d520752f660ba804096232c445ec8ba7024e2cd25ecc12902562c225cdc05f006202a2588cbd9173604b45884ce58afa40d41064cdf86423f825a2c947107a1f144654b438af216425a0cb4519be2d0c12d82671681337e5a2826904be2d025a1cb4304c2337a5a2cb4519ca095c1318b4099cb348412c8b5c968b33d4672825d168945262808216a28f0f3401c803d20b145162d884d4a2870be40b2814ea28315542a989bea27f41e41df513d8b6216a43514a5f81ca297a3a6c5930e9a083a89dc3e1206d44e62f58eb6a1c314cc0a75093a1c2424a819c00f2065427e252909e89e713cc6ff50e9a1d2200289bc1ab048e0d9a5e4c57703091a962ed86a49017354c5e4812d16c906fe00f880a823304640df513581d205bc100435986b20e3a3a7c00b0e9d046e0058009023544ce05290ae8233004c0088118a25b339c0b1912d208544be2ba816f225d441e0d09106a0eb0f4c83a4de18ae20f4c0748de0a263370454451258c764492897c0eb040544b68259084a2570afc1774e718c0239c2894c6a719b5414629e9050a24f056c6f351258d261b7a86ec3e521ba3f6a891c00b0026061a890cce72096061a887c0fb221d29561ea8a54a23f0f541df511d8bae194288dc0130022047288cc3ff0081445e17e836294d7065453551018ac6440288acdbd1fb544366e08dbd20fa372c07d910ca2270e3c8525111898a2e9a887c18d0d5a19746f8510d8cba0b7a34ac6330d1a1bca347c68f0d2a169a18bc697062d442e2fb85b4a1b30fa486c5109848237c2883c2fb15b929ae1ef86b7068e2b0a3fbd043034e1fdc53551058ba208ca6facdf51fb544068808de89fcb0f0c2ae815f03f93efe1ee8fbe9f77158c7dd8fe4a207099c6ad4bb9807e2ee2880c7f50e3a3bc2052c00d00220292862d0c5192143fe01b803506652f1e5e38b5b024e2fa24fec9fd067542b687b90ad01e543f60048182a1f700f419950f9866e00ec19a50f7801e002407950a18452428287ac58307ca0832879c3d10d4215bc379507d87ca41f2878c56d093a150c27650e7a1ce00c419950ef84be2d52279c52709e543b614d80d91f3d43ae2e98652a1d31c6c33b4eab879218ec3eb8eab0dbd439e19990e1046143962eb8652a1c706dc0d880149c7315b471c4b2d966e2cb412d8b2a8e9f002408e417b8aea0f3c0bd41d58e9e1d0c0ea4e5b9cb61a8a72bd0e11cae0cca629c58307ca37046de8c52a1c30ccc2ed83369f8b0bdc7e250df805e060a86ec8030ea22a220dfc061037d436e2348d008e9705643a550d98b1206ec10d50d78c021aea5a8c6b50996066427942cb846e0b2a3fbc7f706c92d065a58b4104ca2d4286ac12d162542de85b8b2f18fa09846484eff8e063bfa869c52b0f56137a868c7030f5d11de23b852f09bd13262648cc2a19f132c378c5810de143363818e108e6b1cd409847418e82075a863c55d218d432e024823ca19315dc70182bf0de5431e0ac81fca18b096c63e4ffd83563ff2861c2b906694306007824a83f703140fd50bf8a7a035c05d4dd98796376285ec5371efd42ee2118b72a1730bdc1b050a9805a029a75dd0a916a91fde3018eba8e970f2c6ec874b0fed42762c083e51586066484e50b7a16e097c12e8b36a16f320c1348b2ca16b0f8c7ed50b3863a0efa858c26518cd2f3e0318067179d36fe1f08dbea15f016c0e250ad801a071282ec02f067136fe330905d1b7e372a7eac5711fa942ae004824aa1532d2412d8b8ca14f0be40a383328d831b045404f97879a3e5c19950a58e06326a851c3ad058542860ba8332a13f184433e509d9b7e0832629cc6b18a6083284dca7f15023db27f5c5311fd5153e2a78dd6a1331b6c14c83bea0bb160c82e4f81834a3e0283ac0ef20e9425e0cf8fdc9ba7158c1e58dd303f9421608b908482f705ec81c4dd39bf2374a84ac067049d424e3518336a123)))) (q (q (ReplayFast.packedGroup 6 0x280c50789fe8d870e442188a4f083e292c36c86db0b6a17f436189fe949700145254a4f872210c420f85db0bae16a42de833d1806010c034806b00be277c4f589fb1402276c2f2875d13fe189c1648a4d1466280a526c67f068a169c3b4823e872321ac20f839113f2017c601800510d60e444fc841f00be292e0188b9b077615241db854504623b1c79d814f002a3fbc7fb486b8ba20cc21c8c42f083e001456f886b14662bcc7178a4b149a383454f83450eba293c032841707da00141dd8549076214dc09b840f0986131c24e850f006e0adc75190bd0721293e5148a9f07760ec457782df0592258a526ca3307620edc711836a90d7107c7178ab3000a1b641d886d7076e292c0e88a4d153e0d8412e834110d628c457986c70d622bc449485db0a161a8a526ce0d20a63a9235dc04703a21aea521c01f0685290636d86d922e128ee2739176800b09ac0024a378db23d12002c27f000928ce36c89fc94631b6486b49fd8c0213f435c46a58b7a10c477a466d8db619b20c7c18f0e151a0e36c86d706521a92002c005050629b2084c049024e042227dc5010d710cc636d86d92215001652e8005066213ea2fdc037056e16e6099880489f70a043648a030d961b0c50085010d0627fa198c5fb14ba001412a86d90dae1b2436589fd0bb61a8c35284d7066216e427d8a2f08623bd43c487910cd61c9c51885010d7a1ae419f85df0c02432c54b4a31954a28ec02481d30d7528be36d8549077a14fc29b8acd1ce22afa2dcc5bd0b72103c56344fb8856012c12a80050bf6297436486cb13fa1b6436b86a50662176c35184d709f628bc54a801b03a6286e7a18ef489f710ac02586c904aa286c2f191b90a0213ec35e4a1b89ae095436b86fb0a0e286c19f86bd14f9286e77487611c1e3bd453049fd8db21b5c5818b050a023d8c57f8673143e2b8a2fdd1b10bba297436c86d7143617ec4ee83a9076e28c44fe8e8f057228cc3658afe94671b2c3378afa9463139c74e844b14621b2c5714a318d9619cc57f4a1b94ba1b248df85dd0db21b5c4ee4189807e0622508c66f199d283636b86c51572139489e49ef803204b403f47c18dae287a002c3b1076e0d84141800515661f0455d86d9081e1f4c50d8ab48f830a0400289ef152601245218283156609541d483b71d721d9c39287c1141a107c218842b15522aac8de8e8f22ee3a72506c6c5157240a4518801b1c351f06141800515662a4c12a8a431d721d84707828113de0ae415b8ab51422283455487c1083e3a7427291ac8f831ab43e0875d143719bc55b4a0d803216e482d446f88de0fca002c283000a27ce36b86fd15ed277627286a2800b1b24002440f8db61b5c207475d8db63a22361c6db0dae19bc4fd840f85724392002c283076e0ec41b0828104aa1b64002840f21ae280a207c6d9081e435c552440f8092103c3008af3149e2ed40e887670e4a1aec5668a1b083e3a7427291be8d7710c4786440f8db61b642da85db081e1d748df440f8db21d74579400585060edc1d883610502095436c840f236200148e191c123561b0c8d784ef0d7610ac2188abe8d770a044ee89f2800b2c8c36c80050d76280a002ca33000a2832519c6d90d76293a002c34103a200143db8bb515a5001636c87650ece1cfc3928005010213bc00f86c31599283636c91b4881f0a045918283076e0ec41b082550bbe103c54f89eb14822a5c552842b141a1c847348ee0941b074421581210102283400d82b7145e40a4551440f85022c8c1418255081e17ec5798a03149e2b642158bb503a21d9c3928a1b824202043658a1b00362c0c15b90291475103e1408b2305060edc1d883610c0e28cc1a089df14961af4523842b0b52177c36c86d709de103c3ca8e0f0d96293435184e509ae29142de8ef49467177c141828104aa08f43b287670e7e1c943cc86bd09de28dc5698a4713e63adc0e88a33000a107c21891c5157d28de1408255081e107c4ee842b149646ac75b8e9d09ce28da4eec41f050209544fc89df08463adc4f889dd238b139c74e51c394062b642128acca38327ac54b842515291f065498a4315561f0455d51bf8d962c0a557cae50d922aba8dec5dd189d46ee2878fa0a3732af43648b06a36f13fc5924ac19582109c2168abe95832b442118ac0a36b1aec552466d8bfa19b28d9c5a90d7146c636d86d90bba16d2551c6cb154546be2f185e5152d46b63628ab8a3572b4c562842513f109be02e803104de02a247dc4a70c7223ea7d6c56d1f5a13b2633cb2d04ce098463351a98cc2393a8d3c3c90c7623ea8d2c1591bb21d567058a988323064437a837103a90fde2e483f6876b1d5467f43af876a0ebc1b051a388c2126a8d0c059014d042605882c9021141b6141906c931b00744c6519f856e2eda836c2b720d93a1e2f88e868bd317a4384422580560892320c6270c8146762be859318fe31aa841d17321051fb62bd8a8287ef1fb41fb4849895a12cc42450fd802243f28cdc56b0411089e1e6822720b129ae17a8a6a82f30bdc1c38178a333162c38151978bee10528cacc7f0b29464e2ab881a9fff162c3818a548f070a4c3c18a1c8d333f2434c8ffea3230f0c0fe518f80c64152864c3e3150d2d461ea90c88ac316045a841fb8ac207ea32dc1f10cb5441e1c49106a12f059c84b45c7804e) (q (ReplayFast.packedGroup 6 0x8224efc575202d276e6468b2f085632424e7c6b11be631aa4cfc3e31c7922de59f8259191122be254859290d70fac81f48698a62165a3e3c5eb18310fde01583f68ebb0fac6e347118f8e33fa36dc43121751a0e6fc8e3a8cdb0e1c849446d88da328a331c4330b7a007c1f9878b081d194622d86228bf70d3c7b245e78b5216bc32a45db82b6055c45b45c1924222bc0ac88688943017479c446f824e01ea207c045025610cc03f4391808e0e421dec66b1cd23ecc11e43bb8096007473c4391803a0744131808086d31a840bc4357879218ec2aa86e2866f17042374311894e273a160c1451cd50246210809121b5072601583f4800b249c0e480050dae27fc4f88a031e25001600281c906ae29c425081c90dae0b0422889f11e26144c37d867515ed0b0625089ff03930c440028391058229144358369039218140358a410b6e176c775841d09fa19d45628af115de2bcc00f846907e6189c2f3867f0f1e1c420e4c369148a21ac160839109420cdc18883bd158a2a7c00f85c108d201241f987890f221c9c207807f04ba2acc3418af10eba2bbc0e485eb0bf507265148a9f07760ec40e48aee8bf72b142e085fb15de189c384867f14662bca2fdc2dd0cd9103e522886b05820e442508337025604b451485fb142d0ef6510839086d3291443582c10722128419b8311000a1b6c36c83bd06d22b1c575801f08d6286401b840f15f217f42da85db15f619445508261009217ec15b8a2b045a04ac03f87231c1e24443658a39064e2ad2328c369148a103c57c800500d63baa207c369148a21ac5758651081e2a82328c36907220ef4563846b143229144358aeb0582007c25083370622098467185fb14550ef61c884a1066e0ef45008ac6877b2914435839109420cdc4ef82c1003e0e4472e87890cd60da41de8a450582194455085e5009208f419f86b31462333a328ca45081f29042ed8a2e877b2914160839109420cdc1348a01156a1a0c51742c185821944435839109420cdc36d8a0115aa19c433142c18ca229941c884a1066e0ef452382c1140227ea1b4c3910942287a160c65113b600c41c884a1066e0c4400283b1076e111c1b4840f05823b1c706846b147e267c52b834514f90b060028a710582282a523c3bd0722128419b89df94022baa1dec3bd14d9103e02f844706d202ac76381e906c90ef633a839083930b7c0e44391877a0e4420789de8f831b5c37e440f877a103c1c8c6510721103e20783bd0eba1f04580440f877a19bc2074a458ca22992331c66315ad28be57d86c51466333a207c40f0f822bf2512c443027e2e6a4edcac70bae276c51743bd8ca22b444358adf144a1944568886b15be1b6c2a483bd0a7e14dc2ed8e710d062aba512cae30d8a28cc57246518ca21b0e4938a688ca31b6c32886630ca2298449383371442280457586c3153e170418880051bf63a345d98795142e383c2374a21924e0cdc50086d70cea1bf457e4a1f866e2802328c65114e9283e05880ce8ca3249c53083370ca219c4500867315d5194636d86d90ba216d42e88311000a1b6c36c86d70bf219443388aa11d1a1e547078bb31432009423583f107e6135c2e286a315f528360288f9a9407144c37d8ae888df00942374a018db61b5c88e49fd9cd227ce2f18f6a93c7012c00d81d30101249e3e08a808f9302940c346c38db63a2a30fc03b1a0d151e12e8e908a8b1e241d4ce691ed50e463e08ada862327f418843838be6187a19bc0050a9214dc24b82c109290c4653683910622299421589e286230e4420f800500621b0c188910517720cdc5698ac10efe017402d8a4707522a5a19bc391000a0c445dc8031220a27cc361805b00ba04fc19b842314d90cde20f83b1076e2b1454a8a451dc60e0c554431187621b0c02c853f00b6086c02e8391083e00141dd83b70a8a0cdc49389ff13e6174418887c906d6141416f8a010842289454d8a490a8e2b82500c3bb07620b7c29f821b152a28845228547159127fe4f88e3293e72b044f94927866e0e4449385d10bba2b045694927872228f419b8031083e00142a4853704620adc24d8e331582188c5694337883e001419b877f827e02b219bc391066e1dfc4fe8ad28eff1b0c02d8391148e017454b800507530ec41db838303d22aaa1c1c36d04be0d041b08926866f1b0c0e5830300b601744ff842314020db43bf838307520edc19b8a448eff0ea41db8a95066f079419b43838682097c5da87650efe0e0a500c3a9076e07a40f28aa9066f3b3419b49ff94da27f620f80050c4527ce562842115bd1b0e002841f006202a4361801301560ea41db8f3b03d227cc7f78e57045927ce0028031083e15241dd80a91fee1b0e0028031083e0edc2a289f28723107c00283bb0a920edc2a283910d8600c45cd805f027204d405d89f3802a3b1c79d814e93e300142a4853706ae467c24d43918722277e43589f287230e4421986d713be46c44f886c90d8a28343418ae3143e2c124f8c53f0a6e1b6c2a483bd0bba39c436b8ae5143e2c1a4efc6d913b627f456649db8d921b14554868315951b0e1c889f10bba14fc29b86db0a920ef47388a0310d627e420f8e9d09ca1b1450043918db60eec2a486d9077a14fc1d88537076e0e442188a4f148239c42da85fd0d8601a4032805f13be0dac16f89db13d6) (ReplayFast.packedGroup 6 0x38c4335821f04463a5c15085a5199e08ec8338a48887710ec0318c870e6212422a0c4510c4510ee21d849198f2114414186228877303c21d8f0f190d10ee4498b3d04b2124465a843b1cde3da422084ef19aa33042f58671199e15041458c991d6e1ce627f8c428923224c59e8259004e173c53d8a7d0922330409b8d15089a2ebc39c8ccf1d2e1d4c3358edb058a131c08e859900163d9239cc44d026e38d2248c893167a09642488429024a04cc4c6906f175e1c8c66a8e3105ba3bcc74b8cce8e63224c59e8259003a173c0048061188611447738edf080e303c66c84d7039a051439c449195b2331c4498b3d04b212441458c990e62107c2148cb51cde3da477384ff09de3354607913918851cc656c8cc709220a2c64c8893167a00740248259099e02043908e691dee1c367468cb4899f074c7738c0e89232b64663845115b2331c4498b3d04b23fbc2e78a7b14fa20a40968baf007202cc2488407080a005424184cf0a9a1c347378cb50e621d4c77384e5181e3fde2e38cd89fdf173c21486211969224e02c8135051a224a56ccad9175e02cc0998ed50cea333a56cc0fb14f23fbc59e8433025a19cc56c4fef80b204d4229803301520a2464c8fcd9d9a3f2e3658cd8888733042218cd49f73139c2cb4fb384d22cf27c8cfab19aa32641328c79147a28427c4cab9037e3dde5d78b03181d3dbe1eb916095ff0854109853115fd3d9620284071ec7121c23d84e10a9930561948c149437007c50d451b8a9a39dc2cc851a838b003400481c49e8b00c462647638be6422a084c2c902121d8c76d47558eaa4132566c00515992b460028ad08d7709a435d46db885a1b6a535c37114d509f622e827c86d30f441b444a184f21282328c28d0ca128362138a0c844b17241124287800a0a1a571c48515c518c632386308887110c7bb49e7800a279a545c00515150e7e024839e9e8700a48394f1da06642b2786cd21228d3b8e1e790909dc30ae48ad4ec787824492628c00518a10006131800084db00141364cdf800a337a1c5c38b21413b061eb8ded0c9e03bc83a8f171f2112361eb848d20053ae67fa87b89277155449d4ea38dae447a6f5cdeb190d3a461e18a509d170f447e24e7b89c239ea744c57f1e3139e60af87a89ce3327c36d8cb89cd743a46e54df3870a37ca72ec587042d390e1e682c293d7096c4f54e3f9c122d0a70dc57d0aaa16426b4cdbd0af61be24f8c57713e1319e1e488fa965b319c5968c8304b231c2615c5831f99309625283ef1ad12c6e58d8e1b185610bc6124e1b884a10a46134b1b96362c642108b1c9bf3049c59f484b895a212a6f9c2411c89379e25988109b93129c44a4bbd801e00245de4d0788e614bc26e4ceb8b0e2bba659c19319c9300e1f5811304252f166dc82ee96cf0fac5b34bc1814e2cba3d4c6970f512ef62c38f81021e08525d5cfc91c12394a0bec3d70aee05f481c4ba18af6154438b8fc896cf161c7a88dc9042d07560ea820c8f6315740af87b09647064c8674b07885e2ae21aac355201d2c1600e82590092421c11e4b03816600d46e44b019b8e2bfe1d0820695fb2edc7b7849895f715a42c383d70b2e2d348258f51042e02cc6e4478b839a263a0e4c5c9131e1e2c0e44af980ca105a57bc045003211ba579ccc117ba04ac59e4af18aa21642547cdd9151e298a577c5670976168a574c1a1035627422ffc5ff05b217ec1264ae5807233d420485d90de52b8e31580b508c92b8621790da95bf011c0e8807a8b7f17940248263003a2b7c11e85bf06f202022dfc5bf17421c8a56fc0490b7e098c00e87610ece38c4392822306fe020256dc2bf0b712b66024839f13192b5e6568cb30d96323256ac12b0ff52b4e273851e95a300ec5e04acd84d62ef2512c28114492b2e0f0844b20d23cdc243847b09ed2b261d48720958b139c7214ac180ba09d479d4abf89961a662ad8698957700cc20140fd81fa0d94125498f803a011c040494585c20b8c0544943928a18ec31c8942928b263c31e894484fb017413e8f3a957333ec3c589ee956f09d4626498d8092263255ac48b10092ace12d8049003a127c4c68c37058a049471f435f85ae0d7a542c00504c2099c5424aaf82723b8a4eec6d90dae17644ee47c18f822a02555c66112e92aa62fa86b8954b07a4144877e89f71b641d883b706c60d842fa84fa954718148c341d9805e016c0ec80a695430ecc1d28332953702c478e49d181aa274254bc0dd1f112a5661c8b2f039a30122edc86d06fe24722e0c5db0b812a4e00f907100fd29c60068ec0862312b41884a6d870e304a534c3e9034e0e1c6754a658226410a3d0c7ad0f41298606291108a7f16243ae41bf84c606fa29bc5370a7e168a52bc57b1439293e2598a4b87c646a2524cc8719aa0b245ee48af8af622ba523cfcb1f2929161e390c694833aec12c82671a6d22de45b8c7a947f09a41328b488f070f8c3c14a39884e10cc5b34a3387d2085a517cb71145e2dea3aec1130eb928c62358469175528be2118b8c94573a9c2748ce69453327c8b28cba944340bc8164a1f8be2015c5e2458f8aae163a50cc1931879212625388488e83431c0ac8740942f39346734a0ba06a1eea501cfb90f7506460ad81908b1f163c705904c94031a5c6f347b19fca1ec426f49ff8aea039410449f187ae))) (q (q (ReplayFast.packedGroup 6 0x6c273843908963c4c65a8cc1024231e20c7c023083e01b40c78c79131a112c6608ad915e5063e0bc801b0bba062613f861e82f30984011841f003632642df8c79031205e45d782b720523f2a0c4c01b0e4219ac5da86cb188633640a381c7205236e40c441798092107c4f7844b198101ee011807b19aa112c660867519da333a03dc39f0047006c6868cd90d96006c01191c518f1008e64c802300f609cc643407b9932008c1448b3d009217940bc807b003600f453d8a7d03ce139c7288fe7199e1c4c0c7848b08f6121c0a58147175e146c6218e971ee632d41de875282f3008c00d8a7b14fa0a2459e842b086632d466081e709ce063c728814b08f6121c28d402380462cf40bc8c8703ba10ac10f41dd80f6006c6868cd9007a079c2738e51080e3f9c49b85a90b56148c2b386910d2e24e48a7891e82f3006c0f3817900462cf400d803d14f629f42738e51080e16a40ee842b086632d46608e7d0835077600d803d09ce3f9c6678e5100462cf402485e500f629ec53e886f0e26063c245847b090e052c5d7851b1d2e32d43a983bd028e310a0bcc023167a01ec00d803d002205e465a806509ce2b140c78e5103060c8c6608af314be45b20c7c03d09ce2b1472881830646122c243820682f3004402485e5003a01ec00d8d0d19b216ec215886f024233040bc8bdd00c2310c1de87531e9e2b120bcc7e719aa05e44148127175e122c2614179824a04f41dd8baf05420aa48338cce8243179400e8892804701ec00d803d0942077479c81e3190e310c021805900be02b45ee8cb50efe04e46608baf084e2834058802310de1e540c78f9880f7006c12a81791932009c63c826704b62cf42508c86804f177430f401b80f6331c00d8c990242009c0bcc25504d2099412f8b3d18f2321c0198ecd1e8a177474e82310466017415a894502f2403a013c01b193201ec6638fcb0242009c65a801b193201ec6638c0f1d9a139459e8e9d0856278c8448c788243009c65a801b193201ec6638c0f083e114c59e826900963b4c4f140278036326403d8cc70872009c63c8e9d09ca3f2a08ed1b71885009e00d8c9900f6331c0138fcd1679009e013801b193201ec663811d190e08dc2df411d8872388a013c01b193201ec6638c0f14f6178c2f285e1196a321c66a8439159a3afc7528fab05b231e462184ef167a385472c8047039a051419f89e4803701ec663801b0bc6124465a401b80f6331c6078a7b14fa0474643827305822cf4013801b18f200fc2ee8c6d159a09b45d98231196a018c0338baf055e10ac5ee8c430bfe049c0e6830c804f0474643827305822cf403d8cc7004e3bac66a8121073f112c1afc6731981048608e8c8704e60b0459e80271dd6335403d8cc704ce04845d78f091421009e03d8cc704ce303c013806300d6019c5ee8cb5188610ac1c1878b19821c8c2258e311dbe3fda160c03308a607a46264121823a321c1398c0f024233647668b3d058228543c58ee518862f745e7835e858301ec6638c0f058210cc39e8cc11c6217f2090c11d190e09cc03d8cc7181e171c3a9873b02420b0459e80330e610b0620f8273085632d47a68e0d1d4a415c6214121981e171c3ad8725023a321c1608b3d0f16048462181cb1ea5047603d8cc7181e169463c825b086e0b0459e8049073e002c0048039175e2abc66c85c70ea61d6c33587250476263477282c5024a04745ee4aaf873e00e45d785a518f201ec663825b086e0b0459e8049181e29ec53e8a1513de1e2c6608acb18852856272807b198e303c01387231c6230dc74b87cb8542333c7688cdc873f169463c807b198e096c21b82c1167a0124607802714f21f2c5d78a1519b2176427284070872112c65a8cc119e20e0c1cf89ee942b012403d8cc704b6303c2e3875b0e4a26344f781251982112c60b8cdc8f97169463c807b198e096c21b82c1167a01246078a1519b2171c3a9875b0cd61c9411d898d058a049466e912b199e19d466085a10f95285603d8cc704b6303c01385d909ca1024203848b0872330465a889395b20e0c5ee42c1981e009c01984531d9a0a247bc81e91ec202ac5578cd917ba310c0218baf0b8e02c416044378b4a31e403d8cc7046e2cf401982890e6108de20f807b198e096c11b8049085610cc65a8cc1086e002c00480391eea2ebc2fe87530cd608ec1628c77149117f660785c71d2e336450a8cce886f29ec53e8437199e17f415082a9175e342c245813d08ff16a478a90f708fe138c3fcce77083517f621b8ccf00f6331c12d8c0f004e29ec53e8c370ea619ac11d82c50bfa199e3378cd48bfb17f433384150b5613e47b24731883e07a4055877f00be33042138cb48b4b00fc13f84eb199e01ec2d28cc68e2719d466045a599ba19d466084cf8b421c0a248c5e50bc2321c66a806b04e63baa237ce23190d02de08e8211016d10ee72f8cdc843f388c65a407b88a201ec7958b3c80f7303c21d821f198211445ee807b0c450c363fc8cd480f704ac00d804504aa0a2c1418277193231e464384cf061a01ec39187131c62310c1118ec50b4a32d41c1c42915a9087e2288bdd1a2a3cf45d78c990042194459e84cf07060954141827718f20c3410f43839a2a2ebc2e78cf707063bf42fc8cd5196a321c12e8108843f321c5ee80451a2a2ebc23787230e42) (ReplayFast.packedGroup 6 0xa403f41798036329c03d8b3d003e00046638f6917ba0114207807f0086330209dc7950036329c03d8f6b167904862d08cdc8233383c7188d01144e27a423384d70542196203dc07b190e09d449a807b190e00046638255023231e41328c991f5633540f4877f06bd046603d8c8704de00046638fab027e041e1af8cd4819b0bec80a407b80f631e40668a3d199d033603d8c7900620004663801b194e19d46608281144a04fc3bf8cb5015203347078337175e0adc87b9173101208b2066c0570f2a3e6a03dc001198e01ec65a80cd199e19d43378442819b0004663825b00f632d402f80cd08763362066c01b194e000466389f50d96303c64c82891e7502de00d8ca700560004663825b0b7a1e547078e3112f6289c61b822308ce135c150863d06061a5c6678f4919b102462d9865480f7006c653802b0002331c12d85bd00f60a2464c80910f2a1e6c718876904460dcc77440918002331c02b8f9a80f7015c00d8ca70002331c03d8cc1027e3e6c015825b0f2a1e6c7188769186e3b6c15082e880f7006c653802b0002331c12d85bd18e620a409c8135175e2f744d18edd1419008e1a68cd48003000459e845d0c4601ec000c01b194e008c64c8001085e02da000c0231932000464380490036329c00f80cd18f209641458f3d19822ae45d7810719aa338c5ee81330232188465a881701220b1466782bf05d904662e58671199d041e0118c990002321c0668c791e7a330414582590036329c2f981071cda333c31185ab15c211143c489ed196903360118c990ba20a143108cb5004632646848c0f050a17440008c870036329c79e8cc11cda335474687950ce2383c311861d199e337448885b10fbe336205bcf3d1981008e0008c870092006c653801f04ba02dc01187670e4a1e6404081d118863b1438640b7819a31e400d8ca7083e109465a85f72115008e0008c8704ba012400d8ca7003e008c3c487911cd21c9c040807f03960744092811918863b1465a8e8709de1e4a011c023196a02dc7628c42816f033463c8001190e0974024801b194e0d0460c82390bd60b1466a8ef3199e0cdc8368bae8047033463c8001190e0974024801b194e007c53d8a7d0f6e3b6c7748c43058a0cfc090879b0e4e008c040807f181e072c092803b028e1dd466c85c51dea135c0c3831d065a02dc08cc0cd18f20004643825d009201b4579817908ae1d8a05bc061016e0462090c0011d1a321a066c001190e0974024801b194e007c2e480cd037e303c09087230e42383c7188e6913d2088c67f82a1060a0c2409d8cc103121104386418999b21734150801b194e34042338a271cd219ac0008c870b9229e45ee81790106333c19b82a30c6a2ebc09e90f71c5a32d42f88edb1d0e1c2416384cb0efa1a020bccc8719aa2924674413b8036329c68084670002321c024801f15722b845d78ccf006a3cb456d8cd519c62f72090c001190e012400d8ca7019a06fc607825d003e01b41c8807f188604940908cc11f122bca090c01b194e172422b8121044633fc1818cd91b9e13a482241218eb61e3c3ac8d00819b0004643825d0036329c00f841f084a10bc65a8cc10bee3b146218dcf19b233fc3ad872519ba2b7c021c5a100530494263400184ee0002011c42513c500066708023181e006c6538043167a33042178179027632640008c79024200a4787906d17ba2ebc02280b108d601f4391872b1e8603320bccf0f15e504ee0218b3d04a6310c023801b194e10bc0908023181e00a403e87231c1e24440c7412180862cf40118c0f03a6073464c82531885010e00d8ca70046303c0148a7b050e017463c9055058a010c5d78f0f17ba02c43288cc108d604a47d58cd50242033c1548ccf09b2107c2248a9b19690486396878d0ce233ec667841f09b1010e02e81211e1e010a090c45b0275010e5ee805d1982010c7918cb48087008c60785f9008611743ec8cd88087006c653842112221e247348f051f563352011c1dd19c2330400d8ca714f601b400f842f0086310c023802318f234245688f171932018c66c81d115e6171403e87231c1e0fcc234846b199e09c45d740238086310c6708cc100da17e453d8a7d024232647878023049a0d3c1a482eb1e660bc2090c01b194e1724217801f03a2098c09083910392336439184d71c1e38c457087cb0441010e02184ef0bf2019c0bc841d196905e653d806715a231e41298c990bf242540bc81470036329c6708cc1085e007c036804b160e3e245d78af3006a01fc39181db145904861c882630769010e670801b194e04846848c791982062482a8a130086017465a8b3d084a102c3ca8e0f15c2333c2e5827a83bb09f459e418fa31a33620c4ccc100470b6466a8671004504863118121088a32d2090c41f0036329c13e8b3d003e32642fc804b0242463c84a8c4303a2115c5798f3082433c3c64c827d167a05e420f8457024105e653d8a7d04c631e401d8be5220a0b5418e8dda82432cf4025801b194e007c5798f2900fd008e3e18cce8037006c011812080f70a3459e4023804601ec2298b3c80f7006c03d81219dce331a03dc12100f6321a090c0230896008c09083fb02f2006c0c7818918f1063e6608121031e1c84335849f058a1c8c718826100da007461b8ad9054219d4667849302820bba090c2610046)) (q (ReplayFast.packedGroup 6 0x128626e861c81d70f5c25f8ab1094227c2047c08f1c06036606c80eb0029146e54b8e0289bb17342e58f6e88df081481383a307420374068846e8837277c0728575225e058c20d41a9835241040b7816308b508de149823684730f4c7e841a9835240fc820823907560e84087859721c22a5a26cca030b2112fe01e8d0d1fce3dba0bfc4cd0ae2142435090f302fe3f5478484ec894333d47b7449389a206cc0b48990892306840d58a9688df425c22d8f81042511b622d8afe8837081c1d0845b04262c040d2841b1f01116e087845a88d3410c220845b82160052224c3eb210a084a221c44107d215c41098dc7036214f454b81c9086d1106087903c8877155471f8dfe88171ac420544379c3a3c6a20dc53d0391103e1eb857715ca27c401e81c7081217547b7440b86fe1b421ddc6110d990ed623987a109b90e7e15190690dd50e463508dec86bf105420b85a9001210121a7c3d30e92035c2cb80e916cd08c619f8230869b1af400043498d2e1ec2118c6bd04610d0e2c3856b0b450d0631c8a8c83af01cc1bd81d686470d14582431d9ab62e3412e8d3686370c6c6b984251b110c6e218842b1acd0c361438e0b1d210c2633d87d11b950c161bc837311010bb62b486f283932a5c5e180ba831306240e442e98b0e438c10b42c78be22b244c742a389123482129c02b04a50a7e0d3904303d6042c0878176850f154c45742858e0a330a13dc3d71c3109ce09c829b017509c601d910484df0f4c103425b8ba618ac2da4253944e17245e9424d80a63bba125c03f182908e61008203074214c410b423787c61dda119c429003a41ba118c6b5000108b65a3822d1a6a09645c4422d84ce096c5a9421f87a21aa20f1c3cf14bd07763598da8839328c45d241bfa05a28846cc8431170d06265148a3108d905e6664825b191104ee12b8d368243356c693825b19f904765208ebb19de098468941198966469a083c6b1000101ee5ef8df91761018e2b986f2808f08ac83c402988d610846808edd0d0d008e0a2804d0e0d006e02680b10e1d000600d8ca70002331c011841f084610b42188cb519822cf40148e23144a37aa014c001198e006c653802308622cf42168cc1084632d40148a2518f100a60148c990046107c00d8ca70002331c2168cc1084632d408c8431167a017c711813f190e3c946078e590ea619ac60c811c80530004663801b194e008c2188b3d085a330420f8aa48047006c6538001198e018c59e801f020e330403d8c9900461c8c707897b1486268c2338ccf175e337415f86570dca3f2a011c0010036018c014810708be33046538b3d003e008c663840f17ba01940908049190e181402341218002006c0318107167a01ec64c8ca7198e1aec621801f004633042078bdd010227bc0e98f7680f7018c59e80010052006c083845f02f23304653801f0046331c339867519aa333c66e81210e461c847078e310cd61a940c4813b00f60bac13f8c7882430004014801b00c6041c22f8cc1194e2cf400f802300fe27bc5798baf00ca1e9a083c01b194e018c59e801f004600046638a7b14fa041c65a804b037e020403f81cb024a07243c487910cd61c540908c9903ba321c559849f18f20b1413f82f08243018c59e8107196a012c011801b194e007c0df80810396000466385e303921e24734906509de00a409084b70a3a278c3658c0f09d233620eec2731a360e545dd82f0839300046638063167a006c653801f12f6119c090c063167a041c65a804b0046006c653801f037e01fc0928121098906fe0008cc7020e32d400d8063194e2cf44fe8720820f10fc01440b790d2085a023c0470e721072031c001198e018c66781070e25018e01481bf147a31e40318cd51f56321c05b8001198e00a42238cb5141a3a145ee410788b200a2031c001198e07240144023805200046638023199e018c66a8107167a072633981bf88b23302083c107190e09540008cc714f629f41348267193206fc63c41078002041c66340638002331c0318c87020f098412d8b3d147a31e2031c2550002331c53d8a7d00c606fc7d58c7904ce2cf2011c0290002331c0118c8704c22cf422c8712804700a40008cc7004631e41338b3d1f561164083402384aa000466380231dd6199a031c001198e32647c88fb2804709540008cc70036329c53d8a7d001e0024031805d00d62f7459e8cb504d2326463681c9056e0abc5d785ff00460cda0e4cc6d045a08c418d85a90b56387c126829f0bf506fe2eb82b909d608bc005800906420c6c6ea8e1f0b5e0a7c2fd824a8233000466385e508dd01ee718801b194e000466385bd04461a5c66c86e5023100a60008cc70036329c03d8b3d003e00a4707897b08ce1a9471885bd0c2606fc660846b0ce60d0c5d78cd5199e337415f86291cbe195466c85d70d2e088c63c41bf80f62cf40148001198e006c653801f1c1e25ec23384bf19b9063e3728a2283130004663801b194e0a8415c8c7904ce27a2014c07b167a0004663801b194e1e5401482610c1a321c7118f6b196905e60248047190e3d3462140298e46006c653807b167a007c66e80290396020402480470096321c6218aa3196904ee0008cc7058a0b6424f8c8680531c8c00d8ca700f62cf400f8001198e182c09d8cb502f233543398cc10b42148427f8c43008e) (ReplayFast.packedGroup 6 0x15f47408a270b161ee4104cdbd1b820f5c36b83e703e20b8c87a907d1b9631ac38182e5031a03ec32e86ad20063a9c6f885e70ba6091c6ea82cf1c3e195460982fb0c563d2454b80bb1c3a08222b8c4790c1625021a0c76f0f76370c51382e3068108262b880cd152e08247ea83a30e790d064e38357129d0b4e52482d3141a0d02169ca4905a60d0652387bb0e8e452a169ca2707ce0cfc524858b0d820b14381876f14fe1ee43df8dbd0e36293417b834107a20efc70f82d305a2322466b8bdf0bd6013c11f876918d61abc253860f0cbe169a1a0c65719a20d0431e88ba86831eec6e187471c760d044aa4a4d85ca290a524c2e3144d291e2bd8e80941b15f42a985910f761d1c76c8a0c94870e5464d837b8bb60dec3554785894e18f47eb41918afa06423b7c57d1d010ab61e380cb0c7a129c18a876f05590c562a987a50f0a0c52520c3c70e8128860d688309223154c51048bd90be38ec43a47cb818a031c45e4257807a095a2f7ce930f950d1e1ef8346877b014c2f7405580aa0ef2425c4b310951e662598910865b0cb43cc475987ce1d62174c3e905d108c62778230858306b44e1427984f20b021aac27906a928c61f38df28bdf17bc52643bd8be20ef22e0c1cb0b8128be1eb8bc8945b0f4434f86ee944f289c514c4a71371289e4b584c114950a6614b829908c928964ce9001128d288623c90010c7e14b47c14a159112224423c8872942338ec7788940941b45ec4654a0b82b2260a501c6b3110508d68248998806f08d401d803713e1230e80988c293eb154c4fa48c3a1b24304461499f8cc2267a26ec4dd0c350c8e2f7832293fb2e1c62f81cd185d1dde3bb8c58931728fc5c644118be210424b8c6c51b4124a67ca88868dcf1b9c3228f8c8c3b411430e46258b5a1892461d0d92156086a35dc2970175095e7c78d0d0de506d6254898a819b06d4066413ba18a04ec12f90b0827731c412b8c828243048409d825f04ca33ba18ec31d0d762d941308d26827704ec68948999972323c12f8c8090f707d471448498aaa154c44c426f899a09ba3e5c0150d9e02ea38ace9111b106b642191990e2a06b43d788488f3724a466441ad908606b48cc87150b1612cc2ca86c114fe1ee47b687ca850b162c80d41ad908646640d6858b0f36295425982850a2241ec2ca87bb0e8e292c461896d12e230d443d49f5894e292a080c101120d27b61e68de293cb162c381858b098a244466149e38802176478649a987ee31ea424c509109126467ca89a88e3b162c38e498f895223824a2c98f1fc91c5638a85091289263e3a387bb15e125164c081ad138223643d8c5511fca1d1c3dd85910d2e14ac3d847158e2a210a49bc5550aae237a49ac5570aa2236a494c423196d0406080896a8e2b162c26384b30e292126259858b050b131c1424839a08e232a264c58b099120762be8590902720647f28834899321242644807900e207440981571071247e74e8fe705852446253884c91f70f4c2cb474d8afa1d32457c6451df23dba182c30511060dfc4bc48939d52261c348898290df1c1480d486986f224920d6c1ad108520a641d8cda8fcf15ec30547d185ee0daa3d0d0c91065191e32686470b691aee35d831c89bf1a4426f4799800a42ca39bc5950e6e04c218dc31b145d1cee14c82c2835f06bc53646cf81ae1b3a102c2fb1d4506b60d687d107ca162c3608db903e208147649157206e040482487e6840b36e410284c18aa626e2102c3e50b162604445903706fe0404852896b05c20e520d6c7d109821b2c0d1901101ae00540d68db907a6081439d44c18982162c77f44c187a608146dc858b0dfe162c3cc8cc30a2213023ccc4a913a61e644c5473ba2ae0f943d08e4f0cba2a1c81b90490d5a03ec08089990e7625aa137c3d30a661344137859701d2061a3f3c9991eda25aa3e8c7d1120d1f6625488948fa3411c6dc87a10b2a1ee43e5cdbd0f933e544cc47a7a09226720d9c58907d6371c10b81b321091e8625489b88f37162c259871c8f331b74181869322511e4e2518e528f173e5435983731f451dfe571864b1f810d1e35983471f290c7e17e8aa881230efc18f8e271ede16b4048477d802200240c34777839a308a3bac47d09891d8e01787c88eb309041c491168e7b0e54629473b848e37c239cc18d04820daa398c3eb15f51c7e17d82b08d9f03a400a46958c263f5c34a86ce833b0674003c73f000d1236381848c8e3b131438ac703198518de32586450b69183e30786370cf91c4e35989288e1f15ec523470d87d60a541e986cb016e11248428f81217e371a05bc19f02c602da384c3c303fd1c1e2d68f868db30ff424c46cb87a644d235dc26921dd1a1e15782b5077d1a061e485be8cf70f242bd85be8ccf02b45a046598db239221a7c56b069d175e2eb84068c6b0f4c2fe4189831228a2314cf151ca23c9a310c5a11951187e1e785fc8c1b4214876460b878a23ea2ffc55509b10c66309831906fa1c7a2fec56b169a165c01a85e187d20ba40598f508baf003426a45bf9f6e3824578455f8e8e370c1e585631bb207fc2af81450042312a0aed0f502ba41f22ddc2e11d8116ae3dc8e808b4b282c740415d8d2601348808de91ba61fd40a2815d0e3a06745318fa50e7912fe14d90e281330264883808d0029086e2c481b90435))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c0b890110922291a427ceb916851d26026874903f9202616082ee833b0f1c8c080c103fa00840ce47f79d722a623bbc55310091d3e15b89a88a37162c28d40dd81ba25aa387cdb90991037606e8980891f1ddc0e981d118010e2e5948b65039e2c82165c8530e96213a115c8e90f8a25620d1c843138e04644a740dd85961d3c2c587030fee19a406e86bd02eb1b643308db481bb1fdc06e81f30b1616240d1903f0a1605d41d583a1075a24d41c5870f14520bac115848f06751c3e38789988e9f0b2c42188090e9d28962ab88049013155c527474f91b2407c40491410af60f8c3a781ad13861e6444ac6b115051d3e0b88f7f0a62374480f8809202215ec8a087990e9e41044e1858d0f721eec6de8dc315861dce5128996859711b43b982ca90eb225480088748ee7222c26481e311b10b2e2368a9b0b16434416589c307c627043588551150d0b2e2c590d105950dae1bc8ffa859706b41f1857b129e2704149855115e2432482487b90d5a26643b983e905ee43640dd80fb05960daa54dc8d9140606b44e3857b129e0f2476485bf1381280e764865c8d97411c4e1446d8aae267a11cc2391d961b2c0b1853508d919e62bd86610c7a19e24f6ce3b10f1123e115809301c22a3c4f68bd90c9a123c2408e5a8fef0fa417b9043070e069c3fb8441140526ae35e80010db31acc35889aa8a6712e4087845b13a21b6214bc2971f3d03766eb901101ba03442994a8f8ae6193c50b4805968644543dc474f8e9e201253ec4f1196d1b462c5852089e71a4c36887db0fba1ecc6e184f293e7409c0b989f294f72ba40b389d094f33abc1ce4a6787ce314a531c3a31f6129861d1814e94bf178c1c1425f94be298412f826916a5298669a825d171101860308e4113ed297e6aa8b5f04c2348a528c00b001229da526c00b1e41292e0a38e7e9493404c807814081fb03f41b048359a4220d214cc2990a99068e82081a308b514ce7c085330a62085c10a83ab021e116c81d814e8047008c6244a4783d6027487342fb87ca1ac4591416785f6059c7ee4a2787ca21f212dc69d04b528863818a4c942f0f44866439d9d1e0e7424e4a158d5a06ba0cec155033900de1eb8577200a00da508c6b11f4642d2506c50103d5280e085809d02ca07aa2f7c09d07120a7a236c0e308b611b40d285ee82df05bc10149f3892207aa44dc70311352796043801482cb05940ba8014917b15dc6eb87e51137400c7a48ea6910f0ce43728f968693132c1a444df8996137a43fc22b00290eee7f986b10ffe1c641dd487d8ab21ea2437c8870d6e226a432c6b110fd0e961d2829b20c105a61e78f7f02d22a5c10343c387864032400c2f706751a563ff88010e321c6c34a48359e260b0a410c3d50c9617343794205852a0f9c10247a190b622340af88808d57176c1be86aa8edf198443e4749828a2a3a367c6cf0e911bc621b86f51805132626489b88d6b0f7435a86f088871d143d98de4886f1104221810b1c0a10dc70e83a301ba2a5c8718fdc8e9b04cc701465f870a42e20cac4c514cd064e0ca8193104119762c5851c8b7b0abc55045a79a3e09846a4458f85360d022b8c1130eba110460185310a7a06c40e48ee2897f12fc7e244c98412162c26485a70a371c0c3d7851c89931324104851b138615ec2a9858b0e0615c42c782870f761d1c508874d11b1163e2a98835094e163c358837f0b1a20643de8ea70e32423a2b8c65d09520a1c2b885bd0f721eec4aa8dbd0ed6031c31e88648cbb20bc63388468b7b250423c8986830f21ec0c344c98b161c0c10484c90e9a169e2d3858b0952146c43745a78a36210a264c2090a36270c2a9857b0b1616443dc8dbd15861eec3a387030d82169c264865d0a3a107c25484d71986115c21f844b08b2332465b8ca9167e27cc2de8edd1de919760f98819107a3bc41f486b1106a37743d045a78aa615ec4e185910f761d1c3dc8dbd0b4e197c32e88228e9b285c753465d94a20e5c7ed451b8aa608242bd851b094e270c2c687b91b7a2b0c4cc451b8af61dbc2a982090cba1104514858d0f721eec6de8dc314ae25ac60182e30362146c38e465d8aa619742d389068cbb129c2bd855312160f948ce8e8114961d3472786ad0f721efc4b780fb0cba370438d82e321ea254c0c6863d22123f5c4984865878236ec7ed476f8ede154c2bc85910f7236f452b896b11b21694171894e8edf154c104857b11ba129c2d28a4b12a60b8c4b746f5a0961bd238ec9c72002253a37ace9519cd1abe35e81068cbf237445285a787ca32ca14ec6b121910a161f08cb2841308244dc42359c3638241ab415d9bd21fac6e0815c84130a143cc82850b4e197c2bb82090dae06b42c48a2707d607cc2a9858b0e063a9c80185d30caa16cc14e862b0a9a13347aa82348cbf0a140d6858b01ea197c35780c722211abe32f8285035a03d42c58a611175197e1428a21103215ec2d245a7850a162c437431786f20f0417a815b062d0a1610485890eba289a104c209050a2192104c209094e1c72104c2851b92292414285a70f7236f463587bb0e8e289c2c5865f117a0824501465f8afa28522d3c57d0aa637242c942d384820a42142c2d30b16169c25487030509169e16989e486830f9c74142d3920e154c2be859105a615f43dc8dc10dea2662169c2d30682) (q (ReplayFast.packedGroup 6 0x5c2c5811082f7005c0bcc0690581044638283910a3904362648017079a0c0c11382950b162a3c37d810d05821b040348a7f06810436181822705c6005a078ce3d150e40dc8878ce481c323c433d8908808f232c03d8946802f005c02380e109922ac4264820910ce225c43c889f0afa319a070c0470412146a03ec209153627b44304047a33201f40238303044e0b943118cc90da229fc54081e3002e162c291856d0f5e133407080f1167e04fc09c81b715fa326c63d839302f20bdc56082791c3e0c9427640e1927603843fa87a5103a08d2078ca7f04d209841338c9b191231ec16a822881c3184410d407da332011c20f81250606089c162807d027204d422e844717622f7c6649077196d01f68cc80470972107c23380170606089c59f80f109ae1ebc1fc85091952007c1f887891cd201f4088813305ae05ec6448e8d196d01f659f801f083e119c1f887910e4e1e2473482e5097204945ef8141008a0384549807d021a0604664906d088a22dc65b82d91e0a335a086c3930386326c0e88c4481e3466459f80470606089c25c8cc3083e29fc54081e3024a0b14086813305ae0b4416e8bb11912335c02485eb01e20cfc1a0823f0ece1c944c689ef18f609741908c9a821b2cfc17284b9198604942338bdf02820384078810d030233248368143116e335c3e1867119a106061728a7f036e09841338c9b191231ec123826c821b0434664906d088a050c63d8cb70466335a086c66319522edc21c8c7b196e007452f40f1926a15ec0c040d58536043423180d50175011e0d9804709ae0c0c11382c504861b4420f83f9195226ac17982550482094c6448c7b05020a0c07842438a12084a023c58b008e06ce179858b0e06197427784670606089c2918243065a06cc1f382ce865b15d432d8ee28487107c12a84ef058a090c2098c89143e32da167c2411462140432f41b38b1606cc1098cc3087e115c2258459196e33246548b3f0bc6007c21a427f8aae154c42e42659e264542114c2cf19bd084e2c584c71096330a0dbc26504d231ec59f813915f905b6247838a820b08a482e406989de1aba023d0d10dfd005e18182270b1646640348113092611b429384d708ce0c0c113806905a20b5c16e8117022a044c8cc801709de0fac0f982c50b16148420f83f9150232a466b8c890bd604141508ddb07ee011c63d410586060bcc12a825318f641ac140827f065a2ec459f8c9b182200940e987ee80d3466429387af00d2005c2bc8303044e04141718460820b13248cc858b0596406a034c46d2332005c2778303044e0b1403482550da2197420f84d707f232a41298c7b04d60a0c1408c8901e3332459f86a50ebe127a034c303044e0fac034821280f70f1c2ab81fc80d3466400b84ef0606089c2c585270f5e01ec0db81b101e20b8c4e8806909721b42034c0690a4103c617b91990606089c1f581f315023dc203dc5270ada135c8cc801709de0c0c11383eb038a01ec1c98dc70da2326c29e841f07f212e472a8495195204e42758b3f18f6098c129406982da01a40bd407b802e13bc81981c50a4e135c233919904160c0c11382c522661b4459f841f07f232a400f83f10f121cbc03d80f105421d3a03dcbdf167e01145d8807b0209149e00b84ef0cb9124e3cc901a88db005c2778a0288c313244248dc90b261eec6e1887509922272165c4a70fb2203a10dc9391166377c48b41b38af612cc8c981818b221eec3a387b91b7a24a44c88551154629148be4017802e06cc4e1417b87f2395424c841d08c216a4329416d87f205ec72a849908c21c1c87586531f5a16a42e5818102da457c87190ae83670c0c29f822682f70a6c7cf401782f60c0c11389c30b1608240d980170b120fac10b846703e6379c10d87051986162410b9149000213fc65b85ed0869086e2c586c1041215cc50b870319861dd427b417b8606089c4e1858b041205ec0d9801708ce0fac10d87050b12085c2c59149000213fc65b85ed086a330c425850909660b2c40d4435898e115c225841f08b233246548b3f12f63b74832421b8b120c0c11383eb0b16082410b81f30dae15cc50b858b0e0613dc3ba8cc30966210a0bdc3eb092605ec84290ed04350fb67df81991b821ee45a185270d690a161f08a890ea2200c85a422782fe25ac06e846d154a222c264870f126e0a145a1890d114a1eec3df91a507961d1c6e1879d121207f40ff86e30dc2054405e86330d1a089c87888ef07da0fe448184ad00f2185421a446d82fe25ac06e8aa5155e2aa442d8863112224dc89d846c95532abc49b828515512abe5578ab18af221cc44885550e2f1c5c1ab4aaf955e3b248a98284955f2aa4764880895532d0c3dd8dc311e20d5c4864aa582fe13bc28d4aa3a092233a550d0491171279604989e49537132444b4a83905e1a0442249a9926e0f842be90370b2233943dd88d9138e1d1c8ae8748921f271c4e08681129d22ae2aa85571155223e2ab85511151219e2648866901315542a889148abf1984735446d8aae0f842be8ce5206e164402681030f76370c6ef855e82ff25ac06e880902fe11b446c42358b2a12b4487417f82fe26a40f18aa70992223a0bfc907138605fc4e38235129d05fe0bf8a4f8afa293c3dc8af11381293e6de8a5693532a9c0f18208904b12cc412495985ee) (ReplayFast.packedGroup 6 0x30406a81110d96269c4a5896507c619e2088ca65133503560608041012215e406a85570222044c8218441034e17bc0858167002a024c14f836d0a2e0c442c687b90f7a36f438c86b11fb61b4c70086172311044e4d28963055a2522088ca6513310356048846f11b1030602080910a1611bc01882310af603540f680c101ba0f0c4ad829312e90306601818d0182261206ac3df0062035446088e50cf2231206ac53f180623240c680c186e60bd41a34041812200c4020856d1ba2410c22081a70bde14f40858a7b02ce29e400a817701264462020c0c100620244020858b0cd2142c35e870302e90306048803112d601062b6875d1806044406a853d034a067c7c081db13a20ffc02082e5073902de7ed89c28123270404880dd016e162c37f80310d4e06da05bc1610332044c05b827b2082270c8218ce702a2024406e816f095225cc06089a482c3066408980b704f641044e1904319ce054404880dd0aa206a40234091816e044c43589c3012205840b887990af62eac4e341718af6154401881b50b1a1ee43dd8dbd1b863f6c1cb8fb7132505860b8879902c102460cc8113016e00c404841618af6058205bc199022602dc17741c987c625aa0d4c1a90ff905be2bd855102dd02de89780b7033e18347c040b787d6112410b8163016e14ec530416f82de1632048c3eb03e61b5c6738577225a0f5c830829b012106de34b8cda83531eac5004113938206640d489c3033206dc0e4811301ba106c0fe90b50ffa370c38e41fd87c6274c6fa8fc88393044c4b541b78aa2066408981a919ce412c0b1846912d61b6486441af8062162c44d416f9eb62802089c75d1806044c298853d034a067c54b81c902de00520ccc9c111b215ec4a28031130106061f187a8809b1ee46de804c82e300c441b41619756214a0aac68d0f15030634b83731421013656188ce808f2b0c41f403182c20134181803101ba07fc02388ab018101365488016808f058400b8a91060600c44b5804702c2135c00b81cb1351011e0238303002e05845488369006205fc277855702a9011e181801702c22a441b4803112d60f8426b817f0af2072c81b859119ca040c3dc87bb033237043a381711196011c8c080c9009905c600b816115220da40db88b882c30c0c01880dd02fe15e40ff8161101207f42c8416183fe005c1078181060600c44b583e103fe05840bf8579002e164467287bb0332370c46c817113be06bc3b9418183fe454c181803112d605fc0ff857922760602107c54f20f507fe0b08017203e23620fec7b91b7a42d44b541b7860600c40bf896b07c2155c6728199129105862ab80c1860600c40bf829d12d500c601880c1120d03864e683ed1339030600b80e1152215f40608369126e164400b81b7018308cc00b80e1152215f411481550aae0304109859082ab232c1f688dc8183005c070823304520554548857d0b221ee46e080c111963efc46e40c18f7e1c6c3dd87470f72370487986330afa135c181801703960f1c0ff81fd0192030402683dd124a3f5c28b84ad13290136107820d009a05140b04233802e142c070415585ca0552109c7bb0426370c1ab89cd03322672114c94707da254a10dc5a51371084e2be87b90f7637046e1820d07ba26744658ddf128d05560aa858b0df6038400b819d8a2e084a0aac0e123321eba070c155033a00c4070890c835f0e1c4ac419d845206bc0aa821b033906de0db87b8835f06bc114c1550afa005c8a985910f721eec6e08dc307ca2a1c87a86ad031a29b41ab87a6835f05540d7421b8aaa15444af41af802e454c1f2917d142a2a1a0c5c2f715b9055600b901f0062062c0aa88f0833b213c4a9415582aa062c45f8551002e0f94543880515421ab40d788c082ab15f42ab85910f72062c00b8155036e45ba0aac1550316155c00b917d07a21b5c17b838707ce059411481af21ce28320c5c031033a2294018819d111e055410d857b0b221ee43dd87b30e8e38ec4848017006215ec1f3838705ee0f442c58703120a062c2b98643145a09241b0866d031a4094485421b833a00c4447904911fd06760ce88e90aa2067400b83e5150e412467286ad11960634536419d9382155c00b81cb07ca4124402819c836f0bdc1c38a66833b15f42ab85910f761d1c81b8ce5009a06720aac1550466055445d81b702aa0f2c2be85bf12a106de4aa8155843605540db421b82aa00c44864155846a237c11a907b0436272c2be85910f761d1c8c080c922d61ee46e082c502aa006a11ad07b0afa1c5a114c2410cd9086e83d82350afa16443dd8dc3043608a211ac0310af641ec2c887bb0e8e370c11a82430f8a2292121c8a11f6a23da11ac91511523e9c47a401ba1ea006c83e4233806223ca114c8df0f8a2552113c335000a059210dc21b0f8a460c34888da843725447da88ba836f15ec01889090d0223c20d9c1b313162d920d9c1b3220633f20d9c263147e344a0b2c2f71ffa05940cac1f70b1d060654188468223300c3ae853d0226024c1398f8080630fac00b811105ee069c53483871ffa3a7c124903f1ba2410c29d811502ca07ac0a7844900623bb419c417b865e3df2088c3eb002e40fc4d54017802e0c0c11382e3021a0c0c11380170b1604440bd86c11eda0b2c0ca4111802e06b418182270b161b040bd8f6d14fe))) (q (q (ReplayFast.packedGroup 6 0x72408981cb00f606140b8884710a2436408b811503aa05f470e80cd210907560e581d482e305c40fec53f139907562c588430a7e14720c2c1850392044c2c5870303aa271c0728ea709d227c20eaca2b108d06160e4858b0e0607f448381c9022615d476580e5138e0f940e4858b0e0601ec1f3857b022615d408683d71d4e400c4f8868d1df241143248151030a16d417e81ff12a20c641bf892f0e7207520ffc3e500f60f9c2bd810d0396154457880f10f72090439e41fd8396043403d8823108a0f942a88a43048203c2097c1c9022629ac097899d203a20f2097c1fd025e10dc421412f839213bc0e581130b161c0c0978ea707ae07fc72689fe83ff437441141fd938205d40e441ed896607fa0e4c88b039207b20fac90522fe31fc14341ed80f6006c38689068393072426080dd909e030600d808f058101ee4b58209018201ec06e81ed11b20f8c82687450cc235a20f6c6690182044c2c58843203a1c043308cd6818303040f6888b024a006c16083e3144a23620f6c0c111160f8c00d808f040906a64dd830d11b5030606081c9111503060fa80c103da04940d489c307c6455c40241f582fe07d40e4880c80f7241c4b58a4f03fa084c4e185090cc201ec8ca8dca84270a140bf4205840a0b02107c5550af613620fec1fd12d60826259919514ad07f60fe857b103e287440187a5104a1652102d193100907fe2c5848c83fb25ac6df884283eb21044fa8832832b0f341c3819502ca0bdc0cb8ffd10fd07b6710801a839336e400d41b78e2a26e20dac8cb1d22265a0d7c85b1d2222220d4c209035a006a0d2c01b10e61f1442d41a3902621120d0c6b111a1067e8b990a8833b1e84505815782ae056c46d419b8c9e2f9a0bfc08f111505d62bc8af10aa21a5c7ad9126825f437448640e387ca1dda060c1131115023e00d82e30182023c0ba812f1301023e060817f01c6162c381801b07ca155c0478a551452393c0ccc66112d505fe06081758fee038a060c01b02ea25ac060817f07c60662060c0c111f9066651280e282eb07240ba857b01c6271c6f487eb1b7a3fc44b5417583320f640ba83e312ea40fc47c41758036162c3818a5502ea038a0ccc58b0e06006c52a819901c61ec42ab857b1452164c3dc8dbd0df227042858aaa8333066407141758af213bc2ab8a290b1a1ee46de8174833315e42ab8a291129023e04789c68223044437941778d621c4a0bac96b216a270a071c01b11b208e40718aa707a63f4c1008e211b7205440bb857d130205d430589c682ef23f448687e7120905d62be89bf13762afc0ba89bd0a2226ba0bac4ad175505961c3816482e73c5441a41718ae21bc20b7c55b09bd059e002868682c3044c13f415d83ea0812086c1cb021904be181817e81b7036c14b411383961322088c6d70dcd03fe21282c681c3112c1cf40d588963d92064cfff0035030617180dc811f3eec0ae40418c7a2752011c37d1421006e4a781cb0192135c0478023003612a42ca87bf0e361eec3c080c70c7a1e1423a812f0e6e183c84f80c080370104064808f0046006c06384a912221f9448640238046210a047c08f0036032401880410fca0352060c0ff1435008e064850b00620104047801b01921f9406a914102e63c6c08985910f76370c800890d130e03840118a97010e27cc28b8389136e24cc7578617043a030206ad141120a25fc4df857d09b1032600d808f008200c42c5915702ce0324088851101aa15f42c887bb0f021eac6e19001136e128c0b089ca81ab243406a8902822303240b3808f22ae010408985910f76370c80089c68193059c0479157003601040188ce71c06054405e816f0a2204442be85910f761e043d589c1019225f431e84a70d2e11da0b7c01b011e455c0208031022616443dc87bb1b7a1eac0b789c91fe624220b7cce702a2260450089c282cf006c0478041006224144bf89bb0afa0f042df81af137d035680087f30f3e1fd43d2863f01aa128c23c83150afa02f4813890882c3261c26b83ef0d2e1a9c26d852f08e611c415486ff1aee3a3c68c41198d4e224c6d941138af215f448541119212032448140d58946154c1f787930a5a11c2064c55309460fbc06487bb0b1a14b429583b481931e043d58d06811f253c2bd80c90346035404784b30b29023e06a808f00821ee46e08dbd0036162c38190030c9218cc7538031096641f463586ad1fea270c28586a902021efc38d87b91b7a1f243ac8fd71259040e1c482d2811f0354020857b003600c42c588fd0966046448680370e06400c75386330d1a3c6447c85950f721eec3df8dbd0ed61de438d8f95055619f447f88ef0c1218441c4910704820a44047890281ab210c064c01b203a2a742bd890e8183188c63840238342059a00dc01b0af623644a787c51085006e00d80c10192236200dc46701aa030409288d9003615f42ab85910f761d1c0188941127e1c248c883e1004240dc67281030045006e09280c111b215f42ab8591133e006a064c94f0afa086a03dc4ad1361006e3dc8dc121ea1eec3a3855700f64604064801a81ab030406a88d88037051400d40d58aae15f42c887bb0e8e1ee416281250062260438491910042054c00dcdc1003503060208906812322947f28908800f001c0cd4041808202442c587030339010602080910a16) (ReplayFast.packedGroup 6 0x10a474687fb102e3e643ca8125025a0f6c7188ba301663b5464985c30442088c14982a705ea19c416640838706049c6478d15174502061488b2f18d231f401a8c8b0b9e095420f8429191e3454034809117462f5471a848902120b9c0418c9480d304dc2268e35012100d62f8804b003a0954212803517aa01a468087890f2219ac734872704763ba4743898d01020b1419f84ef024a072c02a911b1e9630e2034c255006a2f542f883a9084a1724025801d0e421d4c3c4898d010227a411183f5018e0a840ad8ba300d2301201ac4250b92012c00e80b507ea0fcc23380bf0e421d4c4c680811dca27a4111812503962e8c150815b01e6301401a8796817f17c41d440b58be21512034c035084a16e458184671872340403480550f1102466348c930b8634545d18fe11d2e1d4c0488c970b9e186c75985f5192a0004313867f0bd1024668a8ba31d2e1d5c3e685c320d2373c27284670be644f464a86dd0c81023e6f6868d1421023631e890480fb01f449e8693124101f634886971245008601089c300f7143c00d40218042408c00d402180422602026c6fd19a100de28c801a80431ac4277834d0036145401086dd0d4e1bf4018c89319b5008601087e5138d0086010801b006e272c0188e02806f008434b804d1c06006c018c03705e600c42779107071201ec06c808d1ffa44dc18f810280f700c488383d70dae0f9c2b584ef03e20e9483088bd0cb202d426a859b0a99013637e91288043006c7e3856b00620f4c5568db90b2e054401082e107a6165c0a88db9009a242448288ef0d621a5c2ac837d1f9e1e8c500404d85c20f4c2cb8db9009a272c4dd892f09561ac47f9837d0d2901360a88db90d2e013451389be809b160427781f107ce0f4c14a865916a2411435c913706da1ac41f290088063006c01890231301011e7d482170742417a018c03100363f1c35884ef0d7a0c0c0268bc5008d01a612c80fe809b1bf428a86a7112636da023c03105de339c0b18e030fca15ac36b84ef0b0e0c0c0f888af01ae11942a684d50d0a2d42018c047003600c41778e21009a25b2023c9071b7e011a029c63b0c722532026c56b07a6165c0a88abe808f20cc00d8031078a011c4228e21204e20bc05e82930ee23b1a023c55b0ad637fc55f87f302a21db47938597017a0f4c41782930fad00c65e289c70fca339c0a88031120a242447c8559030100c601083e51b7e25a443e896c804321144118a271081006e00389c4802f102c3ed87dd1b7a1de41cc86f6800f001c018801700f6023c14a81ad00420fac00d83cd1f8a069c1c38a69146e42e2010c053000e005c0478047009a15540608823004223fa029c04d000e005c2aa80dc809b001c018858b009a014c547890c80a7011c00380170182023c0fa8822809b013400380170fee0302023c07b000e00c414a8017079a162c023870114fe2a041a0404d819a22940038031002e01ec066858b018242740268a8f0e02426c469404d819a001c00b80c1213a013407188cc809b001c00b80c10af200c4066807b07ce0bdc1c3804718a616ac47340478dae05740ca4007800e2602010c3df0d6e12cc3f64007800e15ec01085570b221eec3a3904d02fd0086003808f0b160084510807a8043001c0478020800f011c02685570af616443dd8747209a370c0038dff11210136066857b000e17fc46f4047818210ec00389c680371af408380c0800f001c2bd80cd0036011c2ab85910f721eec6de8747209a203418681a505822b0c7ff8884808f001c00d807d02f215ec023804d06e2162c889404d819a0692023c0cd1195006e066801b0182011c0268a990f721eec6de874715863ffc0da404d808e030400d80cd1ffe263c0268594808f03042bd80cd232616443dc8dbd008d0086066885e800f001c2bd80cd0042014c2ab85910f761d1c82681a50aae15ec2c887bb0e8e41344064053819a2362010c0070af603347ff811302c216443dd8747035e044c406400780d202442ab80c115321eec3a387092322054c01087b90b16210c18680bf0e06006c7ff807b052a0f540e583e7067e15bc2c586ef1c221a6c31b8249221a24140d38799098a317c6998053000d024600d8fff00fa033446b82870f761d1c0db407d819a2062034c0cd00d241ec2bd85910f761d1c03e8fe51b8637a44e5407d8af60334034807d0bfe23b203ec069019a2e8446f40698af601f403482c1019a03c403e8069018215ec06482c1012216443dd8779019a236c45d831716890246066904910b101f62bd807d01920242078c5510456464a064c2c1018203342ab85910f761d1c82691911fca201c3e288768123033449a807d0af61644064857b0b221ef43a187bb0e8e0304066807b1386216c82381570122075c1f280f1048222c2064c7bb0e8e03340d1407d80fa03243aa83491119032603e80cd10b605d446d407d81920334471857b0b221eec3a3810d0226033406082c100f9043606688e30af616443dd8747034606a41a488d8819b07240868981041e03344e381c903da044a066c1c9022601ec09780cd022a045c2c58847107a1c0c0aa8ea6822b045406681c902e2271c0e4811301ca27c42c5870309d23a9a0b8c8231db220f208ac12f0392044c03d81151086045e80e81fc822b03340e48907133206444e040cd825e)) (q (ReplayFast.packedGroup 6 0x1b5c2c381f303220bb410b84f7029904462c381f30aca139427085a30dfa0f5408840d38b0e068c0a040bb85ce002c00980d3021602ec7b081408243139c525410f85c619a407382e70b0e33ac2a0803f032a3f6400781a70dfa0f546f6864f058613941d98a4b021e147c09081bb072605842ed85c1183a306c3398c1e821f161c07382e7034a0504085850d07fa0ba44d5403f8b0e07cc17382e3000a0adc15c82af056a177401f8bb90fc206bc7e285a3149206942a081410216043c22d913f042219a417c84071e2610e431886fd0d7a181c8a741af8a0e143420341ad8b4e2d6a0d4c6fd029d048625d80e705ce161c0d2814119d6069c1088541001e0b8c37e8ded09ca147c0dd88c30241069e07382170dfa193c0c841a5826a068e7b08214832f0dbc4404121801e0b9c1c9812116821bf47668dec832b003c44541918742428a06ec5d509ce03746488675191d062e2b4882080d301a449540c1815e03020c4c395111606241bd85130a1a02bc2048a71152906261ca888b1a2e1004202837b152a141c5384117822e39c436d8a38830b32941128c74830330fc0e68c0882ff19d43378cbc82fb2c6458e842d163d05e61e6906920c6345c719905882ef188c61c8c910c2224020bac6bd02ee00020b8cc391d8642da0b0c3930665054e2af890a825b1764176408f87aa039c0cd8141149a018a007c00f0047006c28789aa801f006c28c800f05ce188c2878fd901ae008c047892b136a054c358838705ee000485b8f470259023e308801b0a32003c1ea808f070e0bdc096869d01ae058c1738623004605841ea856905ce0b8c2d08e110c6e0c6c3008a131c5e0d9a096c3d521860bb2047c01b0a32045428780d705ce04b430a808e825b24bc49888ef02f22472047c01b0a1e146408a800f01ae0b8c09689c912da24244c1866106fa023c18484a5137504b600d8fd90a1e146408a82e3025a23e4452890b11fa15741f18e78825b006c287800f07aa0b8c0b8837d130a258433083bb1cd61a3409641718036143c0078fd905c605d40b888c702f31a5c1dd4175930a25bc2c18a1d0d2e1b520b8c2e30fc625843308309011e12944bf41639d3a43ec031400f8dfa003a0b0cb37197210bc650400f8036146428780d700460b9c1718155001e271c4b3892b136a26bc30986390cc2038a007c2e30046035c00d8519001e055625d80e719d60504526812e801f006c28c80d705ce008c007862313c61a9c44986111b59003e28c87c10c46143c0df831b097616742cc907f082e16c42d7800f002224b423284d50c2a2bd42a641179ce2045c217842116e9045e5b584291ac5035e28a801a8177116c7d4409387aa191439d403187720a62011c01b0a2a008c00d80310ad2045c05d850f013e024c0f481e502a9008e08b81e503d2024c04f803107aa018c00d850f01763fe401140639fce100c6e680628047054c1ea813f026a04e417382e30336008c34682ed0c6628f400180d713761a5c4bf40d78c46035c0b0415391aa26cc4da834912f9035e1f280d71236129461540d781ae0c4c308837d1839035e4c28961094a160478c40238c46054c372802302c6035a011c967125626d4011897c82c712943088d9682c3242c0aec90311f21294744415587aa04e409f85bd110e247c51e8ee122d21a340a9c153031226ba0a9c18901af24141dd89bc8063006c09a8139027e1bf40f481e503be14540a786bb00620f3406b40318d4e00c20a7c5351f5d04be2b38aef1fd614f47f440d78126021c4f2907901ad02ee00d813f0a2a077c0f28135027215a41ea85a31c221bbc29d853d0c960acc05d89e5029e450c17f86a8825b18cc1764127a046222a084c37f0211045e043809303be079409c81351c49045600d850f022a2ef47e3810d1f2626c433086690226105c28a86bd0db236a46c5862317ae02746ba8425172504565de8fc7021a3e4c4d884bb0a1e19843348113082e1af408b8623013a045435e86d91b1610a45c941178d7a1b646d441158db23672089c611136104367c9896a821315fc35884f2820f07cc7e2854d05a218bc780410385ee089c7f640ff870a062a078c165032d038e874852881bb324c59c81d31815036612c8b0681af134c8a140cd88aa39ca064c6d722d243cc0a640c78dae0f447e283e90b0e07cc2b482f70b6616bc316862f0d7245a4879854d029a13541b287d100220e141274007800e12d2060c3950bb6170460240bf8b42117a05acb3f012307346084083810622b406388b48107030c0628918810330142e384e5192d01a64ed8e23165e32442188c8b0866323c4ed8a5b14ba42dc0408bd500ca0cf403485a9082e0a4427c803f01a9020685b8c7d165e32442188c8b0866323c4ed8a5b14ba020c3b0876701021c941488e331eba46f4243847b174639dc57b8b251529020e2f280490476399c16286691929020652d8a5d0e5638c40418c69003a020461b8c930542122415190630baa179c32a84e3001218ac3fc4083a33e2edc7198ba30542119c0938019141d020652d8a5d003a3a5c61b8ba3054204f46858039091611fa034cc7d067a16a430091b7189e000461c8367152a07ac7304035965e31a400e825518fa0a442f88035191601a45ea808301021fea034cc69165e02440348c8e812303ec2f8801d14b2) (ReplayFast.packedGroup 6 0x5563588850829324b41c08377110504ce095812916150116022903116ae10a469c407980f226c208bc45f022e26c2097c443218d005e1bf86b10afe005a088c3df0221048635889c282230de4359836b20121f7429290d2821f36f47f985071385039e0be80e7184e10cc61440e7886210bc61640df86ea25e206ece9d230903662838402819f3e4c00d40c18ad63c9c2cb90a900b20862047c28f0c4502062d691b280ff15a400d40678bd63d62030c19d02ae231a01ac035191901562ce84f680971a9c057880710763082022cd3b1a8210945ad403f84aa199a014c8d711b623543098c24804b318c5c681cd1865007e74c801f1aba19d46ab401f9d32007c3398d54803f19c474c400f8c9a0fec7564007808a199421480068007006c171819905c619a400182e7054204946528a730052003c64a8025197a04fc09b84bd16762f6c8db80451962109400f8c85200e019c1ad835d1c96059c758803e804b325453982e705c60a840928025167610bc00f8c851426401c033835b06ba392c65881671d62012c01fd08118e9007e00f82a10092097403f90810e4631d470782b705722eb419b8cca804b049409c813500b62eb45ed802508d602c406787290e5a39a43c689a3198a26847258060801f00a400182e30cd232941508125007e32f40078139026a0d545d68bdb190a009423580b1019e1ca43968e690f1a268c66289a100a9003e171866905ce003c0018029007e32f453a8a73194a2cec1ca83931ea60d2c1a88c8518a20ac40248c7501b22eb201fc669007d00a600182e30cd232940ca82a1188202040148c94810304940e781d1181a2cec09f8139026a32f45d68bdb004a11ac05880cf0e521cb4734878d1346331413e89a100c3321402accb108423a32014c2e30cd200a401fc5a119ad00a617186691882335c1718669197a000c652800f05ce0a841c986fd072a0f540cd83030052141c2868623198a10b401f82ed057e0ae45d68c75030a381c67d403f831e05fc665402986063294150802906521a840c78c75030a147c665875b083e1e3c86d402987aa29d453982a119a60bb42e282bf05660ae45d68ea10bf631d40008c8500520c8c6588b3b0063111c7d04003832a3f6400782e700c2000c2898453006202bc1ca80c08063000c2298513006200fc7ec800f05c6020402a8e7f21fa071c00980e714ed015602a800308a601840ca82e7152a0e04496408180aa0f3400184530a1a144c0308031007e06547ec82e701022a547f6838102e902061e6800f05c639fc87e80130292048c19a82b7028101561e6800308a2114c21c8513083e00c401f8fd9001e0b9c1718393067e0154193803d1cfe0cac87e80130246050407382bf08120bb42d486fd049e04ca02ac2e70102092c001851305c600fc0188453001e0e4c02a8141149a45e42ec833f08a210e420f808f14aa1a8c75e8132811f000c28982e3007e00c4229800f05ce0e4c02a8141149a02048bc85d90fc2092c2288e5f1ece2bb4596892c8103000c289800f05ce0e4c02a83cd006202ec15c8f131fd60bb4034c6fd15dd015607380df056e45e405d400380c200c401f8195001e0b9c0348139026a00cc7668ab7011e159428384e700060e4c1ca80bb057238cc24d91690351000e31184e7006602ac02f8ecd00060f347f68055070222640b88c91191a109c480405590d205da001c623006602ac02f8bb906f6000c06e8c8f1922323463e80811872109c02a875281bb188c09d408f80d200cc76681390062100c6f686fd025d01a6018803f05c601a40888155011e1bf2034c061032a003c173856509ce139427080691c6603741c980bb072903768a680c186f62a52034c4e509ce00c42b28061032a003c1738ded0dfa168c034839302d90186018803f032a3f6400782e705c63d8409080c1021e188c2cf81610a0e070c538806109ca38cc20280bb072a0dec06e41618222039c0a08a4d13ee3f9c7b340c1801e3f6409082e71ec200c401f819505c6144c2868451038629c4060806181ce01840a040c19e2645e420480bb0b5203041ca90951681043e1738f61006200fc0ca8fd9001e0b8c08781550223100c78a8a50821f04847b085650a0e13942d181c300d3043c15c8068821f01a415b8feb1c6501a631180bb072a0dec0d9806881770f344004031807e065400782e7027a12ec25e85a1006202ec2838a7102f2290a05dc4bb0b4212f40ca800f05ce278c52140318b3212f425d90690b3a1684719813d027e00fc0ca8fd9001e0b9c17180310802100c4f18bd70b5200241278b2d018100c668b8e3309c200c415e85d503120ce4049c33b05ee0e4a018c7c102da00c47218394807f003c2c3803f027a04dc25d84bd1ea2085410c8e33075a06441f481731f1e141c0e2403f821e02ec0f9800f05ce024c1c983e9072a0f3417b909908ca161c10b8f53007e0ba401e833b0066411c19f811113ba3cdc0a6841f087211442cf8133823a32dc7cc8c888127161c05d809301be04cc2f0821501a706e44d540938176043c01f8587032a3f6400782e701a604d408880930b3e15a40b08191042e04847cb8a4282c3288c71b82651485024e088858703e6168c37e86d7012611942a6816105661754690818f08121434132800d007a13541bd868b152a0844751416187aa)))) (q (q (ReplayFast.packedGroup 6 0x14c66641378036143c379808102e60b5c53140f79116008c0468087013e027400d851901ee04360868127824e06440ce8b70824f2dec0d38d66821b2e1c1048c9e81fb04346bf8b83032e35b207bc01b0a1e145428c80890806100478a8d210bb2050452682d70102298c376889300a636ca04fc01b013e15ac28c850f1d4a03dc0f385971f86298a07bc01b0a32143c7528fc306cd027e00d85190a1e027407b4097812e083a04ec01b0a1e145428c8abb0c4604da043c08d0046006c445800305ee0e1c093813f013e021c28a850f03be079455d80fd013a188c10741279116008c1c3801b011a146428a850f1d9e0bdc311817303ae02761f38ea50a063a7a046c0230036222c001809d0712143c046812705ee146428a8ecf02e2068408b827705063ef40a686fd07a205fc19984af03b60d9a0d0c01b0b4205c41c485150a323b3c04e814c82e3006c28c809d0a1e0e2475280f71c5e3ad41b340f7800603da0aec1db09223c9a0a9cd93034e2e2208cc1a503662dfa046c88b00460e24001801b0a321454287808d04ee3ef40a980530dfa04620a9c15d0bea41140a9415d8c36373c040815385da0e8c7c5408d85ca000c044801b0a32143c046851502ba0f940f7811302a605c42c081a10d2e0c2c18389510f0625b20d0c961128207244bf4171930a1a5c4e4415382c6254c4de896f0c7a054a0b1c6b11fb63e74366415d80060224046801b07ca05740b189bc82bb16040ae8163822605846ad85a11a9105764dd897f0d2e402a046c90b120a02340ae40238046222a07bc41715f203da09ac1350829053659f8ca9027b065c65b408d811a23c209bc031041d04d62d885a90bce05c208acc6f231600ac5b4410d821a35940ce8b6e821b069c0fa410b8036143c4454107964a045a07dc8b106ea232a068c1a31669033e35e81a10001022600d8587019e034446c8089097a12ec09f8137022a19a40cc8fa90432371c1f48107164a071400d86d90d7a03ec5c98d8b025a065c6ba41078036161c04481371b8e0ec425d84bd04323ea4067819901a223640f9800301f616842b48e110dde141c2f38f4904b60152044c0d111b2033c00d866903320224289850d0a32043437e8107135604f42c383e91ea2085c0d88532820f006c2c380cf0cd20664086859f0dfa022428c850d0a26034446c800313560fa47a88217021604f408383d10269041e36b858703e60bb40a6854308ca041c77c413d80360fa47a886d70dd23c0c7e28135815e0614606410d8036161c0018ceb0b4615a432b80531b610226067819901a2236400d8587011233ac2d1856901f7271c029813c8113033c0b980d111b219a40cc8115011203ec145810d0376044c5c5819d1b0d0436067817301f60a2c334819900363ad48db8e5d07d2266408981dc81f71bf4067817301a223643348199022a022407d83ab07420fa40dc8283021a46dc0e6410d826a045c1828a3b02c503ee067817301a223643348199022a022400d8587021a000c7a8821701f646dc09a888b06f22664823894f046e15fc4e141b9837208440e6c1bf111506e61f483a10756006c7d48141236e04d4182916706661a8487f80f8826b2d846a6819d1a89022600d8587026a0a2414080951f5208646e383ab07d20224819850701f20ccc0c28305183d022604a80890372429c36c86bd060a357a09eca8d0fe61c6c0e640d382c226e2068c01b027a0d0c37e904b1c061d342f080d101a63ea2029c00300a6271a10ec1131991086e0f68b3484270e543118b5c841f083c1098ca1032232b2109c1a50336327207ec38705ee07ac523809d074203f2107ccab193e065465c4209832e360a0c3c29507ce3db40c342058ede32f204dc2f71462090425f90f9013612bc6e241778352204206fc17701be24941b8891c81bf0dbc06f41ff8b422e320fecd6f1b02065c5c241ed997206cc64f41d783ae07b20facb7903222e0a0f6cb31166e065459941d783ae32840cb8cac83af068c0d98c9c83ab17ac02786270ec21da43478a5283a7161471c41cf8012101a09ec01b0ad6161c09e8137160107360898676839318f42af41bf992a2cec0e88c4081ef03dc0a041bb970236540d18d7c82cb01e43a040f1835206ea071c6b10a32044c071863302fe1a34366406787a21b5c2b384bb05ee0e1c033816501e2395c5db849709321b940a741bb822619f2090c121000106de75182f2836b107c20641b3886226c203bc077136101c603889b080df01bc4d841a9896226c20d3c42f1361069621689b0834710ac4d8419d885226c20cdc4271361065e21289b0832b108c4d84191884226c20c7c4331361062630b89b0818f031c00d40078852001a0b1c3d102c503c61c380f080c301843d0418583f206720b3c45102cd040e0e5837a80cf0e1c081404f809e019a04bc28d012d060e00185ba819b173c066410d821a006a0bfc07f22d105f61e5874882f3072c5214177832e21b20bac56b1e4e00bc3f44013949a004c0c1417385d6000c17841719c22087c3754167911614545eb407580ea26c2099cbc7026643545ce404593620dec1ca80ad0089022604a80890029048e49788b102be2472055c00d002202aa009c0130022048a0b0c4a51361039e4d880e71cde2c6a096cf8f025a10120abc9b10f3632a2030c1cb00c1) (q (ReplayFast.packedGroup 6 0x1744046804318de0a2c2e785cd0c3216a42db825500de3cfc19e8d05022a0214055804f17d22fcc3e38bd08157347c6978eb50165013e0278b811a9a151c75a8d9c810b1d847188223010a353c68f8d4d17d2315431382c9077a3ad46a84085861e32fa037c5d1011a0a2c2e785cd0c32095403787611c620a34055406f851602342e7861904aa0a3405b808500dd02de05b8b4e810b02145b98d7d0092151c2f5823d03fa306419f80b918b9021602b87b71dd2021419f81fd0d7e1404593819718b502e628086be81671b1c69840ab98de045407e8cff00df34ec6a0819716b5010e32882770c32000c26385a10b520a2c30c8003098e130c2b385d10b9e172c2e6825500860cf405980e301562dc45bd8b6516922d540158cff0ea619ac3db8edb01722ca2021c28b0c32000c26385d10b9e173412a804300de038e07b8b9680df01bc055c13d0c4101be5b88b7b16ca2d2458b8b55005633fc05580e4808717342d4828b0c32000c26391970a0e106402185cb17c2130c2e8907f1ef620a40018339211a459c87e82df1789010e037804304ee3222021c619008502e6162904e80df1864021806e816702e4059849c80df16a430c80e3067a3dec2e6828b0ba2173c12a806f01ce19445b28b9516e22d245bd802b19fe1d4c33586611db5039e1468b9680df01bc07380f79aee065c6c740e78092039c69f8d031ace33fc3a9866b010a3ba46bc833f0c49039e02481971b1a351c68785eb19fe1d4c33586610475038e30c8f7b0b96173414585d10b9e16dc12a865101c503965b28b95172e2dc45a4804f00561c42071c0e501ce2e545cb8b9116e2038c5a440e780de336c66b8cd103aa31ea072cb1717d62fb45fe81970d8e2fbc75a8bfe81c700ac0ea40e183be03765388c4681571d4c33580aa81a7015c208409f813e35aa05bcd29032e34aa055cedb058a3a6a050c4f90829027e6bd819716fd025659a81971955024e598819d1939023630c80898352019e42180038006019a034ce17165900d60498394805300a45b28d53033a063c6a38efd1ab5008e10d80231662069459b4023831e0382009c0230026069c0d28b5c804734ec5ad81b31a91004e5ab818f1a79000e00d850d000605cc12a806900260a2c011828304ee0a3408980351dee021c59781a7191500a65b28d3f034e354a011c01b0b42326a009c0950036143428380030052023403681130f82161401181cb01c2027c73f82bb002613447838e508027008c0e580890026050204fccb90302067427f8cac812b006c2868507000600a4046806d0226008c0e5808901c218a40f180e513be196c3be8a76811b006c2d0821c8053006c286800302e6095408980691922000c0b98289003614340898b368007023401183810036143417286230046023403c8189012a141c04f80030052034c5be40298046072c00d8139015605d2001c2e50c46008c03c8189012a000c59b8cb915760584014894d148226ea04fc01b0a1a141c1728023011a01e40c48623013e000c59b813915fa2ea4638894f138223641528164813f008c0e581e313be084c3be8f3a812b006c09f81fe811b0b944964087991e0a2c65c406980460dfc4c0806900cf019c4e1406980d2008c1bc899880d3006c496802306da072c17b8087074201a409c813f01420a04146809504ea141c7a08333230a03e41b384fd041d01a6496808707420bdc00d82e500460db4286850701ba01a42d08669033206fc8db814c80d30b94334801b0a1a021c1d082f706da141c06e82e50046072c0448199037e06f48db8069022e0a0c19980f900261f52043c36d010e197c2808e44810f0bdc172836d048a09d41358277010e271c1e883350d3e19a400d8087138e0db417b83d1066a0ccc046809f016e1684286918501c332840d381ec816f06645c5409f80361434089408d8dae384c321862d038e05ec57a8a05159e14340d9408780461b7437e8669033236ac5ca86c903a236d42808c6480d315ac0b440678112241c86e8023810e023400d888b0a2a1464287806707ca008c4e189c11302044c34b816280470b94011801b1116166c034850f1386066405b8f9d01c5019e011801b111602342cd80690a2a1464287800302e6270c4e0811307ca3f6c0b187ff0d2e1ed44c0856100ce266204ecd9f172a36ac0ce91971b19023600d888b0a32143c04686690332270c08986b11b5636d40408dfc811b0b94496801b111614640c4801b111614641728623004614542878003138627041f286b102c636bc34886970d7a271c0338980810f022448340539f863e145928df08047222c04680870046027400d85190c4616742d0813f0a1e14540018053026a075a029c01b0a2a000c353865700a5027600d85190b3a168428a8d2120d2038402940238036222c28a8519010e0234011809f01ce02742008d210bb22f84029409d9116023404f801b0a1e027428c81070036146431140e78036143c0ae81e103b606ac04e85150a32000c31180f7022e039c7529175024616a41178b4081ef027400d85150a32100478a8d210bb2050407b801b0b3e143c379808107460e840b982d706c503de00d85150a3210042ec8d2100a5027e4458023011a021c04e801b0a2a146404f80f70b3e188c08b84011e2a34842ec8141026e014e00d85151126) (ReplayFast.packedGroup 6 0x32c31140b18d5600a2049c0930322069c599404987f603a200cc01900922ce40ce8cba803300646574071809200640388b7716fe066c5c4407180e2063c0ce8d8480e3364c0d18d7a804f249c03580e51a2e00f4273848b08f603540c285ad004e052c03d84d480bf13540c24049899e3342013c03d02961fa48b140198032062401384cf172206cc2678da6804f062400c811902a5006606c811302c604a47118ca3036234d4024801904aa01c4116825f1d3a009c8cf80c318622f2c20a8b2515f23e147e185df18c22fd402f8ccf068a0514058817e8033388c69a8a6f020e46dc75a8c61199e0d1412687610eca38c439f812b09de039c27a80c31e223c1c74e8c311796344462780190b6e16a4111841906061df2095ceb5199e388c69a91b718c209343b3872514de062c6c981ab15f2139c5fa8c3102563cd20d8cca3035f465c71580090186455206ccca306be036400484190b52030c200416395d62b1c2e783308253044c5b68b890b9e17dc0948a09080904a62fb85cf13f629bc8cb8e2b1c460cf40048b53162a101c0b1847b09062dfc58681291cc63bf40588b8f04aa3c2a0d5c41703561052083c07b01ae041c20b81ab8b52073a0c5c06b01ca11ec0c5818509ea105c20a8011228906862298aba8303060483141979af236440cb8b98832b36240c78b7a83270e543e88392831702fc07284e1030906262fb804e830f33240c38b3e80db01b46c48d6703662dea036c06d032a068c5b84187836632a20c2c9270a9901b65c681971ae5009603689fd031e00920c1c28d041d0606005902a80cb07cc07c821700ca2be41f58f5f1ced02a600184c280bf34d45fa82c91b4900ce019805f087a02a20bfc70b0ec208fa0bdc1b70df904f62e7813c82f3007c0fb8dee82eb26e4255884282e3000c7b8416b80060bca00dc18b0035011e023801a82d3384c00d416797c2006a042c085003505968dd801a82c7074c00d41618c6a006a0aec1670035053e0ba801a821f043c00d41478ef6006a0a0cbbf0035015602a801a81b3036400d40c18182006a09fc61f003504f60d7801a8273053c00d400f801e006a09bc34f003504d6398801a825b188400d41258bfa006a091c3430035045629b801a820f41fc00d4103969a006a07ecf51003503e67d4801a81ef3c9c00d40ef8432006a074cead0035039e2c2801a81cb166400d40df8a1a006a05fc565003502e62c3801a816f12dc00d407d8b46006a035c59d003501162b5801a803f159c00d400d803615ac1e985970036007c00683d3052a01141f3887b0d9d011600f82e1001a0f4c00e81f104a216c47138e1e803f006c1708fd900420f4c0f883b7076202da006c01b1fb20084073877d05c2007412380df071a01740358011001a0d3c4458ac50a26011400f807c801b006c1e9856b0b2e006c7ec8021001a141c3be400d8036003436740b7872a0a5475183bf0dfa222c0818abc801b006c170801d1fb200841e981f1001a0044268816b028e02dc00d85850c06181428240b784a21f040c3403b9fbe006a00fc075165d007600d83d30ad6007c1038fd90042222c07b80bf01720d3c15082c5060a0e3c01d807d165e01d4289845705c20adc00e407d8036070c4e1838f060a16840c98c588077006c7ec802101720e3c18283d30ad6007c10380e91116165c2d080bf0a0e1434353877d016e20ec6b0401f85c202fc00f80e70dfa09c400d834f01723f6401082e1003e188c28681c31386037c1c680f707a600ec077888b191e039435e810680770a541618be30bea222c4058106803f006c7ec802101720b8406f838d01ee0f4c2b5801f0a263ee4009401f80363f6401080b905c2037c1c680f7017e0f4c14a82a1058a007400282b9056e466c3be91230076005400f82db10f500763538b4100fa33e45b18d591a4a00744ec849e81ef006c7ec802107a615ac17080ad0a261d8c2cb40e780360f4c7ef40bf817e006c7ec802105c202b40528513224102fe0c180f901ce0b8400d80f70a26103c05f8115094102fe00d851307a615ac0f88117017e16647f190030efe081a07bc01b1fb2008444580f70a3e01142d08a2a81cf006c07c8fd9004202e41c783050306222c1e985850a0e1434457840f05c2011431185a101ce09bc37a8a2f0a0903e600d80f901fa144c08ad04516a1041e358819318ad03f600d80f91fb20084289850d083a004489040f980363f6401080b9071e0c140c180f701fa137407c40fd803603dc7ec8021071e0c142fb80f98986004a07bc01b07a6103c6f0812c81cf006c2b580e70b42165c12b801281cf006c7f18a2b208902e605c904b003607c405c86d71fb200841e980e7030e13a45a840e799ce02e2072c4ab1371038e4f389eb13f102e617080b88197144c00d40c38a0e006a05cc01b1fb2008444586fd02f102de0928075178102ce311802b1bf9018e0198062815743f4792409f8f96255c06188e0812b209c0658814811b2234265885b110222440c28698810b159428984e709c213948a640478ad6161c023406f9dae06d2027c6230c3600ae13b802a8087025464f402b8ba202340218c6f0516173c2e585cd0c3216a412a806f1a9635ac6cd8d2d005633fc3a9866b010a3cfc19e8bf11bf6013a042c08d0086172c03785cf0c320a3404f406f9bf6))) (q (q (ReplayFast.packedGroup 6 0x1e12a8009000e0e4c1ca82f7016e009c0b9816b07ce005400c8171001e15240a382bf02810066013801f0a960d4c31989e109360adc29c400f84aa05cc1f382f702e2150401f4007804e0954003817302d60054007854113ae09545a0803f1eda2ee2007c00704aa05cc0b580150012003c00180270026032c05b811700ee037c27d89c31eda0074355801b009601cc046401587ce02dc16c82d70492091c31880db0c8e16d402483fb01da01dc0a080150a921c7a007c009001e0e04445400f800e0cfc013801304aa00c45ac825502e60b64162802d169617c4037823e800f009c0048255029205cc0b58057165e095401382d9000e050c5a040078026009c16c806904aa02dc06f82dd0006119c15b80190572003c01981330a821f4c2ef81ad04be0554003867517ed01a612a8b591a3a09641308cf31eae350a02bc25500120524013803100560146004888a806305ac05b8b5b16c219c45af803116c900b602b805116960b5c589402b800601cc42140278056002412a8003015a114c22e802700d200b45cf816b003204ea034c00904aa000c056845300d2051c09c8255001201a400180ad08a6051c2a48499147a01dc22e8005004e02940a7816b0fbe437c32382bd02760ce412483011c3d009e12a800900d2000c056845300ee0e4c1ca806b004d01de2a5808b028101ae14a82f707ce000c6ed817b022901a600180b70159008e00180ac8027004c2228013088e008c00980df00d100fe0718a851516096454f4033803e16d432391a2804f09540b540238026095421c800305e6006615c82b701d1004e00180270312008c7118255173600640048eb5236e0d9c0a48013099e0c7200cc255003200248db82550726388c75a8032804f06247118255004e002475a91b7000600fc1c9803382e601ec1f38192805709540b9402784aa006600480188047095477e82550046001474e40239c4609545968003006500260018009006e02040118027099e00aa004c0270046020401b8009005746dc005402780f6270c358803701660002004c037098600dc0048077010201e2004c09700f6270c03b8023010200dc06b8623009e02cc01585b10bf200243588196801303940359155004e00240e0409780ee020401b80b1016604aa03bc023006e46da013c5d700ed008e01b80810046188c145802703d5008e04080370046133c04b8187006e041a04bc023099e020401b807980f22cfa011c0370102035c03d800b0356008a040c1df002101e666481a3196d009e01b807b004e133c02180d91dce002a013c03714fe2cfc03c8027025a05340d99197199101e601b804319860364773811880bb000c0ba403d8956031439a81fa802300dc03d8fa10022133c04b807b006e3e8400884cf03d2035c0668e751d9a01e47d080cd138600f40408000807b13c456b40318c9e1bf2008c0370062249c00180a300f600f400f811d01ae07a407281291cea1afc04c844f00ba0ebc008412980f602cc7d0815681330264883868902f1047603d8fa1023900f6054803180f6035c01b803d034200c47958037041d00f606b807b0006270c01881291cea020401e4129806200dc0c1801f0272125c24a803700420afc84140a382e601ec0518165014604a432880d7023a020473a81568253028c018818301ae39d4040812882a7013c2fb814c8087010c0c4802281df00043588aaa8183270c445803ba1ba241a01cc04503e2000c0138039007623ec1018ab501dd01968db8064805f030401781d9234203e200dc01b0c3a37b20a2c90701eb3b644cc40bf8ac6160435883e5139e37dc7f98f1f0ffa200c3a3875102fa0832049c00301e9002e00580be8087024c021412b80f60482094c07b023b270c01ec03d0001036601b807b020e465c01140d59b22368c0ce8b9881a31bf4091400b801606740c78cac817f32ac0688cb880bf2dc40c78d72802300440048407080616b423d805e81770aec013409580063cba042c0b91465020e4e3863b129d00f653e8c44807300e401e80f680f330ec61f819b187901de23d8184806b000c08f40198a3e001600180d70186032c00c80050002055403a80770d6221c2002c00501ae032c00180ad0186262475a81d68053133c59f40058196044c00280cb0c46133c01481a9197100a600c80030196035c41580791021006600180cb0c46035c0568b370196044a005cb3703362cca002c4e709c2139406b80cb000602b405f800501ca002c041888b1c6600a41ca8393006a3b2405d83a701ea03640c2818100322cac58482a9013e20ba041c005124e039453f8f628053035c44580851485002e07284e109ca02fc42a81670dde418c1d3800b20560612002c00301ae032c00283950d5602b4014400581ae032c00180ad000a0e4c0a48028800b020c1ff80d509ce139417b8095067613ac5db800502e6467c7b6854b1c8d025600180d7019602b41d08095016302c408cc195023206745c640b19b32360c0d18b86812b030c0658ea51d6a2c943e8408381aa030c00184e709ca035c06580ad111638cc0588395072600d43d780bb079e03d406c8095161e047404140959116036407a80ad109a025408ec11d171a2e1c75281198336065204ac095161d036603c8075105a21344188683102902c606b80cb000602b404280b081ab) (ReplayFast.packedGroup 6 0xc0264007802a001c0058010800f005400180b701a1001600a8003026e058400586fd0d7a19a40778cd68007000c1e880150036049400589aa80070004001800d039600144898007114e02bc4518053001e301c2678c10800f000c0f886d700fe072c7018ce7003a448c032814b115e11940244005800a04d4010801d00d203e2002c1cb001a001a001c00d0396004c0028003000f236c4638061000e1a5c4e181111071001e00681cb11b6231c030857f0d620dfc34b8017072e4022002c0010026003445240038dae004c00c801f07a200140e5802300c600f402b806f0006001c04781048047001403a84cf01122cd200fc075001a072c011801f072603ec597401f83e60fa417b8170803307cc00986d701be007c1f482f7003205c200fc00d019d006606f81f307a21b5c03f83e9010a00bc00c80fd00e201cc063864f1e01004e00d81351b72004a00dc001120d0016002801591b20036004800d1386032c357801b001a270c042818d002a270200dc1cb001a030200cc02d01fd0056358857f1bca04bc3da83972041003606f8009811201d401981cb00460a3400140078dca133c24c4005808a406401f400382263324267802a8003000400186dd000e006c4a7808311160f2400489c11f6e1fcc38d80051386037c03d400587923edc3f887ad0d2205bc0028151017a03da004c001000e000c36e80831d9226043498e65021e1faa002c3c90dbe3aac3f5839b2261000600088d90036222c00186dd0416001401a86690dfa01ac0cc8bfa800b082c0a287c10019000e002800111d6006c44e800312ba36e476c805900ba26b44bb86c3001900160018005000e00244a786d7001a03d2004c05912d5001e00088d88007271c0038003000e0004004885e800f000446c801501be0a840e5800700ea030c07584cf0052025401540158416270c01d800580022364001c01b1115000600080370002000c06f89c280070004033888a80030024000820b099e00e426780a908f6000c0028a7f002a009c0454015800a46dc03c4003815211ec267801f009e16c40028a7f1cf60052000c001003207e41058009004a010c00f803f0006030c015813d22b20334036805e8087024c03e8089174d0096021807709320092000c01903f200040258093004b01f4012404b803e00fc24480398226001466491b71e560532000c019099e000c0618ed1022602240158cbf0c4602cc00086c7010d00ae08980891971000e2678003138500960448bb1099e2e9a00cc20b0032066401c4019804a0024445805d13720154170892d0056006402581591382043c39940258012222c01280df1386019e06582fb1381009603381f90012133c04689c30186009403a89c10112056459a8081180d00962678009004a044c65c86231ef60b84102408d80ce133c001c4ef0012082c445808900ea28640018b3480cf29544e38067017e042c4e140678416072c3a580c10186270200cc01900cd000e00180e08117000c06e4081800602aa00ac015030901f604f8066808f000c023407b81e2019a03bc003033d01d603a806680e70054064407180064142037c003215101b6001811a80d7040403340698006446a032c00301e5017e588806680b7000c78e40599b7e019a02bc003014d0156062806680a712ac033404b8262019a024c0150a9900fe00a807c807b005402c805b042900360f8800c8073000c033811f0cd204045ed4033967e133c59a40298052010a006cf6d0019002e001800a806302dc008402f8dae3a2a016c3850135009e49380548043006c37a401da242006e0018020803301cc01e40158012005405c8906802b039c4e190dd1115004e00182ee8023002428f400b81be0052003c0031d4e400c2e983d703e2001403f86d7018613fc27b80eb0c56195423e8485021a07641004005843a00140088094800b002400280070016054c664400b800a2cfc0d9812c800f02ec44580b51889001600286090162001c00c8b87034a2dc430480b10012004c28f84fd1732106476f800a803306cc0c78d711d6a368c3628a071b41004e0618414800f001430480b10f82180400981b3031e35c45738da3000e25c2009c609016218043e08b87140a2e640d28b71000e002e3628b96800f16a42d8800909ca4114351851f080201fc0b484811ced0016622800b170e2e3400c85f90bee17d40038b55024e2dec06a8bd709e20d14002825500250066005801900ba2e1a00cc00b171a01445c38019024e3b9c77d828b02d9006600f801c800f16c42fc85f70bea001c5aa8b7b01aa0d1427880128017311400c8d99004e3b9c61789fd02ba06bc6c180b31b461e1c2d885f900161f3c69940198032006c013c1890219006e004801b004b000c0bb401d814201f200dcc451dce024200cc1a70012017c00c888b1a2e009200cc1a700be02c40048c4500323a945698d37004a2be47e18f8517f236bc04e82c910de014c432401995ea02c43e080e7018613f427a8f071d3a36bc51a8bcd1a26388c0388d370b860aa419140158012006400a888a8033002401780c3099e1bf40758042802b1f040e5802f01ce01140918039002a01940364015839600bc0a940139dd23b5c069400f82b6057c42b4007800e02dc01384cf001e004c03c4007800e002e00780270026002a007c2550c46)) (q (ReplayFast.packedGroup 2 0x2c0918011016e004a003c00f002a001400181cb0d4e0034003804712860dfc00b8c9706b2002c090401792861a5c020895e801b005400280030dfa003400581230062195a007c015000a072c003800b001e004e02383cf027e016c081400f802a002c4e18005000e011c0c680030cae00340848942801b) (ReplayFast.packedGroup 0 0x2880090196000448380030396001400a80070dfa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25302 : (runProg 6 (evenMask 217) (s25302,get4 s25302 0) p25302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h32 h39 h60 h63 h64 h80 h88 h96 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4521 u32 32) u39 39) u96 96) u103 103)
  have u81 := (R (R (R (R Z4522 u32 32) u39 39) u96 96) u103 103)
  have u33 := (R (R (R (R Z4523 u32 32) u39 39) u96 96) u103 103)
  have u97 := (R (R (R (R Z4524 u32 32) u39 39) u96 96) u103 103)
  have u56 := (R (R (R (R (R Z5728 u32 32) u39 39) u96 96) u103 103) u120 120)
  have good : Claims4 f s25302 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z718 u80 80),Z6020,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1759 u97 97),(R Z7187 u64 64),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2615 113)⟩,⟨⟨Z165,(R (R Z4980 u32 32) u96 96),Z165,Z165⟩,⟨(R u88 Z1027 88),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1956,(R (R Z7415 u16 16) u80 80),Z1956,Z1956⟩,(R Z2916 u61 61)⟩,⟨⟨Z308,Z5248,Z308,Z308⟩,⟨(R Z1304 u81 81),(R Z6700 u64 64),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u108 Z2225 108),Z7525,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z505,(R (R (R (R Z5600 u32 32) u39 39) u96 96) u103 103),Z505,Z505⟩,⟨(R u60 Z1433 60),Z6859,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2395 45),Z7774,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4772,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z906 u17 17),Z6132,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1819,Z7245,Z1819,Z1819⟩,(R Z2678 u124 124)⟩,⟨⟨Z186,Z5058,Z186,Z186⟩,⟨Z1095,Z6432,Z1095,Z1095⟩,⟨Z2030,(R (R Z7447 u16 16) u80 80),Z2030,Z2030⟩,Z2991⟩,⟨⟨(R Z351 u103 103),Z5345,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1344,(R Z6763 u64 64),Z1344,Z1344⟩,⟨(R (R u108 Z2293 108) u124 124),Z7582,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3351⟩,⟨⟨Z541,(R (R Z5664 u39 39) u103 103),Z541,Z541⟩,⟨(R u93 Z1484 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2478 108),(R Z7816 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3674⟩⟩,⟨⟨⟨Z87,(R (R Z4850 u32 32) u96 96),Z87,Z87⟩,⟨Z967,Z6244,Z967,Z967⟩,⟨Z1850,(R (R Z7303 u16 16) u80 80),Z1850,Z1850⟩,Z2759⟩,⟨⟨Z255,Z5096,Z255,Z255⟩,⟨Z1140,Z6540,Z1140,Z1140⟩,⟨(R Z2078 u103 103),(R (R Z7466 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z401 u80 80),(R (R Z5432 u32 32) u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1368,Z6793,Z1368,Z1368⟩,⟨(R u109 Z2321 109),Z7697,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3433⟩,⟨⟨Z560,(R (R (R (R Z5725 u32 32) u39 39) u96 96) u103 103),Z560,Z560⟩,⟨(R u29 Z1505 29),Z6956,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2528 49),Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4915,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z999,(R (R Z6312 u16 16) u80 80),Z999,Z999⟩,⟨(R u109 Z1905 109),Z7383,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u63 (R u56 Z2796 56) 63)⟩,⟨⟨Z286,(R (R Z5157 u39 39) u103 103),Z286,Z286⟩,⟨(R u88 Z1228 88),Z6616,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2164 108),Z7491,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z483,(R (R Z5510 u32 32) u96 96),Z483,Z483⟩,⟨Z1407,Z6835,Z1407,Z1407⟩,⟨(R u45 Z2338 45),(R Z7731 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3500⟩,⟨⟨(R u108 Z601 108),(R (R Z5970 u16 16) u80 80),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1567 29),Z7082,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2576 49),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z722,(R (R Z6042 u16 16) u80 80),Z722,Z722⟩,⟨(R Z1763 u97 97),(R (R Z7196 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2628⟩,⟨⟨Z173,(R (R Z5003 u32 32) u96 96),Z173,Z173⟩,⟨(R u88 Z1032 88),Z6378,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1962,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1962,Z1962⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z323 u39 39),(R (R Z5261 u32 32) u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1318,(R (R Z6716 u16 16) u80 80),Z1318,Z1318⟩,⟨(R u108 Z2270 108),Z7535,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3318⟩,⟨⟨Z510,(R (R Z5609 u39 39) u103 103),Z510,Z510⟩,⟨Z1447,Z6869,Z1447,Z1447⟩,⟨(R u109 Z2421 109),(R Z7786 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z923,Z6148,Z923,Z923⟩,⟨Z1825,Z7251,Z1825,Z1825⟩,(R u113 Z2708 113)⟩,⟨⟨Z190,Z5066,Z190,Z190⟩,⟨Z1114,Z6496,Z1114,Z1114⟩,⟨Z2045,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2045,Z2045⟩,(R Z2996 u124 124)⟩,⟨⟨Z357,Z5357,Z357,Z357⟩,⟨Z1348,(R Z6778 u64 64),Z1348,Z1348⟩,⟨(R u45 Z2299 45),Z7589,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3372⟩,⟨⟨Z545,(R (R Z5680 u39 39) u103 103),Z545,Z545⟩,⟨(R u93 Z1488 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),Z7838,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,Z6264,Z980,Z980⟩,⟨Z1854,Z7309,Z1854,Z1854⟩,Z2777⟩,⟨⟨Z264,Z5121,Z264,Z264⟩,⟨Z1167,Z6556,Z1167,Z1167⟩,⟨(R Z2082 u120 120),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z5446 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R Z6805 u64 64),Z1388,Z1388⟩,⟨(R u109 Z2325 109),Z7706,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3456⟩,⟨⟨Z564,(R (R Z5732 u32 32) u96 96),Z564,Z564⟩,⟨(R u29 Z1509 29),(R Z6991 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2532 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4939,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1009,(R (R Z6320 u16 16) u80 80),Z1009,Z1009⟩,⟨Z1936,(R (R Z7400 u16 16) u80 80),Z1936,Z1936⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z290,(R (R Z5165 u39 39) u103 103),Z290,Z290⟩,⟨(R (R u88 Z1248 88) u96 96),(R Z6628 u64 64),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨(R u108 Z2178 108),Z7497,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3199⟩,⟨⟨Z491,(R (R Z5533 u32 32) u96 96),Z491,Z491⟩,⟨Z1411,Z6840,Z1411,Z1411⟩,⟨(R u109 Z2358 109),Z7742,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3506⟩,⟨⟨(R u108 Z611 108),Z5978,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1591 93),Z7120,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2587 49),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4743 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z767,Z6060,Z767,Z767⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z177,(R (R Z5010 u32 32) u96 96),Z177,Z177⟩,⟨Z1039,Z6406,Z1039,Z1039⟩,⟨Z1968,(R (R Z7438 u16 16) u80 80),Z1968,Z1968⟩,(R u60 Z2958 60)⟩,⟨⟨Z332,Z5271,Z332,Z332⟩,⟨Z1323,(R (R Z6733 u16 16) u80 80),Z1323,Z1323⟩,⟨(R u108 Z2277 108),Z7552,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3323⟩,⟨⟨Z518,(R (R Z5627 u39 39) u103 103),Z518,Z518⟩,⟨(R Z1463 u124 124),(R Z6877 u64 64),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7796 u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4805 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z932 u81 81),Z6192,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1834,Z7278,Z1834,Z1834⟩,Z2731⟩,⟨⟨(R u1 Z195 1),(R (R Z5077 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1124 88),Z6510,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u56 Z2049 56),(R (R Z7457 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5367 u32 32) u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1353,(R (R Z6783 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u109 Z2313 109),Z7610,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3385⟩,⟨⟨Z550,(R (R (R (R Z5709 u32 32) u39 39) u96 96) u103 103),Z550,Z550⟩,⟨(R u93 Z1492 93),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),(R Z7845 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4877 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z986 u81 81),(R (R Z6294 u16 16) u80 80),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u108 Z1858 108),Z7318,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z2781 u120 120)⟩,⟨⟨Z275,Z5132,Z275,Z275⟩,⟨(R u88 Z1177 88),Z6572,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z2122 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z459,(R (R Z5457 u32 32) u96 96),Z459,Z459⟩,⟨Z1392,Z6812,Z1392,Z1392⟩,⟨(R u45 Z2330 45),Z7710,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩,⟨⟨Z573,(R (R Z5762 u39 39) u103 103),Z573,Z573⟩,⟨(R u93 Z1533 93),Z7060,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2552 113),Z3826⟩⟩,⟨⟨⟨Z157,Z4946,Z157,Z157⟩,⟨Z1019,(R (R Z6332 u16 16) u80 80),Z1019,Z1019⟩,⟨Z1945,(R (R Z7405 u16 16) u80 80),Z1945,Z1945⟩,(R u56 Z2843 56)⟩,⟨⟨Z294,(R (R Z5211 u32 32) u96 96),Z294,Z294⟩,⟨(R (R (R u88 Z1252 88) u96 96) u120 120),Z6664,(R (R (R u88 Z1252 88) u96 96) u120 120),(R (R (R u88 Z1252 88) u96 96) u120 120)⟩,⟨Z2209,Z7512,Z2209,Z2209⟩,Z3208⟩,⟨⟨Z497,(R (R Z5540 u32 32) u96 96),Z497,Z497⟩,⟨Z1416,(R Z6847 u64 64),Z1416,Z1416⟩,⟨(R u109 Z2362 109),(R Z7747 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3534⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5992,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1734 u33 33),Z7147,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u49 Z2591 49),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4757 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z774 u80 80),Z6084,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7209,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2670⟩,⟨⟨Z181,Z5027,Z181,Z181⟩,⟨(R u93 Z1077 93),Z6418,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1973,(R (R Z7442 u16 16) u80 80),Z1973,Z1973⟩,Z2965⟩,⟨⟨Z347,Z5318,Z347,Z347⟩,⟨Z1333,Z6754,Z1333,Z1333⟩,⟨(R u108 Z2286 108),(R Z7565 u64 64),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3333⟩,⟨⟨Z531,(R (R (R (R Z5655 u32 32) u39 39) u96 96) u103 103),Z531,Z531⟩,⟨(R u29 Z1473 29),(R Z6883 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2466 108),(R Z7807 u64 64),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4831,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z957 u17 17),Z6216,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u108 Z1846 108),(R (R Z7296 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u56 Z2748 56)⟩,⟨⟨(R u65 Z233 65),Z5090,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1134 88),Z6524,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2069,(R (R Z7462 u16 16) u80 80),Z2069,Z2069⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u88 Z391 88),Z5380,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1357,(R (R Z6788 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u109 Z2317 109),Z7688,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3417⟩,⟨⟨Z556,(R (R (R (R Z5717 u32 32) u39 39) u96 96) u103 103),Z556,Z556⟩,⟨(R u93 Z1496 93),Z6950,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2523 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4909,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,(R (R Z6305 u16 16) u80 80),Z992,Z992⟩,⟨(R u108 Z1862 108),(R Z7352 u64 64),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2785⟩,⟨⟨Z282,(R (R (R (R Z5140 u32 32) u39 39) u96 96) u103 103),Z282,Z282⟩,⟨(R u88 Z1181 88),Z6596,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2156,(R (R Z7486 u16 16) u80 80),Z2156,Z2156⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z472,(R (R Z5481 u39 39) u103 103),Z472,Z472⟩,⟨Z1396,Z6830,Z1396,Z1396⟩,⟨(R u45 Z2334 45),Z7720,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3493⟩,⟨⟨Z593,Z5958,Z593,Z593⟩,⟨Z1553,(R (R Z7074 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2556 113),Z3854⟩⟩,⟨⟨⟨Z161,Z4960,Z161,Z161⟩,⟨Z1023,(R (R Z6341 u16 16) u80 80),Z1023,Z1023⟩,⟨Z1950,(R (R Z7409 u16 16) u80 80),Z1950,Z1950⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z299,(R (R Z5224 u32 32) u96 96),Z299,Z299⟩,⟨(R u93 Z1286 93),Z6676,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2220 108),Z7519,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z501,(R (R Z5587 u32 32) u96 96),Z501,Z501⟩,⟨(R u60 Z1423 60),Z6853,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2383 45),(R Z7768 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3564⟩,⟨⟨Z671,Z6008,Z671,Z671⟩,⟨Z1749,(R Z7162 u64 64),Z1749,Z1749⟩,(R u113 Z2605 113),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z719 u80 80),Z6024,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1760 u97 97),(R (R Z7188 u16 16) u80 80),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2616 113)⟩,⟨⟨Z166,(R (R Z4991 u32 32) u96 96),Z166,Z166⟩,⟨(R u88 Z1028 88),Z6350,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1957,(R (R Z7417 u16 16) u80 80),Z1957,Z1957⟩,(R u113 Z2921 113)⟩,⟨⟨Z314,(R (R Z5258 u32 32) u96 96),Z314,Z314⟩,⟨Z1307,Z6704,Z1307,Z1307⟩,⟨Z2235,(R Z7530 u64 64),Z2235,Z2235⟩,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨Z507,(R (R Z5601 u32 32) u96 96),Z507,Z507⟩,⟨(R Z1434 u32 32),Z6860,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7775 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4773 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z907 u17 17),Z6138,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1821,(R Z7247 u64 64),Z1821,Z1821⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z187,Z5060,Z187,Z187⟩,⟨Z1102,Z6440,Z1102,Z1102⟩,⟨Z2041,(R (R Z7448 u16 16) u80 80),Z2041,Z2041⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z352 u103 103),Z5350,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1345,Z6766,Z1345,Z1345⟩,⟨(R (R u108 Z2294 108) u124 124),Z7583,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,Z3352⟩,⟨⟨Z542,Z5666,Z542,Z542⟩,⟨(R u93 Z1485 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2485 u80 80),(R Z7817 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3675⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4851 u32 32) u39 39) u96 96) u103 103),Z88,Z88⟩,⟨Z968,Z6252,Z968,Z968⟩,⟨Z1851,(R (R Z7305 u16 16) u80 80),Z1851,Z1851⟩,Z2768⟩,⟨⟨Z261,(R (R Z5104 u32 32) u96 96),Z261,Z261⟩,⟨Z1146,Z6546,Z1146,Z1146⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R Z3051 u127 127)⟩,⟨⟨Z406,Z5434,Z406,Z406⟩,⟨Z1369,Z6795,Z1369,Z1369⟩,⟨(R u109 Z2322 109),Z7699,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3434⟩,⟨⟨Z561,(R (R (R (R Z5726 u32 32) u39 39) u96 96) u103 103),Z561,Z561⟩,⟨(R u29 Z1506 29),Z6957,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2529 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4926 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1003,(R (R Z6314 u16 16) u80 80),Z1003,Z1003⟩,⟨(R u109 Z1906 109),(R Z7387 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z287,Z5158,Z287,Z287⟩,⟨(R u88 Z1230 88),Z6620,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u108 Z2173 108),Z7492,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z486,(R (R Z5524 u39 39) u103 103),Z486,Z486⟩,⟨Z1408,Z6836,Z1408,Z1408⟩,⟨(R u45 Z2339 45),Z7735,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3501⟩,⟨⟨Z605,(R (R Z5972 u16 16) u80 80),Z605,Z605⟩,⟨(R u63 (R u29 Z1568 29) 63),Z7084,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2578 49),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,(R (R Z6044 u16 16) u80 80),Z724,Z724⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7197 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z174,(R (R (R (R Z5004 u32 32) u39 39) u96 96) u103 103),Z174,Z174⟩,⟨(R u88 Z1033 88),Z6380,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1963,(R (R Z7434 u16 16) u80 80),Z1963,Z1963⟩,(R u113 Z2939 113)⟩,⟨⟨Z328,(R (R Z5262 u32 32) u96 96),Z328,Z328⟩,⟨Z1320,Z6720,Z1320,Z1320⟩,⟨(R u108 Z2272 108),Z7536,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3319⟩,⟨⟨Z511,(R (R Z5617 u39 39) u103 103),Z511,Z511⟩,⟨Z1453,Z6870,Z1453,Z1453⟩,⟨Z2435,Z7792,Z2435,Z2435⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4791 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,Z6152,Z926,Z926⟩,⟨Z1828,Z7257,Z1828,Z1828⟩,(R u113 Z2713 113)⟩,⟨⟨Z191,Z5071,Z191,Z191⟩,⟨(R Z1117 u24 24),Z6500,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u56 Z2046 56),(R (R Z7453 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R Z2998 u124 124)⟩,⟨⟨Z360,(R (R Z5363 u32 32) u96 96),Z360,Z360⟩,⟨Z1349,(R (R Z6779 u16 16) u80 80),Z1349,Z1349⟩,⟨(R u45 Z2302 45),Z7597,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3373⟩,⟨⟨Z546,(R (R Z5681 u39 39) u103 103),Z546,Z546⟩,⟨(R u93 Z1489 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),(R Z7839 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4860 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z983 u81 81),Z6272,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u108 Z1855 108),Z7311,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2778⟩,⟨⟨Z267,(R (R Z5127 u32 32) u96 96),Z267,Z267⟩,⟨(R Z1169 u24 24),Z6560,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2084 45),(R (R Z7479 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z441 65),Z5448,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z6807,Z1389,Z1389⟩,⟨(R u109 Z2326 109),Z7707,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3458⟩,⟨⟨Z565,(R (R Z5736 u32 32) u96 96),Z565,Z565⟩,⟨(R u29 Z1510 29),Z7022,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2549 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4940,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1016 88),(R (R Z6326 u16 16) u80 80),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1937,(R (R Z7401 u16 16) u80 80),Z1937,Z1937⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z291,(R (R Z5170 u39 39) u103 103),Z291,Z291⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),Z6656,(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨Z2182,Z7498,Z2182,Z2182⟩,Z3205⟩,⟨⟨Z492,(R (R (R (R Z5534 u32 32) u39 39) u96 96) u103 103),Z492,Z492⟩,⟨Z1412,Z6842,Z1412,Z1412⟩,⟨(R u109 Z2359 109),Z7743,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3528⟩,⟨⟨(R Z612 u80 80),Z5980,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1593 93),(R Z7127 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2588 49),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4744,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z771 u80 80),Z6070,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1800,Z7204,Z1800,Z1800⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z178,(R (R Z5013 u39 39) u103 103),Z178,Z178⟩,⟨(R u29 Z1044 29),Z6408,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1969,(R (R Z7439 u16 16) u80 80),Z1969,Z1969⟩,(R u60 Z2959 60)⟩,⟨⟨Z334,(R (R Z5285 u39 39) u103 103),Z334,Z334⟩,⟨Z1327,Z6737,Z1327,Z1327⟩,⟨(R u108 Z2279 108),(R Z7556 u64 64),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3327⟩,⟨⟨Z519,(R (R Z5630 u39 39) u103 103),Z519,Z519⟩,⟨(R (R Z1464 u96 96) u124 124),Z6879,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7803,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4815 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z933 u81 81),Z6200,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1837,(R Z7282 u64 64),Z1837,Z1837⟩,Z2734⟩,⟨⟨(R u65 Z221 65),Z5078,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1125 88),Z6512,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u56 Z2050 56),(R (R Z7458 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u88 Z382 88),(R (R Z5371 u32 32) u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1354,(R (R Z6784 u16 16) u80 80),Z1354,Z1354⟩,⟨(R u109 Z2314 109),(R Z7611 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3392⟩,⟨⟨Z551,(R (R Z5710 u32 32) u96 96),Z551,Z551⟩,⟨(R u93 Z1493 93),Z6946,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),(R Z7847 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4881 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z988 u81 81),(R (R Z6296 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u108 Z1859 108),Z7323,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2782 u120 120)⟩,⟨⟨Z276,Z5136,Z276,Z276⟩,⟨(R u88 Z1178 88),Z6580,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u109 Z2128 109),(R (R Z7483 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z465,(R (R Z5458 u32 32) u96 96),Z465,Z465⟩,⟨Z1393,Z6813,Z1393,Z1393⟩,⟨(R u45 Z2331 45),(R Z7711 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3488⟩,⟨⟨Z579,(R (R Z5794 u39 39) u103 103),Z579,Z579⟩,⟨(R u93 Z1534 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2553 113),Z3829⟩⟩,⟨⟨⟨Z158,(R (R Z4955 u32 32) u96 96),Z158,Z158⟩,⟨(R u88 Z1020 88),(R (R Z6334 u16 16) u80 80),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1946,(R (R Z7406 u16 16) u80 80),Z1946,Z1946⟩,(R u56 Z2846 56)⟩,⟨⟨Z296,(R (R Z5214 u39 39) u103 103),Z296,Z296⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),Z6668,(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨(R Z2212 u44 44),Z7513,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3209⟩,⟨⟨Z498,(R (R Z5551 u39 39) u103 103),Z498,Z498⟩,⟨(R u60 Z1417 60),Z6848,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2363 109),(R Z7758 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3536⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5996,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1735 u33 33),Z7148,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2602 113),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4760 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,Z6096,Z776,Z776⟩,⟨(R Z1815 u97 97),Z7240,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z183,(R (R Z5030 u39 39) u103 103),Z183,Z183⟩,⟨(R u93 Z1082 93),Z6420,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1974,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1974,Z1974⟩,Z2978⟩,⟨⟨(R Z348 u103 103),(R (R Z5329 u32 32) u96 96),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1335,Z6755,Z1335,Z1335⟩,⟨(R u108 Z2290 108),(R Z7566 u64 64),(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3335⟩,⟨⟨Z533,(R (R Z5657 u32 32) u96 96),Z533,Z533⟩,⟨(R u29 Z1474 29),(R (R Z6886 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2467 108),Z7809,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4836,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z959 u17 17),Z6228,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1847,(R (R Z7298 u16 16) u80 80),Z1847,Z1847⟩,(R u56 Z2749 56)⟩,⟨⟨Z244,(R (R Z5091 u32 32) u96 96),Z244,Z244⟩,⟨(R u88 Z1135 88),Z6528,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2071,(R (R Z7463 u16 16) u80 80),Z2071,Z2071⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z392,(R (R Z5395 u39 39) u103 103),Z392,Z392⟩,⟨Z1358,(R (R Z6789 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u109 Z2318 109),Z7689,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3422⟩,⟨⟨Z557,(R (R Z5718 u32 32) u96 96),Z557,Z557⟩,⟨(R u93 Z1497 93),Z6953,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2524 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4910 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z993,(R (R Z6306 u16 16) u80 80),Z993,Z993⟩,⟨Z1863,Z7354,Z1863,Z1863⟩,(R Z2786 u120 120)⟩,⟨⟨Z283,(R (R Z5141 u32 32) u96 96),Z283,Z283⟩,⟨(R u88 Z1183 88),(R Z6600 u64 64),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z2157 u44 44),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z475,(R (R Z5482 u39 39) u103 103),Z475,Z475⟩,⟨Z1400,Z6831,Z1400,Z1400⟩,⟨(R u45 Z2335 45),(R Z7722 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3495⟩,⟨⟨(R u108 Z595 108),Z5960,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1564 29),(R (R Z7078 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2557 113),Z3858⟩⟩,⟨⟨⟨Z162,(R (R Z4968 u32 32) u96 96),Z162,Z162⟩,⟨Z1024,(R (R Z6342 u16 16) u80 80),Z1024,Z1024⟩,⟨Z1951,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1951,Z1951⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z300,(R (R Z5227 u39 39) u103 103),Z300,Z300⟩,⟨(R u93 Z1292 93),Z6680,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2222 108),Z7520,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z502,(R (R Z5590 u39 39) u103 103),Z502,Z502⟩,⟨Z1427,(R Z6855 u64 64),Z1427,Z1427⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7771,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3570⟩,⟨⟨(R Z693 u16 16),Z6012,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1750,(R Z7169 u64 64),Z1750,Z1750⟩,(R u113 Z2612 113),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z720 u80 80),(R Z6026 u64 64),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1761 u97 97),(R (R Z7191 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2617 113)⟩,⟨⟨Z167,Z4993,Z167,Z167⟩,⟨Z1030,Z6352,Z1030,Z1030⟩,⟨Z1960,(R (R Z7419 u16 16) u80 80),Z1960,Z1960⟩,(R u113 Z2927 113)⟩,⟨⟨Z321,(R (R Z5259 u32 32) u96 96),Z321,Z321⟩,⟨Z1309,(R Z6708 u64 64),Z1309,Z1309⟩,⟨Z2241,Z7533,Z2241,Z2241⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨Z508,(R (R Z5602 u32 32) u96 96),Z508,Z508⟩,⟨Z1441,Z6861,Z1441,Z1441⟩,⟨(R u109 Z2409 109),Z7782,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4776 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z908 u17 17),Z6140,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1822,Z7248,Z1822,Z1822⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z188,(R (R Z5062 u32 32) u96 96),Z188,Z188⟩,⟨Z1112,Z6444,Z1112,Z1112⟩,⟨(R u56 Z2042 56),(R (R Z7449 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R Z2994 u124 124)⟩,⟨⟨Z353,(R (R Z5352 u32 32) u96 96),Z353,Z353⟩,⟨Z1346,Z6770,Z1346,Z1346⟩,⟨(R u45 Z2297 45),Z7585,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3357⟩,⟨⟨Z543,(R (R Z5672 u39 39) u103 103),Z543,Z543⟩,⟨(R u93 Z1486 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z7833,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4852 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z971,Z6256,Z971,Z971⟩,⟨(R u108 Z1852 108),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2769⟩,⟨⟨Z262,Z5109,Z262,Z262⟩,⟨Z1148,Z6548,Z1148,Z1148⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7475 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u1 Z408 1),Z5441,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,Z6800,Z1380,Z1380⟩,⟨(R u109 Z2323 109),Z7701,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3451⟩,⟨⟨Z562,(R (R (R (R Z5727 u32 32) u39 39) u96 96) u103 103),Z562,Z562⟩,⟨(R u29 Z1507 29),(R Z6958 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2530 49),Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4929 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1004,(R (R Z6316 u16 16) u80 80),Z1004,Z1004⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7394 u64 64),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z288,Z5159,Z288,Z288⟩,⟨(R u88 Z1233 88),Z6624,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u108 Z2176 108),Z7495,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3195⟩,⟨⟨Z488,Z5526,Z488,Z488⟩,⟨Z1409,(R Z6838 u64 64),Z1409,Z1409⟩,⟨(R u109 Z2356 109),Z7738,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3503⟩,⟨⟨(R u108 Z606 108),Z5974,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z7086,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2579 49),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4740 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),Z6052,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7198 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u60 Z2637 60)⟩,⟨⟨Z175,(R (R Z5005 u32 32) u96 96),Z175,Z175⟩,⟨(R u88 Z1034 88),Z6386,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1966,(R (R Z7435 u16 16) u80 80),Z1966,Z1966⟩,Z2946⟩,⟨⟨Z329,(R (R Z5266 u32 32) u96 96),Z329,Z329⟩,⟨Z1321,Z6726,Z1321,Z1321⟩,⟨(R u108 Z2273 108),Z7537,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3320⟩,⟨⟨Z512,Z5618,Z512,Z512⟩,⟨(R Z1460 u96 96),(R Z6873 u64 64),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7793 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4797,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z930 u81 81),(R (R Z6174 u16 16) u80 80),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1830,Z7266,Z1830,Z1830⟩,(R u113 Z2714 113)⟩,⟨⟨Z192,Z5073,Z192,Z192⟩,⟨(R Z1119 u24 24),Z6502,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u56 Z2047 56),(R (R Z7455 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2999⟩,⟨⟨Z366,(R (R (R (R Z5365 u32 32) u39 39) u96 96) u103 103),Z366,Z366⟩,⟨Z1350,(R (R Z6780 u16 16) u80 80),Z1350,Z1350⟩,⟨(R u45 Z2303 45),Z7607,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3375⟩,⟨⟨Z547,(R (R Z5685 u39 39) u103 103),Z547,Z547⟩,⟨(R u93 Z1490 93),(R (R Z6942 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),(R Z7841 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4868 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z984 u81 81),Z6284,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1856,Z7314,Z1856,Z1856⟩,Z2779⟩,⟨⟨Z269,Z5129,Z269,Z269⟩,⟨(R Z1172 u24 24),Z6564,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2110 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R u65 Z447 65),(R (R Z5455 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,Z6809,Z1390,Z1390⟩,⟨(R u109 Z2328 109),Z7708,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3460⟩,⟨⟨Z567,(R (R Z5741 u32 32) u96 96),Z567,Z567⟩,⟨(R u93 Z1531 93),(R Z7026 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2550 113),Z3813⟩⟩,⟨⟨⟨Z141,(R (R Z4941 u32 32) u96 96),Z141,Z141⟩,⟨Z1017,(R (R Z6328 u16 16) u80 80),Z1017,Z1017⟩,⟨Z1940,(R (R Z7402 u16 16) u80 80),Z1940,Z1940⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z292,Z5176,Z292,Z292⟩,⟨(R (R u88 Z1250 88) u120 120),Z6658,(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z2187,Z7499,Z2187,Z2187⟩,Z3206⟩,⟨⟨Z495,(R (R Z5535 u32 32) u96 96),Z495,Z495⟩,⟨Z1413,Z6843,Z1413,Z1413⟩,⟨(R u109 Z2360 109),Z7745,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3531⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5986,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1712,(R Z7136 u64 64),Z1712,Z1712⟩,(R u49 Z2589 49),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4752,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z772 u80 80),Z6078,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7205,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u56 Z2647 56)⟩,⟨⟨Z179,(R (R Z5021 u39 39) u103 103),Z179,Z179⟩,⟨(R u93 Z1070 93),Z6412,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1971,(R (R Z7440 u16 16) u80 80),Z1971,Z1971⟩,(R u60 Z2961 60)⟩,⟨⟨Z340,Z5296,Z340,Z340⟩,⟨Z1329,Z6743,Z1329,Z1329⟩,⟨(R u108 Z2281 108),Z7559,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3328⟩,⟨⟨Z522,(R (R Z5653 u32 32) u96 96),Z522,Z522⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z6880 u64 64),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7804,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4827 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z934 u81 81),Z6210,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1844 u44 44),(R (R Z7293 u16 16) u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2744⟩,⟨⟨(R u65 Z227 65),Z5079,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1132 88),Z6516,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2052 u39 39),(R (R Z7459 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u88 Z385 88),(R (R Z5374 u39 39) u103 103),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1355,(R (R Z6785 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u109 Z2315 109),Z7618,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3393⟩,⟨⟨Z554,(R (R Z5711 u32 32) u96 96),Z554,Z554⟩,⟨(R u93 Z1494 93),Z6948,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7851 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4887,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z989,(R (R Z6298 u16 16) u80 80),Z989,Z989⟩,⟨Z1860,Z7345,Z1860,Z1860⟩,(R Z2783 u120 120)⟩,⟨⟨Z277,(R (R Z5138 u32 32) u96 96),Z277,Z277⟩,⟨(R u88 Z1179 88),Z6584,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z2133 u97 97),(R (R Z7484 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z466,(R (R Z5462 u32 32) u96 96),Z466,Z466⟩,⟨Z1394,(R Z6817 u64 64),Z1394,Z1394⟩,⟨(R u45 Z2332 45),Z7718,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3489⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5800,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1535 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2554 113),Z3830⟩⟩,⟨⟨⟨Z159,(R (R Z4958 u39 39) u103 103),Z159,Z159⟩,⟨(R u88 Z1021 88),(R (R Z6336 u16 16) u80 80),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1947,(R (R Z7407 u16 16) u80 80),Z1947,Z1947⟩,(R u56 Z2852 56)⟩,⟨⟨Z297,Z5215,Z297,Z297⟩,⟨(R u29 Z1255 29),(R Z6670 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2217 108),Z7516,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z499,(R (R Z5560 u39 39) u103 103),Z499,Z499⟩,⟨Z1421,Z6850,Z1421,Z1421⟩,⟨(R u109 Z2364 109),Z7764,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3538⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5998,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1736 u33 33),Z7158,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2603 113),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z894,(R (R Z6110 u16 16) u80 80),Z894,Z894⟩,⟨(R (R Z1817 u97 97) u103 103),Z7242,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z184,(R (R Z5034 u39 39) u103 103),Z184,Z184⟩,⟨(R u93 Z1083 93),Z6426,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1975,(R (R Z7444 u16 16) u80 80),Z1975,Z1975⟩,Z2979⟩,⟨⟨(R Z349 u103 103),(R (R Z5341 u32 32) u96 96),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1341,Z6756,Z1341,Z1341⟩,⟨(R (R u108 Z2291 108) u124 124),Z7579,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3337⟩,⟨⟨Z536,(R (R Z5661 u32 32) u96 96),Z536,Z536⟩,⟨(R u29 Z1477 29),Z6890,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2472 108),Z7813,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4838 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z960 u17 17),(R (R Z6234 u16 16) u80 80),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1848,(R (R Z7299 u16 16) u80 80),Z1848,Z1848⟩,(R u56 Z2750 56)⟩,⟨⟨Z247,(R (R Z5094 u39 39) u103 103),Z247,Z247⟩,⟨(R u88 Z1136 88),(R Z6532 u64 64),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2074,(R (R Z7464 u16 16) u80 80),Z2074,Z2074⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u88 Z395 88),Z5401,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1359,(R (R Z6791 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u109 Z2319 109),Z7691,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3424⟩,⟨⟨Z558,(R (R Z5719 u32 32) u96 96),Z558,Z558⟩,⟨(R u93 Z1498 93),Z6954,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2525 49),Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4912,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z997,(R (R Z6308 u16 16) u80 80),Z997,Z997⟩,⟨(R u108 Z1864 108),Z7362,(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2787⟩,⟨⟨Z284,(R (R Z5142 u32 32) u96 96),Z284,Z284⟩,⟨(R u88 Z1184 88),Z6606,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2158 u44 44),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3158⟩,⟨⟨Z476,(R (R Z5486 u39 39) u103 103),Z476,Z476⟩,⟨Z1403,Z6833,Z1403,Z1403⟩,⟨(R u45 Z2336 45),Z7723,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3496⟩,⟨⟨Z599,Z5964,Z599,Z599⟩,⟨(R u29 Z1565 29),(R (R Z7080 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2558 113),Z3859⟩⟩,⟨⟨⟨Z163,(R (R Z4971 u39 39) u103 103),Z163,Z163⟩,⟨Z1025,(R (R Z6344 u16 16) u80 80),Z1025,Z1025⟩,⟨Z1953,(R (R Z7412 u16 16) u80 80),Z1953,Z1953⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z303,(R (R Z5236 u32 32) u96 96),Z303,Z303⟩,⟨(R u93 Z1293 93),(R Z6688 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2223 108),(R Z7521 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨Z503,(R (R Z5598 u32 32) u96 96),Z503,Z503⟩,⟨(R u60 Z1428 60),Z6857,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2386 45),Z7772,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3575⟩,⟨⟨(R Z694 u16 16),Z6014,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1751,(R Z7171 u64 64),Z1751,Z1751⟩,(R u113 Z2613 113),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4733,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z721 u80 80),Z6030,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1762 u97 97),(R (R Z7194 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2626⟩,⟨⟨Z172,(R (R Z4994 u39 39) u103 103),Z172,Z172⟩,⟨Z1031,Z6358,Z1031,Z1031⟩,⟨Z1961,(R (R Z7421 u16 16) u80 80),Z1961,Z1961⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z322 u39 39),(R (R (R (R Z5260 u32 32) u39 39) u96 96) u103 103),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1311,(R Z6712 u64 64),Z1311,Z1311⟩,⟨(R u108 Z2269 108),Z7534,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3317⟩,⟨⟨Z509,(R (R Z5606 u32 32) u96 96),Z509,Z509⟩,⟨Z1442,(R Z6862 u64 64),Z1442,Z1442⟩,⟨(R u109 Z2412 109),Z7783,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4784,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z920,Z6146,Z920,Z920⟩,⟨Z1824,Z7249,Z1824,Z1824⟩,(R u49 Z2682 49)⟩,⟨⟨Z189,Z5064,Z189,Z189⟩,⟨Z1113,(R Z6446 u64 64),Z1113,Z1113⟩,⟨(R u56 Z2044 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R Z2995 u124 124)⟩,⟨⟨Z354,(R (R Z5355 u39 39) u103 103),Z354,Z354⟩,⟨Z1347,Z6771,Z1347,Z1347⟩,⟨(R u45 Z2298 45),(R Z7587 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3359⟩,⟨⟨Z544,Z5674,Z544,Z544⟩,⟨(R u93 Z1487 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7836 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4857 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z979,Z6260,Z979,Z979⟩,⟨(R u108 Z1853 108),Z7307,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2770⟩,⟨⟨Z263,(R (R Z5116 u32 32) u96 96),Z263,Z263⟩,⟨Z1165,Z6552,Z1165,Z1165⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7477 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5443 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z6801,Z1383,Z1383⟩,⟨(R u109 Z2324 109),(R Z7704 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3452⟩,⟨⟨Z563,(R (R (R (R Z5730 u32 32) u39 39) u96 96) u103 103),Z563,Z563⟩,⟨(R u29 Z1508 29),Z6984,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2531 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4931,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,(R (R Z6318 u16 16) u80 80),Z1005,Z1005⟩,⟨Z1924,(R (R Z7398 u16 16) u80 80),Z1924,Z1924⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z289,Z5163,Z289,Z289⟩,⟨(R u88 Z1239 88),(R Z6626 u64 64),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u108 Z2177 108),Z7496,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3198⟩,⟨⟨Z489,(R (R Z5532 u32 32) u96 96),Z489,Z489⟩,⟨Z1410,Z6839,Z1410,Z1410⟩,⟨(R u109 Z2357 109),(R Z7740 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3505⟩,⟨⟨(R u108 Z607 108),Z5976,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1590 93),Z7089,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2586 49),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4742,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z6058,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1789 u33 33),(R (R Z7200 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z176,(R (R Z5006 u32 32) u96 96),Z176,Z176⟩,⟨Z1035,(R Z6398 u64 64),Z1035,Z1035⟩,⟨Z1967,(R (R Z7436 u16 16) u80 80),Z1967,Z1967⟩,(R u60 Z2950 60)⟩,⟨⟨Z331,(R (R Z5269 u39 39) u103 103),Z331,Z331⟩,⟨Z1322,(R Z6730 u64 64),Z1322,Z1322⟩,⟨(R u108 Z2275 108),(R Z7538 u64 64),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3321⟩,⟨⟨Z515,Z5623,Z515,Z515⟩,⟨(R (R Z1462 u96 96) u124 124),Z6874,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7795 u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4802 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z931 u81 81),Z6184,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1831,(R Z7271 u64 64),Z1831,Z1831⟩,(R u113 Z2726 113)⟩,⟨⟨Z193,Z5075,Z193,Z193⟩,⟨(R u88 Z1122 88),Z6504,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2048,(R (R Z7456 u16 16) u80 80),Z2048,Z2048⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5366 u32 32) u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1352,(R (R Z6782 u16 16) u80 80),Z1352,Z1352⟩,⟨(R u45 Z2306 45),Z7609,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3382⟩,⟨⟨Z548,(R (R Z5708 u32 32) u96 96),Z548,Z548⟩,⟨(R u93 Z1491 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),(R Z7842 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4876 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z985 u81 81),Z6288,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1857,Z7316,Z1857,Z1857⟩,Z2780⟩,⟨⟨Z270,(R (R Z5130 u39 39) u103 103),Z270,Z270⟩,⟨(R u88 Z1175 88),(R Z6566 u64 64),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z2116 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z455,(R (R (R (R Z5456 u32 32) u39 39) u96 96) u103 103),Z455,Z455⟩,⟨Z1391,Z6810,Z1391,Z1391⟩,⟨Z2329,Z7709,Z2329,Z2329⟩,Z3463⟩,⟨⟨Z568,(R (R Z5753 u39 39) u103 103),Z568,Z568⟩,⟨(R u93 Z1532 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2551 113),Z3823⟩⟩,⟨⟨⟨Z154,Z4942,Z154,Z154⟩,⟨Z1018,(R (R Z6330 u16 16) u80 80),Z1018,Z1018⟩,⟨Z1943,(R (R Z7403 u16 16) u80 80),Z1943,Z1943⟩,(R u56 Z2841 56)⟩,⟨⟨Z293,(R (R Z5197 u32 32) u96 96),Z293,Z293⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),Z6660,(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,⟨Z2189,(R Z7500 u64 64),Z2189,Z2189⟩,Z3207⟩,⟨⟨Z496,(R (R Z5536 u32 32) u96 96),Z496,Z496⟩,⟨Z1415,Z6845,Z1415,Z1415⟩,⟨(R u109 Z2361 109),Z7746,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3533⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5988,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1723,(R Z7144 u64 64),Z1723,Z1723⟩,(R u49 Z2590 49),Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z4755,Z35,Z35⟩,⟨(R Z773 u80 80),Z6080,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7206,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u60 Z2648 60)⟩,⟨⟨Z180,Z5023,Z180,Z180⟩,⟨(R u93 Z1076 93),Z6416,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1972,(R (R Z7441 u16 16) u80 80),Z1972,Z1972⟩,(R u60 Z2962 60)⟩,⟨⟨Z343,Z5317,Z343,Z343⟩,⟨Z1330,(R Z6747 u64 64),Z1330,Z1330⟩,⟨(R u108 Z2283 108),Z7564,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3331⟩,⟨⟨Z525,(R (R Z5654 u32 32) u96 96),Z525,Z525⟩,⟨(R u29 Z1468 29),(R Z6882 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7805,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4830 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z6212,Z936,Z936⟩,⟨Z1845,(R (R Z7294 u16 16) u80 80),Z1845,Z1845⟩,(R u56 Z2746 56)⟩,⟨⟨(R u65 Z232 65),Z5081,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1133 88),Z6520,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2067,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2067,Z2067⟩,(R u63 Z3018 63)⟩,⟨⟨(R u88 Z389 88),Z5375,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1356,(R (R Z6787 u16 16) u80 80),Z1356,Z1356⟩,⟨(R u109 Z2316 109),(R Z7622 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3399⟩,⟨⟨Z555,(R (R Z5715 u32 32) u96 96),Z555,Z555⟩,⟨(R u93 Z1495 93),Z6949,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,(R Z7852 u64 64),Z2522,Z2522⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4904,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z991,(R (R Z6300 u16 16) u80 80),Z991,Z991⟩,⟨(R u108 Z1861 108),Z7351,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R Z2784 u120 120)⟩,⟨⟨Z281,(R (R Z5139 u32 32) u96 96),Z281,Z281⟩,⟨(R u88 Z1180 88),Z6588,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2136,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2136,Z2136⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z471,(R (R Z5473 u39 39) u103 103),Z471,Z471⟩,⟨Z1395,Z6829,Z1395,Z1395⟩,⟨(R u45 Z2333 45),Z7719,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3491⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5954,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1536 93),(R (R Z7073 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2555 113),Z3841⟩⟩,⟨⟨⟨Z160,Z4959,Z160,Z160⟩,⟨(R u88 Z1022 88),(R (R Z6338 u16 16) u80 80),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1948,(R (R Z7408 u16 16) u80 80),Z1948,Z1948⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z298,Z5220,Z298,Z298⟩,⟨(R u93 Z1281 93),(R Z6672 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2219 108),Z7517,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z500,(R (R Z5564 u39 39) u103 103),Z500,Z500⟩,⟨(R u60 Z1422 60),Z6851,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2365 109),(R Z7767 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3540⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6006,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1737 u33 33),Z7161,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2604 113),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4770,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z904 u17 17),Z6126,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1818,Z7244,Z1818,Z1818⟩,(R Z2677 u120 120)⟩,⟨⟨Z185,Z5045,Z185,Z185⟩,⟨(R Z1091 u81 81),Z6428,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1976,(R (R Z7445 u16 16) u80 80),Z1976,Z1976⟩,Z2990⟩,⟨⟨(R Z350 u103 103),Z5342,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1343,Z6758,Z1343,Z1343⟩,⟨(R (R u108 Z2292 108) u124 124),Z7580,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,Z3339⟩,⟨⟨Z539,Z5663,Z539,Z539⟩,⟨(R (R u29 Z1483 29) u61 61),Z6903,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u108 Z2473 108),(R Z7814 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4841 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z962 u17 17),(R (R Z6236 u16 16) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u108 Z1849 108),(R (R Z7301 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2754⟩,⟨⟨Z249,Z5095,Z249,Z249⟩,⟨(R u88 Z1137 88),Z6536,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7465 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u88 Z398 88),(R (R Z5420 u32 32) u96 96),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1360,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1360,Z1360⟩,⟨(R u109 Z2320 109),(R Z7696 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3427⟩,⟨⟨Z559,(R (R Z5723 u32 32) u96 96),Z559,Z559⟩,⟨(R u93 Z1499 93),Z6955,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2526 49),Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4913 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z998,(R (R Z6310 u16 16) u80 80),Z998,Z998⟩,⟨Z1867,(R Z7376 u64 64),Z1867,Z1867⟩,(R u63 (R u56 Z2789 56) 63)⟩,⟨⟨Z285,(R (R Z5146 u32 32) u96 96),Z285,Z285⟩,⟨Z1200,Z6608,Z1200,Z1200⟩,⟨(R Z2159 u44 44),Z7490,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z478,Z5492,Z478,Z478⟩,⟨Z1406,Z6834,Z1406,Z1406⟩,⟨(R u45 Z2337 45),Z7728,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3498⟩,⟨⟨(R u108 Z600 108),Z5968,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,Z2575,Z3860⟩⟩,⟨⟨⟨Z164,Z4973,Z164,Z164⟩,⟨(R u88 Z1026 88),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1954,(R (R Z7414 u16 16) u80 80),Z1954,Z1954⟩,(R u49 Z2895 49)⟩,⟨⟨Z305,(R (R Z5247 u32 32) u96 96),Z305,Z305⟩,⟨(R u93 Z1299 93),Z6692,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2224 108),Z7522,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨⟨Z504,(R (R Z5599 u32 32) u96 96),Z504,Z504⟩,⟨(R u60 Z1429 60),Z6858,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7773,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3585⟩,⟨⟨(R Z695 u16 16),Z6016,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1756,(R Z7172 u64 64),Z1756,Z1756⟩,(R u113 Z2614 113),Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25302 ok25302)
