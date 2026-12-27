import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29947 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7526956208386795044880) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 109963242962996) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 666610816082149390) (lf 14027399367) (lf 14027399367)) (lf 16577781927)) (node (node (lf 11476787339) (lf 112159850332176) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 936833944040112140) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750363153) (lf 135249997512726) (lf 53331750363153) (lf 53331750363153)) (lf 69826975031351)) (node (node (lf 14026940557) (lf 7379508363183486566428) (lf 14026940557) (lf 14026940557)) (node (lf 855784546461073558) (lf 16510050422) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106603593) (lf 140750642741316) (lf 48934106603593) (lf 48934106603593)) (lf 3547567)) (node (node (lf 118209782145159) (lf 7896017206044386557996) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114341567) (lf 1130531063107223622) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 8560226095687728234544) (lf 1843297) (lf 1843297)) (lf 3162439))) (node (node (node (lf 4630814725) (lf 7084261372214724771856) (lf 4630814725) (lf 4630814725)) (node (lf 15637815463) (lf 9371864823832450269238) (lf 15637815463) (lf 15637815463)) (node (lf 44535388872717) (lf 130851414065166) (lf 44535388872717) (lf 44535388872717)) (lf 7449976939)) (node (node (lf 112709673787525) (lf 6641602569237720039448) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953460911) (lf 1130493676355878932) (lf 12953460911) (lf 12953460911)) (node (lf 16309215443) (lf 9076734915458884042774) (lf 16309215443) (lf 16309215443)) (lf 9372058511608756486326)) (node (node (lf 29139004497941) (lf 116558702215196) (lf 29139004497941) (lf 29139004497941)) (node (lf 516139) (lf 137999849816102) (lf 516139) (lf 516139)) (node (lf 680011) (lf 15972810840) (lf 680011) (lf 680011)) (lf 3440925)) (node (node (lf 1261056277933662228) (lf 7822320301741961707564) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 141300197728433) (lf 1130534363923857512) (lf 141300197728433) (lf 141300197728433)) (node (lf 942183) (lf 1107999865461932088) (lf 942183) (lf 942183)) (lf 3211609))) (node (node (node (lf 4765048839) (lf 7379481334988652527632) (lf 4765048839) (lf 4765048839)) (node (lf 26941055131661) (lf 117660629778496) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 8781587005880947834894) (lf 130305886822541) (lf 130305886822541)) (lf 130307430383788)) (node (node (lf 3154255887) (lf 105563317338136) (lf 3154255887) (lf 3154255887)) (node (lf 1482805) (lf 1130511268676403222) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 11140792358) (lf 134704470204565) (lf 134704470204565)) (lf 2089087)) (node (node (lf 117110136316053) (lf 9371756724247253647390) (lf 117110136316053) (lf 117110136316053)) (node (lf 1400987) (lf 936845489918836784) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 7305703376888051138596) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162407)) (node (node (lf 103914386137229) (lf 98967723868206) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111478853765) (lf 666609714423037964) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 1153029265337024580) (lf 7315693637) (lf 7315693637)) (lf 3211625))) (node (node (node (lf 10268844165) (lf 7822239221555506102288) (lf 10268844165) (lf 10268844165)) (node (lf 1433647) (lf 117661971955796) (lf 1433647) (lf 1433647)) (node (lf 7449665551) (lf 792714902036152340) (lf 7449665551) (lf 7449665551)) (lf 16577880275)) (node (node (lf 1187857) (lf 139648178307096) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 16845766704) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 13153894456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249067233)) (node (node (lf 84023517546404981246148614) (lf 116558836432926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12684992669) (lf 138005084799032) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 882802288551723056) (lf 6510338135) (lf 6510338135)) (lf 3211577)) (node (node (lf 999903581552459926) (lf 117659421818926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035945575462789254) (lf 7305703363693911605260) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1892455) (lf 8781695128555888640080) (lf 1892455) (lf 1892455)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 9371630615761105649680) (lf 1138821) (lf 1138821)) (node (lf 1324114369164140550) (lf 117659824472116) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15638012101) (lf 675618015336906766) (lf 15638012101) (lf 15638012101)) (lf 1621353597059760200)) (node (node (lf 42333143932939) (lf 9371900831738748370960) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781442908838841073806) (lf 10403037198) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085524113) (lf 747680007421476886) (lf 123709085524113) (lf 123709085524113)) (lf 17114783987)) (node (node (lf 82814444134824463330082835) (lf 100066027552796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974220062870) (lf 17181925504) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48934106505241) (lf 134153707094086) (lf 48934106505241) (lf 48934106505241)) (lf 3211535)) (node (node (lf 7896026202252887867526) (lf 7084369473998944649260) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819226783) (lf 1130537660177088582) (lf 12819226783) (lf 12819226783)) (node (lf 12987084341976450695248) (lf 1044931877553242160) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3342663))) (node (node (node (lf 1613957) (lf 86871082516496) (lf 1613957) (lf 1613957)) (node (lf 1908901) (lf 117659958689846) (lf 1908901) (lf 1908901)) (node (lf 100344827939109294114947084) (lf 7674638246268285353998) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943819)) (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686289) (lf 1130512368053829652) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 96768029491236) (lf 1744981) (lf 1744981)) (lf 17248985321)) (node (node (lf 83418980840614172431630340) (lf 1277980) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564861) (lf 936839992360697894) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 129757942218856) (lf 1810635) (lf 1810635)) (lf 3359007)) (node (node (lf 253979) (lf 112161729380396) (lf 253979) (lf 253979)) (node (lf 1153027620231151792) (lf 1130537662861443182) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925349) (lf 9002902928456405270596) (lf 1925349) (lf 1925349)) (lf 3473755))) (node (node (node (lf 1630343) (lf 95667175669776) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 139650862661696) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 82473304375316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140203773452463)) (node (node (lf 96216999387275) (lf 109961363914776) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864341) (lf 137998776336406) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 140748629475366) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 115457138711704186097745982)) (node (node (lf 117110136283269) (lf 100066161770526) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548349) (lf 1044931880975925296) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 9445624768634053771300) (lf 6510321693) (lf 6510321693)) (lf 3309863)) (node (node (lf 990895282651873420) (lf 100067235512366) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 954875284611965060) (lf 675616915825278988) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6778560549) (lf 9076734941847163109446) (lf 6778560549) (lf 6778560549)) (lf 3342697))) (node (node (node (lf 13490135173) (lf 7527136352371890192400) (lf 13490135173) (lf 13490135173)) (node (lf 61026049777679) (lf 1753174) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879407054862) (lf 936830092259754004) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 2007157)) (node (node (lf 44533509398541) (lf 6420241642551826022428) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772698647) (lf 13288824902) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 15570108472) (lf 135804116164807) (lf 135804116164807)) (lf 141304291655872)) (node (node (lf 87421443301511) (lf 1294366) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362592303) (lf 936856485035114564) (lf 4362592303) (lf 4362592303)) (node (lf 778327) (lf 1044931877552980016) (lf 778327) (lf 778327)) (lf 3350935)) (node (node (lf 1315106070263595045) (lf 139649654702126) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 48933166964805) (lf 882782498684698636) (lf 48933166964805) (lf 48933166964805)) (lf 7047274535) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 6641530507245635469328) (lf 1204363) (lf 1204363)) (node (lf 12282290311) (lf 7527136373262611120182) (lf 12282290311) (lf 12282290311)) (node (lf 614411) (lf 96766553096206) (lf 614411) (lf 614411)) (lf 197919140266056)) (node (node (lf 42334217805837) (lf 139647641436176) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 792718756098211854) (lf 1450033) (lf 1450033)) (node (lf 123159329702032) (lf 882787994900561942) (lf 123159329702032) (lf 123159329702032)) (lf 17114783959)) (node (node (lf 12013723795) (lf 105563585773596) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 137999715598372) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210438565960) (lf 127557308317776) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3522833)) (node (node (lf 31337759301653) (lf 9371765739143089799212) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581121) (lf 1130534362313244752) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 936856480001851448) (lf 141302345474257) (lf 141302345474257)) (lf 3539279))) (node (node (node (lf 11074183301) (lf 7379472327789397770256) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 109964048269376) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 7674728318260832927758) (lf 112713566560397) (lf 112713566560397)) (lf 13429720636300764741676)) (node (node (lf 6346382602072256233604) (lf 95667712540696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 10403102742) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 127554355527716) (lf 64327135043605) (lf 64327135043605)) (lf 16510779624)) (node (node (lf 99516339626131) (lf 94568603549726) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056381) (lf 1130531060959739942) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 134156257230956) (lf 1827019) (lf 1827019)) (lf 3490079)) (node (node (lf 1269907) (lf 9371900847131911159852) (lf 1269907) (lf 1269907)) (node (lf 46734412161093) (lf 78074720927756) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 8560226106682844512324) (lf 1990891) (lf 1990891)) (lf 3408225))) (node (node (node (lf 11208417415) (lf 7084360451406527102992) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 117661166649416) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436432455) (lf 107762072190996) (lf 5436432455) (lf 5436432455)) (lf 139654017663150)) (node (node (lf 96217938911371) (lf 116558433779736) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 1130537656955863062) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 114361021104176) (lf 65426915254343) (lf 65426915254343)) (lf 141304358887615)) (node (node (lf 7822230218758660702340) (lf 7896071241543333707806) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074925) (lf 1130538758212337712) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 7305793449980110340134) (lf 15101305045) (lf 15101305045)) (lf 3457327)) (node (node (lf 10551960965571011592206) (lf 105564793733166) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 114358605185036) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1153030364848652358) (lf 15638241445) (lf 15638241445)) (lf 3539315))) (node (node (node (lf 1646737) (lf 9371810759746200797200) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122137102) (lf 698136016963354636) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223437) (lf 10066788374) (lf 6510223437) (lf 6510223437)) (lf 16443662549)) (node (node (lf 1225023082331250702) (lf 7895981168451274506268) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 65424633159703) (lf 1269848) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 17180917816) (lf 122609976533143) (lf 122609976533143)) (lf 3219847)) (node (node (lf 118207768879239) (lf 7895990184446622285868) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228309023) (lf 1130533261996294212) (lf 4228309023) (lf 4228309023)) (node (lf 778271) (lf 8560172052492199690288) (lf 778271) (lf 778271)) (lf 3473729)) (node (node (lf 11611185285) (lf 9371765743541136310324) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745223) (lf 8707800028486463782924) (lf 57730333745223) (lf 57730333745223)) (lf 6912794663) (lf 3506559)))) (node (node (node (node (lf 2483134469) (lf 85771570872336) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652230) (lf 9371810780636921724982) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128656552321162) (lf 114358739402766) (lf 128656552321162) (lf 128656552321162)) (lf 15638241481)) (node (node (lf 95118293049483) (lf 85772107743256) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416605713) (lf 1044920335231418382) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839151123) (lf 7674737329858134196246) (lf 5839151123) (lf 5839151123)) (lf 16577650871)) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 137999715860516) (lf 499763) (lf 499763)) (node (lf 778333) (lf 135253889826896) (lf 778333) (lf 778333)) (lf 3277079)) (node (node (lf 1261038683667218452) (lf 105564659515436) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11806492703664705601592) (lf 138004547862616) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 140752589668560) (lf 936857579513495608) (lf 140752589668560) (lf 140752589668560)) (lf 3424599))) (node (node (node (lf 2617368583) (lf 9371720687753653223440) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 9371864829330008408128) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 8560181040999756775438) (lf 114912724033677) (lf 114912724033677)) (lf 130307833233612)) (node (node (lf 7527046286980976582788) (lf 98966247473176) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12282388627) (lf 1130494776001740822) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 140748495257636) (lf 117112149942421) (lf 117112149942421)) (lf 1007731)) (node (node (lf 99516339658901) (lf 95668115193886) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056383) (lf 1130538757541249062) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 140753461313646) (lf 2056403) (lf 2056403)) (lf 3227941)) (node (node (lf 10478164980977407000588) (lf 139649520484396) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940565911115702276) (lf 639588118806249484) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852597349) (lf 9445669822222513602628) (lf 7852597349) (lf 7852597349)) (lf 3514795))) (node (node (node (lf 1187975) (lf 9371756716550672252944) (lf 1187975) (lf 1187975)) (node (lf 8707655931444491223180) (lf 1671244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747471) (lf 130851816718356) (lf 7449747471) (lf 7449747471)) (lf 111830139851395719213236274)) (node (node (lf 783705509597364358) (lf 117657945423896) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 846776247694688404) (lf 16845684774) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 47834326425623) (lf 130853695766576) (lf 47834326425623) (lf 47834326425623)) (lf 9445881521099197104318)) (node (node (lf 30238650343447) (lf 7822338308443889827870) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559213) (lf 138002668585016) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 936839987864404006) (lf 14832803997) (lf 14832803997)) (lf 3359031)) (node (node (lf 105014031999119) (lf 112161863598126) (lf 105014031999119) (lf 105014031999119)) (node (lf 127008023060679) (lf 135249326424076) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 1071971067906162768) (lf 16443547845) (lf 16443547845)) (lf 3252619))) (node (node (node (lf 1006739467) (lf 109960827043856) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 1130500272888872972) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223377) (lf 10067050518) (lf 6510223377) (lf 6510223377)) (lf 16443416757)) (node (node (lf 11879456911) (lf 7895990175650529263644) (lf 11879456911) (lf 11879456911)) (node (lf 100617327796375) (lf 15838961772) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 127556503011396) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3350935)) (node (node (lf 118209782145171) (lf 7084360466799689891884) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341855) (lf 936857584546742342) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 8560181059691454447664) (lf 15101321375) (lf 15101321375)) (lf 3178821)) (node (node (lf 99517413499013) (lf 105565196386356) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333810761) (lf 9445831921022773657612) (lf 57730333810761) (lf 57730333810761)) (lf 16577847527) (lf 6346364587667236257808))))) (node (node (node (node (node (lf 155653) (lf 7822104113566684741648) (lf 155653) (lf 155653)) (node (lf 1324087980348203014) (lf 109963242962996) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 15638012103) (lf 8781316789903305113614) (lf 15638012103) (lf 15638012103)) (lf 15503777959)) (node (node (lf 13624270987) (lf 9371864802941729341456) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 1130533258238197772) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556937) (lf 140747555733526) (lf 123709085556937) (lf 123709085556937)) (lf 13798732086116386258998)) (node (node (lf 114910844559501) (lf 98966515908636) (lf 114910844559501) (lf 114910844559501)) (node (lf 1107989974220161190) (lf 16509788278) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106603545) (lf 114362497499206) (lf 48934106603545) (lf 48934106603545)) (lf 3383707)) (node (node (lf 6715326495144419672198) (lf 98967589650476) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292335) (lf 1130533262130511942) (lf 12819292335) (lf 12819292335)) (node (lf 106390194929471084095537232) (lf 8707800048277673082928) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3211591))) (node (node (node (lf 1155205) (lf 7379409277394614468624) (lf 1155205) (lf 1155205)) (node (lf 1908903) (lf 116560447045686) (lf 1908903) (lf 1908903)) (node (lf 59928820162573) (lf 135249460641806) (lf 59928820162573) (lf 59928820162573)) (lf 16040960235)) (node (node (lf 95118293082253) (lf 6715389545532692463640) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702673) (lf 1130494775867523092) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 1062931982679998486) (lf 14430134419) (lf 14430134419)) (lf 17249001717)) (node (node (lf 46731190542357) (lf 116558702215196) (lf 46731190542357) (lf 46731190542357)) (node (lf 516123) (lf 882796796832153638) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 16375513176) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473693)) (node (node (lf 10268893333) (lf 109962706092076) (lf 10268893333) (lf 10268893333)) (node (lf 106115624304816) (lf 1130537662458789992) (lf 106115624304816) (lf 106115624304816)) (node (lf 942187) (lf 1153035862406725688) (lf 942187) (lf 942187)) (lf 3277145))) (node (node (node (lf 1171591) (lf 7527055287578597376016) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 123158187999296) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 1044913185855569934) (lf 130306960629901) (lf 130306960629901)) (lf 1957999)) (node (node (lf 3154370575) (lf 105563317338136) (lf 3154370575) (lf 3154370575)) (node (lf 31339638579237) (lf 1130512368188047382) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364932) (lf 129753513033766) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 70927023792239)) (node (node (lf 99516339626117) (lf 7084369466302363254814) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056363) (lf 1130517867491098672) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 7305793448880598712356) (lf 1810525) (lf 1810525)) (lf 3211559)) (node (node (lf 846763051944411276) (lf 7084369475098456277038) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377247941) (lf 666609716570521612) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 9445831951809099235396) (lf 7315693605) (lf 7315693605)) (lf 3228009))) (node (node (node (lf 1187973) (lf 100065222246416) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 1736788) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879407054918) (lf 7674638249566820237332) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16577880243)) (node (node (lf 26939175854093) (lf 86871887822876) (lf 26939175854093) (lf 26939175854093)) (node (lf 1098981675319459988) (lf 2056248) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103366625961301253300994070) (lf 13288128568) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17249067201)) (node (node (lf 87421443301523) (lf 117658348077086) (lf 87421443301523) (lf 87421443301523)) (node (lf 864795044384964764) (lf 138005219033144) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 794719) (lf 891809487940681776) (lf 794719) (lf 794719)) (lf 3277113)) (node (node (lf 999903581552459918) (lf 123156980039726) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 126458200121478) (lf 7674638245168773726220) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449944167) (lf 9445831958406169002064) (lf 7449944167) (lf 7449944167)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 5829873768000938803216) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 1474612) (lf 12282355879) (lf 12282355879)) (node (lf 15638077641) (lf 9445408583757311688718) (lf 15638077641) (lf 15638077641)) (lf 197919140266084)) (node (node (lf 24740957921293) (lf 117657408552976) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715651726) (lf 738675560569667598) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1008921229187940496) (lf 792716001547780118) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16577880279)) (node (node (lf 10134659219) (lf 9371765730346996776988) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 747687708499165220) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 135253218738246) (lf 53332287332425) (lf 53332287332425)) (lf 3408145)) (node (node (lf 7896026205551489900678) (lf 7896026213243641315372) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 17114325167) (lf 1130538759688732742) (lf 17114325167) (lf 17114325167)) (node (lf 12987084341976450662480) (lf 1153018270220746800) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 9371657637358869921808) (lf 10000375941) (lf 10000375941)) (node (lf 1908913) (lf 1490998) (lf 1908913) (lf 1908913)) (node (lf 114912724082885) (lf 78071231610894) (lf 114912724082885) (lf 114912724082885)) (lf 16040943787)) (node (node (lf 112710479093893) (lf 9371720692151699734552) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766673) (lf 936833944576983060) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327403610181) (lf 108862657576996) (lf 64327403610181) (lf 64327403610181)) (lf 140753999134952)) (node (node (lf 86321931657363) (lf 139648446742556) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548467) (lf 1130517866820010022) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 130857453863016) (lf 2056413) (lf 2056413)) (lf 3408159)) (node (node (lf 221203) (lf 9371864818334892130348) (lf 221203) (lf 221203)) (node (lf 140750441922736) (lf 1130538762373087342) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990885) (lf 9076689904751377694788) (lf 1990885) (lf 1990885)) (lf 3539291))) (node (node (node (lf 10134610055) (lf 95667175669776) (lf 10134610055) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 112163608428616) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132620) (lf 6493929535256949604372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139654017663206)) (node (node (lf 87420906365063) (lf 7822338305145354944536) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987297813) (lf 1130531059885998102) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 11811618864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 115457101795695841518534718)) (node (node (lf 6641530511650192507012) (lf 100066161770526) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362575925) (lf 1130531061630828592) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 1153011673150980132) (lf 6241820749) (lf 6241820749)) (lf 3326247)) (node (node (lf 8117414155484147122316) (lf 100067235512366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878649892996) (lf 90169349013516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906709733) (lf 9445669823322025230406) (lf 15906709733) (lf 15906709733)) (lf 3244397))) (node (node (node (lf 1646725) (lf 7822284257551779889168) (lf 1646725) (lf 1646725)) (node (lf 91276186993368266130636814) (lf 139652339056726) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920488879407022094) (lf 8707800032884510294036) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 1675403390463148084)) (node (node (lf 1225005488064806924) (lf 6641602571436743295004) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 65424767508519) (lf 16845946950) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 15838576696) (lf 118211661586583) (lf 118211661586583)) (lf 3162371)) (node (node (lf 100615985504407) (lf 139648580960286) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362592287) (lf 138001863344196) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 7305793455477668479024) (lf 8523604055) (lf 8523604055)) (lf 3375425)) (node (node (lf 1315106069726666756) (lf 7084369478396991160372) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 57729259987013) (lf 8707754992490189996044) (lf 57729259987013) (lf 57729259987013)) (lf 7449927719) (lf 3408255)))) (node (node (node (node (lf 80273610948740) (lf 6715317483540607893520) (lf 80273610948740) (lf 80273610948740)) (node (lf 15503646887) (lf 7896071254737473241142) (lf 15503646887) (lf 15503646887)) (node (lf 15772262603) (lf 9529917454) (lf 15772262603) (lf 15772262603)) (lf 197919140249672)) (node (node (lf 81000834017446539126980612) (lf 139647641436176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622125) (lf 882790748645785614) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229187940496) (lf 82469278122006) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114783927)) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (node (lf 1405154423445291032) (lf 882795697320525860) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12691792317210438565912) (lf 129756331606096) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3522835)) (node (node (lf 48929945346069) (lf 7379562415175108132908) (lf 48929945346069) (lf 48929945346069)) (node (lf 70922862534705) (lf 1130537660848177232) (lf 70922862534705) (lf 70922862534705)) (node (lf 1153045214564942032) (lf 107758045659192) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391829))) (node (node (node (lf 13221666949) (lf 7527046280379342618640) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 7822338327135587500096) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871693) (lf 882783598196326414) (lf 130305886871693) (lf 130305886871693)) (lf 13429720636300764741676)) (node (node (lf 7526974222789667537028) (lf 7084360455804573614104) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282405043) (lf 16845553686) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 129753378816036) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17181884648)) (node (node (lf 117108525670547) (lf 9371720695450234617886) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564851) (lf 1071947981182058534) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 135255768875116) (lf 2056415) (lf 2056415)) (lf 3522847)) (node (node (lf 1269899) (lf 117659287601196) (lf 1269899) (lf 1269899)) (node (lf 11953940565911115726917) (lf 7231763265011608305676) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 133056612319460) (lf 8707800059272789360708) (lf 133056612319460) (lf 133056612319460)) (lf 3440993))) (node (node (node (lf 13355901063) (lf 7822230214356251344912) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 1638472) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747531) (lf 108861583835156) (lf 7449747531) (lf 7449747531)) (lf 139654017630382)) (node (node (lf 96217938911367) (lf 116558433779736) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915996881045) (lf 1130538756467507222) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 11811881008) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099734106334)) (node (node (lf 7822230220957683957892) (lf 105563719991326) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074909) (lf 138001863180344) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 7674728331454972461094) (lf 15101305037) (lf 15101305037)) (lf 3506479)) (node (node (lf 10551960982613777399830) (lf 105564793733166) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5839069255) (lf 9395961868) (lf 5839069255) (lf 5839069255)) (node (lf 16443613413) (lf 9445831952908610863174) (lf 16443613413) (lf 16443613413)) (lf 3195253))) (node (node (node (lf 1646745) (lf 7527172381168909221904) (lf 1646745) (lf 1646745)) (node (lf 97318524510375) (lf 10403020812) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436448785) (lf 107762206408726) (lf 5436448785) (lf 5436448785)) (lf 16443662517)) (node (node (lf 1225023082331250700) (lf 94568469331996) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 93694038668630720082395158) (lf 2056280) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 108864805060676) (lf 135804116066455) (lf 135804116066455)) (lf 3260675)) (node (node (lf 118209782161559) (lf 95669054717996) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341879) (lf 1130534361507938372) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 9445615768031868780592) (lf 8523603999) (lf 8523603999)) (lf 3506497)) (node (node (lf 15369347237) (lf 7379562419573154644020) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 9445669791436188024844) (lf 48933703852101) (lf 48933703852101)) (lf 16040927463) (lf 3539327)))) (node (node (node (node (lf 4630618117) (lf 85771570872336) (lf 4630618117) (lf 4630618117)) (node (lf 1368229) (lf 7896107283534492270646) (lf 1368229) (lf 1368229)) (node (lf 1679437) (lf 9530179598) (lf 1679437) (lf 1679437)) (lf 1908965)) (node (node (lf 112710479093899) (lf 7526983234382605828120) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702701) (lf 1071941932995690510) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 891795195497594902) (lf 14430150867) (lf 14430150867)) (lf 140204310421719)) (node (node (lf 15944596496403) (lf 109961632350236) (lf 15944596496403) (lf 15944596496403)) (node (lf 499755) (lf 1044925283906158628) (lf 499755) (lf 499755)) (node (lf 761939) (lf 140751448047696) (lf 761939) (lf 761939)) (lf 3424537)) (node (node (lf 1261056275853262868) (lf 105564659515436) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11806492703664705601584) (lf 138004682096728) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 140752589652176) (lf 108857557303352) (lf 140752589652176) (lf 140752589652176)) (lf 3473751))) (node (node (node (lf 4764852231) (lf 6641611572038928285712) (lf 4764852231) (lf 4764852231)) (node (lf 15771984011) (lf 116561118134336) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323533) (lf 9445624756539425865742) (lf 130306155323533) (lf 130306155323533)) (lf 130307833233580)) (node (node (lf 1171471) (lf 7896026202248525037592) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 792718756635082774) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319253) (lf 96768163708966) (lf 134704470319253) (lf 134704470319253)) (lf 2089211)) (node (node (lf 117108525703317) (lf 9371729702649489375262) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466539) (lf 1130511270421233712) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 135256305746036) (lf 1728667) (lf 1728667)) (lf 3260709)) (node (node (lf 10478164998020038606868) (lf 139649520484396) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111747322053) (lf 8559928838321111941132) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 1044942872669519940) (lf 7047258181) (lf 7047258181)) (lf 3539297))) (node (node (node (lf 1253511) (lf 7084369458605781860368) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486540) (lf 139651667968076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449698375) (lf 134150351650836) (lf 7449698375) (lf 7449698375)) (lf 16577896691)) (node (node (lf 783713206245908618) (lf 123155503644696) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1098981675319574692) (lf 11811553307) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426781003799) (lf 134152230699056) (lf 65426781003799) (lf 65426781003799)) (lf 9408965512754617893054)) (node (node (lf 47830836387863) (lf 112160789856286) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559197) (lf 16845045816) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 8560226090190170095654) (lf 14832738461) (lf 14832738461)) (lf 3424567)) (node (node (lf 122606218043535) (lf 116559910174766) (lf 122606218043535) (lf 122606218043535)) (node (lf 118210990497927) (lf 140746884644876) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 1107999865461997648) (lf 16443547813) (lf 16443547813)) (lf 3277175))) (node (node (node (lf 9597722763) (lf 109960827043856) (lf 9597722763) (lf 9597722763)) (node (lf 131404458762415) (lf 882790748511567884) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750395977) (lf 127553416003606) (lf 53331750395977) (lf 53331750395977)) (lf 134705544077493)) (node (node (lf 14026940559) (lf 95667980976156) (lf 14026940559) (lf 14026940559)) (node (lf 135801968418967) (lf 16846274670) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 129755526299716) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3449251)) (node (node (lf 100615985488007) (lf 7379508371979579588652) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575607) (lf 1130517868967493702) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 8707755012281399296048) (lf 17114587351) (lf 17114587351)) (lf 3195205)) (node (node (lf 125906229502117) (lf 105565196386356) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 5534689832924518449166) (lf 128106595147973) (lf 128106595147973)) (lf 16040911047) (lf 6420151563962208682000))))) (node (node (node (node (node (lf 1161938600137375748) (lf 83572547584016) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1324114369164197927) (lf 112162266251316) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 128107132035269) (lf 82472901722126) (lf 128107132035269) (lf 128107132035269)) (lf 9076870068535266164902)) (node (node (lf 7453250302387237781643) (lf 116557896908816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 698140415144149006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724066449) (lf 738672808166719510) (lf 114912724066449) (lf 114912724066449)) (lf 13798700558169410289718)) (node (node (lf 14027202705) (lf 98966515908636) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974220161174) (lf 16846340214) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348809) (lf 13288276038) (lf 53332287348809) (lf 53332287348809)) (lf 3195149)) (node (node (lf 7895918115861830975622) (lf 98967589650476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819292319) (lf 1071965573368102982) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 8781587024572645507120) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260743))) (node (node (node (lf 1220741) (lf 7822131135164449013776) (lf 1220741) (lf 1220741)) (node (lf 1450149) (lf 9371900852629469298742) (lf 1450149) (lf 1450149)) (node (lf 59928551661581) (lf 140747018862606) (lf 59928551661581) (lf 59928551661581)) (lf 15906726091)) (node (node (lf 112710479126669) (lf 7822194189957278826520) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751783057) (lf 137998641856532) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309182611) (lf 1098960780235833366) (lf 16309182611) (lf 16309182611)) (lf 16577896681)) (node (node (lf 46732801155093) (lf 117658213859356) (lf 46732801155093) (lf 46732801155093)) (node (lf 1007679) (lf 1130511269750145062) (lf 1007679) (lf 1007679)) (node (lf 1827037) (lf 16509747288) (lf 1827037) (lf 1827037)) (lf 3490077)) (node (node (lf 10268885140) (lf 9371846803936382615596) (lf 10268885140) (lf 10268885140)) (node (lf 1153027620231151792) (lf 1130538761970434152) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1594336947366314084) (lf 7674737355146901635140) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3359067))) (node (node (node (lf 1237127) (lf 7822203192758487072784) (lf 1237127) (lf 1237127)) (node (lf 59926672416805) (lf 1572928) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 1071934784022446094) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523735087)) (node (node (lf 81604190059559036492267526) (lf 7822320290746845429784) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 1130517865746268182) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 130853024677926) (lf 990909030104334484) (lf 990909030104334484)) (lf 115457138711704186634747998)) (node (node (lf 117108525670533) (lf 7527091324072197799966) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056347) (lf 96767425839152) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 9445615761434799013924) (lf 6510321749) (lf 6510321749)) (lf 3227943)) (node (node (lf 990878240020267148) (lf 7379517380278345973806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 82472767504396) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 936857580050448454) (lf 7852564549) (lf 7852564549)) (lf 3260777))) (node (node (node (lf 13490069637) (lf 100065222246416) (lf 13490069637) (lf 13490069637)) (node (lf 61026184060967) (lf 139652204838996) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322848423588385046542) (lf 792714904183635988) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16309182643)) (node (node (lf 44531361898509) (lf 86871887822876) (lf 44531361898509) (lf 44531361898509)) (node (lf 1499191) (lf 13154607172) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 13959299128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304358772929)) (node (node (lf 100615582834835) (lf 117658348077086) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 891820488761327684) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 936845484885475376) (lf 8523620447) (lf 8523620447)) (lf 3359035)) (node (node (lf 8191210140077751713934) (lf 1425454) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 9445525676248111906828) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 1153052355081388120) (lf 7986815079) (lf 7986815079)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 6346382602065745772560) (lf 1138823) (lf 1138823)) (node (lf 11745419399) (lf 139650057355316) (lf 11745419399) (lf 11745419399)) (node (lf 1044949476249747652) (lf 90169483231246) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1621353597059760200)) (node (node (lf 42333143965709) (lf 123154966773776) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 747682759824424974) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912656949392) (lf 7674638250666331865110) (lf 114912656949392) (lf 114912656949392)) (lf 16577880247)) (node (node (lf 12013707411) (lf 7822284264148849655836) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 1130494776941264932) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332377) (lf 140750776959046) (lf 53332287332377) (lf 53332287332377)) (lf 3457297)) (node (node (lf 7896026205551422750854) (lf 100067101294636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325151) (lf 138002668650576) (lf 17114325151) (lf 17114325151)) (node (lf 12987084341976316444752) (lf 9445804919216218685488) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3359055))) (node (node (node (lf 11074117765) (lf 6420241635954756255760) (lf 11074117765) (lf 11074117765)) (node (lf 127555161342116) (lf 139650191573046) (lf 127555161342116) (lf 127555161342116)) (node (lf 130306155323595) (lf 1071934784022183950) (lf 130306155323595) (lf 130306155323595)) (lf 9224444023324234301610)) (node (node (lf 112711552835717) (lf 6715398552731947221016) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460881) (lf 137998642118676) (lf 12953460881) (lf 12953460881)) (node (lf 48933972254741) (lf 114360215797796) (lf 48933972254741) (lf 48933972254741)) (lf 140753999134952)) (node (node (lf 99516071190675) (lf 139648446742556) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548459) (lf 137999850078246) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 135255500439656) (lf 1810587) (lf 1810587)) (lf 3440927)) (node (node (lf 1286299) (lf 116559775957036) (lf 1286299) (lf 1286299)) (node (lf 140750441906352) (lf 5460875833932270125068) (lf 140750441906352) (lf 140750441906352)) (node (lf 1925351) (lf 9445624786226239815748) (lf 1925351) (lf 1925351)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 9371729694952907980816) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 116561655005256) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 96766955749396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1144045712696983726)) (node (node (lf 96216999387271) (lf 112160387203096) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 1130533258909286422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 107763951239216) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141304358953199)) (node (node (lf 7822122132367603810436) (lf 9371765731446508404766) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575917) (lf 1130533260654116912) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 7674638259462424887334) (lf 6241820701) (lf 6241820701)) (lf 3391789)) (node (node (lf 1302559) (lf 9371765740242601426990) (lf 1302559) (lf 1302559)) (node (lf 1026937276696404100) (lf 96766418878476) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443580645) (lf 1044943972181147718) (lf 16443580645) (lf 16443580645)) (lf 3285391))) (node (node (node (lf 1253521) (lf 105562780467216) (lf 1253521) (lf 1253521)) (node (lf 91277957880799342247591950) (lf 1835104) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1712209) (lf 9445669795834234535956) (lf 1712209) (lf 1712209)) (lf 13724904574675183108148)) (node (node (lf 1225023080250851340) (lf 7379472334386467536924) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 65424767508503) (lf 13959913552) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 15972810808) (lf 135804116164759) (lf 135804116164759)) (lf 3187075)) (node (node (lf 118208171548823) (lf 139648580960286) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523358271) (lf 1044942876092203076) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 7674728336952530599984) (lf 6376054815) (lf 6376054815)) (lf 3408193)) (node (node (lf 1315106070263537668) (lf 100067638165556) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 48933703852103) (lf 936825694213242892) (lf 48933703852103) (lf 48933703852103)) (lf 7986798663) (lf 3441023)))) (node (node (node (node (lf 1089541) (lf 7379400270195359711248) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 105565330604086) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980235) (lf 107761669537806) (lf 13758980235) (lf 13758980235)) (lf 15638257865)) (node (node (lf 86321394720907) (lf 7379400274593406222360) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189365777) (lf 891797947900542990) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728595) (lf 882787996242837526) (lf 1728595) (lf 1728595)) (lf 16577781975)) (node (node (lf 14161436819) (lf 9371810766343270563868) (lf 14161436819) (lf 14161436819)) (node (lf 1405158271937314840) (lf 891802896575283236) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12691760790363645214744) (lf 130855843250256) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3277077)) (node (node (lf 48932092846103) (lf 7822284272944942678060) (lf 48932092846103) (lf 48932092846103)) (node (lf 11806208975238779568176) (lf 1130538760359821392) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709958095056) (lf 1107993268392067128) (lf 123709958095056) (lf 123709958095056)) (lf 3539285))) (node (node (node (lf 13221798021) (lf 94567664025616) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 112163071557696) (lf 15772000427) (lf 15772000427)) (node (lf 121510062301381) (lf 8560172033800502018062) (lf 121510062301381) (lf 121510062301381)) (lf 130307900154029)) (node (node (lf 7527046280383705464964) (lf 7379508360984463310872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 1130493676490096662) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 130852890460196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17181868264)) (node (node (lf 117110136283283) (lf 7084333437505344225310) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 1130534359494672422) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 140753327095916) (lf 1826971) (lf 1826971)) (lf 3178789)) (node (node (lf 1286173) (lf 117659287601196) (lf 1286173) (lf 1286173)) (node (lf 11953940561512800755716) (lf 7305550241306580729868) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876069) (lf 8781587035567761784900) (lf 1876069) (lf 1876069)) (lf 3473761))) (node (node (node (lf 13356032135) (lf 98965710602256) (lf 13356032135) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 116561923440716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747527) (lf 114359142055956) (lf 7449747527) (lf 7449747527)) (lf 1144045712696983726)) (node (node (lf 6420178585566483398790) (lf 9371900836136794882072) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859460757) (lf 11007123492) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 127555160834096) (lf 65426915254295) (lf 65426915254295)) (lf 9445881521099734106302)) (node (node (lf 7822230220957885309060) (lf 105563719991326) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094009373) (lf 138001997414456) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 882796792335859750) (lf 15101304989) (lf 15101304989)) (lf 3522863)) (node (node (lf 10551960982613777399822) (lf 9371810776238875213870) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 56630687899719) (lf 127552744914956) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676933) (lf 1044949469739286608) (lf 15906676933) (lf 15906676933)) (lf 3277173))) (node (node (node (lf 900803498022584452) (lf 7822320286348798918672) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 97318524510351) (lf 1130493675819008012) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223433) (lf 108861718052886) (lf 6510223433) (lf 6510223433)) (lf 16443547861)) (node (node (lf 9731956877) (lf 94568469331996) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 15570526312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 114362363281476) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3285391)) (node (node (lf 100615985488019) (lf 95669054717996) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 1130537660042870852) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 7674737344151785357360) (lf 15101321431) (lf 15101321431)) (lf 3522881)) (node (node (lf 12148056197) (lf 7822284277342989189172) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874309) (lf 1062926485121859596) (lf 57729796874309) (lf 57729796874309)) (lf 16577798375) (lf 5756068777307456864272)))) (node (node (node (node (lf 2483200005) (lf 6420178585559972954128) (lf 2483200005) (lf 2483200005)) (node (lf 15637733541) (lf 109963377180726) (lf 15637733541) (lf 15637733541)) (node (lf 42336231399437) (lf 127552879132686) (lf 42336231399437) (lf 42336231399437)) (lf 1908937)) (node (node (lf 112711552835723) (lf 7822131139562495524888) (lf 112711552835723) (lf 112711552835723)) (node (lf 106114751783085) (lf 1130534357884059662) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309199059) (lf 9445624760937472376854) (lf 16309199059) (lf 16309199059)) (lf 140204310323415)) (node (node (lf 46732801122323) (lf 112160655638556) (lf 46732801122323) (lf 46732801122323)) (node (lf 1007677) (lf 1130533259848810532) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 15570108504) (lf 761931) (lf 761931)) (lf 3375389)) (node (node (lf 10330573028832560988180) (lf 9371810775139363586092) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11806492703664705568816) (lf 138005084799064) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 843877) (lf 114355115524152) (lf 843877) (lf 843877)) (lf 3490135))) (node (node (node (lf 2617434119) (lf 6715398548333900709904) (lf 2617434119) (lf 2617434119)) (node (lf 1053937981860438154) (lf 116561118134336) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130306960629957) (lf 936826793724870670) (lf 130306960629957) (lf 130306960629957)) (lf 130307833036972)) (node (node (lf 25840603766799) (lf 100065759117336) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308920467) (lf 1130500273559961622) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206597) (lf 108862791794726) (lf 134705007206597) (lf 134705007206597)) (lf 2056435)) (node (node (lf 99516071190661) (lf 98966650126366) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466523) (lf 891809493645049904) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 140753863966836) (lf 2056395) (lf 2056395)) (lf 3309861)) (node (node (lf 10478164998020038606860) (lf 7822230230848925761582) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 112713432342661) (lf 5534689831825006821388) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 1062957271447437380) (lf 7047258149) (lf 7047258149)) (lf 3162467))) (node (node (node (lf 13490135175) (lf 7379517363785671557136) (lf 13490135175) (lf 13490135175)) (node (lf 8707709974640019669132) (lf 139651667968076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5033746447) (lf 135249863294996) (lf 5033746447) (lf 5033746447)) (lf 16443662547)) (node (node (lf 783713206245908614) (lf 1245208) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1098981675319574676) (lf 11812429872) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 52232641372183) (lf 135251742343216) (lf 52232641372183) (lf 52232641372183)) (lf 2105473)) (node (node (lf 47832447000599) (lf 112160789856286) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 138004279394360) (lf 12685058221) (lf 12685058221)) (node (lf 1008927826794610844) (lf 8781587019075087368230) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3522871)) (node (node (lf 855771350710796430) (lf 9371900848231422787630) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117661167575174) (lf 7305649320498383061004) (lf 117661167575174) (lf 117661167575174)) (node (lf 15369543845) (lf 1153035862406791248) (lf 15369543845) (lf 15369543845)) (lf 3342711))) (node (node (node (lf 11476770955) (lf 7822338300747308433424) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 891797947766325260) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388905489) (lf 130851950936086) (lf 44535388905489) (lf 44535388905489)) (lf 1103514964915290292)) (node (node (lf 114910844559503) (lf 95667980976156) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015642742935) (lf 16846323828) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 134153572876356) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3482023)) (node (node (lf 118208171532423) (lf 7527082324569524437036) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575599) (lf 108862053744710) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 9445624775231123537968) (lf 14967038111) (lf 14967038111)) (lf 3293509)) (node (node (lf 125906229436549) (lf 9371810779537410097204) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 81373390077966) (lf 13490512069) (lf 13490512069)) (lf 16040911015) (lf 6641512492847125954576))))) (node (node (node (node (node (lf 1106053) (lf 83572547584016) (lf 1106053) (lf 1106053)) (node (lf 1324114368627269638) (lf 117659824472116) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 14027399365) (lf 675618013189423118) (lf 14027399365) (lf 14027399365)) (lf 1908841)) (node (node (lf 1155085) (lf 116557896908816) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 1130485979371716622) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556881) (lf 7231871356900223533078) (lf 123709085556881) (lf 123709085556881)) (lf 13798732086115580952630)) (node (node (lf 1543675923) (lf 7084369465202851627036) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 17181139072) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348761) (lf 127556637229126) (lf 53332287348761) (lf 53332287348761)) (lf 3244301)) (node (node (lf 7896026205551489900690) (lf 9371756731943835041836) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 17114325175) (lf 1130534361642156102) (lf 17114325175) (lf 17114325175)) (node (lf 12987084341976450695256) (lf 9076734929752535203888) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3293511))) (node (node (node (lf 1351813) (lf 86871082516496) (lf 1351813) (lf 1351813)) (node (lf 15637815461) (lf 117659958689846) (lf 15637815461) (lf 15637815461)) (node (lf 100344237589254090412032012) (lf 7674593210272011567118) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906726059)) (node (node (lf 112711552868493) (lf 94568200896536) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953460909) (lf 882790749048438804) (lf 12953460909) (lf 12953460909)) (node (lf 1089988771796639890) (lf 1153003976569585686) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 17249001705)) (node (node (lf 46732801187861) (lf 117658213859356) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 1130512369261789222) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 17180917848) (lf 1810643) (lf 1810643)) (lf 3522845)) (node (node (lf 237595) (lf 112161729380396) (lf 237595) (lf 237595)) (node (lf 140750441922748) (lf 1130537662727225452) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892581) (lf 891820484265033796) (lf 1892581) (lf 1892581)) (lf 3391835))) (node (node (node (lf 1368199) (lf 7895990169053459496976) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 139650862661696) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 1152999578523074574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140203773485231)) (node (node (lf 87420906365067) (lf 109961363914776) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864357) (lf 85222218203158) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 135251071254566) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 115457138711704186634616894)) (node (node (lf 117110136348821) (lf 7822239229252087496734) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227824150015983770) (lf 138000521166896) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 8707755005684329529380) (lf 6510321741) (lf 6510321741)) (lf 3260711)) (node (node (lf 990895282651873428) (lf 7822239238048180518958) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026937276964864197) (lf 675616913677795340) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7852564517) (lf 8560226107782356140102) (lf 7852564517) (lf 7852564517)) (lf 3309929))) (node (node (node (lf 1253509) (lf 9371765723749927010320) (lf 1253509) (lf 1253509)) (node (lf 61026184060943) (lf 139652204838996) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920481182422974478) (lf 936830091722686484) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 9224480056519836713138)) (node (node (lf 44533509398543) (lf 9371657643955939688476) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339772796967) (lf 16845930564) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038389123694614) (lf 720952) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17248821441)) (node (node (lf 118207768879251) (lf 9371909846634584522782) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362592311) (lf 1130512371275055172) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 96762929283120) (lf 6510338079) (lf 6510338079)) (lf 3473723)) (node (node (lf 1351717) (lf 139649654702126) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 936825693676175372) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 1153055653616320600) (lf 7047274567) (lf 7047274567)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 6420169578360718196752) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 139650057355316) (lf 15503581351) (lf 15503581351)) (node (lf 630859) (lf 91268994875406) (lf 630859) (lf 630859)) (lf 1621353597059760200)) (node (node (lf 42334217707533) (lf 1179664) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 1130494775464869902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159329734800) (lf 792716003695263766) (lf 123159329734800) (lf 123159329734800)) (lf 17114783975)) (node (node (lf 14161191059) (lf 7896071240443822080028) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 1130500274499485732) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287234073) (lf 13959364688) (lf 53332287234073) (lf 53332287234073)) (lf 3490065)) (node (node (lf 1253401) (lf 100067101294636) (lf 1253401) (lf 1253401)) (node (lf 9371810785588483047582) (lf 1071971070926241872) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345490641) (lf 891820483057057848) (lf 141302345490641) (lf 141302345490641)) (lf 3457359))) (node (node (node (lf 13221601413) (lf 6641602564839673528336) (lf 13221601413) (lf 13221601413)) (node (lf 3154485291) (lf 139650191573046) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 7305793436785970806798) (lf 130305886871749) (lf 130305886871749)) (lf 1941613)) (node (node (lf 112711552966797) (lf 95667712540696) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446912544912) (lf 1130537656821645332) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 64327403610133) (lf 11006574628) (lf 64327403610133) (lf 64327403610133)) (lf 17181884660)) (node (node (lf 117108257235091) (lf 94568603549726) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548443) (lf 1044926383417786406) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 140753058660456) (lf 1827027) (lf 1827027)) (lf 3473695)) (node (node (lf 1302683) (lf 116559775957036) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 5534662810227242549260) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 936856480538820676) (lf 1990887) (lf 1990887)) (lf 3375457))) (node (node (node (lf 13355835527) (lf 6715425569931664982032) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 116561655005256) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 9932570644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 131407344877742)) (node (node (lf 96217938927759) (lf 112160387203096) (lf 96217938927759) (lf 96217938927759)) (node (lf 99517816152213) (lf 1130534358420930582) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 108863462883376) (lf 1761367) (lf 1761367)) (lf 141304358887647)) (node (node (lf 7822230220957885309074) (lf 7527136360068471586846) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575901) (lf 1071953478740197424) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 882796790993584166) (lf 6241755165) (lf 6241755165)) (lf 3359023)) (node (node (lf 10551816850382935736334) (lf 7896071250339426730030) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026937276964839556) (lf 107761535320076) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638241477) (lf 1071965570348023878) (lf 15638241477) (lf 15638241477)) (lf 3482023))) (node (node (node (lf 13490135185) (lf 105562780467216) (lf 13490135185) (lf 13490135185)) (node (lf 91277957943850287122169870) (lf 2080894) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448841) (lf 90170020102166) (lf 5436448841) (lf 5436448841)) (lf 1675403389523623988)) (node (node (lf 10035389090457605750796) (lf 7822194192156302082076) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 65424633258007) (lf 16846028880) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804653068487) (lf 16509747256) (lf 135804653068487) (lf 135804653068487)) (lf 3195139)) (node (node (lf 100615582834823) (lf 6641611587432091074604) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228309039) (lf 1130531062973005892) (lf 4228309039) (lf 4228309039)) (node (lf 1040479) (lf 882802289893998640) (lf 1040479) (lf 1040479)) (lf 3440961)) (node (node (lf 12148121765) (lf 100067638165556) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874311) (lf 8560226075896518934540) (lf 57729796874311) (lf 57729796874311)) (lf 7986798631) (lf 3473791)))) (node (node (node (node (lf 1409392645) (lf 7822122127965194256400) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 105565330604086) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772246155) (lf 108861181181966) (lf 15772246155) (lf 15772246155)) (lf 1908967)) (node (node (lf 112709673787531) (lf 85772107743256) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416622097) (lf 936833944174329870) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839167571) (lf 9445615753738217619478) (lf 5839167571) (lf 5839167571)) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 7822320292945868685340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516157) (lf 1130512369127571492) (lf 516157) (lf 516157)) (node (lf 12691792317210304249880) (lf 134154378182736) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162391)) (node (node (lf 48932092846101) (lf 7896071249239915102252) (lf 48932092846101) (lf 48932092846101)) (node (lf 96718788228421268288241712) (lf 138004279394392) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140752589668572) (lf 1153029265336860728) (lf 140752589668572) (lf 140752589668572)) (lf 3359063))) (node (node (node (lf 1543626759) (lf 94567664025616) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 112163071557696) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 891790797451083790) (lf 130306155323589) (lf 130306155323589)) (lf 130307497500845)) (node (node (lf 7527046286980976582794) (lf 98966247473176) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308936883) (lf 747682760361295894) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 135250937036836) (lf 134704470319301) (lf 134704470319301)) (lf 1040507)) (node (node (lf 86321931657349) (lf 95668115193886) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564827) (lf 1130537658029604902) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 135255903092846) (lf 1728715) (lf 1728715)) (lf 3195173)) (node (node (lf 10478020865789331144716) (lf 1409068) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953940565910847266820) (lf 7674485122781442850828) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7315726437) (lf 9076734940747651481668) (lf 7315726437) (lf 7315726437)) (lf 3490145))) (node (node (node (lf 10268844167) (lf 98965710602256) (lf 10268844167) (lf 10268844167)) (node (lf 8707709976289488486564) (lf 9371900864724097204300) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436399631) (lf 9932832788) (lf 5436399631) (lf 5436399631)) (lf 7986913395)) (node (node (lf 711647915559436422) (lf 117657945423896) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322458773) (lf 16845668388) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 129754184122416) (lf 65426781003847) (lf 65426781003847)) (lf 9445881521099733975230)) (node (node (lf 1237015) (lf 9371810767442782191646) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 114359611818040) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 9445615762534310641702) (lf 14832804045) (lf 14832804045)) (lf 3424565)) (node (node (lf 86441664369572064459407374) (lf 112161863598126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12027736550504451858438) (lf 129751768203276) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906676901) (lf 1062963868517204048) (lf 15906676901) (lf 15906676901)) (lf 3162487))) (node (node (node (lf 1138699) (lf 7896107262643771342864) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 747682759690207244) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436416017) (lf 114359276273686) (lf 5436416017) (lf 5436416017)) (lf 16443547829)) (node (node (lf 97316511015053) (lf 9371720694350722990108) (lf 97316511015053) (lf 97316511015053)) (node (lf 93696104730988573316399126) (lf 16846225512) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 13154058308) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293443)) (node (node (lf 118208171532435) (lf 6715425585324827770924) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341871) (lf 1130538759554515012) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 891809489148756016) (lf 17114603743) (lf 17114603743)) (lf 3547567)) (node (node (lf 15369412773) (lf 7896071253637961613364) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745221) (lf 9445795892225754628108) (lf 57730333745221) (lf 57730333745221)) (lf 15638257863) (lf 5829855753602429288464)))) (node (node (node (node (lf 4630683653) (lf 6715326490739862650896) (lf 4630683653) (lf 4630683653)) (node (lf 1450151) (lf 112162400469046) (lf 1450151) (lf 1450151)) (node (lf 59928820162629) (lf 129751902421006) (lf 59928820162629) (lf 59928820162629)) (lf 1925227)) (node (node (lf 86321394720901) (lf 86871619387416) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318524526737) (lf 16845537300) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916691) (lf 936831191771381782) (lf 14295916691) (lf 14295916691)) (lf 140204310192311)) (node (node (lf 15944596496389) (lf 112160655638556) (lf 15944596496389) (lf 15944596496389)) (node (lf 516147) (lf 1130537657895387172) (lf 516147) (lf 516147)) (node (lf 778315) (lf 15838576728) (lf 778315) (lf 778315)) (lf 3391773)) (node (node (lf 1261056277933662230) (lf 7527172396562072010796) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 11806492703664571351088) (lf 138005219033176) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 942181) (lf 1062963868517138488) (lf 942181) (lf 942181)) (lf 3539287))) (node (node (node (lf 4764917767) (lf 7084333429808762830864) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 117660629778496) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 8560226076996030562318) (lf 121509793800333) (lf 121509793800333)) (lf 1067481769849749676)) (node (node (lf 2080514063) (lf 7527136356769936703512) (lf 2080514063) (lf 2080514063)) (node (lf 1089971177462849682) (lf 137998776074262) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 121510330671253) (lf 114360350015526) (lf 121510330671253) (lf 121510330671253)) (lf 2056427)) (node (node (lf 117108257235077) (lf 98966650126366) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056371) (lf 1130512369932877872) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 140753998184566) (lf 1663131) (lf 1663131)) (lf 3326245)) (node (node (lf 85837127663780156267462668) (lf 98967723868206) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377215173) (lf 81373255860236) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 1107993268392230980) (lf 7852630117) (lf 7852630117)) (lf 3178857))) (node (node (node (lf 1646727) (lf 7527091316375616405520) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488437388) (lf 117661971955796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449698319) (lf 140747421515796) (lf 7449698319) (lf 7449698319)) (lf 16443662515)) (node (node (lf 783713206178758790) (lf 139648178307096) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098977826827436180) (lf 11812167728) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426780905495) (lf 140749300564016) (lf 65426780905495) (lf 65426780905495)) (lf 70927023611969)) (node (node (lf 47832447049751) (lf 116558836432926) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 138004682096696) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 1153012772662607910) (lf 1826911) (lf 1826911)) (lf 3178809)) (node (node (lf 999886538786652302) (lf 117659421818926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 126457260597382) (lf 9445471633052583362572) (lf 126457260597382) (lf 126457260597382)) (node (lf 9003074085041038983332) (lf 8707908152260916215888) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3449251))) (node (node (node (lf 13624254603) (lf 112159850332176) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 1130512367516958732) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 134150485868566) (lf 53331750395921) (lf 53331750395921)) (lf 2023543)) (node (node (lf 11879456909) (lf 6715425576528734748700) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 16509747227) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 135253084520516) (lf 53332287348821) (lf 53332287348821)) (lf 3514795)) (node (node (lf 118209782210711) (lf 7822230229749414133804) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575583) (lf 138001997561926) (lf 12953575583) (lf 12953575583)) (node (lf 17114587295) (lf 936845485422542896) (lf 17114587295) (lf 17114587295)) (lf 3342661)) (node (node (lf 1026919682631049348) (lf 7822320306140008218676) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107132035271) (lf 666610813934665742) (lf 128107132035271) (lf 128107132035271)) (lf 16577781959) (lf 7379382255796850196496))))))
set_option maxRecDepth 524288 in
private def p29947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2a769ced31e993d9e3d687489ecb17e435085b10ca93d8e77287be9ec309941034f5f8b8a12ac1db44fd87fa3ba227dc4fb0a5e13f2738c0551ce13d7624d84f89eb712b41db4f5985e23d323e4c7690f92182a7abc5ed09be0f5a7aac5ff061301241f04307860e0ccc1844f53804603d478d4f518016001c0c14f4f800e06127a6c5e9007a082238cc10703220ba410481610e8e1f3438c4f4b809e0f7a7a4c6910d26061a171c1f502920b7e171832b05bd3d1e2a88f458aea16527a1c16d0afa13e27a0c13b0ab2131a79fc4831e713cf64fd818b86960d344c241878316003c0c34ea98d263aa2627c36b0ace3afa624cc4918ae339c0c88c7898933cf4627819518913cf60cb819318e13cee085814a9e7315442ca46418022026c70c463d8c8216a431e4f378bce183a79ac6a3098d3cce117826e9e6317740ff4f2f849225fa796c4b90a813cae03d80b083c70cbc194857903c53ca61c2838904313c9e1c183009e4b042c0c24e1184de1adc7084f23803209240f54f218216054239fc60f0492006439f4f1f828e0b7278ec07b01a93c6e03d80b49e3314cc1a34f0b82663c2a300c60104313c5e37385989e2b0364119807b04b93c4e2a88553079d166e15383aa8b33166c29285989e230bd4787c7ed0eb71f7c3ad4f0d8bb20f3c2ac84c107393c2e2ac839c9e13095c12f8233016507260d681c89e0f15e42ca4f0580f602ca781c1b3035a02ca780c49d0ccd1f4e3f187d29dff01ec06b4efd8466004a77dc2eb04113be61be83a29def01041eb47d58f9a1f5277ac2b3068d3bce2fe85b29da3010c7684ef18c1a3bbe1038eed8ca21efa775c00f0022035a557cb61058a2aba774c02907993b9e2d986bd0cc215021cbc369072d3b963f087809dc7011403a4ee1850a193a76cc6bd1db13b7e2dd83f507693b7638387389db7193c11883469db319742a04ed7858a16f400e81ec9dab16ec1fb860e9da70c4c3a087e10ebd3b46118808101a93b3e76780e901c63062767cbb101ce2f42766c10b029902e62bf838d0db102de05b800901713b2e23f80ee9c2b0e1470a4ebf9d7e161a764c5570776111a763c6bb0af61a7c36b4ec583520dc40ac81d29d8706a41ba80c303a93b062c48ebf87363af63db87b90ee507860d781e09d7715142858582875b0e0436c415589ca1bec396414f829e002c0aa43ab875a0ca41d546f180660f22377c0050de21bba758c0531d613ae635d86890dae14bc3334eb78b121b2475ac7e70f5d3ace14e8e368e371f7c38d4eb189e6398a757c38b0db53ab62e783c69d5716f40f54ea9870e1b5225ec4b7097a1502753c5e30c213a9615d83469d47155c2254ea18cf21ac274fc5f707c13a7615983029d3700cc0a84e998e6e1d8274bc01103091e8e3f087be8deb1bd43d185148db71aec36d47638f9a1d8a74ac581091d3a4e24d85409cfb39f428a4e918baa10f41e74e8f9d1a183a54dca9d15361502746c7370f813a2e2ee803507951df63d6877c9d131e8439bc7e30e6d3a1e1ff8e858bee0f7a741c10d068d3a0601882d702a11cfe3e481eb0df31be439f40858366021273fc08d011e23ca73ec7c51cf71f343d14e6b8106035a380c7330b121c043dd47299cd61ca273cc643051539de2328e138dfa1cba3c7ce130f1d39d6311864a9ce71aec10c85fd0c021b6a738c60307bd39be08581829cdb120c2ca4df38aaa37ca735c7e90f5d39a60a281330025399e097813f0025071e2ac81c69ccb155c2624e638bfe0f8a72bc1ad1cad398630182189cbf0d6c1d44e5d86b20e9a3ecc49b09951c1e3ec87069cab06b472a478d8fd21e3238ac7cd0e291f2e3ec87ca9cb71f8c3bd4e598f5e1e5e3f487968f3b1c3c3d846fd8dfa1e3a3a6c7e50e991c0e381878d08d51e663dc879c8df71bec3cc4e578ab639561ad81c89ca71df43d6873c9ca31dec3f187a09beb156c6fa4e4f8eae1f7c3904e4d8c3a1aca36ac6bb0da9392e1da8e498c1e391e3bd87e30f8139160d781b301ad390e311863a9c8308c41434e3f846218dc0f982569c7b16bc2d8864a9c77169c2d4864a9c7305241e284cc9c6f0d641d1431986320bd271ac0ab039138ce118825a9c6310542a047598e061d6417a4e1786ce385a717c6fd0e1a03ba38fc76d0e1f1f9438f46ff8dfe1c3a716c35d04620a6c0f78e2b0876095a715c1ef06ba0952714c0d303c5389e24b84e49c4b02b40fc825c9c4717ec02983de9c430acc70fc23106ba0d1a70ec35f02720e7270dc0c3104538660e481c506be054270bc2b105e938560d7816b03c11ef62ec83cc8ca71cd4328c7e10e81037632885ad0ca5036e06d800d01b91dd63f983970eab1c043ba46ed8e021d522d2c6ed0f7a1692708ce110d91384e3e787ee9c231fbc3a8c7cf0ea11d3e3f4874e9c1f042c0094e0d835e078a705c49b098d382602180d69c0f1dac702c7e90e51380e3f887318f721cc23f3c7e90fcd38061d18dff86560c0a6fec357074537ee1ae82569bf30e6c6fbc7e70fd21daa6fac1ad015e37ce1b081c89be30da41a781a705260e6c0458773037a1c9637f87249bdf069c04581bd1bdb03bc38f87e50e150e7e2b18588838f06b409d81c6873b06b40e34317873e0c5c1ce4deb834e15241a781ba8b1b06a42b3836b03a5162e2c685190b1537a618783670739) (ReplayFast.packedGroup 6 0x1d9a7e3c0331fa11d9e0178fc6885310a43c58766a08f171c81c43fb8b9e0fea7b0c5eb1ec141061639040a08b014c74250438b920ed21ffc5f707fd41062e381eca07f104c316503d85660c1274cce9906250ffe1ff8f4a87f70fec1e5503b87de183280cc04301ea01ec80c50398032090c0f54f79807a3de2816c02107d640b40f6503785660e0c18250358a4a13e2819c5a707bd40c60b38116a05f3dac7768ed4a05b1cdc3e08f36a057180c7dd477f8a5e165237cc0210b923d6c162877f0df207b2814c67909913a3e1fb8e8e862b0b1476b8e990629409e2f4901a9d1f17240f58e53076d208e43b87ff02b6208a37acf9d09a61bd43c241299dae041e2de8e8e800b007c08380050251409676b90238e6e1f04305502180923e1a80fc139203b0d7c2ad839ca03700842de860d0f82396c39b83b503d6106c11f8f529f9309f406c476980420edc0f684a90ed1113e2f48fc888931124294844e9fcf194480c8f6d00223f9a80cc5f1008219447ba8206a02f0a0c2fe8218a02b042c7df8f24a0270e141824f9d807e3e72808c37b0749403e2c3900d8de61ec2805c2b305b108e611c85b2a01313041e750078b5a18e2802c62b00fa08f2801c679098540062f98f729fff130c0a84edf883e3b7a7fec387068d32d665a8c0c9ff738f43504ff98e1e37aa777c32d039118262db8608996b3bbc65a8c0c9f3f00f47cf4cb5809232b422c83e30bf632d23bdc77b0eed3fde2fd83e29feb15442624fc99f923f2a45dc19505da135445d4ff3871a3fc62bf8e0c9fdf154c22245179cf6145a7f6c7bf1e6d3fae2dd8fa69fd3396c3e08ed49fcf0b940c44fe5826a045a7bdc01b1ef53f8e2e283b69fc300a42e783ca9fbf0e240ee4fdd86b60e727edc37f03b93d8e7b1859c98df31bc6554fd9856a045a7ebc2b9022d3f562ab84c50a6e111a309c5310b2918461e583c90bb2131a2cec6130b3a18427e9c57903bd3bbe7778cac98df32bc2698c6e9fa313043de4fcf80920f7274fc0491d3d3f362bf81e4962b10540424749962a2c5c2a046f78dee1d227e4ceed1f913f2e01c82630bd2081a7e4c5bb0c193ebe01c87d09f4b3d9c7b64f8b9bfe0e927bdc4211dbd196e35a865b0d653bbe22b8caa9c9317541e54e3f8bce391a71cc095002538d61c28e298af2383270cc6e70755385e2f98e749bdf15541af81c88fd3108400d85bb1c923b7a3f2c6e10b311f8e2aa81c48e2b16dc30540058e2a00123f0c1ad1c311f7e1aa8dee8fb717a47d747d18bd23bba3e7c03d1ef51f360208f8a8f73155c71c41bb834e06ea0e7c1a9039d07560d481d48f6f156c71a41bd834e06f20dfc1a7037d06de0d381b68373069c0dc47ad8616385a0ebc1a903ad074e0d481d283a306a40e847ab871238a2365c6b70d951b1e35b86c68d8b1adc36247a9853638fa364c6b70d911dde1fb8fa482131ddc084475d8eee1d72399c7770e651c9e3bb87268e231ddc38847a78f721eda37bc7ad0ded1e1e3d687868f171f3c3c5470d8f9e1c323abc7df0ead1bce3f286f28e271fa438947a58f9a1f6a382c7e30e091bae3f086ea8cb31f4432c45238f56148a3b3c7a90a451c4e3d285228de71e9c29143278ece0c9a084c7130211001637980048dd71bac00246f78dee00127c1c1ad1f053c1e2aa8f069edb01047b64f018d7a3c02791c5c31e453b0e2b88ec29d670df475943ad8d760eb26f9c1ad1be5045e0d881168ccf1af433346d38d761b4a36bc6bb0dad1b6635d86d8838706b40e141c5835a07120e5c1ad039518b635f862c83bf06bc0ef41e5835e07920eec1af03b93e5e2ff8f969d8f0e1c76340b98d7602e2730c0551cc13f1e21c83ca9f8b0cec19a83029f87126c27a4fc182c6004a7dfc0c70025391e1fb8e469f7b196c3504fa78bd23e9c104425f85a20d1a12cc259065a097a7ddc3fd07bd3ee602483e29f6f17fc1ef4fa5803e3e927dac01101613ece0248fb18bf60f7a3d1c6230c711d062f387410f463cda21fc5d5087d38861c18e208ed30b040a8474b8ed21d2a3c0c52709e91d063a0878104120f5c17284cf03113bbe75382651ddd3ebe1328ef09f5b16e43044fab8af63aba7d4c5f90c4616ca723c01f1daa391c7d24eb78aca3ada7d3ceed0c1d19062ad86408f271f943c94fa58b763d6a7d1c71f0729044e08984a69e5b043c2a044bf897e3cb27d0c269040d3e7e2f48f789f3b134c1eb4f9b80fe15027ccc5bb0bc61832274c4ef09d13e5e02984f307c11c6601e87189f2b155c2634f938bee3e4602483de8ecb1fa43b283268253041c0c984ad003e04a27c7c0af02993e362d8864e9f170ba47b64f89804a01d27c3c5f708060f7a3ebc6850fae1d2a266c699060d1326264852709991e8602087a09f0b1a6427d4f838ab207127c0c5a90c9d3dfe29b853109e93df619682848e2f1f8438b4f7b8b3a3de61748208887f00bc21f47a18bda3d9c77d477b8ef612b43f187a10a2d3dde31086309eeb098406c4e979d2e035a7b3cf670f0d10fe22083ca886310fc218854089d313a42a047d78ed21f720b0c7e10fad03de03d80f701b1000e00181609df717bc77d4f738c46193a7b8c70f0e551a1e11c83468d071a1c2d086829edf17bc17882089edb17c41044f6b84c6081a2f6c5ed09a20f5a7b4c38d1e9b15fc0f047c98f92)) (q (ReplayFast.packedGroup 6 0x23ac046882e88df14fc29680652342111c56e834103620cbc0d6833d036629cc074822304360954009802500c601ac03382d9102a20cc1fa846f154e20343fc8121105d20ce5b68b1b048620ca54cce530769041e08390529517188c53dc5cb0c7129c65408243195911be5898a7a80cb11bc8bb846f00ca29c45748a7d87fa4182538cadd15da466c197834104aa463c29f852d088e29cc5728af507ea468a4cfc53f0a6a14b429d8a7d04861d22237c34123362bb456e9179066e0a144cf846f151a40045388a7720a61cf43be91a11ef62c8a53bca9904c62cba538cb0b04c62a2a237caed15ba267c074833706820a14237499f866e0d041428aed15ba29dc53880e704c611be0d881b3002614fc2968029088e018c421846f00d62102032caed234a46741a091a50a7e0cbc8cd825515da2b74296919f2342111c549842122e2469c121899f00ca20ca8d3c4571515467e0d881b307ce467c54951a5865e0d048cd825515da2b7429f852d14e645dc8c791a1088e468c1f783e716d9468e07481ad22e201ac031881590e620540488830a34306c40d9919f8052004a8c7d1790c460cbc1a0919b04aa463a8bbc341066e45da589c24316252a4e22b8a92a33b115c538519b836606c48ccc0270025465e2e58e42a32b095431d5177850e45da8c9c84910da464614988349dbb3b74049518f8b9618ea8afc03122bd46360198f3aa317188c77951898bca183a8c3c1f904a9461621b83caa2e71a248b98666952311845485179a2f22b72419c0e9084220ca8bcd17915f11cfe2e185e707e21cfa8c1c07901c6024a8c0ce8d1e4545fe57483eb15e945f6031883301d22bb28bdc3eb1e6d45e6539832f0682096c12389b69667159c89e4a8d951a099c1318b32951b14fc29a852d0a762a341328a9aa2ef06cc0d780de96472c8c1318a929dc30d0419b8ee0a2eb0dac1cc4e4581f639128b9c6a90dad45c60d881b3002545be0ad81d0a2db02440de516b8afa1a640bf84f88edf1d6c3b751698d7e18a42a051678ab2020c03d8541066207228b2c549214540a60a49028a2c705dc0be8012a2c3159435b81a70a921bca8afc2d72265457611b828a9c2308bc0608e10a2b70e142be817f03c145662a49138a2af0e140b581dca2ab15f40b681de8f371bf43cd51538afa05b40f04e11852a0ddc3228e10a2a30e140bd81dca29f152489c879d0b0d453623c85632297152489c91498f3a16228a3c0bf08f20754394858aa28b162c07787118e221eea8a1c5d91f8e0f348a0c0ab039544fe29b853109f144f60ea913b8e52161a89cc355011606f289bc4970a0612d23cac32d065208343ca51358b6219f2899c5db03fd44c61c5828d8d2215ec36b4289851a0cd4144512f82763e0a887c35f221d44b636e8598a257082c18351178d3e445a894c13b0989449e10591259f8a0a1a36cc38b0db1448e2aa8e1ca24302940e2511f86fa0d6c88ec6e7074d38661488e18a2370d6c36e83a683af15cc1bc868103ad44662aa86e58dca444a88bc173060944561bc85730d91444e2bb8596a2230df415283a2a21f04e40e146ed84de1bb423450f386fa43ca886c10f0cc2129a885c357074d3c3e78786ca83af057c3658e0303ad39e605d8e78a1ff021c87f51098ea609ba883c37d074d441634986d68ea71cc43a9510386ae41b2880c551211543fe08c81c2a1fb082c14350fb86b60e9a87cc74f04dd43de0528e56a1eb0dcc36350f3854a37f2878c5770dc2165a877c5db0d6143b60ab84e4a1d7085479350e986da1b1a3ccc79909c9439e24385530b2943960f782d8a1c70acc16e50e18a62112a86fc4150896111c86ec5d50799436e1088300a1b3050426350d78aaa37cc1ce802b013204ac00950d58eb61cb2869c5d9079543462aa839ca1930d8486450cf8fce1b22866c5770b29432e24f81168f2b033414247278e4e1e52864c55520fd39761c086e31cb9431e0f782daa12f0d6414e9096a18b126c27b50c3a0f21662860c40f08d142fe0a082dca17b013400950bb8dce42e62468598a16f0e0485ac6e3075142ce0298e6e85e7098c1794e139c2611a27fdc5f91ff542c61bd83a2a15f15e470a508987124222856c3790d8e42ae70181d4a15315bc20790a0a14f191436450a585560eaa851c12103754286364878f08d1427e19d8256a13b0cd412b509b828e0e726dfc3b10a0236fa84cc2a5212f0df41d4509586fa0a2a849c6810d8d42463739086a11f1544843908d8a5e130a845c5750b2d42260678e28a10f15442cb5085855a0eaa841c0cf05151bb637687908f331e643f850818bfe3e4283fc0a3039141f612a82350c7141ee1bd8dfca0f3041470c507782ae19fc182507584160a12839c5551ca941c62aa81c8a0df014c1ee506d86f60e9a765c08f017a0a540ea8ecb20d71c3439750698b9240e2833c1a31e4941963fd80c30fed418e2018e9e9d3341041638e989c1f012c70750178be2081a086c10d057d1d460269016864f09bc3a88326a0c3013c7d84fe389623f8a82fc5e90c1d41762f48ed49f1b16bc7c6504b8bba412a3b4c5c90ed1416e2be8e0ca0b30d1c32fc65f057d415e23888daa0ab00bc1e450538b7a40e2828c5dd006a0f3a827c62b0479413608784a6a09700d41e650498b920ed40f5841b047e3c6a7e8c5cf080a) (ReplayFast.packedGroup 6 0xac7c751ed83de0b7a8f5c33b065a0b6a8f4c0d10025479e15b8666a3c318648f04eb9856e19cc75c4fab8d223eaa8f2c2b50025478e2e985cb0d61478633b86b0a3bf387c15b85b2a3bb155c1dd918f0985442676183752211476e2ad81caa3b305048be51d7841a034c144509b8ab60d7c84d87b7073a1eac32091d58262004a37fc6ff0ee508f620984150479473e1ce91cf0391474e11c8346a3a302fc5be51cf805602d28e6c1c9073a00ac78d51cb8e3e0c5a767cecf179a33440728c10a2f30adc1a341cf82be073a170d17905c1472654a8ec4a38f0784706804b01b1471670383949e2b010c78a51c3802206228e0c7c10e6e07a28dfc48f1a3546f60218a8ca377140c63c4fb99f7210328dcc3bb088946de05f857103a946d65a28ad5017146ce2bf838d0db546c60a381caa35f19242d951ad823246ae33c917ca1af156486b51a9811e03ba81fc235207d469e3aa8398a34b15b40ea51a386c202bc12d519f8eaa0e6a8cec385068d466e0ab81a4a3330d7c84d519182be15b40e9518f8a6e11128c2c141099145fe0a3917d8776132210bc5b30d1a085c1815179867609728bbc2cf04b91a3634686970b65404e1599012a2df0d7c1ce4ecb86ea3b2a817c5e9205d3ade35b8eb690ef17c443b5167835a459a8a3c563228d3a3e0108e8ea05b1724816503b8bce40ea3f4c3f50fd144a61fa844e8ef70fdc3bd4feb87ee3faa320c0090c813c7e33c8f1e9f4f17647d34ee18ab23b825a7c561169d18262f18608a22f0a5c8c850c7870e445a856c49b225138462b78e10a14715b48b74fc98ae642b27b5c35321453d6e1ae90c68d7303f47e4401f803e3d6a0d5c0391ed504260d581088cb31ae432c514386aa450a84fc573213d41d61b99074a087008482150178082405a3cac2a30f293f8e00f8fe2a0cf0114833507f86c241fa84dc55921353d5e01f8f56a2e70dfc71447b7835a1eda3d5c1af0f553f861ad81c6887b175c21e4a818bb22a027d4c4091fc13cc601a8f30875b0e041d68fa90dad45b61bc8e050fce45b28b8c37f22a545b62b9909f03a619fc0ab84f8a287153c8b650d98af2165a86bc39d039201ec73450bd828a072a78fc2b31e3d427e1bc86c6a127082c79350758ad6424a804c577070e1b5a7e6c34d05320e527d3c3c70ab6450a7bdc54d22713d9e2b98e050fce074c17686c69537153c54d4f038dbe15942c34ee1828e39de33c84c69ca70d8486b4e45814a44ba70dc1590b192e3e3498304970b15842a4858682ab05540e94b7d83aa41ac0784b7986be071a5b6c56d02b6074a5b4c5070b150c6618c839496cb161c5abceb50d8d2d3e27f8e2696930e0c83a4b458afe0e3436b4523881e152c2914b3d8a4a14bc597c67921b12ca6143828b00f642f257cc35d213e0b6a56ec6910d5d2aee01984bf21b92ade2ad81c8953702340de4a938ae21b5c36983650c86384c0ea4a8d871a3f3221ec02d04a607fa217c42f087a1502544c5711cee0742542ce5b0e6e1da2540c033201129de2048f9294e700842e483b6933f011408581a3031121de7ce8f671ef1211e0d881b31651208e2fd864a903b160437447fb85d23e9a29fc04b031914b62dd83f70fb511be2378b2f036206cc02cc059002511be597917100be2be41a08535066e14ec2968065105e01240238043008a0a1427b853f0ff620745a48b3d15762d1423784d310ed20762968065105e0cdc023834100860a143fd853f009214d429d804509ee2be40d78a7708de207402d8822903b2adc1318a8488df11bc3fc8a8107de0fe45be47fb809214d429d804509ee06bc4208847103a016c53987fa8a7f14b403280490a6a14ec02284f715f22d5c4cf82290a7d267e0248a888a7f01940248043066e011c1a08285105e2a3429f8841108e0f4c4cf452d965e2be429a853b15ba2a6c21f8b4f22e201240238043008a13dc65a8a9308de17cc2964a93836606b4058823f1e06106c54b8a92969f2cbc5a79170952f172454b4b4f965e3c0c57c81b3035a02c431a8add0092011c0218ee10a592d0670d8840965f001c0118064953706b40d9825301612a4e5498b64952f00845974a81952e2d0229fc82f06820cbc416822904a914b6540853f0a6a14b429d8b8f170a115c54d4a8186820cdc1438a8095bb040456e4a91804217240f54a89967a2d3c0218a90950306bc06d8a89150211845bc4a9395262da25abc5cb0c4617cc2d9864b0a6a0cdc19e853b22e52cbe1da8e5303d51fd63fa87fd024620423fac127024a1fd2594c02d00252c8e2fd864e952f2ca41318a96963716b431d4b1385e213545134b0b8bfa3dca572c17303492b7621d8f0295ab17e43274ac7820a1232555c27d01b52a9e2b981d495333b0c54ace0707312a26540845908ae2e12540c53f0a6a14b429d8a971536115454a4a738a12056c56349c984ca2722538c41d0e2520be0328add14e6038c0218a8880cb01940359170902b18d42d94065836206cc8cc917900ca1fe45728add00ca2054539841b00362b5412190690e721c1c8c1882e906700842e48a9920d120be7228a88902b45c4032806309191fe62ea8029080e4612237d17f15c9019603291a108de2a0429f852d088e2b741a081b1065e06cc10d825514e2004c6568b57065e06b419e802500c62aac16c917d058a))) (q (q (ReplayFast.packedGroup 6 0xe0c93353418536082c1c18e40a34f0db48d34f0f880201d2252c4a50ccd0bde1b98f0f05ed3ef63598fbd0d694cfe26284c70cea0f2a99ec4911a3536fe3408dbea6771af415e83468167004400580b2a67300440594e799c0a1f9c73c53378c861b12920c34f24814cd6188871f1ed54cce34c86b2a663103c23984689c9f049c727532f83e202b412c532d804602ca326c5a70c9938de153837f1c6d4cae0ae8f10a6530ae4182531da63a08b2993c0bf21454abe05c827d1fe54836157920ca4a70e1c929524786560c12892c385255d427e70391908def010437b9016874b0de42b982a106fa082c993909f0e621b743f883a506560cb41819247050d427e1c1820b05424c9c39887f1213e445433f864322494c9e15083790ae62a9c0e980bb02ae4c869908b48a64b0e1c34993238dc61b5a990c33b21254b2e9658720a63f0ae4849504f893e127415f42818502413a700c20b05420dfc700531d804e44ca788c3730d023c4483a531b85420eaa98cc379236d3c0610a8284864319c4780427384e63f12138ce050fce41dc19d8e7884db09c4190826c8f5b4bb429b8ec88edf1dbc3d653178cea19c48d7476f8ede0e5298ac6750d694c4e1a9854d024e06ea988c367073139e61bc8e78a61f00940a5519186e24642986c163057d4c2e2fa86a0a1ab1c3c0dd42f582be15b417a90d503a54c263ab872ca60f010c06c4e4f9c9e0b32982c6750b654c0e20084f68cdf14c4223402d805a00ac16c466b887233822cfc66f0b3e19aa8d7c647235d4c06003814ca5ff0b7401882daa5fb0a2c143804d1dfd4bee006800701694be62b9837903a53d9e1bc8f66954f0de45534e65878a052473252f78aae113429b84caa4bb0e64703925ca5eb09e475452f3846e026c58a52f186ce0e522e8c5d10b9a0b7a977c49b25db0eec73252eb82f643aa974c5d30c754b9e0a181fd83fa0b7a8d3d1a70d9142ae88a83790ae642aa972c0431dfd4b8e2eb863aa5c30acc33b8673042d1a1e35f8686a5bf126c96ec5570776130a96dc17b02ea004a96cc371236d0bbe1b98573213e0bbc0e951798d7a45e296bc02b005a0b7a749c5571d254b561c691fea5a7001c06c504f8102413a058c023001a02c2900c157240145062ad835f22814b462518540a47b0d7c0a1923c83370bb40cd52cf869a0e6a966c72d25971c6c0ce4641a3320d7c0d6855b203e1edc32091d522dd44de3348119226d497e1c2925ea58f19e42ac92c6a0ef15cc1bc8e050fce41da882c38722094b2616c85db05b9436e1c290daa33b0acc8ce51a988e646a2963c1471c151b2e3f886caa58b08b40238218847b08f41a340eba0d603aa961c02502994b061b6839aa57f0c3c1ca52bd8096060a95dc6e324c94ae62be81e4a56f15a43c6879708d2148427252b587021b8c88552b38aae1112958c6dd1c214abe2be817f03c91c9639287f0a55b14e429584c4a55311cc954471f8e3e0e62955c49702ab15b40aa52a9818203ba953c2310536095a951c54d25453c7678e80071e0949c60119270a14315bc85047c38f961f0a952c54d069e4a8e09181baa5430d740fc9260a53f0dfc1d3529d8bfa1932913c67f02ae489a94dc08d03714a66298809901094a5e3228c20a3cf1284345867323cd48961bc8573244a4452933c37924cd4a561598300a37b01148de5293876236ba948c1e100963832947c35d028602a40e1528d8a5e078266cccbb182209a466c4f098c723c22945c04503054a260118074a50f002406a5285894e1502941c7310fe2427a940c56d06f241d40af9224859f0b3c1a3527f86ba07e40a182d8a4fb0acc3498302a4f7495493cc045031149de38680f0a4cf08c41428e410176190c9338aa6a4eb07ec57c527386fe0e8a8fdc57f23f549c600680b2a4df0f94307526d845a49ae0238600a4d3009416f52679c06445286dc17b21b5477e1c591dea4cb1a4c5a252638dd233c2930c0a904a9389e2818e26a4bf1a640bf8304a36315648d8525d8ae63b12928c2b3242e388435e9250a4b70d9c1878398a4b3155c7055257817e15c45be4e738afe0e347395255856a042c16c52538d3e1b6a928c2b31c420e0c35f8216a49f0c6c1ca524d82da0692925c67902820b7a924c5f90d41491e33f86430d95477e324864723bd491633b81f705bd490e05f8e2ea48347d454d523f9ee22a6a876c67f21d948f60fa82d89bdb02346f6523b869e2a6a91cc6430cfe46ca91bc52709ed429e2b790a6a46b082c18152339c0a48a2918c61d0d69469e8d387f2a45f05c41ed84faa45b1dac915ce05236d48a61b591b6a44f427c912ce0303a541de84f907703a5488e2938537089948863878299243f1db41cd4e79a22a39e4553521d960e2c2471050e18a4a438290dc5431c39486635f8235068d485e1ae81fb0cee0b6a90ac6ff01e13f060b48fc0a427186c11651db815e476a908c1fb0cee0b7a717ce2f0e5d483e0b190caa41b036c608520b89363d02904c37503a9481e0d882b51c3d47a606991e8a40b07e409e82dea283050c8a05203817a0dd48d2520181762a328ffce0d00f6471a8fec57f1c2947ee1a38e0d23f302048e351f78262050c00951f58e3e0e6a8dcc557237147ce703839aa3e3381c0ea4ff1882a471a739ce73009a3fc28f7ce051d853e062d38f809f1f) (ReplayFast.packedGroup 6 0xf46e88e9904060ffc131870680070f942368d7d045208ac11190631f2e133c3a280031b82379c6a58d8b194e0084174803d20821cd43288f61040637941319061188d000e1f98dc31a8a365c64b875f05d200f40ca871700063a623a2cd5707e6357a2cfc59f0d4e1d1468d45c7832a171a3a2c6a71a4e1a9c53b83ed1a19171e17483130ebe171c32887ce8b8f1d843af87d30ca2507a2d1c6bd0d7e16ca277c4ef1ea9167e7e883e519e2186c35286a7005208a411587f91f520f3420d84a90b3e2fe45ef8be517ee0b1c2e382450b4607a2383cc47032a302a2cfc2290d4e167c00c8cb88b3f186c1f28029079a1a9c3528cf10e0e34f425482c720821cec3ea859e8e0f08a43538cb88c6306ac8c187070e89168e39c873b0f961f5433685a30c6135f6a108dcb1b5a0fcc6e84d739b1635f41f48d72a84350846e083e71bb950861e883ed284135266a48d4aa84f029422454258ca23db2a11c04300e93bde2f88ef699e31a9c67854219b720fa46e54d979b2e370c6a28c971aae065417482c70625507e33685a11ef1319e1658c66a83b0124743541ba3ea37aaa0cc5532115505e2a98596a72f15949cb90e8a82b1b7c5375413854a0eaaa08c35b2701503e29b8529098550362ba90c4a81714bc2c948db91b621e423d887e91b7120423f8a4a918f234446d850b118d4f662b293d8a813155c2615407995a378c1638da2a603003c98054058372500e3ce85849a9335241f48d44a80305641b893a0a7ff154470553fd9ed63dc45b6532b85624caa85fc2b3217d4fee1c4857f1fe64fe60f0816323d11b561c586d4a7ef456c40953f58c2a103299dc54910314a6e1a981baa41f153c94d517f8cf245fa0e7c371039d4596097920ea14f0ddc8534f1f86be3c7a252c55121b10d061a99164857b0af4252432f868211bc317832f04b51d0602087409fcf012c7f350498042412280ac04b2029270e1b989c2a4eb06c499d45cd8b9a49d2867c565219e161a9f9c36d06d20d9c4e653f186aa06f24abc1731f09250e4a1907512ad293e9f88a5109fe293a9f8c5050a162982818c12d2061259e2b285670ac2259a9f7c5d9079d4fb605e938ca7d70dac5b64f2580a23c92904c0bd24114fa63d88588a7cf4e8c2c453e58c0616ca9f1ca3d09fe29029e1c5670e3a1c3c70287b103aa039c2c447ff805e0f2a316d3c30ffd08ee11d862ca7c319dc9f042e185c20f229f0c1fb0bbd4f7e2b28ec087c3169c1f053dd9f2e077a9edc35503754e5e9cb87f0a7b32d5c2c450cfa19e1eba9ebc3331c194f56199832905b54f4e75e8316a7a3004400580b4a79f10945e8410f821e05329e6c36d1d6d3c1696b8f049df30d5c77c53cb81020d1a48dc549123546c61af91b0a79313042234fe5893e3f928cec49f031921d60d7919c8fff21d43ff53c7a3ee0e729e2c34f03794f0e287850b100540c6251903097e309141218bf0878f3a2c1e386f10bb20b7a9e0c54514794efe70392ce93bb14344ee53bda77a234c2838a60a77b143427f88d8a77720e4426829310e10b8601a82e0904b1fdc286882496cb15945b25285856a0cfc15b9284a7730d7c8f291f705b907462b3870103a1028605080129fcb0ad47f253b7826a132a818c2b5206144ee2b3913b03a14ed61b5839aa76719ec16d53b18a92151c48f53af8a8e22029d6d1b3071a3e5c0f049238a92151449153ab99a6343c6608d1d183644a467b53a986521b6a9d3c5d5078d4e961a7834d11e94e8e39481d2a743159c89d81d29ffb1aec1598ffca73f00f43fd539d83460782170c35d005e00cc17052958096013494a495d8a8e25729cdc547146d4e668f28346998b099c1318cc4a72f1e9c2c44ab7814a2ada9cac56706d64e4e2c4872903a94e4603d802301694e3e54a81d4a71b0dd4599538b86d24b3c49853898a8e151452a513d8ace0dac89e48758a1a21d28e1c00d23854e1e2ac907ea60b19c498253618cd24d8289ad1350c714e160b78215060d3f369168fcca70704ec0e550ad8ab242b29c0c55903914a1e021928700e93f161058fc516914dfe0258184888b3cc40ff85d7088914fe06a853ea57b035495e526183e249829bec0a9026e070a193c38d24ca0a340c442fb85f60c9a3b7c3670edd4dee0118f04a5a7002496953798012001c06b40d58022003c06a43278222198a173c2e7064d198e33182bea6ef4abc1d542f585620dc417a53318ade030499853758ba619f29b5c55b026e4daa9b9c165263d1dd63ba9074a6e319e485f4f1182be3c428edc36123b542f62ac8361015242f25bec0bd16f94dbe1ac906ca6db15f47ae4271870609c2727c2b11c9d0b361a582cca6d702ac0e253698d16128427a5367a5f64a22773c5ff1dcd3fc62988ff0a6cb11f407953318c8a4cc29b1c5a70bae4b129b0c11905994d7e18682cca6bb00240088150a44f0e0c10583790ae6424c9138302a6b738ec3d1535986b64a7a8e5c31123963daa9a3c1f1268d48fe91f91b6a6af0c2c8e2521383e6484a3b7c30b0edd4d2e2ab844d2696112a9aac2550c46175c31c4e4f86a6393c989504fa09e0d1a9a9c011001e03629a8c6911eb94d3e34986daa69b45a456a534b8776124285bc359053a42da9a4c69f1eb94d1e0568254a68b199425182bea4bb0de492e534385760c0a933c29b0416)) (q (ReplayFast.packedGroup 6 0x287617284cf133d116e22d871294371afc35d82792539272693b87b4938b103c80648bb809240ca41ec6bf0d7a4f92411c6bb0c95195616b843c8bb73e9477b4515884a0ed2176c6bf0d76208a101c21b044a080c1f282ed0a2a176c84086548f8b00e48174655867e0ce418083430d7a14cc35d8539181613dc2f686a10bf20a1c38c8655167e2c9c5618b8705d2272232ac3f107de2cb45c68bdf0ca91c665ad83f116a9195602087cd157a3d8456745db8a2a0bb4101821b0452176c60583e50bda19545bf904b16aa2c9c5618b8b09aa1c6455484c10d61176e28a820307ca14cc29c84f91f9d16fe37486ac8a2b16fc10183e50a2a3e5c1768225043608a435f86bd0d62176c2d985e10bf620f41fb87c4907b0d0c19c8287067e0c0c5bb8b2516a62cec41e8b728f8b2cb45a38b5b173e2e6c5b582eb04ca16ec3e482048b7f0cfc19c821b04060f9428a8f97060608941a185bf0bf60a1c3e28b2d168e2d6c5cf883d17351f161a18225043614542df85fb04060f9401385dd09fa3e5c176822906620fe445d87f90ece096c3e248bb86860ce4143833f06062e545a18b2b16b22e4441ec2eb13911f1675081fe8a2b089410d820305da14542f685bf0a6614e43d0c69509e911862308aea8a2b145460585ed15d619561f883ef165a2d6c5cf8b8d00822f7c77d45158bda14542df45ed8bda0fac1f88b6a8bdb2dfc1fb8b668a2b0f940138343066214ac29c85a708c22dfc1fb83f90d2e2d9c5bd899f20961fe43b384c704b619e40ff446187e22bca1d9c7f9174d0bb61148af6840708a417683b304062e021d9c2ed0452329c328821b166208945a58ee50d76010480b8f6d1dee3d8413082e50bda133c7b28ba0840708a410d822505da2d2c61d8ca70ca22d74598820315961afc1a1853d068a14cc19c852b07660a1c5d085eb04ca081423082eb1dce2e92230cb6f172e14ac29c85db1746130c25589da87673ac44e242038d7e1aec01e8f7905d23d842f08203188e2e82176cca70ca2089410d86bf06721aec19f8ae10b3a1f0472d865506020bb42f48fcb08c21af429986bb0a722afc5438ac90086145456983b3158613dc02086a11ec217e456743b38d7e14f41a285330a5617fc77385bf0bae176c5608acd15a20ecc56284011e95145656485330a7219fc17587a109f2081456182651fee2b3a230c03d1ef23d641038f6116be2d8c1308c9685db086c19f83390caa0c041128ca715c23b941a186bd0a661aec55c82ed18162c9c01f8f5707ae2ce426786a10bf20a1c2308b35151e115459580fb03c2036a176c65504362ae4590833f06720c04653859d0f8a39ec0b085330a7214542ff8b39165a13e426a82ed117601cc50d4515907a1afc35e85bf0b662c942ed8b370a2a2ce417686570d0a135459645158d7a1aec28a86a0907b1afc35e86bb0bc217942df85b316722c942ed86a1166e14562678b2d0956065428a46558b3a1f0472d86550bc217a441e4655844a329c57086510d7a1aec32a8a9d04120b942f68a1d0bfe13cc3504a1d9dca19447b0820905ca081c13086bd0d76287435085f915f5287635f86bb099e0f5c50e45ed994e19447b08ee517562d8c5af89c516aa17b45ad4bab994e194477d8b04953b086c56c483d8436009c35f86bd0a5614e42df85b3164a176c0fb8b371fc6327455146558caa3ac441e4a1d992e2e1a41ec21b1079195610d8655107b2bac0208ad88cab086c32a883d15b1271611486bf0d7a17ec87785b2907b2b8c1758b048cab0cfc19c821b060608946538ae10ca21afc1a186bb143a0a1441e89c51f96099432a8a9c938b1afc35d8a8f04ce195459a483d840a2714547840100e22cac073883c943b086c6538651143a081456c4a1d8436089457086bf0d76098450e8b3904ca2eac32ac5fb0ca9287610d8ad9043608946538ae104ca098419f8339060601140b08a1d00e601c435f86bd0d7603648e184cf07b21a142d986550cae176c5d44a1d84360cfc19c83031439329e11487bf0b3a2bda64ec1a302163ffa64bc5f90ca916fe35f86bd0bba16ca1d9c5bf0956107c1d94c4784c2195261dcb3116ba1afc1a1853d0d7a0d1429983390a560cfc2ee83fd1dce16cc5d283030bf60bac1438ba104ca2712605c5e70bd22c9a5fccb830ff22dea5c6cb990ff22e32230c6511f962cd42308b2697ef17c40d58be58ca62a425efc5b70f911f5612281ea8fa700e4131873c8f9f17649ff477da386471a3b0c6df21d11d7e2dd917a8e8b0d6c0e1473d8bd23bc2365c57306ee3b0c32287310d951c5e09192cb25451c1e1b585671d8119b635d91de8b8f02fc23c93948b8b0e0499145a18af20dfc0f0459f82b23b1418692cc87730d7470f92190c9d000e353800304463322001c6a70b3e340435386a519e2167c001870707ca0fa42e38f971afa374c114822b0b8a12ac6a48d7300420b1c82087350e761cf432887d50efa19b41dc85a1083606ac61d85f581f612322e3c5f50452171a2fac6a70d4a33c42cf80030e0e0fa46e9941d1bc5171e35386a519e2167c001870707d212ac2fa8d49193a0b1c2e345f587ca17d47c8470787ca37046f38ddd045208ac6a58d8b0042410439a86510e0e3e5c6e885f1202e06ac1308c4701f6036c246849103b6505a383d0410e6a194465387cd05d2) (ReplayFast.packedGroup 6 0x391c39d87370ec61f04189905f05d60fe43518b9516ee1fe438a8d32895f2bcc56c917b15c62acc2de85330a720ba401e8f9f1fd61fec3a183f10e6e3b5c35184f915ce3f1c7e78aa888c3133c83742c985962c2410185330a561aec541846116222c342f484af05920ab455a86118f923e7a257c20316222c3458c84af156a06541748ed2895f080c58f8b19067e0cc416d86070a7a14cc29586bb0a720ab42638aa1095e27fc1f886b11f2e1d22230c2cb0c0e2c24299852b0d76118415682c90d623e5c30842ad804a068c156461185962c24230897b04060cfc19882db1402080c19f833105b60d0c299852b0d7614e42f683f907e200a45bd8b89055a1fe40d18b83098e18445548439095e29fc12e8f2e92f7181c299852b0d7614e45ad8b2d107617a43588f9716fe40b45b58029055a068c2638aad21ba3b5c5cc896f8e6e1f0438a44618596118402486071f6e1ac2230c2cb08c22bac5718af315b221dc559482390760fc4411483b96b60b1c5ce482397120b1c5aa42cb95ee08ac57b8b0904060cc419f82cb0d520b6a165cb0915ee208c02286a9066214ac29c82cb0b9e00a47d483cd098e068c03a8ab71e750b2e02286a9059614e429584c315ce2bf457984ab13fe0fa47428aea90472c2435482cb06720cc41d185330a561aec19f853903c21a9c18284f90dd2165455284c3104627f44f589f313ee27d43408501173d208e8318a070a721aa429584c304060d0c19886bb153a208c41d825712de29d414c810110a925be4bb897b130e25fc6df897c90771afc53d482384061afc1a18331090e208c41d85cb0876465241dc203068614f419883390a56095c226911725fa20ec14c896e954b3f446e187f914ea260a53cc30f24b90b2e16086a905920094198852b0a721a9c16580450346042c79d807502a22adc7d484c285971aa4111820314f20b2c56b4a798a7214cc27c833f06720c145ad8abf16422c4c5b142cb858e2bf2164c20305962c4458f82c915410b2e55782c705962a9253ac20314ea2c3c53c824916990ab60228075020a0ab455c4b8d84062c641228b8d0bd92c762f28e469507080c2de85b9163d184629585390c2129d61018a8314ea2c72541c24504862a0a6e1c20306860cc412a843f1b8545ee1018ad694eb091c53a512193be19145354f4f82024a22780c025008a068c03a439f88f20e7a71cc36b069e15240de870f2786487a6bec3111af906e609181b8805b0e0c11882b31c42481c0d9832f005a004c94a8f009baf0cec19682d88143025c0504dbd813e38e25fac5d72315211e423806497db002c7a74be988ea292a211cbf508462fb420f8be88847108c2128dae97eb375c5fa84211b79380e8538e031d85117e22f900ea2130a64967508388f23b0222dc23121050c8e2b586b7092e15142c187af0fce1e5c36386c509c20c8c22d50ef8b161ebc3f390a69ff33fe43d850e984620a7c14550e586960c441cc50838712420a850c6992255416e2be8b30a06715dc3694acd869e2b32662c0bb198940be2b18584a01b0a7412a4fff86f640f2662ccc519b13fa605182549fc7056459a4ba58aca2e927d2c7110b093de61aa92a29ecb0a846cb4f5986f22db213bc277248e42c27abc35b2161360e12482431b053bc61bb8645018242826e1c3431b853b9e27f85829d6b033c8924e998dbe4f32709d1c527d5381e1ab90109bcf0dcc75b4bdf97be0d025d0c50d17412a5e1228a969663033c5984de58842107c5eb4de39bea123a6e9c639254d37461b4839a9b9733d49e78d129b87080c12b4dc19c5e07526d6cd031a1e134c63b4d9786b60e8a6c5c0cf1fe534f62a48d3c9afb4fac70391749af715241a78706972f2e5c05c4d7387021b8c87d49c5892e27126afc50719fa4faa6abcebd0731352e23885889a9314342c2879d254535161c6828c8fbf15243ef4d41824a167a69ec5850f3a0d0267ec7290b0933ee1ba93fc99e33b0c20780c308e2384a5bec37516f9329e1c2816b20791c9e33c9184896b4c4c39384b4993b08bc0619108992f3dc49894c57895a315a62dc55b014a072a628c35721c5311e1c691529877156c8904b8f85660e1c5c74c0b871a471a567c70f159d2f86159837b06012f7e3ce858a97570e1c93e4ba78dd21aba5d2c47f0b112e8e33f87618aca1d825d0c12328092e6e75a8582972f1a9c8d94b9189121f925c5c67d0d692e0605f8c0496e715d427b4b6f86fe416a5b3cd7b1a8209245f04b5f8726333a5aec57916b315542cb4b51848a2a425a5c6a301712d0e1c49152967714941ce4b378dd2349a59ac56706e24f9a598c3891c19194e32990409657048c62b4afb85660d748724ae198aa065c6724ad387120782568c2a903de0962567c7b1159d0ea61ab83a8959f158c2c34acd86da0e62565c42319f51d463a88ff29593188c313828a9067108441945c184b2268a28ac5c10a292b0e5618d1d1a1e0fbc6824ac5958a31d426a8d0a958b134c2688c80895b12b462884ab18b512b625784ad19f91f562e187d495872b0c68883f11a052b0e1fc83ed1a0d1f0e60d84571a1d1936311864d0c7118263e1860895830f6427a4abd87fa3f3a55cc5950dd12a7659f8b5109a22d1a392c725214d2a3e1768b72950f3fa47af48238d7e17cc41145158036145237ac1950de9)))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c20d8cff0e6e3ea47558d2c8bb7176c62e86f91a49176e2f8804105961d0c3c18209143a3bda26ecf930852011403a8d250346465467744299a1632042e4820115fe2c0c67783070f9a0ba43a185db10ba396c39b84d909ba29cc8218b51207211cc21451958df231728c6c29103ce080453b822c8f93089410d825319ba331c7a987c91845462e7ce8c80a30b16ec112821f19de32dc663939f0df241746408c5d05961f0269fccef19ba34fc1d583931461460e30d931480071abc00186b4a2f7120c959483b83be0774292883aa237002c00381889bfb37f41a05113869e3afa84dc57b21353d961a7876b0eda3814387858d032606ea6c1cd8317c53b9e23c8ee68e3313fc38c424d840609326bec37d1ec92fa61a58d7c8a9b11c45f441b98a9a06e27bbc357253d16de2db8f76a1870c34995509b82e64d2238ac5e30e293b2e2b38eca8d3b15f434e47fb86f63a722f2c6e10ff510ce21985e4a07f18d481f508d88023eca82fd01f2135085e1c18216a0af0e0c97042e1a74e0b82820c35f278d0cf619e92848edf0d2c3b750258b964d8a811c57f275917362e585cc9cbf0dec72f46d78af61a6c36b50098576199a7f5c13b23b53d361b59108956b0e04371828c8f233d3455a8ff28ddb47fc897451986d2146428e84690dda1e4418d919e9c9f0a547274d579aae161a7f4d1ef0f5d3f361c583469dbb0d847f44267954e099c88a4cd98c8a34e20f5c0191dba07aa662ccc519b230841328c0e9f770dac9ab91909f6f1c3c3d8839e9f2f0d9c2b18ec081cb0d3c1b585671af60e6c07291f09e5f0d3ca0d4ef3852e393a773c29501821f7a76cc549069e420a746c36d1d193b4e1a98a9a9d1b1b7c9ef4ded9bda48ea727cbf5017a38ba723c34f0a9e06ea6fec70f0f621b126e7c5051709370e370828c84a3125c1284bd78af2439a5e6cf390aa242325e5c70f06812dd65ba8bd716e32dc45e58245179936fe2b38ec49a9b0a4c1ca471f869e1c7c952426984d2099c6a64cd78aca1b220dbc08b036d1d26286874898171dcc3d3839e97f3191406181d697eb159c9044ba98dce430a5cfc55121e12e763708d44973318743584b958aa2164a4fac56d02b627d25c9c4830b252b165628d051a4a137c63c4b8d82e61332214c54b081e10a25c4c35326692e1e1fe84f4970715ec9a84b7f89063c1a5bdc3df09f52dde1b58fcc96eb2dc4659824319ad2dc6124824719510c06194830085eb0c2c17a4b6b8616393a5b1c0990152004a5b0d1e91fe52d6e23a887896ab082c74e4b5388f220125a6c58120ae23325a3c28b23160a1254aca9503a52cfe3938e8b24952ce61b5829723e64822596c3891c512c9e2b4847707a611aa592d1ef0e392c868db847924852c7e240858a9633151c23f8706962f056c28393a096271e9c7734b1182160e72587c6e919bd2c362bf8c0a95fb1a3c32486d495ef0e245004af388e61c340764aeb85260e5a25ac6e109692b9e2a28ae3a6321ca41cf4ad986fa0a846fe4ad78a0e161a55fce1113192ae606d9296956b031c7074aa586b615548388aa507392abe706929121ad2ab62b08748955313fc2b087b10e911bce1bf911a8d3b128c0bb84f88d371a7434d85b28d8b141c5c244518d6e114422a86f30fd61b12552c5a112de45ca551c34f011648849f84aa1862227d2547c6df21c925fe36f897e950b08c41428e3317ea0952541c4c7231a130a53fc61d1d4129ee33c923094eb191475b4a1b9c0a1632369c57b0da528062bc8e291c1e07824fac36b13e74b340e949eba50e30224bfc36d16c912d62aa911284a3153409384b4849b0934128834682c3410432b873502c21a124bec57701b925ee034805d002514fe29f81db097a105406c4093848e024a4b7c07b0056383a41ece0d10770ca40e448238b5a0acc2d785a7042d1fee34990088f9300e47b047a1809e0f723b1ced9097a19f23a4c5450b0d1c6624b856109c518962ba8fc28c1f15d424d87a08bdb159c9d185848bcb189403f8418885f0f7c1ee85ad09e213ac21783cb274e002420c84bc895f15ec34886d287670ecc62284571b9d0ece22a8459186d0c560248fba85db00a41e442ad855a294a165c10b0346009454242ad855a0b2c25782cb055a0bb433482030b720c5458c883b1ce20eca230c5e312dd0ece5bf85e720462dfc1f78203163207a45c68460862b0bb43348203067e0cc416d85b907e20fe47388b1710462dec3fc8b83062a2e1c2f187150f821cdc0f48245043e2cfa18ac203162e286c59f8dc3048a260a176c2ed16b61c645b083f7107a17645a942ed862a0fc41fc83f705da17941d9860f107a2fe42f6460f8bb2174c5b843b397260ecc5ba42ed87ee0fc4307883d151e17641768ba88c1f1afc35e85ed17122e1c2ec8ef28bcb0c541f882030bc639c42f68b89162e3f1c55487151d1a3b5a18acb9d062a12be73885ec88c3087c5a3431584062c642de86bf0d7a17647e385b3155a1784812431386164c42156c2cb0c0e080c156822c8593420427b42ad85962c24299852b0d760b248bd85bd095e0ab457986a306262ce45908aa30bca3b5c0cb8e470e761cdc18a8b251cf61f041c880290bb2183c37483cd07e216042548b2708c2144a189cae30a561aec29984af055a45ec5798a9f0bd216f476b8197058a) (ReplayFast.packedGroup 6 0x86c65b403587fe34b401a8d0b0bce041c663801719fe349410d8cb719de1be43af8c5d0f821efc1658ee5231500d601a8107820e32dc00b8cff07fe34b41128cdd0252113c6114129825234cc1ff8d2d002e33fc2dd8107196e089466e81d91a1607a468c85e901f6123420d843b17b2006c72541e987fe34b42f4801719fe16ec81d87bf0fd217045ec41d9820e32dc1128cdd03d2076461141e9802e33fc1ff8d2d0b7644a401c8d190fb610a20ecc049020e32dc0948d33044a337401383ff1a5a17a400b8cff0b76418469b87db1f32000401e87c10f7e392c6408e5b0ca2106c3e48bd90fd2346469280fb003e137403a4129820e32dc1ff8d2d0bd2005c67f85bb0c1a1f043df8e5b0ca214545ec822519ba33bc7e58f9f184632044b78c5d0eee3492049c01719fe0ffc0498d2c820f0ffc69680e719ba005c67f8093a30a349203cc01719fe0ed400f841f08423174699865517b1007602581d92579005e00b8d2d0a5a005c696822b045233740738cb6802f024c65b8079080e346469283e5003a342c2f3801702521efc7728f9d08ae320461181e9198e087c4b78cdd020e2f62094c093196e16f403c83e5003a3cdc685409380f2005c0498d3b09822a048af82d71bea01cc0a7409380f20f9400e8d0b0bce34940498c811f3a1e1c3e38fac8127024c10d8cc6812701e400b810b0346024c69d85b9008a0f9400e87411a15024e2608e80803b29dc1fe801c80f3181c00ec0171f8e1ac200bcd25002e32dc03c8d0b07fe34b42f3801d18ba04a467740799a4a005c65b8c5d07fe34b400e8cef0252178418a40359ce2331a00ec3ff1a5a31741f883f91a1634643fc908d1a6634dc67784611dad005e00b822519b9005e1ff8d2d003a32dc01a8d0b002e133c69283f10436331c7b18ef6802f00d4685801d196e005c61183ff1a5a34941f88079043633bc66388770b3a320404987be83b303640ec93ca812701c410d80731fce331a03cc0351a160ffc6968d2507e2179c00e8cb7002e308c62e8b01160a412c74584a90aae01e42638cef032e1bd4640821b198e01043e88d3701263cc435981eb1192010c036853f02d6036a0f5c4a907e209847599317202e1ba43a385810a2d024e750904a80f3007465b904b07fe12dc3584035803a32dc2ee801718460ffc6968c5d16022c1453e83fd09fa34dc01a8d191a4a0fe47e78d250952133c67781971cfa3a9a01ac5dd09fa0ff47458043006a03ec21580751f9e0694278849b097a3e52026c2831615007600b8c2307fe317400e80e7198e34b403c87370f8201340f58d0a809b01348154079a0a63aac3ea8bd9047e34cc2208f52802f005c1fe84070c61005e00b8cb701ce331c62e801d00f234cc3ea87370f820ffc696809303d716f42f3860a80f3005c65b83ff1a5a16f42ea843f17b2038c03c824303d6106c217c0290795024e7388d0a802f02ec1ff8d2d18ba1774049801717b2086c66382631f9619443df842f1a16115c68c84070ecd024e10d85dd01760ffc6968cc704c63f2c3a186510e0a1efc2178d0b08ae346420387f91d161d9c699841b17b2038c03c8092885f0ffc6968cc70bd217741488b01160a0c5402483fd0bf634dc14487790c161c542dc8d33085e34ea3bcccef198e3174640830703220ba40d288ac8c63342c22b8d1887ff0ffc1148cb687ff0ffc296c223198d0ffe073822b19b907a62f485bd00860ffc68583ef1a4a07a467788770252320462e810b0e8107a66928d0b07de33bc2f48877025207a226ec1a318b90ffe01480e719ba03e402185e90b7a0ff403a8cef1a4a0fe4094939f03d331740d18c8081cf07a468580e7231a33fa073c0e71846137468c80fb07fd13760738c2303d2342c26e8d3720c20f9420188331a5a409c5ec44dd81ce308c0f48d0b0bd614b44198bd9004603d480d8d2d08061372296c1e91a1601241f283f51d0a34b21ffc0e7184600840f48d0b07fe42346968d370a5a3aac39b87c11f32176e1fb8d248a5b08fc12282431a662f6421d939081cf07a468580490072176c0738d19211a34dc7438d2d0a5a34922edc02103d2342c02485db1a3244a47c38d2c8bb7176c5ec803904c602ec1d781e91a1601241488201080242347a781011a6e0a247b088410e861cdc3ea8a911a6608fc21d8843016e0ec442290ad1f9d176e01c85c903d2342c121906901c601e439a81eb0ca210847b08d190853423469b41e983d210a467f83e91a4910a60f484290f06176a214c1e90852176e68c83ed1a4910a63bc8fa9083607a41f285f100820a440f387f91fa234cc5ec8b711e4600643188735184619447b082071a6e098406d80dd09221b845a241e98ef20a440f381e91a32102c2148cff0ff23f44699825916e2268a214c77903d23464205878307a210a42ed8cee8ef334b43e685f1020e1de23e6c7cd1a591de669687790f9b0fc4692477997b216f47f685c18ca240647e58c2283d317c422b8c2303d234b42de903b020e1efc80c8bd883d3115c61185c117b2008c80c80f50e6a1de48248cff081210fc69985c30faa0914677801d03d231741638fc71a75170622a8d370be2010414881e7010e20cc1218cff08121f3439a8651040e098480085c08f9b0a448238d3b0d5234fa3c1c5f1020203ec5ec8c23048600640d5863117ee)) (q (ReplayFast.packedGroup 6 0x13e27c3d0c521023d72380c5670e022fd27c1ce4d0919297e007800702a1235e46b850d14bd382e23e8e0a9a3334641424f758a92171a28ac34f0a293bc624780bf011a2f447788c188cc304940ce41138cc2044a7b8c36b24593dbe0f782b310ea375c86d927f046647527b1c38321f93d7e1c4823106c23a9c01a8a7323d23f0494c8e0c806b058c09580349e6f1ba40ec4f3186a606f2786c6df09e13be62a9858f09061f6a778d2711dfd3bbe040904f0a813b9637390d89dbf04fc0d24ed794e614bc0958fd69d5705ac349912a877b0ef42244ea786c24df2304c39f0e524b622dbc6090b6d3a967b891589d33193c8d94a619ef22982746c6bd1d491f462aa87d09d03429c5354e7d84664b6a736c30f144d392e7da81849c730d5c8834dcb832e31120f4c1e91b9538be83580ec9c1738bc55345ff881a17fc7dc4de5a0aa1bc43f14d83a3d24bca137c3690f5e1eec3a78755249e09ba25bc299096d1e3e998878f214d026e72b87b71e16026c96d8a729a7f1c3c69dca0706822492278c47909e134de18791c88577386c51440e59c72039407180e9272909367198255150a0aec1264d338dc64d62696c38927f22cb2692c64508e242a268cc11100a301440c44d0b88e233fe3228e9885df0de435b81a91c0a1f9c177876499df0acc9134cdd8a8e352a663c29d1df132de373906c97e317fc5f84c8b8f5e352a640c1571705317634c8ffe984719e496f4bf78cf231425f8c3e31d62013c5464b938d2a1a2c2d94b7782da2e0a382c3690e092d461bf857d16a22dba4b7c06726e6016c009416f82de02aa318c31116ed07060e08145172625bc86b804f0c612f662be916303c92c8e33c91d88daf19fc2e246d38a5e127c09f91e91c191a6e34d86d70da60e2c59140ab813602ac0094bcf838e0ca48a9485d90ba13d2017c02f1e19210661d80a50ab64dac09588408ec740c488780571b7901fe2be9199093615640d68bcf1c160e7426281c50cea0ca419883c10ec6078403f9162979f15f424d8133028a2e4c8b3916300260f6c3184b938afa126c2ac81ad03be383441e916306723e6a5b8c379228d2d464b781e0967747fc72b4b0b8c860a5c28c4b0582da2c0e09c81a49603128c0bb81311fb12bfe2b18464884f11cc2134af986c2070a41dcacb10752bde2388584908307241948acb03ba20f40b488411f812b2e0658fbe94fb071c9b58a7c952f48ac3d74a8185320dac91692ce94fb44bc195809b22ca3f04009832900860772539c38923d2077250ec29904a516764ff83850ab2077470681750a6236f42ce891693ff032c8a844fd89fa3fca48bce691f052106298859c89fb032c42043e180920f8427e49018dbe0e62464c157248d2316155907a916b445422c8aa6912b1b9c5ac4877882616ca42ecff320c2408a420c0c71cd230ea419c5751eb91fa67338013078a13123edc2ad0a811e6e3cd84e68fa717fc7a547d186c237cc04c839d01522bda3e6c48d1e0d1f267a184f70d2a3d2a3c1c6e101711de6187871e8eef05743b747698566497a3a0c2b3218d1cf62aa85948e0b0a5c92046f98aa62e4a37ac5531cd919561a7923e8c7f11b42cc46318afa4312311c3571de9183606080bf126d1466060836908f2158c28c8ec1073e0c6c87c87ae8c0f158c3b587730f1a1e9c234851d0b09178e8f481e484cf38143f382668bb710ac7968e9a89e313c428e8ef08b9b13742e0c79d1da516e61c191268b3b36f4777808483d72fc46c141e983d207aa0a6c02b2672053229fc29b169114b630b81ef1bf6173457c82350ce616ca21bc437274d145e1bd82a1212644ac105833b0cfe4cdc1434515a3ea06f2278c37708f229d226ec547174912de1a68e8c88c308dc042444f8026052c0a880992701110e1b081c888831b84819443f887e110444a8127118911060908125122d10fe48088b5024627fa214c03d1edd10863228c9c883f064c0cb8c8a87ff0d2c74643b58d2246ca18ac34b14f10bf62aa8f4485f34f549ce82de85970d7c55b425386963eea0f5cde5179d07a66e58de51595076623c8d1a82530d747fe40e7a60a039a083ca5d153624b2073c5591cd2382a049c0d301a2004c96d931e80f3009c116401f85fa0be41a3401787fe34b400b8cff0bb6007a01acb3b03c1007e1ff8d2d002e33fc00f8cc71a4a417401a80791a32100468583ff1a5a007c66385e90126337400b8cff0f7e07642e0801b17b101e603c8d330126337400f8cc701ce32dc01383ff1a5a17a400b8cff0fd207a48948bd91a16308c07a807b087a094c0248f531e56110c820407987fe34b400f8cc70bd2024c66e8035002e33fc2dd860d0fa61f043df8c231cb6010c28a8bd9203203d403d8d0b0802346476f80011eea1cf200fc09319ba00d41ff8d2d002e33fc00f85e71a16100468c80791a66107c54b810680f30ffc696801f1a4a178c69b801719fe188c2ce87c11cb61cdc10d8cb70042410c5488f5f083608fc69d85d30c7d007e00b8cff07fe34b409485bb0c1a076468c87e917b2392c3e08e5b0e6e106c01a8d25150e007c69d8c5d00f232dc0398a91047e008c3b4807127a1076600b8cff07fe34b42dd87c11cb60edc25487bf1dca00d42008d251a162a1c00f8f9d1a76317464081a30596042c7408cb68253005c67f8021020f) (ReplayFast.packedGroup 6 0x27f47698914918f11fc380485d89361ba440bc69110b9200e2c08e948d0706c496842098d221ba201ecc77099e005c27d8e61197e00f42f782f10d061f743a582088feb1a4479b46d1a092027400944438fea205c401812110a50ffe2408a5280ff143c463402f86c201fc1ff802f0ab242f409d81cb01323f5c5c143158d7608c47e6421186c2004c5b18137039500be1ff807f005e05cc5c68211088500be1ff85811f76378c1ff807f0d22311c2bd86bb06c206b4017922f0886059c5b18df51d4e3bf47eb8f9f01b60e2c757864715f209f431c8e32805f37d41ff802f1d4e0f2418a43ff80fe322c1ff4459818644f2201c47111010ffe1ff802f00fe15ec3488ebb1d350ffe03f840308b20ffc085802502a111662c088730a4e100c1b081c31bea123c017807f0d2215ec0d684f500a62d8c77f81111d360f6487c8c1b1a4e343c36884591a411b4635d86d124323b6a57cc5a71f39100e03f869102fa15ec1b081ad15f2408c2018b56a04700bc74dc62d1d352be630c8af89f3b16ac2d482bf1db53a6e2c08df51d2b124c74a4ddd8926236c6ee4e9591b6343a017c07f06c200bc2ac90bd1706322c09d8fd70132072a645cb830d2215ec24d84f500a6156496390bd06c221cc099844e90e70d841ce42d18ace4e4a0ecc48f03b100be1b0802f05a205c443942d185a201fa439c16716c6068c0e144438d2215ec81a84f90946434a017c07f0d2215ec1b08873005e0b4478081c3073a02a429384f500a601d2168c6910af640d427c84fb0886128c0248b62805f37d403f86910af60d8474a82d103860e74054852709ea3a6c0178c8a9f33183460c4e9b8d2215ec27a801708f2408458ecd0f19ea315458e8d1085a315ec3488ebb02160b4474d83ff87fe011473742d18af61a4475d810b0d760d840d68f9300a6060c1c382d09f2718742064e959bea3a5275dc4f91f3a408a439c07f0d2215ec8d98ebb1e6e18640be8fb110e53cde43484fa9d7701fc1b08f690c323aec0e14ebd9f1a41743274ebb80fe1a442bd8f6916ae05f41b081ad0805322e1fd86b088071a4434e838d0d760b4620180251dfa05441a382d10d612d5e30c8873a1ae13d2434d1b320c22a3234fc297115d18a6314848b8106106223dc47f14b10ffe1c3869f06c206b49478ffd207a08cc0c0817900250b8623f8a3484cf342c42441c19c06211203fcf3711260b8403f8f371bea160443481c104ce42f4856888110f6201c23d848a84cf15949d78887110220a442b887b069611ec75d83ff0f5e21cc148826710ca09c44254b3592ae21f67388b8c90e70db43d787bb1ece1d5448041c1838221a41b6856505c201fc79b8df5275e221c440887b1d76142c3dd897f0eaa19fc7cc90da90d33cdc437448b8a1e122c6874315910e220443d83b10a160c5241fc87d0a1621ca170c07f1bea4b1c1708f370b023eec245862d110e220443d83b1062b11ec6d7407f9e6e224c03f8f371bea4ebc18a883f10de0db443488811052215c1a58b3507320c2c43281732256380c4254b358aca2cd2434c67f0d321d843f9875510ae0c4c432483f8aca01fc79b8df5275e20fc434922f2056149c2928881105245b464548698aca4ebc33f87610fe21e9c6a58880907f01fc79b8df5275e06b4410886924a220fa434cf371bea2d5c33f922f205640d40ab8868862b3e4c03fcf37112643f496390bd0ab23cdc6fa93af06c201fc785839d089e0f6c89384fb02ae060443488071052215c18a8864966b3af46a54869904221a442d84711669449e963867f0d32449a03fc07f21f9449e9d78b5706da1d843f9875521b52d5e2b2886910b60dcc5ab8d4aa1fb3cdc87c8b36911320242868888a1f3201c28688869f3b13ec81a83db1f3a110a86dc80721ca215a59bc581166d434e5b18442a15b434c856502b86c204e4818902aa06b149c81a50d3a1a6482a86bc5270885431e19d9176902b18dc40a5049a092004a854c545110d41ae1b68a8ea0a308c414d8254957712442238abb08953e9e4e4858a9e2b0f3c82885d51e290b861b08fa705c1411e35182dc859f080c16749c386da0ddc4e146198132411a30ac6150c3216ca2f1c3890bc541a625084f88e23162c38880f2a0bb0afc90c5053a2d240fa827c49b260a2e4c1e19408a0933bf458a50478152458a821c529010940ee118829b2075390673890611c81199e2508666a0770d84930502784620a6c715805b2542409a819c173206d0c4e1a583129faf05c47eb502b96c6072a813c0990025296e2a38a5aa0470d8429384a308860e7405481509e1f01247874a978ace2a5c2c4501b8ac63afa79bcdf50b02123c79b5019866a4a4477e4fff8afa0e2470681e102ee47a24acc5450a8e2562597c49b0aae2cba7f6c5b31fcf037481f4fd9809213ea75dc47b1d753f5e0b38012910711c44414fcb86ea030c6924fbba51e3eea7dfcefd068d3e6e2859292907f20fc1ba80c31f353eee09c9031221e0264009817103493ed61bb8d249f5b45c42be837f03c205dc5b7837f25220d8406c91ff0012113c3a241c186c2156422181c107393e7e04c80850a52110a7cec09920813e6e41f88711a4a21a27cccea722aa05b427d869d1e86013c293801300f6110a7c9cea722aa05b42be924d008604ac039801300f6110c29384f72102))) (q (q (ReplayFast.packedGroup 6 0x7e424885cf0b96149c8c742098cee07ec00b823106ba07e431b825d1bf602b413e86d101ca3e3c90841f98ac607ec99d823f0b02123c20183c70b12345c65687b10f761c3c3aa81f90baa172c67a8d1109563a3a0fcc23106ba09746fd8087052209e49e28317197e0bac40941c18b022d6c99e401d803a00f42c081f903821ba458383bf0dd208241c7933304462e32104c1ef23ce0d7429686950412205411a921904ba0274056805b23c914b63598617102a08ac29643bf877e3f9c10441c183f2007401e807f0b021ba469385f701b63094832850d0a1e2d046118889038220922fbcd27102e43e20fcc01d007a1a440fc9031188e036c75d81711fb107e601e86910af61aec00e835d03f2126c40b8679170603947ca87b9026a22b20fcc691007a01fc0fc83e5002e0b0411f81ef0c3a43e46578d1d0b7a47048c441f980fe16043168b5b13f9007601e801d00fe17dc59f81f88bef01cc00e41f98b02124c46d880303f220fa1e3c581091e100c687401d80fe0f041e3801d005e01fc99d85810dd22e0c0ab84030ac616243d78e050b1a209a1e3c01d005e01fc99d858101b6123c20185631a1e30642c4882520ca1ebc2868e051d86211200ec01d04cf01fc1e0401d84ce1a4433f802f00fe4cec01e8581003a123c20193971112343a133c07f04ce0f062c0848f0806346a133c03d0b02099c00ec01d0dd1099e1e0802f00fe4cec01e835d0b02123c2018aef1a1e0f1c43f826711110f1e2be81af1fe63da48d992d30c52157478a854109d63e4a1e0c57d007a01fc1e08d270c5a126c072867909ea3a1435543c18afa160442e862d100508261048b930cee186c35a43bf9e8612840b684fb0dd21abc35986770bee3fb20fcc885078e3e6c43c40e5893613d40298f5c80ff00bc1e081f9103e22749d8807f077e0d3c072895b15361c3c4b587b117490efe9d8880a80ff160401e881f23ce19e424d857b17061a447d584f508f2123c8d7805300fe2bb40fd83bf24a2492c73784c8903f00f433c849b06ba160459792df1f2a1ee440f82ad026a0824374857b170613d402988ad9dfa004c73781b3003e2eaa44ec581078211ee23d80db091e3e6240bc57d035e19e424d92df1f2a155ca0487b9055a12fc8298e94878300f40fc8581113a0f04374881f03b10f061c4857d09361aec7f9920723d2205c1e09028913b00f40fc8769005e160400e93f30dd2207c494834f117e00bc01e81f90b020074374881f27620e7a40fc03d0cf2160496f8479267900763b4857d035e19e424d835d0d762ddc5c186911fe60e348d984f50bf600748ff8f73218e47b20fcc1f9113a152407289688d3f40c44bd43ff86da0d9c4a641f9913a11e42a4839f0f6a1c343d8870f278a021c1ff8389046215f401e835d1ffe38340fc80bb103e09521ffc89d0a920e7c3dd8755069e00f43b483ff27e60e6c28cc29713c90ffe2a4839f0f761d543d8870f0f5e1e342b18479069e1a441ff91b30c862344952869f073614641b388ac91a323441cd851906ce271a45fc7b10f761c3c3aa923b07360a5c4eb489d805e24a240fc29101e120462b1840f08e2119201ec03d111d1fde0619394807b00f401787f71022227440f89130a920e7c3d787b11c0a1c3c769929b06820464977894f117e2b8c96c8a392136284240fc03d113a126c40887f7005e11e42b1881f0a920e7c3d787b10fce1e343878ed325360d0408c92ef117e3d0c33f916b07fe284487a8914913b1fdc408881f0a920e7c3d8870f11374c4c51e481f805e1fdc48848118fee27e2407c2971ba11fde01e802f14161fdc494854901ca0e7c3d887bb0e1e1d5491d8deb26260d041898119101e4bbc44d8ae51289203e44e8ae5128d202e2e388e48fef00f401787f70a8615f40d789232762126c96f905319162b0498247f794160e7c3dd87550626456c51543ff9fe602ec0b68691236613ec32183d108d500f601e886f007a2d6c017803d07fe4cec2b385890f5e38142c681570f761d543d8870f272a0dac3fb834b062643943838291101637ac08c81a5100d202e05d881301861a647e2880e8fef055c408834f1bd645d408c8191034a1ff21ffc02f007a21541ff933b0ac616243d887bb0e1e1d546f583410626046440587f715ca207a405c3130e1e4c4c405849b10fb45ac432480b888621840b6887d1f090ffe99d88111016158c2c487bb0eaa0c4c9fb403d88f200f42c083ff00fd112e2a4891280ff126c2488d1b0dd215ec3488b8309ea014c7d88fab1d3500f623c8b1d0b0200bc1ff84911a361ba4348857b0d8201fc01e8eaf0c9210fc76d85270a6e12842518171102a112c77f80ad0da100f606d803d02ce05c475dc0670da101fe2c0849100fe343a58ec581005e0ffc2488d1b0dd21a4400b857b10063aec1c58eaf00fe10fc25091af163a3b6e7d984fa963b2c74555828324252c76118829b1d9e2c74142443f89f213d40b88fb080ff1604248814f18aa01fc21f4ebb8b02124474dc0db1f312c760d1905504462c7201ec581092200f443e84fa9d2b10548b18de3a6da322e34a904e96af412c12c49fd8922343a3e4c16d0afa1f221ffc4790b0212442be83ff10ba346a468c29713b50ffe23c8581092200bc1ff86e91a350ffe62383ff029e315421f8d0f0a16143c46849159472) (ReplayFast.packedGroup 6 0xda42a385631a963b043d787bb05261e343aa875b07320c3c4c6408986d24e942a385631d820a4c453403b803a03842a381cd0ac6103c6a587af0f621eec3c6870f0eaa1d6c1da864308c6204c01d889d115e23f46f593c5023e046c04480c50dde1c2244ec8dd104a24a2444c30f13d920961b4834f07320c3c515480986d2151c2b18d0b1a961ed43dd870d0eaa2024872883f1072261c14b8769104920fe1b488889013202441f88aa91130a4c967487f8e921e74952485d869e4c42423c6dd1a8920fe0478295255120ee1bb8a748eb715f492991250c8620fa1cbc09117410bce8ad857d012a22f445c88e106160d2c1588d25214e02ec3f687f303be1d6c3aa815705e60e5a104c34d15d5050e2b188130dfa1ed41048582812b15f45808143013e0254565881fa2c6077a0a1c57d1602050c41d91631596207a422cb9b214d20fe05d881282870d7c0a181c2905f274414a8998904b22ac6f48990903f383419a90431079105e8f386770b6508ee20b823a903b445c14c8972804f08b40138074902f2134061882a808f011c44743cf80520f3a331c6631f7d204e2b190c090170b1c63347a984624d1c11887a9041a46bc93a86d0900720548d147c58a922e823c4c5270a4a13da3a2cf0b16c518b60f78dd71c55172e24d86050b9601d230cc2330109181601480250989172e02280492189113e7a89271089d011e00e80470c5a0eaa27cc8970a1a248223dc0bf018224ea227d33903050956206821980524fba10ac1f10459011e0238eb30039011e0238073003a0a9c0238359042a42c400e806b00be0d6415385cb0c3a180411681ef03e6211c06d93530afa0dfc77e844f08f613e210ac0470c3a0074153821506b242c402f806b04aa49ac10d82190c021ac42d785a70b5a3c24368925502164bbc33e4255803a2ad406e80470b020854035805f06b20a9c858861d07ca1b74116820303de07cc423874508f209543c4848f207e2e4c27d86b10c0a055c98289230c320f1a3c4ccbf183234546688faf1a2109561fe840104aa4eaa3a2c3590afa0dfc0f28177089e3bf482c86b08ccf169c803453b8a7611ea2e5c3a321620dfc95e44b1a44613d2255cc571a4612c467b43db9ece339a023c01d1d6600740238745054e0d649399286808f172c023806700b61b440b383db0d4e185c5bd43db808e019c2e5805b0da2059c008801d22e20a9c1ac8581216206943008e67045a412c2488479095609566888cf5197e33443e28c18808f172c00e82a706b2011c35486a70c2e08a412a80ad07b5095612c8255102a0cec33340478b9600741538ab50b021e2405680750092011c02284fb045a1a5434581f31fd91e2615384911d9d1d168b880da8c9b06c474145cb803a0a9c10a83590c9a186c11485cb26f61a7e83e82588b97193430b86a7003a236c2c0821527620a9c36e8ab50d3e45c402d83df0b9613ec49b81570c311a7e24987448c9b007446d8581092608549d882a70dba2ad41ac878922e21a7c05d8f1d01aa20bc7688e2b04aa096c296821b0c9a18e45c685b1057e48641b282d119a232fc68a8265126d1a7e00e82a70b02236c2498359074633444018d112162306419a880b0d3e095a405ce8b043633d43e28cbe8c03398430084fa8f13124c1538e37250e1d16767927125111a7e9629025200d196e2a388ce8c6b159c67e8bf48bc7196c5c542159bea178c36e801d042a4d64663858108f2123c06d86348d3731946b38191191d18d65b78f988bc737d423c8215258e4e2400e8cc7156a18b41ac8fbb21620e8c1bf85cb115e178c49b462d854e00722ebc527206a42cc27a452d84b6175c12a42159bea08521e3c52d1271085600e8eb3078d060610a8181099911ee29c9345068d0f1e1e3858108f518a60098b630109186605f81d08bef151c4ec45e38ace16243d78e051d8a2b8c4e645cb88f214b438085b78a8e2962296c4f112d512ae3068c3c889f2e4c331921887b701d40228fd8878f00741ac857d06fe45c40f092910c3205dc3a2844f00620f1c118900c878f3eb400e427b964a4c4a133c353122508d6158812126bd07062a48d48803b0074447402f881e030c549401d803a00bc01ed415148900be133801d0dba15ec348828d066e00bc24d855720a613d413d869a805f1a442c0801d0dba35141338df522620f1c23c803d092200bc11a81c1041108d651d823513f2325c48843c792d2279423c83bf8ac60a5c5be427b8cea186c355426784ce291201ec01d0dba3514898803c84cf007436f8a6f003a160424784790dba35148988e9a846b27445fa8952803b007452242099476143446041f98afa05b42f1402f81b600bc60d403d81b600f20e0cc47206248bc06d8eba80ff1c343da839e807b3064017c0bf018224d200ec01d005e00f48f3823100fe07e410481c104ce308c693835d04b6027434f90f8841301fc00e802f03f2082401e91e7038208d4133c6350c6e18545c986b2846b0f948f38b09046209842678d35046a099c555827b04f2481c66486d107b6343477b87890e96405a133c3e5083608fc69c903f0c2a16dc697423586ba3892104c03d005e007403f838922a617da0fcc267005f207435d801d007a0e2c903857b00fe00bc8f38fab0d2246bc0fc82b3242d07e633b80170b0208248f086b1087e)) (q (ReplayFast.packedGroup 6 0xdd458b4181a4a20d1401641798d320e0c0d6835f10460acc8f3903703021a1c2d9817920ae4b24973801305b608dc1674817869e15242b3836b115a161c6ab8817274119861b5834d1a6d01fe52c801d80fe23242be801d16620b4a03fc8dd0b02232403f866112031b746a2885c8cc3160400e88c90afa2cc4247807f1afa15f4598888f008e26dc04786dd071202dc150817f075228ac5f3830d1415188e186866080ff237403f801d11923eac3218ff30176158c4808cdc80ff11c43118aeb1192151c576807f13fa0d3444882991f2e28b203fc547224a02ec4fe88910532023c03f80ee95db188c57585470aca16243dd875515da2c041a684b7115e0c3c4314b1d892a1c4a311caeb05a62c720bfc17f214109fe311827f17c12c7600e8b1d1afa291258ecaeb111e2c04494914b163315945374b0195d6011c4db4af99cfe2fca576d15b11912bae464857d16620072572cae5114d232646488dc95cb450c44b4ac185320d3458c48c991921b7400e913111921604560885c959b26e436f89989583232436e931b003923264b488c90a8e00742b38acd08fe16243d7878d1f56190c05f8812919325a446482d311922b9402388910a8e159c560858895cb159c2a385890f5e381498c8acd9192223a560c47f0f6a1c344dc80bf011e03b254ac3831de9232600e8a950dba44c454a88c900792ab61b080a3053e38cc31c83610462028c2964aab84623b7254aca9512d12a6e06480cd00252a562b38cdd152a159c33d4a958ace337454a801d0f5e38142c68157214109361c181ad06c208c4051829f049a43a254ac8c914892a3e48887b10e1e450c4cc4a1ba78a238a456c34f151e22b48ba871d032a286a549c56519b92a3e6f5834f115a065c8ba48c9803a0df41528d9711912a261ad94111e1636f2464c01d151225a449482a511910226091808891930df455a8a6f0ace1b741d48a0b06821c747028ec525f2232451547658ace1d92544c01d054a25a455a8a6f1252159c1be8a871c0a39e4762833b20ee28aa543c5470e3a3dac8a18a0b198e26da33dc7af1c0a19ea4a6c7af0f6238143878ec5129929d6321881293e31ebc3d88e050e1e3b147b589f094b71ec449a401d93ca16dc00e408982b227ca00ec01d156a02245374a358ace33c241dc4790c691d962868d408113296441d801d14b6011c1bb85650d6e1b7446e888f136e11fc765808f052a08bc4b48a3514a6393491893590d3224a451581a722860d54044871d0eca298c15886791415296e41d86dd210a007251ac50f1f4a4d92508c359055642c241dc83b14b123268088699119120ee23889e5003a20ec55a8a6e93fb011c4dc49ed818245124eecf210385275e2b1879d19b92736322896a938327044dc49018f5e1e34409467b9d8a28aa134d4011455099648082691852099461341fd8cf605240fe49c7927e2f7c47249c18e1e450c494494d9216450c4c8494791be14345324945925e450c471483b8a8e20ea49dc8fb0c8a24aa49ac56319b924564e69401127524066c28d5d04c63102468c47f1009205e0c88ff888f711ec40b46299dfa18a245fc6df272d22e61b08f6e91631b7477c48af86da2402456c5491ec920be417881d81c22072409c47110251d161b08744915711e45ad423586a608d2169c47908050b3e16982ce913b13fc556462386f6188a441c3bb22f5217601e8a6c84cf0d2c13343ff86d60ffa1fec04714d10f861fe83e08a7f08c429f484d87062d52411c383104511462b78450908f0dac54a432389fe0c8a016c35d005920de2b68d5e901315242c2480187ee2a1a3c8c1ad20bd1d6e6f5819715991c261b4836b126d1bbe1b4836d1099007600e8a588bef11e4441439988f220021cbc30f10b903164aa9401142d0076238801c805f11c451a401d93ca031400e803d0dba25a4348857b005e2962062c0c513c9047e188834b234d031608f801d018a296c701895c818b031408f801d0fee33fc4b542f38a8e342a08fc11f05e6159c1b583970bee16243d787bb1c0a1d540e98157115e386c87289cb171e27021cbc2f3023e15ec34887f70a3a4e2424d8b8302ae13d41e880c315110bce00e8968823f03144e8411b83f637ea062c01d146a158c2a385890f5e381476189528113151c1cb403ba2863dac4bc401d803a00f4423801d94b2291401d801d0112046c45885470ac6352c3dd875513d203141b68a8f0ed2270208dc11f06d2202404a811a823f20241b482f28113007452280891162151c2b18d4b0f5e1eec3c687550eb603164ba89cb069a496a044c01d148a00ec04485470ac603146a5834d03161ebc3dd80950f1a1d5441b875b052e37a44c740898a8e158c6a587bb0eaa20fc454401d948a00ec2a3801d270e02548ad808927e6047c45883990ee61e9c2c4858b0aca27721ccd0e51381047e04a82f30237151c2b18d0b1a961eec3aa90e5141d022600e907f0a560d8405181c322b602540d7838d1ed23fcc3c883b502ee00c40198af91d7a1a7c2d680fd0c7207a201dc03b011222c447e85470ac6352c3dd87550f621c3c7b589e913822b3418787691395022604483690a8e158c6858d4b0f761d5449590e5069e0e641878a0f0ed228ba044c5471a16238201dc03b0112151c2b18d4b0f621c3c47e914312e902269d28089018b) (q (ReplayFast.packedGroup 6 0x161c3d8870f007624420a1cf691fe6446c80a81c2805b00b40a181f102f601fc10a8f6906ba07bc93d42158a8e01fc10a8507018907c695a817a828700b40bd854700fe07c40a18361096e158428385870f661c6c18e885b10a20574a008623104221ac1c6857f155d0c762a38507063a031225bc1431116085418ec0a306c23da49c3911b13b908562a384711229050e2a382150ac2141c2c387b10e1e0c72026ca0b068224a2016c17b009a050c663886d0d760a7c0164143828629121e0c8ad12a9050e0268143118a05ec1e092bb10510f062a388ad1091050e026807f118a222a026c17b0a8e01341e08143096e158428385870f5e3814436824d0176033c8518954896f01fc520414386c2050a10ac54713ae12da0a1c29d09ad01360bd807f078207c4349804d2366190c436817b0a8e4e1c0178ff30176050a026c8af009907c672e817a809b0d841c3888b0c52273c05186930eb60aa44a88f69236607c480081751fe6013410a8aca8783151c2ce85610a0e161c3d8870f063a05ec26e86e3078116760bd807f0b3922be2a3882d92a622b44e8475b8ace3fa466e469f81864e32314c4dd11150c764fc8341122106e60d38497254606e4091831c8b3b222c49a85470f621c3c25b84dd86b20aac26bc6e3202112de4878f6b13ed10761898a2a872f0a5c4f3431b869a26ea179c5610a0e355a0bdc17b14dd09ae15981ef05b244dc7ad417b89ae151c03f839708fe29a445f8681145601fc26b89c7072e10740bd854708fe12dc17985470eb622fa0bdc54708fe29a445f8681145629a42a3847f106e09ac15981ad117e19fc9289217126e0acc93f835f035a0e1480992191d3a05d40bd8efd1d1a084c2d9426b89ba1eec3aa87af0e9e151c23f88bf0cfe0db44078297063625a4159927f06be0e148098e9d02ea05ec1008efd04d621d405d853d0c51107626b839709ba1ec4387923b12510e5e4e384d70a8e1a7c1cb850712fe1a0420e8a2b0a8e141c78187bb0eaa25fc33f859d107e2134424459d8a8e141c4bf867f05e62134416441d89ae151c1cb850712fe1a0451589c709ae1a7c1cb841d0a8e141c78187bb0eaa25fc33f89fd115e20fc42682b3127248f42ce48af938e135c34f8397083a151c4fe82f3126225344ba441d8a8e141c4bf8681083a28aa2dfc33b065a0b7220ec5470a0e3c0c3dd87550f621c3c4bf867f083a20fc8a1884d11f5107615985470a0e3c0c3d8870f12fe19fc4fe83910b0223cc4a2841d1bd60e144d68119060619e416f821d0b7d1d6e33f884d12e90e5e34f89c709ae01fc3ad8397115e1dcc3d3919913fd22be45789b2872f0e5c3b987a715250e5e1cb88af869a39b4457439793160e5c478475b938e135c03f875b11ae1dcc3d38f1f13fd235e4e384d700fe23e478f88d691f328442a3897f0cfe21344f0475b8eb61db43878925228626ca3adca1111f2277c509875b1249284e38e87e70ec219fc4264a11907e26ca47cc54712fe3c0c33f87b10e1e213447c49ff8a8e27fa34fc4d700fe1a7c2a38a690a0e25fc504c681145527fe46b8f028d3f223c4e382b309ae0d742a3807f14d2141c4fe897f0cfe27fc051921724fe2824154869e94130d74101896910ea39f480949ff8552151c2838f030f621c3c4bf867f13fa0acc1ae892912d20d3c0de81af070a485c04392190c7207c22ced01302ea2b2c2ce49f18ee61e9c66e49c789ae151c03f89c70a0e3c0c3dd875520d6282a4e3c4710aca151c2c487bb0eaa41ac50444b3a076024c29f431d89660c7453844d789ae271a3ccc6810f31271e447807f14d225c6283847f0b02123c687441d8f261c3c2838547092e048c0dc9161083a12ca0f8c25b04b20cec11981f125b60c124a0c07f14d123e64b8914311f1135e26b8a6e922b25447f18a1289af291426b807f122a271c2a38a2b06e625044e38a2b06b6151c2388de7222244824e3c9ff129a2a242b289c70a0e2bb44f249c78aca235c57689de929b033c2ce49418a0e1a045b2491580fe151c53489fd12d123263d8870f1ed627c44a044d789ae232448a8a470a0e15842a385870f621c3c1bf892b1ed6450c50689b906ae0aac1d149159192135c48a85070ac2151c2c387af0fce41d450a85610a0e151c2c387b10e1e06bc4888f6b22862bb44fc899913a238842998b30922b141c2b085470b0e1ebc3f39075145624a42a385610a0e161c3d8870f1ed6450c48a82a520f63acc4c149158ac228445768972919301fc535807f147e01fc2b2892519ba1ebc3d887e70e1e3a0469d914313be331c4d944d780fe135c5358a4712ce23244b585470a0e161c456894d1d662452464c96712d6151c28385870f621c3c45689e712560a947b5907b1419135e03f8547119228fc4fe895288c7135c23148c9919201fc4b3850708e243bc28385470b061ebc3f3907513fa252449b82a520f6271a464c07f12ce2a1c4648cdc960306546764a8780fe2c0458b82a5124e258c1388a86962f03748908ced032e065462c906718f92c0603f89670a8e161c3d787e716020a94890911512c92c062a3807f12ce161c3d8870f20f634ea2cec3851c1a0774292859c95db151c575c471108928a634083228b3b27fc2ce81751b7a1f8401281c489af135c38949fd86f22c5a464c9650f5e38147628a28915b) (ReplayFast.packedGroup 6 0x29a444e892d0a9237c46f58dcf136204648d589a48c9f4e9440787730f4e2cbc491839e828f19e40a391ec8c5719e492c44e58c56084c327426b91ba223c27283910b02243c2728a0b13ca1da41b4829714d21584283875d12523c7c1af8a630a8a1d2475f87b1069a1e4c13589b68ebb152488944e5911e282c1c881af0b0200b451589e506ce0a5c27286dd10ba240405c8b450afe29a433f868f0ac2141c18c8495092e298c2ab91690c9d139614b8de90ee61e9c48a8a5309e229bc27286c5113a24a48bf8a6289cb29a458583b486330c3c0ae84e50f3e1d543ae8318926b11e4817493188f22da20cfc157033d219e1cf8866922b143c58f411186d6384a031c20b07061a4c7e2912b06060324066811100c6004a487c6dd24ca2172485c239050d1fa62ab87e891f3438446bcf730b4e390a1c3c3870d2623260b2932890ef112475183c310ed045e1958116918b4c145cc48b980a60612457cf8d1f0219f226bd11b1e75052e003814a828715ac0a143df89ae0f7a44ac0c922b90c06195830085730ae409790ca903f15f440f48898a36138a3a9c7531e651f263e4915490eb0cec15b8b468eeb0db43ba486b85620c2c78845158a9e1452417c0dd19b120b61c3934e827b015c009412d825a04f400948259d521a4c98b86ae8db346bc36c48138aea22523fdc6dd21151df62bc8f69071a17945ce877c8f332ad4534475b8af24242388c38304161a349a146f38ae606a435b8b1d22d91b6e2a884c68cf70cb411b91ce8c534de4a1146238d020bd22fecb252285135e2fd8e71051112de370913088831a442204463861a06e60dc8f6a863b0c4450542738dc61a4c26b8ea904e618ac18e43b9a7a24bec0c2424d8d2646cc5d585fd056606bc1c386bb07710136283856506e61a04026851b16c905ee2a489fc805b00b452c404da0ea05743cc402f8dba3dda016c02d005e505402689410dba499428385610a8e28ac0ae8af7061e1ecc38d819e809b00bc03f8a690a8e01344b4409f869a0da46a6404d88e220da017ca45005e00b4379802d005e11c403f8a690a0e1584494804d0dba3ddc126404d805a1b742cd402f805a027c026846312a601fc520815b0a0e1b742a3817b142a0dc401785ec88c725a4238807f005a29a4283856706b61b742a3858520da19ea20ec35b213105ee3498ea902f6005a026c09f148a01fc5348471009905ee321817a809b4ad428385470ac201342c2424d8a8e16143d8870f1a7a450c4c141b982424b2a04fc07f005a25a4534850702b6027c238858110ba0d6c36e85470bda0dd41bc910713cd027e016807f14d2259c4b4815b0a0e151c04f84710b0a17b43d883791381027e4b4815b0a0e160442e86dd0a8e0d6423885ed06ea0de404f829d13cd027e2f6836520220ea42f68379013d05ee0d485610a8e103c23885850bda1ebc192878d08c5050e0ae86811c4d027e2c285ed11920dc448540318cf21ad2016c1b900fe05ec0168031013e29a42bf814316620b4c28389b7111e0a64047871082872794062c83f136d027e03f802d0a8e093453440318a8e01fc01887730f4e1674534403180fe05ec01680c500620d840d685470b0229a42b085070b0e1ebc3c6809f091e0b4c0a18231062a12cc20e84b7052204a405d80d301a2204c32180b923661a8c6ce903b2772222225bc361035a0c54118838d0d7637a44f7920720760a6c8f48128828727941b490e51416050c15d8de914550aee14b888e82871aec45c409f82863fcc34980bb14ea46ca018c0c5005a05ec03f803100fe1604534848f05a6027a018c0310a8e09362b085070b0e1ebc70293eb12d100c62b18cdd0f5e381425b89df155a191c15d829f0d760e1c349824d019a1b6c2928030896f158c66e87af1c0a12da2cec56115ad0aee15d896489bb20bc8c944b79d86258a0a1c3610146050a018c23106c2028c55580c9039600c432680128373158c4f840c59252031403f8a690d8a1ec43879143136d04a61c68d19151901461c681af0d7608c4903829f019e3884546805105090316016817b0d76151c03f8a690ac2141c2c387af0f7638143aa93eb096e0d74062823112d221d4494834f24b628aa062c0c51252151c2b085070b0e1eec3aa87b10f261c3c3d781b913ca298c33c8129104912de2a385610a0e161c026c7b10e1e0132094c1af025207bc8f540c58a8e158428385870f5e38149f587b10f261c3c47281b91bd63dac4b08119127e00ee33c91ec805b29140bd803b005a03143718d3301c202dc23f8581091e2be218ecad50c9e17f43fd41f18afe0e348fc8ff2818b00b4070897107f9027e2838d0e807700b401d894112a6151c283847f0ac216143d78e05264d00ee070817b08fe160437191be805b00b40bd807f007607c40628a410a0e0c741af8547148215842c387af0f1a15fc1c6886f1fe64a4420784710176031c23491f70c86070c8d980b9013e4794823431d8a8e0c72062c1f1007605ec2a3807f147e141c0628693109a20b2062c54701890c762b08507151e161a0f8c1f1007700ec522817b1a66223c1ad817b063a12dc2a38969115a279218ec17b00fe0d6c2b18cdd063a12de3719098863b1ebc702821593c23b0c4b4403b805a151c03f803b02f601fc10a85070dc6349a10acd3f14b500ee51f85610a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fb68a688e48f6b2de40378a4e8f3f380c47040c58a922392044c9e5005e031453486dd011225a401e833794b212bc3218a3481131b7401e86bb0d2215ec763828d095e0ccc194833706ca190c3cf877912d2291451587b51252022456e86b30cee17cc7b98ec30e561c3c9e28deb010e046416c81f50c3a0f34911843e8113298c2b388dd0e9e0c3c04447b58e2e1d8c0239117193a26da38bc56711ba1d3c18781591c3627cc70281190ed6476c04f89b6818b0314534454da3361632062c9e5005e291438b807f12d21ed406283fd276215343fb40c5805e279438b8a450f6a03144b4479d9242142c48c40c5a74a4ec403f80c5077a1e74383847112391ed64b4807f0ec603123cecd7b0a9b01bc2a64717805e279452289690f6a03140368e031d861cac387879d0c561c5c08c8deb12551ed601789e5148a25a496380c50ec61e763a784590ef31514531474f94c6143446e40c58ace0da402380c303aa38143b580c48e93380c53247178af61a44611849b01ca13d47428ea08d8b029c12c468d92a60a4c4974665869a2ce2240c15f0bd909ce28584810b09007e5c79325175609cc29a801e8c9f2cbc0398b3e8bf3063434986e88abb0a640458b2089b711e42b3858524661eba22fc4db08bd13e626e82af161d138683a86810fda1bec155402f805e2792228c79d22b1070e371929e821b06bc7538361006a385494892d52032198c0e1834723663e34086433d8cca0afa017c02f14150c8e23c8818811f2fc47fb91b2805f00bc04792b5148907de0fb93b286332b9446640c18aba0cf2017c02f00da0302179c4ff14750aae2a481a7092e13fc191845109c103060608a6f111e0dfc88586dd09e109b627f914e8183023c0608a46849b28ec0a1cb231461030601e826c805f023c0608143049a00bc494824d055643dc3a742aba1ee00b4346424d918200b416589108287030404781430dba3ddc04780c1007a050e0a1824d04db13c4436424d948e050e1ab814311be225c127880523321594534824d0cb609b4853878f0fe22c4c465424da33219046fa824d16a638444528a291145050e1ab802d05560bcc8cc80c70c8229a412690a709e21fb437d8a2b02862212179c2ab09e22062155c02d06ae0aac063892a855700b41bf8a690a0e24ac6cb8e570522021c448847913d9093e063807e849b0dfc94a9150818f156c7ee8b510391030606086dd1eee00f2060c08f0182031c46e423d8a7a08f2063ca450a920dfc1ab80dd07460aac53783770c8a429c8678ced0fd6065c38781bb06aa26da060c88f018e23740608ee708f21b742a4803d136e0ff428383ab126a0a444e440c7818e00b440284f10e9d031e063889106ee191485387f10f4e20142b185490b3a1d2475b8a69110a308c5ad40c789e229ba054d1b9049e3b22047c08f141502561ae80a8811f2794047864f012a01867f98f69018e01847e0409581de02546fa8929049a029c1c6831905e61b7405c8b451d7217e440a8ad085e723741a7854906d228ac534830f05e50c66126857f0d7606bc34883b50f3e23742c0839112020da4515877914c5025604a80ef805a237204ac57f06d20e440d7858105964e9404a86dd1202243c05c8b4511ba28ac53483bd125219fc187815d0ac2141c18c8717092a298c2ab934c812b0b2c362809506d21ed444c89270ac2141c07784fd12510256362857f0d760da40d780950d220ed49d2879f12461ed40d786bb0afe0ed4348879f012a13e480d47b5852623ca362c7b506d20ef47978119101a19e48be856306d20d3c1cd87730f4e152446e8ebf0d8a143c528480d869e0e6c3b6870f277a1d742b089b514c223621dec293136d032e24280cb159602841de47b5835e1aec2bf8691076a1e7c2b18a6310fe23723cfce93184603943c9cfb11efd05d60ba8fe48ed328ac83a89248c9f0e4401e864f14dd1d3e01688de846708cc58a474d8cf21b7e24f81351f291a362b28899012a0d7c8cc8ab727124ef457588ce8c9f0e442c086e9105d0c6e15784dd19bd0ba62a4890485cf4cec3ae8ebf069a2032137c4ff280509b623f88cc84d7008c795424ba5a63c6a0f3cf6902c63fcc623857f0d7606bc2ad8a7d161a020c2a084a70b5e16c43448e98811f023c4f241c786ba06bc1c282b3194e485c90c868c811f282c047888e815319e49b890bf0d6a1abc15b930a811f09ac04780a907fa0e442c081c70dba1b7c537890f125202e45a28a2b0a92190c33f81ef03ce492c117c4ff14c5079e0608479052e24d43d7826f0e9e4adc174826c838f0a5c135808f01520ff41b485611db224a2054c139221e45bc05480990a4a3f0498381de811f223c505829706d209ac1c88581011e0abc0e386dd121e02e47398a2b136e190c1a6822f1fe62b7c56d8ccb197602ec17341c7838e407c8878f531fe5071e9d2880f0eda1c3c4db8107a2b224a2077d3a512463afa047c26b052e0e44786831b020e2b34117876914ba151c23f808f0c9e04e4582835f14d2071c70e856114ce149427f85850f621ed43a6870d049603bc0f380bb27ae0b62327c3910c9e2b323b4d01f0c9f3b9c49641079e1a0c6c14b83690c9e041c582835f14d2071c9c485611d823afc23f84ff14ad041e9d2880f0eda1c3c083464f9e1a407c9d2880f0eda1dcc38787a70c9e) (ReplayFast.packedGroup 6 0xb0401d80ef0d960e24663803d0d76481c0d7823106ba45e432d9251008e04d40678b60826b0e240d7823106ba45e466386dd007a1aec2bf80b90cda481c31b81fb0c36129c9f0843104b9016602c80ee80ff11444044059858200ec02886dd00b24abc0288059058200ec150803c80b301642ab80510dba19e4160803b071216041d4803d121e02e475c91af019e0f0c7f991e9093e4eda02cc2c10076016403f805082530acc54a820305b501fe8798d8b0079016607782c10076016406986410ac601fa02cc05100b2014436e82c100760e24885407f9252298c44788dd136e022c23c87c480b33fcc01e4051858200ec0be805902ea0a6c03f85810252014422d81af24a20e241ae823122f249246638679174d04a603f81af24a219e409480d301a204d485e93b8826b0d741188f05230e04d2094c07f035e494433c812882eb0b0401d8059035e49440be86790712033c0ba81770e9a47a20bbc6cb0cf20e242c08ff31c1a23e429792dd11b105d6160803b00b21b2c0be8047071219e40d79251019e04d61ae8231071206bc09480d101a647a49cc8fe504064952094c38903ba1d247ad40cf8aae0f140a487d90996446c946405980b205f48cc88a2814343543d84059858200ec17182a3058200ec0be82e302ee033c33c83890b0207f40ba8059151a04a48e180a101723ae48c191ae81430e2433c80cf03fa02843a6801281431e548eb81f7235e1b341904059871219e406781fd02ea05dc87986e900b20cec15a8749050a07941068531002602840424059871219e406781fd02ea05dc02c813505be0b741968285051608743dc4059819e01643ca827e80b30e240d782dd05b60b3c11b805882eb033c159817525d609fe15e801283fb155c1e2814903fa09fc38b84cb093a2d1a0bbc4e502ed0b8e171807f005a0e645348561063246640be42e382fa19e4160803b0b020e8c171892687470e8c16082a100751ee67fd86ac87470e8c3dc4927924e1ba436f8b608f730b0401d817d0b021ee449386e90e9a2d82493ca7b11b11ee633c87b88e2f0f140a492d725ed196e33b8716863300b432d83189147158c45147178e2e46bc05c49198dc638e21d1c2c1074600ea0bec17d01dd1e4633991d283eb1a1c82b417d83ea0b0401d879111b205f40358ffe91b3160424888ab1a351e4682d817da77a349a0bbc0cf07124ae40be817717b20af605085fc84ff0cec19692fe83eb0b0401d858103ea0acc975864104fe1ba42bf8ff317560a0c416427f85660e240d783570d0e415c62892ff05b63b34101827f03b907d648c82c100761c5c7b48ff301a207d413e83b52236383c11282de83eb0b0401d87171fe603442bf87ab0f223da41c488d903ea2d8470791e505be0b7410d832d050e1b3415e91ae8e2f19dc33986a30e2d2466160803b0b022b6437448f9853a1ba246cd245004a3b320fac1f524d1234623c888e919b327c26f8dc483770d542a481ba91970b4c8df48a3805a196c5a683198b120c643d8487f8f621c3c3d787e70a9244e44c7907513750e66468839882530cec15981288ed322ac68743a386ae0e241d147498676346238bd1af23651b2e0678389035e0a7c118835d08b6029c8bc8a848d1b2b249744627853e08c41ae9186811f014c04745fd846e2c52272c49b1cc90f068a689b8813f16ac2d386a08077237401d8357013e1b74836802f003a133c0c3896902b6141c63c41078c4e18ea04fc01d0a0e00ec4f2802f101a22b42a2809f06f6041c00f8bf70e91027e1ba88ad16da1cc43f885450a924ad404f84cf233206f63b4892c813f299c9408a22803f0d5c35d801e807700744f2802f013e237401681bd12d20dd45b6872b0e1e29141e089291bd64a9408c803b14c50f064b48375007a466427286ca837b0f040de8969102e24a21e0c1bd08960f020decdf50059027e00e89e5005e2374346802d0bfa1b744b4803d06ea2db43958e050e1e1dac52293a5136e24a404f8549037a0c3c41b8087145611b488288f91d5117f62fe8549018a112c47a83bd06ea4efc9f545fd915a17f2346c96911ba1c5c8cc803d0d191c5e4b48375005a466434684e5148a1b2e38b8a2a89cb1b741af81ad17563ff42728ea88d1b0dd45b68e050f5e1dac456889d278220fc4d745fd8d1a16743dd87552716254a18cc70f0631146e9d0815f1455041e1ba84cf115a056c28d81550cfe40f47928e9c81130bac515401d94d20224083841b003a279440686cb0dba21fc4518763125217f44db48a3911e3b2c4db487fa14a011a210c60d111d041e210880d011227943658107105f1b74842410794b2011c2b3901f111e48244db872b0e1e041a365c089101a279455a8e0314dd1086044880d0d9610823cfc1d31d8a055c62e8a2a8d9727943cf807f21ee2ad406e88dd0d96143c451874e8d97159c3658ec31846381452987af08ea20bc2c246cb8dba159c8f3892912463b0c3958e050e1e1ebc2c2847514de298c52986cb1ef219fc4db86b3207e18523cfcab500fe43dc061807f10fe1e7c286850f0e92228e6118a5290ff159c1ba81d50e621fc45998549214e24aa417c5491251108604489e5156a011c44789b70ace4824395870f22b210848cc892888430a5421084790ef2251c31a480d805e25a23fbc56508ea2112315c1190c55)) (q (ReplayFast.packedGroup 6 0x6d6160800504be00720bcc0050d3e27920bad21b124503167529202800b025c062800502ea05e45bc88e282f3025c0368097018a00142c0864f249619e40a08179072201cc0d28b3f008a08a436f86b50bf23a820bcc097018a001433c814102ea05e4628895282f306d404b80c5000a193c53485610a9205d44a9891904b61ebc3d887e70e1e28ac83a817882eb025c0368097000a05d47f08f1f258e05de5348a45136e07dc3b58e05232205da0bac097000a193c534856702ea096e04b81410cf2096c2c4858b276214148be891a84b70b4c8be88aa82eb025c00281410f5e38142a68097000a19e40a0825b02ea33bc6288a4684b7025c002864f04b629a2134d281121107de7a6888e819f252c4b6907512c900160628969012e033c134800503ea07dc70e854314d21ed413841f7812e033c0fa800504d229a4143877904e213fc51581f711090a1e067809704d207d40028a6904820a1c138c36b0a35097e01b89b883eb04e41af81ad05660e0c0fa90e2806f4a04515400584d2025c0678763000a0ad49c4834d05a61c1c14c888e800b09a41c88581012e033c09c825f0dd2090416080970ec640c409c9245056a0b4c13885670b024e542c487af1c0a163401b806700e6016c1e78493002636e46368077000909c62c080731bb909a604b806d012e033c90d813904e235cc12f8a69057a0bcc13442bd87161aec09c835f035a0acc41190e325921e42138cad9278209c443642b5a06204e41af855b03960a7e02d80aa84e32b8c52342698ace161c12dc7af1c0a0a7a120c545135d07f64ca84ff132d033e4db825b125207f449180cf111e298c2b385870f621c3c87993f106aa1ebc1348a45189e0a441208a6f04e20bbc51542698ace161c3d8870f27b604643d78e0504be09a42c6815714d22e3c14fd191145509a687985670b0e1ebc3cb8e050352290424b9191142e2e3c0ab84e3274244ec192845d201d097e8f386911f56192432391af082e1744358425b818a25a20fec0cf14c6142c04b888f037701bc52940cf819e23d406781fd0ace248c0dd85870f5e3dd412f825b14d209a4159829f070641dc4ce429f85660df4145d077137509a62b385870f5e38148c889910d6e068212dc25f03fa033c2b389230376161c3d7809704b6263c1ed89ba84bf07f47ba80cf037626641c58357216a0a4423c80bf1f4d033e12f838b03fa159c49181bb0b0e1eec3aa8f4d229e1ebc70280e1019e29a4488919106ae1b8c85a8a2b043b4bd45d541bb83fa248c13481bb11de13fc28588f111da087457188f683773dd413f81bb14d20a1e27f89ae8377025c55a8741037509fe57189b884d3453412f8269043a1e72134ca6909fe248212fc1fd229a248c12ecae3125507f60fe80c50fd9096e34c9032843b479c348821d1f55033e8f386911f56033c10ed1e1235d07f6062892e83f7152447a41f7a13e3d320f2d14d120d06ee304898882ef48a4432412d88f22a5a08dd10f203e4f4497d818c818b025c0368389012e03140668ff301a2034c09682df0b7e08a435886b50d9a086c1128286819b19cc32d40c595b2025c2c080730189032616a825e818b1ba446c40ad9c1a08dc78c40a7944641d4533409791ba014606482c10076029c36e80c5005a025c02892510a6a441401e4097812e00f2028c0c9005a01440238187014e1b7406480c500a20ff4160803b007a25a41c58eb902b62ac414d838b0d76481c11880cd015a2ca4324811b0cd9031605386dd01920b0484b803a814f0324160803b005a05dc04b83fd0a0e1aec0538af11c41029e160803b019200b40bb80971bea031204bc6bb0716481c1ae829f014e025c1978314818b0b0401d80c9053601440648047030e0ff428382c10076331c0668087018a056c63c40c5818a16743d8870f14362552066c2311c55025e1ae8231053e029c04b862704b614b406680128237205408d417781920b0401d8cc70b021ba490e8581058200ec0648cc70dd201440bb81bb099e056c0c38c82837703241fe80c9058200ec14f8231005a029c71541a18352161c3d78e0506f2433c5b28aa708be4be20cdc54511a505f60cd81a082f3239c4159139126503260778051058200ec06481790dba25a40be803d233240748988119058200ec46e93bd148a29a4531836b13ea056c955830f0cfe2134515417d82f2032436e835f0582441c01d417991ba05e4064817d203a04c48cc817722820d7c0d693bd03ca06ec13441e580a20b0401d838305661a1c82b8129046e004c83390ea82f303240be8177058200ec0bc8567148a28ac33089b68377159c2a293c1135e1984511417d91ba05dc064817d14d243dc44781bb0ef23c7c8bf8a2b14a636fc39489148377141c4fe940114de007c515417d819243dc0bb82c100762ad496381790ef228aca00850d128e2b8c442417ba3c216ca064c051058200ec06486dd12d238e401e913111ba24a44db8a4514d215249f588370e5611d43878a531ef206ec8d68a628193237406481771252205c522417780a225a20bac6931099032646e8051256a03244b48a69125205ec53740c9a56a29bc028896906f2159c49489b70f3e1cac3878f79037618ac5314097846e032420a8097010904d62428ec8819b033443a40cf8b0212443b440599dd64dfa028c05900a2) (ReplayFast.packedGroup 6 0x91463141f985421a3209fc13f078a01a424880231fa906f600a82e50006069c1b181bd015a079e539812f034902b61c481af02c63f048f4865f015906f6001801506c619d41c481af0012002c00383c50fd2197c343863b0046488a0d3c01505ca133c0bb817982f229cc097849f1f2905e61c48163133e47a47ca852f1c1905de09f83c5099104de001890280c30184476411d89361f22030c5050fed007e1a5825e802b298c00a8179003e069c7b481571fe602ec8fe8c471a6629a4030802f026e13fc2b0854508f209a408e41378ac2151413489d880c305e400f8c4700c229a47b481a702ae3fcc05d85610a8a09a4440406180c2007a08ec5450b061eec4d48a37143e1d540bb401582f2007c6238d8b14d213fc2b093fb026e005413085450b02069c7b481571fe6123c16985830f5e1e5c5a7867f23660a0c7b481570a8a13fc2b085830f5e1e5c5a7867f2366190c38c878d1fe602ec00184690822315465f8a0b023a1bda0d3c841022e079a00fca6300da05e453781f9003e069c534817922aa454c19491cd0a4e02ec8ad9171138615942a28f430cfe1b1c3f887a7073e212c7da8880834f06f423c84ff0aca15142c187af0fce41d40d38e1502d60e148ab85250496473472a832b04da2e8c18241a7834e272a0dec4ff080607f200fc1f914de01b40bc8b4314d213fc2b28545037a0b4c00f8582837b38540de8525026e008c0e241f980da05e42ad811703f245548a99353065202ac0e441f982f229bc0368a6903f2223c155835b1cae0dfc01a829e855729a427f811708f209b62b28545108a274a0fcc4ff022e15942a2800306da062c0fc881d1d7d07e61c881170b0207e20fec5650a8a211442541f981ba137415786e91b1a19144244117a6d6045c0b18d831f81045e1c48a7303c204ac01a852f022d02ae02180aa837b38540b58ed6834f151450f8471108a28ba0bcc179034e26ba0dac6e326ed069e0368179110a4534490417982f2069c00181b502da1a441da87f5115e2e620dac1a702f245c47f9800306c60e347558fab0d220a0429d8f4282f3069c1c6857f00da06f40da8a690ac222743d787b10f2e1c3c989817904d906d60de89110a8a069c1c6857f00da07f40f08a6902ae06d20dec1bd14d2158427f889d0f621c3c0fc9313229e09de001898283f329a444e87bb0eaa06f40fc802f0696203c47e41f994d222743dd875503f20c4c0d38eab121107e6534889d0f761d540de81a7000623ac88483671d5623fa0bcc1e102ae05e20dec06d111622743d8870f0006206c9898854834f06f40d381f9229a26b20fcc1a700da22120dec921034f01b42a281bd034e07e4989870f0f622274534917104130e7c43641f983f215940178389056a09b4104816b22ae09dc33f8a690aca227472c82aa856b000c8b88851229a25e2104c00304120ad48a68980856b159400184ff229e13844bb42098412222a136c00314d22144136897883f3000c167870f0f6215140fc9171073e21c20fcc003059e1c3c3d8889d14d1069e0de81a70a8a01b40fc802f26261c7438787e70f62227453482b50d6e15941b687610b12335c33f8f43092a114c38942b5805e4c4c38787b1024e15141cf83910dde4eec79741f9837a01b40fc816b05aa0b74989871d0fce0ad43b042dd8a8a096c23c82b5117d0b5600182cf0e1e1ec444e817f14d107e616a8a6905ba0b8c989871d0fce1d8433f869d00ce07e2171c36d0a8a000c12d8aa313050b762a28003059e1c3c3b687b105ba0c4c43342dd800621648a6898685ab000c2b084ff113a1ebc3d887e70e1e4c4c167836d20ea1d74427829912ed0b3e98988591ef6261a0dec1bd00da0af6496827111e90a4e6058312837b15145a1856303fa161c3d787e7052606f213bc277060d0ad633f912a8527455c068896e851741d46fb8312850f45c453442719036384447e426989fe11c420785830f5e1e343cb846924722d3a12fc30b0ee9096e00188548413158442c84e1109d06d61918561036907f627f8a68836b160c3d7879702f31b5c5a741778616082208dd0a711f5007e3d787e7000b41d4515400380060b04002880c8007025c001921b0582025c0018005003a133c0bc87b502f205dc00f82c10006001400e84cf02360b0400e84ff13ca1584179834d167222120bbc01f00060b0404b8005003a05e428284ff02ee2de403789a082ef0b04002801d09fe000c26789af02373c7c0bb401f8582025c001800513ca0074267802f1fc2007c0da850509fe2c0c08d806f1499007e09c835f1eae08948054003858200144f28375012e00742b0801f0a92248c0fd93b1028219e48be891b0a0a000c0fe844b274a0a4c59c806d05cd07f63718bf704d224b200fc01f00da025a00fc2c1000a00740bc8505003e27944948097018a01cc43c41b586ea146a00fc2c1000a27941ba801d0ac2133c0da825b171e1a4c0ab93a103a61414702876b003e07f49d2827083fb07f453f899284b706d41608005003a096c12f850509fe160437489ad0cf248c44d1425f836a096c00289e508b2266a12dc2b30582025c002801d06ae4dc412d889d135d096e1bd82b305161eba0dac1b5058200144f2801d0ac2025c95a825f0a0a26649d28b3900da096a138c3bd0735097e1ba93a102be263212dc0731061))) (q (q (ReplayFast.packedGroup 6 0x544db40d38ace034c4494015802a453405640a183d632b200ac01501423f8449440a1825626b409e8545025600540508d7302d209fc41a4169825604f405080151ae60d6c87b9111134e26e47e58972814304f4095801504ee02840bb8ab514d213fc0b488f482ef20d457389b8814304ac09e827711e60d4c050850b02ed05a61a980a0827b06fc095ca63002a04ac6b981690a8a01b44478ae314dd04ae0b48015025604f41a881b1156a29a427f80a1125106c6095914d02d204ac2a2825c827b000c8a68902825705a40368015000621541a8812b156a29a427f80a1103104ae001806d02d221542b385451126206406993128143151409385670142161a00ac0151489041e2a385c6802b26dc0b4806d002a2b044474015802a296206fc6b70352271444e4015948a00544db406f8482171a00ac16915020054447405787161a4c91a4015948a041c55b832d187604ac9b580a51c8a156c00a816906d606c4120813d01762a6c168846d00de015c86f80de83632adc1968c3b02564dac052836b0ace07e409e80bb03aa38143b581b083f32a6c09ecb15027907961bc837513a9076e2a388c683b3377c6d8842517dd06fe00a892e837b1c3c8a18a58836320fc4f2416582ca0ae2069c71d0e1e034c9f4410780da041c0de8911020f01b408381b11eea223a0d8c015125e453441341078362041a0dec999229a21b20d8c8f31502206209fc1b3027d05de03789a282d300544b441638006282a083c01511c5034e70287e7116903460a981b11e5901869c283831192004a00ac061002a01b40838581091e0b4c3718d1a802b01841c6857f00da005406886ed00da041c169810700da02dc06880610b02123c15784dd17c6223c7f980bb125239fc3ef89a681a3058c069801501a2399c03093fb005213240b493172365058e7f98060820f0184083801500da16040d786bb0afe0e349488f6902c604fc24e85370dc606d48c183ad23fe4d2a083c01500da01842bf838d02ee2ddc0834177a25e045c8ff4169a62e2d2a083c06100da00540b4810708da22ac1dd85ff172e1a948cb91dc820f05a400a806d00c2041c8d9846d071a22ac46b8ff12371041e8d9838d262e041c455416982d201840bb800306c601b47b4838d0d7606bc17d91fa82d305dc001836300da01841c6857f0d7600542c08f69035e05a40b182fb027e1a1c1a38537046e399c7e083c509924ba4011934a82ef01b40308a69002a000c2c0817723660d8c1c686bb035e235c15784dd1f1a06fc0ec8a8d037a4d4c96982bf1e560c1c9a58213082623120ecc16b261906fe1a3823d200a4d2a0bbc0612366005498b817727f506f643484911aea361c26f8c8c827f155c2a084150fd101860308287002a0184534857d02da3d745e781bf027e06f423c93b10cfe1a6445f93d906e607944c441bd837e01b420181bf002a01840368a690afa05b47ae867f093613dc1e8813f0aca455405d915316860d9436387ef0dfa11ac3228811108504fe03681bf00c229a400a85f7179e06f42b1813f11ed06f60308a69002a2f3c0de914d125906fe00a806114d2155c0d7857d02da126c27b8f5d1bc61afc20984e8837b01b444841a7827615647a084c50cea1ffa09fc549000620e44d589870b82162209bc86f05162192030c06d002a160403081371fc21ba40ec80ac826f018403682d30b02123c05b8561125202b48a58bd1011a26a2056c06d111d018600a8a7d00c21584056816b0a9200540368581027e06940f38119005e4a6c38787b10b1201cc45540ad815a28aa030c015015a01b42c0813f145605ac0f3892b00e6018413881fa80c309c403088e8820f0eec2ab917d0da6130a056c07303f201b4056837f034e3fc40178581002a04fc09b854905ca155c0018491115606f40838fdb034a3cac9e44107827e44cc2488cad055a19d41a9837f099e06bc0b18fc120de197c083808703fa06fc1d582c50d4636846ce84d11b31041e2ab81af020e111c0ed84bc83fb0d4c043807d037e0d1c16283a11b4507e609b81a7005e01b4056837f002a15240fc81e1034a14bc08c9409077622ac10041f9834e00bc03680ad06fe3fc42c08015027e04dc7e081fd24e60cc40fc81a322f908060de929a83f30d4c2a48557035e000c2c084911156111465681bd03f2076c03d8abb1016345a0fec581002a01b4056813f1f820dfc0d38ff1005e04dc039835306fe15241728557035e000c2c082ad092222ac2229407074206f40fc81db1ddd07e6706852f1f2a502408c83c3037e021c08341bd8a9215848a441a78b02005403680ad027e0dfc09b854905ca158400181e702c63f048f482370bfa3834043852f034e44cc1509095050a190c1008073115606f443f8588837b00540f3815705ca1584267806d04b60ac40fc88390d020bda0d3c015026e15242b0806d1f2a502408c83bb11560a840de9272815b01b42c086e9063600541c480ad03ba034c0688e67034902b60018015034e0d8c2c082e500da04fc05641a780da16040d384f8837b0d248a481be82f332846ed84d31b9104de03681370579041e9a58107162904de00a806d026e0b9426780030b0206f409f81e702f244cc47981f982f20e242c08163133e47a470681f90a5e4bb424888ab195a0a840fe82c51b3e09146b241fd98d6) (ReplayFast.packedGroup 6 0x2fd470287af03aa09a204ec6dd07560a8436e892900c6223c4f2809d253e0d64061cee7136d02764b485670a92018c44789e524121cac702870f0f5e3b4c94d91592626296408c89b714c60ff40618a5325da127c06d809d12f5049e05f8e2f25b101de2b080768213021c59040c38a0a24d2047c0c31095021673f891d0116269a00cc0630032223c36e8581010a03bc46e808f168a02e448092650cfe1a3c344864314d2049c12d8a2b04961ddc0848291136e08c4401412780c600642c0808f120229a436e8b450cfe499404288dd111e279412d82970eee28aa047c019010a23740778063111e0b0436e89690ace070c8988a690a0e056c52280f7049e18c42a48119136e476c49440858dba0214932801914562d1405c8689024e46bc30d808f0c8619fc03183fd111e291423c8167052207cc3a8822c824f0b0435d808f010a15fc36e8b45071a499409381af06c24a4475380350cc5049e00c89290a92099c36e808524ca28ac05c8643168a19fc031808f07fa223c1608a4513ca0a5c1b3830b072a1db43878f3125363b4c0438a59024e059a042c6dd038600644b48063011e0ff42b0888f04b60dac8db8479017e1cbc37e826d010a28ac17a867f0daa190c234846b0a3a134407b426d80c6223c12d896906d646dc70287af08f2023c1fe856112522024282826980e6294a12dc019148902161b081ad04620e2c75491050d260e1c74693850a4a14c48d78b63042214b413e808483bb15649c141c3803225a4031808f07fa15844478a4513ca0a5c23c8b7c811f00642c0808f1202018c53486dd0172190c5a2867f24ca26dc4478a2b0213291414c847902cd023e00c8969136e018c44786dd011e28ac084913114d228745224109803226dc031888f0dba13740848a69095e190c13489e4821300641298a44811f00644b48063111e1b747638ea914d2190c047882514c61de427f80f789b62912047c969136e018c26e81dc80ef13fc03f401980321b7412d92651a662ad41258a6880331b7412d8b450cfe499405c857f156a0e0416080630b02070c0da8a6907560d647b48ff3252239cc46b8157011e03dc96980d9236a01dc30f85a903fe01cc24888ab197e344c6568ce51a062f442e18f23058a006402085f10e6a1bac2d282c3058e1264084865884d32fd405e83750ea5096e6b98e5d04b5092e49488dd049628aa12fc3811d521a4c1d5906d04f237fa12dcab514d2094436e825f136e25a4494854922b211e438e825b1c0a298c8c888251455097e55a8a6904a226dc4b48929018a279212ec0450309096e2b0826f26250946031888e8483141c2b08d3c837711fc4ad417b854e397a0aac4ff02a9059e3b792010ac20c2c0b3876f0ed6181c269870282cf0d2c9784063905e018c36e858110ba29a48988167003a282a0b3c58100c629a448089690ace217436e828d06523b1c51586910af605ec0b388dd1d8a1d94395825114c5059e0bd86dd0b0221740318a6903760a341948ec71456059c55b8a6312522dac3348adc82f71b742c0885d00c629a4898817b13c906ee2c0806314d224044b4856710ba1b7414683291d8e28ac348857b0376090446e8ec50eca1cac51d82518e1e2e0c07283411cde316c494424183761b742c0885d00c629a489889d1051a0ca4480896902ce28ec55b827b125106ee36e858110ba018c534913113a205ee480833712d1018e36e825b2826018a0aac3710901018e031803c826b01444fc406380c6096c36e8155026a282c0afc38b0e4e492c75c8b3d0bba1b620aac097141504d6031825b0dba298c27f8497026a28ac75486930c8e282c82b86ae826b096c6c58969026a152436e8afd00c60e2c1b8815f0bda055433f86d5141607e43238eb902f5018e0dd813504b623741258063145506ee12d81350a921b742b081bb14563aa488286930c8e14bc4128a6309fe094498986690e1e402435687b10c2a07e42c241bb84b6362c4b4837102be464439686fb048206ea09ac1351251092e2a4824a84b71b74842825a8497141c125425b826a1604494854900da00ec46e850713ca282c1258cfb1456243c4b441dd993a2792027c3dd20de013c0ee424b82ba118a120c505048104d609a85610b0201b401d81fd21ee217446e8507049613f44b4815b13ca2914505824f06220d2c08c811123b60ef2125c06d03fa43dc46e85070b02217409a803b0ac2133c36e824b12d2056c5318a0b024a093e5228aa11415092e7b492651876446c79042418ac211d41e988890bd904d636e824b04821584127896915fa01b446e80970a0e056c9f5802d14161cb405283110df627d40928a63026a07e4529883707a6222209ac1350776104c982940e849f1b7420e8a44834f069c897424b8dba107401e42418b02362c36e841d10b908f603688dc846f030c9c7423380da227a109c02d119d08062bf882c83fb01b407741fb939a24da093c11908da07e43d68a63024e282a0fcc47514a507ae4e189d506de28620f2c64513a105c6348843f095d059e35d857b09362e0c0b38171027f04fc3f441d58a8a09ca031c2a300c506fe1ad824e836316ac388417786d60792063c35b018d01460c7805080770b0401d401d8582007208ac1150679027604e8232805b063c016416985061ea209ec4350bb504ae29285d6802b)) (q (ReplayFast.packedGroup 6 0x24f401e806f00c601444f2801d0032159c03f8f3d16722152031c06f005e25a403789e5003a006403183fd00fe223c7ba8bf503b638143d7889d019637d449440cb80323dd448f814714a901fe00e806f13ca006442a8f7503b624146fa8a0480c7159c00c8003002a228433287fc803b01bc01e801d00da00ec4fc401d80de00f409a806f005e00f403f8063003a254a031c06311850076072801d099e01bc4f2803d0032032c9f688c113f214140a193e281cb01bc017803d273604e2065c03d10d90076037803d003200741fe8015116501be08480ef01ca00642a48b8906d20d04387876d0626205c6fe806f13ca29a44b48eb5145501be00c80e5005a063c03782c1007a039c18880cb071a3da47f9815701de15246fe812106822e248e581b914d20ff4390831f0a1a0ed48ad836305021d5c16680b90a7619a42ab8a8281cf00f4072806f0032112c07383410e1e1ec410440e591ba01b4072810901de15240838eab0032223c1498a2a820f03bc2a48019002a01b41a583fd0ac2006444789e505760da484140ef80de24a2073c03d00de2442047c0bf011d039611e80cb80de04244b48019111e3dd449440a580321604465406f80de07f4052815514d2006408480a500de07f407284fd17d225a2052c10901ca0c4403781fd00da0b040738f6918763c8401980ef14d230ec7b4810b0afe0e349488ff31bea2cc42ad80a50d220ed446b80cb0f261132077c01903fa30ec08c8f690216055c2bf838d252237d4598806d099e141c0c4819d04021c6c46b87b3284e11b45b440e782120394188806f00da0d2c3bc89690ace00641b5874f1aad039611e806f81de01bc086857f021206b435d888f020e00b418880e701ca00644db8299062e1dcc3d3893081cf00643bc89b70e9e0a649e9893481cb29a43488e93076a039420984151efe17ec073410780de043446e40ef80de04346fa80ee813b0a64497406f80de027400c801512d2042400c856711ba0d2c1888be9108e3204534409d9bea04244b4888f0032041c52c406f813a011c084888f12d200640378f7103ed027653481090032057c00a93bd12d2006400a856106962fa41b5809d03363afa0afcdf502124e2400c89690b8e223a0aac6910af606b435d849b1d2613d4209841501ca039c73485fb2752316a086c38d0afe0b0435d8019002a3d7c0864139803221b44a989d105c21c02084c03d148903de00c8df5002903163878aa88173221414c89ac813b201414c88a680c74e6c9e08feb089500f603190b7003200f40b14095803224a46fe8a6880ff006400a8003116d00f603181b5007901de00c8015229a22a201ec03d06b6018c3719106807b00f40c7806300321b8c55a825f14d2061c6fe8c8302b6238a031c03d031e00ec0318077005e279401690f705d22ad45038019115a24f203bc03d005a018c87b807700fe2ad4492407f803200f4016806321ee063c01d81210dc62ad403f92651ed2135c62f407f956a00f41a0871d1c0a085403bc019007a37f4016806321ee24a2031c7990702006401e802d00c615fc59d802f0a0e37f447e83230dc649942e2858b121219fc3d782b1061a0dbc0ae875880c700f455a8a690a0e00644f28969111e0dd48a3403d9cba006400a88dc806b43dc0fe4019812a00f4031807700321b74505896906be00bc5a280b9019a0e2404b8689235e00d49738b6080c701dc04a801900c61b742c0888f141625a44948097005e2404066815f14d2158c53184ff08f201fc4db808ba40a4fea03bc095007a070c0628251013a025c03b80950dba29642a3808b12520424898815f01ee08bc534410993ca007431a8ef309fe021c8d88a62811701dc52c808b018b094404e809700ee025436e8a5927360314084913103ea057c5348a2b02aa28ea084c09513ca00747658635136e13fc0a38a3a818b01dc52c8251039a018c2c08ef11251022e1b5865504a101de031809d111e025c03b836b01160d7c6fa855b027226dc0e582990211022e03b809d00c6025c04a888f0dba24a42a4808b136e0ff406289e502be08bc07b40c580c60efc447408b80ee0dac031855d111d01de031809d012e025444786dd00ee0d7c6fa855b027226dc0e580871c9e2794898815f03ea28ec534817502aa28aa03bc063013a025c04a888f0ace1b74494844b00ee26dc1fe808b0c6a16144f287af1c0a4644515821d0301022e04a84ff0a0a093203bc063013a025c04a888f0dba022c72789e52262057c51d807714d1025604e86dd012a3ddc4b44095813a03140b38063111e025c36e8047012a05d466389e507fa298c27f883a818b027436e89b71c72018c04e888f012e00744f280c51d9624a480f8a5882cf4ad404eca0b0033006404e803c81870494490409d813a018c36e88dd005a030c9ac89690ace059c4db83fd23b605ec28381190b3e28aa0b3c063111e11e406186dd26b225a41ad910713ca018c44782950ace2df2061c019013a237401686dd12520d4c1a087210eae059c4b481af01862794883833103860904534857d02fe28ac11a866903aa298c58c81c083ab3a4c35784131915070e03188d08187018c44789290dba166c0614167813a237449483410e3a3814031888f0dba2fd498d89e4813b018c36e888f013a3f8487d935914c60df44b489e50ace) (q (ReplayFast.packedGroup 6 0x19a4069823510fa20a2016c047002a00b401e80190b9a084a01ec015007900b6016806e808f0054002807f003a006444988e10a0e030200ac019002a033400280350116223c01d84ff003200bc522828b1eea25a453180a71455001600c8005008e159401a85490b0e1ec43878341047900d601a8928808f0064002807f0a9202945678340800b00640288005008e159402685490b0e1ec438783410aca00642a485870f5e1f9c40388bd229e41d41fe88a8809b011c0318051000a00d400c88991212013453480c5006a0c341b9856500321ebc3d98e050fce1c6c6df86c711ca19fc0cf936c808f014400280cb00fd001600c803b012a2e143d787e7000a025400c803b170a1ebc3f38e05002a011c017801d01360a741ac8a2f2322017204dc095003200ec5c287bb0eaa007400c8a49062628ba04ac07f012a006400a8359005e0a7493980c6812b01fc01d80350032244c145890880a3026c0288095019e152400c85650b0e1ec43878341005e201c8a78eb31151033e02880950197007400c88e1112611e45ef4095813601fc01a802f019605fc0288035012a2262066ceb3005d032e1d288e480a3014404d40c7806a006440d8b7111c90316191858a814f05ac76f81e680df00d444b4063806a007400c892300de018c2b285870f5e1ec43f3870f018a032c98980a6818b00d4031806f1212248401a8923003215942c387af0fce41d401d837316ca1ecc38d87b10e1e0394092817c80df00d4491801900c615942c387b10e1e01bc1a080e5006a248c00c8063005e005402880c7003200d449180630aca161c3d8870f113601be0378a69006a248c03180c5005e244c1d2817f11c901be01a892300c6031449084cf00de00d449180190aca161c3d8870f0f5e1e5c3f38e05005e125c07289131eb2041c28b90ed1c0101be01a8923005e006400a806f018f0db406390ce80df006400a8035005e3acc4894063803a01fc031803b00de2992031c07f00c6158c065c3fd007600d400c85490b0e1ec4387834125364c4c221914f114903161b6834b0aca00bc00c897f219e3afc33f8643052216e2031c01d003237f4031407f806a0332031c06f11a9017693980ce80a300640178eb3002900d601a805d00a2282a01ac019003a017401a8391062216049314035948a00d403f805d005a039c03185070a1e29a41fe80c501be28ac18682b112d226dc0658a5281bf00bc1d28968819736fc1a8930901bd018e0658a4500fe017400c8063145601341b98a69018a451c4b4406381ce032c522807f00ba00b4017801900c62dc44b440e780ba063c3a78a4506b600bc1be807f00ba00b42ad8051031e006407380c51fba1edc53481511e42430c7ed81e10a66193413a90b11455039e4b480cb00fe00645b840dfa5de4d8496f40cb948a00d4447409b803a006459b407f819635f4017406386b6026a02ec05d11b90186150932080bb0174030807f01ee018c0178019002a3d7c01d80df12ba0db400c81bb14124f6206fc063005e006400a8f5f037625741b6802f00323adc063c6432681018e07b802f003200547af80df0376018c06340df8a8e25647f0894e818f00ec2b0802f003200547af801d0b121ebc3f38eb31285018e0178019002a3d7c031895280ff0074030802f003200547af896a80c303dc02e85b700322b8c00c85c7035200ec00c8015005e00740968479017e0e7c192837103a21ebc030840f14722884031c29d1ead01863c685610e26136457f405d847a20140178019002a3d7c4148063003200bc0d6801500763d7c7598061018e0db494080df00fe4ebc02e8a2a81bf00ec00c8063250200bc0d680151d6601842b090a901ce37d4928885f01be2182073d0a90d6e158400c885309fe0682063c85110424944940885a80c3006401780151ebe031c031405d803200541b081dd013242f403f8559005e059403082110cfe4f6402e88da818f20a401d8019002a00bc93381368077006400a806d07f900be4f28019011613c4073808b007600bc00c80c7021224a2063c03b01de007406e80e7005a022c06390f7111619142838d2081df007406e808b003216043748cd881cf022c00c84f1015a2372072c8992626234a037c01900dd03168b881be81830ff41e0406f818a4c4a01dc9e5018201bc036803b127a03bc07380e506ee030400e801903f6335c3f58bcb11c504263928340820f00644728dfd12c903be037806d0076030449e80e701ca1594060801900de03bc01a895281df191408f40e780de030411940e5818200744b540c193ca0064701806f00da00ec06080a501ca007450640e5964a0d02060c0c1019b007449540c18032380c037803500da00ec00e80c10197007452340c1814a283400c83750ace0d2c1888236814b01b400e88de80df007400c806f078e209c037c9e500de0064278808b803a29ba037c06f109101fe00c8feb002901be00c8e0300c70074448403d805a201200ec019003a00f4001809700c6007401e80970032000c036804704620d7435d838b240e16040f7805b204e0a6c71592a700de492c77f92fd0c5e10cc14286cf08de05a40608e1e80df006401e809700da0074001823106ba0e2c02d829b1c564bf477f80a502d20a12031c0cd0115007600e806d007600f60378a0a803b01bc017806300a2) (ReplayFast.packedGroup 6 0x11dc52941e1964e294a0eec6050795076e7898f4483af154c00c40558032180c02a857507c5064e5ff8193180d061602292791c6a06120eac1fb02b644820e8c2031d16412c2158e9283970f4c52941c796ce071c5ee824517d5071e12182471a8d070e1d88a528383154c86c41bfa83200620ddd0bb003106e65d48018836f2e7c00c41b5a25a00620d3c08d14b10686293940a833f2ed45d784d3177106762698d0883370bf400c41899e8a00620c0c3cb0f9e0f220bfc12d003105f62ca801882f715d400c41758fca00620b7d089003105ae2aa87e3073a4a2402181e282d3088c1444167892a148a0b1c31314150586207842682bf421c0a7415d803a0eaa0aac5eb1f41048634d841f1896065463040c39416048406140a58bde02920a8c19719c5051e3c08596828728cc046890c82770d7415b867305b504e60f48a58826f0794523413598fa2c04690412d8a4e1dfa092cacb1fa5047e2948612822f40d47a241158aa619bc87340c38186282a086c067009904261ad8cb6820f126c251815081ef19e49ff40efa74e2d5a074c6e71eed039e08a854081cb04541a340df802a204c53440d7910614c479f40d38b4e2c6a067c2a113c903360ad815d1291032e19f820305b1031e5528018818b102c56340c188123ba2055c1970005029e7448096814b0bac32b81610d0a00043ee874b1df5028e68e84d31a0d026e55280468007000c3bd40978006144a047c0030a21015e1aa81b6800b4d0414d809700ae023c195829b0a7e082c038861d008601e403980930009015e14d80972682015c545822904b1015e04b93410536023c195809b0cce015c73a409b812e4d0414d809b0a7e418412c8e8b158607a4525409b8bea14fa002c20b1e4e0e0c0028e96812f025c25980a325ca14fa04bc53f012b01ec07a932c811f08c49aa8e32811715d437a407f869e3e8c952407788161f92037c61d091901a62aa916e80c74a0c97c405d8802255a028c88f008f291400a8a690032155401a804722aa454c5a19353065241c405591cc808f00d400a8a69003215d42aa85970dba25a454089b6807b10e482a403b9026006201ac01514d237d400c85551e8a394c006800f12f6123200fc2bb1095005600a9123003100565058019002a447c00f80190aaa436401a84b5007a29ba01bcf95099214bc21c8594803f006401b8df5002a045c36e8035096a00ec5228015022e37d400f403b8076292201ec03d148900de00c86dd006a011c02887cd00ba291400fc0371456188c04e801e80bb00640238035096a291c00a8067009a00ee44989bb053200ea028c019002a00d4522802f00d200f4026c5791a59011e00c805b1ca500f6515862312d100ee517825312d900de432886b105100d600c8037002a42bc2678034806f006401b8073217100de00c803b006e01cc01e403b803200542678047215e00d601a87e320e20cac01d4047803201cc6f2802f0dba00541c190af0aaa133c105805b1ca618f433d80470522089402691cd01ae09f4195823b060606c410b86a30d4e177a026c56b051e190c522834b06da37e436440478aaa19ec5a491cd1dfe0cac01d87e2807b12340d3852f1e7100ee8339092806b4dcc14f40158032448c00a89bf003212d48918015006a2a941ad911d06f6283c49f8bf913dd00d601a8019096a155489180150076436401e8a0f2562261201dc03500320054023804d006a00648918015127e27ec79e803a809b448c7298df31bea0264007808712f624fc4fd8a05140602f414b8e0a808f006425a9123002a283a01ac0192246215c00ac015006a011c8578aa50aaa436425a803d1396274c36e89e909ba007a023c00313c600d601a8015003242bc552855521b212d436e8a45052e00f4537801f157d00f67838e531be6026401e800f12f500f66fa848c806b212c01e80350aaa005485790d9096a219415d86dd003e224a01ec015006a2a944374037827600dc3f1403b86d615b41c880bd052e00ec0438df3241900ee05e8b39052e370436e863e806f05940b781a4806b000c446401593ca00541a58019111e00bc2b58969017a2ce436e8b5912fa2ae2017c019096a29ba00ac9e5002a29141ad802d20da25a4322808f03ae28aa016ca45003b1b9c00cc00314d9005600a8d7314dd00560018a43096a2922002c6992469000e045801d06da001404b803b003200d42a4834f005a000c83a86810fd61fcc9ec870f0eaa4f14074839a8007001400c8003012e00540e38a2a805b007401a834f0a92022c1b680050032000c04b802f046200ec01690750fd61fcc3878755278a0e6c04382911c5500b600280970032000c0368015038e218a00ec0050032000c0178cc7148900564b48019000a025c00e8015006e00ea00ec02f003200140018231198e0d7400e85810dd22c1c5848a94802b00744b5807f0032001404b806d000600bc663801d11263dd45244005941600d400a80050a92006411e850706821c3c3d8803d011615942c481f906821c3c3b6808b20d61c7400c81fd005e12141dd8a6925be29141be82a520b600b433a8671047239e44b4403d80da1d3a016c3d927e900560028015005a00d42a48019007a011c1fe80771f6e0d02023c50711b900f62a4801d0032201c283850d0a1e0d04534888710f61c8424d92df0eae))))) (q (q (q (ReplayFast.packedGroup 6 0x21c88c8291018e061c15080cf01c203740fd813481c302f4075920281bf006407080de800b37d400242ab8baa0f3a154c0eb154d04a635f8343068a0cc482b8128854b128c5b9401f8a32007a0c5c18b111d0a8e83683ab043e0c0214fc21519c509c637883cb04e212fa14ec4dd0495089e37383570cf20acc70386b5044e0b6a0f5c04503d50a5e1b4831115310a561188e4105090a4e14981a104823602149cd6d040235c203cc07900090a2e0e58d7684df12ec826426d8aaa0ce41988a01073908f6776871484432d7400c41eb8aa201d42e5911a83b7179400c41bd890e00620dccfcf1f22169c0ed418b847229620a4cd531b6a00e461840838652427203dc08300f6113208acd611ac608446b341119dfe39ac22641058516441a081c5ef04dd03e636e85910fb502466698cd1042a333a03fc07f01f229a203fc1b9148a01dc00c8575047a02440dc82a9052201fc2aa873d21ce1fec0818a591bde062c4b48a6f276a29e4207876b14561bcc0a4854b14c501fe4948091020a25a436e80ff047a0dac36e80770522298c53792a500fe1c741878e0514564be4999815704421332082c2a9274a024403b80190aea0a44082849b12d24ed43b5916d14dd041649482a9274a08f4048829112d24ed43b6870f254a298a07fd101003103f68108ce281f3041400c80ff1bde03e407e823d055209b449493eb136e06f439540f9847a03e4082867902220eec11a86df01fa056c267818f0122097463c41118032121c5e640f981f2006407f811481f303e426783e081f3006408282cb090e133c11e818f012216640888bed1d9a03e411282df0d46005c0f5815198a6054468241eb89a21f0a088c019090e08f407e815b01f231d463b84571809041611e80fd03720aa41488a4503160c7408840fd92d2024608280fd03622964149809103d50a4e15489b683d7006414981b114b203f40b781b905221f942cc81eb0dba1454136429380320e1407c8e2881fb24a400c80fd1e0d09c62d483c3083109b60dc8a4483bb09b42c8827103b90936126829319f208246834293846e0874679424d9a0633d41098d1083632f5c00c4093885612fa03cc29b0a7e06c41058093265e01e430b8814849709341258213048235da146c1cb199d0a2e1948f7c850f334c2688cce82f305e446684d509a232620c6c0b303190a0e1418c33186e084c6214283850630bc1208c38850708441178c3483e702fc4a941f183e20692095c12b19d507c69ff919d0db5005600a8a688277072c681409b81c2043414184dd00320a4404d828714d204ec5cf810d003215e414180e10522026c26e828714d204ec1c691ff215e39cc0f8822d04b240043c141f1821a0a0c00c829101c2137404d828714d204ec0f88579071a47fc71581f304521b842f14287a2aa4b4c9a9915306720cd48aa816d0af2010c926801304fa01cc0418e2b04be0474068413b821a146401684cf021a0a0c07084dd00320a44857828721b216640f7813b0aa63e0c985926c850f43642a98599094a42bc143809f00de178a143d0d90aa63e0c2cc42839c320062086c10d00310a065ba89b684ff00a4134427d80f63bfc7ff80d88117022c00c427b8dea006213cc4890031012e06d80d900961682137c42905e21f5a0eeccf904de347207ec0190aaa15e408180fd107905ce2ba85510b2e126c9ff84c50bb21a8c5c381dc829301dc5378573093600642ba8a4506d6154434c84f51066055c0b988dd03a638143b58279141639dc0a4900307f63a8213cc0190aa229143fd90e481632fb40588e4a84ef120c7644273895a12aa0cecd23033a31fa134c2691a0e34741088cf884e309c411b82411a1d09c667b820119e909be0d08d1084db349c68082411a5d0606014818084d7072c682426984d208bc1208cf284d334141098cf684cf422c12fc527206a42045b9425b9a3a135463d42538aea16642cb8401246d094601483c9049f154499f412d8aea04b41648116849b35c46bc82111b11092e6b7822f1ad5028e0518c7a848f0f941db408f87ca023a121c3e507ad09061fb8a52847311f4529423787ea294a11ac50914a508ce2808a52845f0fc4529421d87de294a10ac3ed14a5084e1f58a5284230fa4529420987ce294a103c3d514a508061fc8a5283fb17a43084115890e0452077d05501dd055607a826a807300e40aa409b81c2026a023c0e1008d07e615486c483d74fcc0f541b18b6206c2089c4ed0225032e19880ca8183173c06041f78aaa1f8c01287e08297003c0a541f597da3cea03bc019096e110437080770d22440484587e5028e40d40298e87115e1aaa0d0c3f314a505c6235851f08cd01de03b8018825732cc66180a51a6101de2bd86910dc217945ce81f70d6601dc0fa8593034205c409541f58d221b84359807703ea506424641f78d221b846e1833306521acc11482d883eb110437086912116051c5c88e23206901060208c1514a6306c1f49021182d010652985cf0452088c7d48a77045603046068c0f0aae305c6088c130be2010460d83ed18321fe47e88c1f17623c8c39a86511df63d84103801718420984353801912fa165a0f4c68b20d1079e2cc801883cb120c00c406394de018c4b4403182161b9c30e81a303ca4c3c01892c283cb031c4098109030d051e2ba814683c7) (ReplayFast.packedGroup 6 0x226039819b006601b420d82ed047200e4115822919ea070c65684cf031e02dc21180a1014e2a4201cc0730472106c176805b007202247d8831e811301cc20d82ed047200e402d8dd51b6208447d88dc6807301cc11c841b05da2cd4019819b0072025421181d9063e090473890811aa636dc0448d90807301cc11c841b05da01b410d8cad029200e47388213063e08446e34039883608f412081d91bc2356c01c8c3e847b106c6ec84231ab230f401cc0b7007208fc5f241499b6a36cc6d8831f1ce208f40a4421b80e608e420d82ed04360894144826513b6070c6188d6d0136183218fc213045e09046d240c9871e032218ed3a52581078e0f1888e8637075c0d98e3085f32964239888e85bf0d3c9da42ab89360c2a08bc1a302f601b40128fff03be0be49a9815280670624155826d00660c6c0f382ab0d4e068c08b42ab83ce0b7c354826d0312075c155831b83ce1b740c4807303b90b7e18d818903ae0b7c0f7863c863705ec0f3817f06361a9c81084f4863709b40c481d703ce0aac36e81dd034a06240eb826d0556103427986b123c644d2019c0331d210c5605b807d1bf505ce18a831b042a05ca18dcd910422366218cccf71a0a082468743178526362218acd9b1b3a08246c9424f9476070c52c4213842636bc6d3821d1b75084e1278dc504263752127c209046e3732113c3110936068c1274019844e00620dcc1b9003103e607c801883d707ac00c43139bde00620eec1dd0031094e12980188303060400c425f84be0062133c26700310c46a068018861b2dcc00c427784ee0062127c24f00310946128801886173fd400c43058dca00620e0c1c10031012e025801883e307c400c4031806200620fbc1f7003106160c2801881ef03dc00c412d825a0062181cfef00310c0636d801885fb1be400c4147828e00620afc15f003105ae0b58018822f045c00c42fb972a006217bc75b003103a6074801881af035c00c4125824a006217ac7830031047e08f801885e71fec00c406980d2006201bc03700310bc68738018809b013400c42ef8efa0062174cee500310b9e3e8801885c722c400c42e196b2006216ed0cd00310b6e86c801885b3189400c42d5965a0062169cb7f00310b462d08018859f423c00c42cda2e60062165d11d00310b268388018858738a400c42bfa116006215ed08700310ae685c8018856342bc00c42a5a0f2006214fcfd300310a6e3f1801884db3d1c00c42579e72006210bcf170031083e2a88018840715dc00c42018af200620e9c6e1003107362cb80188393164400c41a18b1e00620c1c555003105ce0d08d8e82730bb4094c1291a06084467a4129842a0684679410b8032163c1ee829f19c9042606380e79a06080468340c7842a08bc68840af818e15c405740c780322e7c0738e470e3a031c7028f5914d1039e0e68119019700640c78c4904ba2fb424f824e818f1c7470293eb14d502be00c836b0aea05cc08c8e470e3a38140e981571f0d02668788018806b112409c402b8032032c29983450a7a14e4295859701f2122419c80e700320ce4299852b0b2e14f41a28539116203e424480cb073a072401580c7021600d414d809923fe017c08480af20823c82057c0190a5614cc1a2853d0a72165c07c86bb11ba1224057410b8032031c299852b0b2e0d1429e853901f20ce4458848901960e740e491cf239a0abc97d93d11c52042c00c83391c5214cc1a2853d0a7214ac2cb80f90d7e0d0c35e86bb067e01cc2008407043e4d7414784c31c76192c35182170c1e060c106410b803214cc2958597068a14f429c80f90196080c19f912305b604a435181832606100410640c7803214cc2958597068a14f429c80f90d7a1afc4588489019618541ce8203067e08b40398401080e017c06391cf041e4d7416d86770d46042c2d1420f8d7e14cc295853909861a8c982810b89ea083c53484dd1539031e00c853d068a14e4299852b0b2e22c446e80cb073a072401580f90912080c1a183390d76095c04c874526b609b48208f2125fa02be9818a69015e031a073cd970076223a065c0190a660d1429e85390a56165c07c8073003214cc1a2853d0a7214ac2cb80f904060cfc073840101960b6c012810b1d9a13dc158410b84060cfc33c82da81cf006429e83450a7214cc295859711ba03e4200840702164ab4073410b8032237419c930f004a004408582a5140229a4057896885631a8c106cac514d1039e0618a9e815f056c559409f9d0e3dfa002c0191be60014107820b0572083415880e70d4216c404f8361015e086c6e940e780320d842aa81ad0d7615dc0738314856300141b082b10866086c953420d8032001410683612192088c10d86b120a24a9c2e98099015e18e42d8810926e90ad68688018800b0a6c002423199ce31c42698ce2800b00641b090c904621f442aa81c925ca0a141c5801905721f4486483610aaa0724972828905760ae400282b514d23fec56242bb80923fda15cc019000a0ad486480350aaa15d415b8025020e13dc7878f44856f00641b090d0856b0064864803506c21f442aa8b1125150ace26a8c86856337cc00c40098012001c01189168213245c0118745016903ae0b690c481bf02345e2403b8032042401d40c781ba036c0fd81350216061201dc03b14d2006406f88dd20e6)) (q (ReplayFast.packedGroup 6 0x3ea2043c05102f6021c17882ec810f0194136405180ca01448108065049a079c04386dd03b9028603281e6812b0c5c11b8d6e810f01940be817b1f9d01f609a8ac52241019603e8065037a09e401482ed079606dc71d407d80fa0294043810100fe08a412c828080fb01f40324087837a18f413c81bd00ca199c7b98e75071601fc54587a30baa0294738829480fb09e47d940658142029c056806d11ba06f413c8e8b00ca1b74080807f00fa03fc0778437050101f6534823504d501960568029020201fc04a80ad0142029c05c8065037a09e474583cb079239242d4820f04b22dd4057892f040205bc4b9808709162b2c24f807c810f021c66240af80fe06f413c80ad1d160404724825916ea0a944cc83c9012a028405380b900da237405782c90626245c19483491416225414b8972815f0a944cc81bd14b209e405788f2817301b446e81bd04f2001c1e480b9093612e40658007001e011409240b984f206f400383c9041e00341e585d90202131c7248e8b055a02e40d0827115ea0326578822f15d102e66938d0d1a5e2f6c65c873f1a6902b605080a7012a0292053c2791f21028605082791ce206f42d38095085e029613c8268814301fc05080fb1989028607d807f0512279204ac09501f6088c03f8cc513c9025603f80fb02d1021e79482c280fb03e40e6407b9cfe223a033cbed1dc5015e11a83b300ad016e0bd820f0b95015e11a81cb1b8901460948318807b00cc1e8817b03ae09ec0e6803d0dba126c302831105b20ab4028403d80b6007402b803307a2016c01e808280af015c02dc06d012e079a02bc03307a200f41348223099e1a9c354801700ae08ac11480950229015e0bd806d00660f4401e82690d4e13d40bf848d08da068c35482730dba2cd40b6815726d201dc4af861b0c2e16cc02b86431cea48949118893144a021c0934057a07e02e451e403d806600a406082ed21ba0f3482581d7031200f402b85e7045e16d43058caf17a6460468f40578b6a01dc71d841b196234a45ea8d2b04923c8c31087390f9618ca028c17b1fae13b418d4039803a0732019c17b0066075c0e6801d007100ce019807300ce0f2c1e488bb044d00e6019806d00e6016c8d08057018200e4028405784da03fc24d848d08560b8a028c03300e62cd402d806702f601b417683cd2096075c2d3818905e600f421582ad0d06004c36885fd055e4b1201cc03900b601b4735807b00a2015a03dc05b00664684039806702f6068c0c081d70312073407c849b022603043de86b080af05ec036803901b6016c735806704fa02ec03b8033234201cc12f812d04ce069417987f903a2123407c8fc7055a126c06880c1079a38b435885b50cfe420402b821f038e333c447807d1f9226e202bcd07197a338c0fe8c748073016c01991a100e6019c0bd806d02da454c3e49155025a0ca424d827d03a21ef41648117249900ce039805b00ce05ec03680330072015c8b88fff02da454c8aa81e904be0ca413e80d90592123403d80a10d2a420440a80a50539028602b915500da019c7ff805b00e605b412f803322a60ca413e82c922e201dc1798339166a180408e924d007211b407e822d111e0a4405d8a6f148a24a41a792152581015e03b8039006611b40398b3500b6019c0bd806d017a03ac0eb82f3055a029c08180ad01a609a48408f910d6216bc2d380c90cfa044481880a100261b4423d831b082a0f7c23084eb010e069408c829101e61c2c49589b90e1e015a069c0ad0206016c0758073006600e405e807702f6075c17982ad014e11b459a806700da034c8408e711f221ac42d785a7019219f4088903100261b4418d84eb24460694043811901fa08b414880f30e161c343878771063a244402b899881a701cc01c8268819305ec0eb842d0d06004c0d9831b094213ac06981a526ea38b477e80c8820700e405e806d00a103f60bd86b1227e0b5c06840eb813e00ca05ec07300da00740ae80cf0d661a540758f4b014225a405e888e81d701cc13440a782f6126c185812f027d02960bd81d7039a089492680eb02da045c35184fa8143305460d82411839027e039809d80da123201cc0fd0072088c1158073013a098481080a1197a027c00b40a182ba1a9c07f82bf1a1a075c5af824e813f133c33f82eb0bde08143a387a50d0a195c0a386a91a11027630d86170b4608ac0ae8223045200cc039805b00ce05ec267809d03921a9c354809f002e1a0c00981b301f212842d98095014208ec8468cbd1956029468440a180da13742508073102a123204acca91976029466d403980721a943549021028d00e601c90211b5100e604a809d045618bc2378223045200cc039805b02f6133c353809f01f2028481080388143133c6c78d4f1b2a13ac32b81031921025630d8617044608a4019807300b6019c04e80952042363a04ec03300e601b404bc2bf03ae123204ac5a302f6133c0e486a7013e1a0c00981b301f212842d9823b211a00e66a18d51014a36aa019c03304da00e408f830314b1020e04182688113007435940838d4e13ea03ec09d12a500e6056807308360bb403680670066066c0c78239007208ac1148223195a33d40e18089047e020c12c8a9101664cb404a807d062a1cec14281531cf6339404b8c3d1ab231a416289bd04c635fa04bc4cf012d) (ReplayFast.packedGroup 6 0x80403340ab80a205ec1008067040205ec297906725da029e028817b040214945f6906704ba004405a40a582f613bc74f86b281431014756409d803a0702038c05100e2223a04bc051111d0256516830f01a5024e1a78a44811f00dc46e40258042179c2dd8ed5205a1f041608e5b004a091c011c50314d1002e005802303ed01c64dc8299148d014603880508117064c0cb819517f501be46e805100ce09a4111822914d208d403780a505ca0c1c64d8c951926321464486a500423db43298ca480df0144534823504d2088c114822b030e02bc64d8c95191e32146448209040e00842e48c9f00de1d0c39b87d520722a446518bc9047e10ec9b3406f80a2405c0d5826113d501b60d6843905920a6c1af80930279016e01b81f28073075c01c403d85a21082019d3011f110096083830c800701cc001846d00da030423682930129000e03680810066009403680810066063c0018d66806700cc2038cd0806700cc01e8fcf14d20a2c036803d1f9e016a019c06d010200cc04e8d7f1b02022c1178029079635d42d38308806701b4040803303020f44125406d80da023c534803d012e01bc6684097807a01b417c408f811e133c831828c811f102c267906303ce1a9c1438016811735fc6b68d811aca02ac63140818346004a001cd611ad2000c630404181ea339a009c073002500fe1a782df258225aa009c01307a200cc7e7401380da0104246803d14d2004c01f806d0082123401e8a69158a0694009806d0082123401e8a690392068436e82ad04d2028c064842b0a82024c8864041802601043538056808301b409680b914d100fe3538ac480270104009820115a5004e03981e7011e075c0e68203012e00fc0408fcf14d2069404586a50456072c0408a69033a069404582311a0a08cc532801304520b3c63787f9058e3f440e38259130d00fe04081e708da028453481cb014e223c4b48291007d029e0408fcf14d234341188b5f006e291204bc0811f9e0832047c1e701421232020c0a10082020601982bf07a21e22020ca690082029c359404180e606947aa808103ae0b6c020808b84d23f1c35a404181b601cc2108040810301cc15c4037806e085a025c2f903ae05f201bc073006d00fe1bc9256806f02740eb82e900fe00fc01b8fcf00da0574040804b01161084141408b80fe176400e86b480970a840ae403f80fe012c01f8697011100fe01b807f013a3f3c134802b02ba00a41e6842b0026022c0d7803e8117057403f82a100da057404080371f9e108460b8c1d045e306a01fc1d704020b341bf81c10a8200fc1d080e4809701fc04e81d700da00dc025815d05d2020400e8fbd039a440c045852f0bc60594151804503461fa418587671629022e19a832d0595020615080da80ff08ac0ae404b80da0c140eb8073091900fe03f808104ea012a01bc03700a2007404b8216806f022c01b9171007a00fc00e86b5043202f201fc03307a205ec107849b01fe3f0c18881a31e6900de0ae80c5042d00966698c4d19aa02ac66640138026083c59e8727080e05f2009c141041e2cfc39383c5004a00fc00e8b3d249619e473b80f71d4206940be822503de16fc01b86df092a29a4837867f02ae01142368013162a02ec047810d03e23d8c32181cb0ad21e6c0b8408f80a21374669805b999e08bc66a403f841e2cf40e640258452492a007c0fb00b6003c0c78c49004a03f401f84cf04623c3c07a403f98e203e4205840119d2338c01f85e7011d03f663880fb00b6003c28180f90816101c2008ce919c2338c01f85e704861e1c3e38ed481f701c4007408f84861e1473d808e81eb31c411884d520422af407a40f985f2339202dc00f0116079402d83bb14d231c411884d5204203d62ff801680b7003c13d808b040229a4281895f02b631c2007c0f503ae08d4028818f14d205ec0be805b189200947c48f0f001e4c0467187e1042219aa07ac23500a2063c07a805b14d103d6176806500a2063c0b980491f123122079c0c3177d03be1bd8f8a81d705ac0128f0128460a7a073c201284601d40ef800f030900ae198802a81b33bec1598d5481a72994495871f148d03466018dcb1859032e1b392be818f023c728824680af032c06380568197039c68240c1805203040eb818914d206e409d805103c5030601482ed0796169c136830914d201440bf825103163c046d640b983c605e205ac873016a0a6a057c0cd144e05644b140ad94d2029646e809182b625a2043d4250f7d01f60c181d724e10196032848c80a3021c7e7805100ca04240438fcf1a0a014403280579a3a0874687405180a23ea40eb80c100ca015c2f982dd1cea38f443b80f500ae01447d4806503ae0b7471e80a501ba06c4043906720c601fc9909249158a015c0288fa9014a3f1c03281d705ba38f404381b120ce037403f93212492088c2f98229196a39d40fc9063002e02440958245136d015e0288fa90362021c0529067044601fc03e80ad0512277c03680511f5206c404380a520ce02b446e906300ca015a056c06d11ba014404390630182019402181e704ae04d4056810b032a31dc10a8c74815b343c22a8d04814f418c562407d80da237403280511f52075c16e81b1010e0294833906304c2079c353807c814b01440608fa9014a14bc7ca80650d52079a052c05105e2))) (q (q (ReplayFast.packedGroup 6 0x44522402d812e00841a792c10ed61dc43f3870d214e279416a80bb01e10086028800108da012a00ac929002a25a404b800100220de4049923f14b2075c0e6817d005a025c70189e5263238143b58a81136e499c716816314550056494809700a20054537809903a601dc0ed801303ae29640468bdb00fa063200ac8dd004200545374021925225a40088a45012e15cc008809311ba29e459c8a2b13ca2a04010401583a601dc0ed8a69030e005201bc001006d01165348235009e09aa020cd270392343a01fc397012d00f601e836913d100f604b9241125500e604b870513c900de3d0906f03bd00d60b68012806301441dc4015899e0052015c391012900960e983268017017459a40098012002a00ec65d04dd00660158aee802f00dc0234015815e320a008c001003a0af400e931b00a2004405d82cd08410046000805100fe02240128015003a1ad400c82fd011e00441708037043200c41bf80e9075647fc1538016806301447588f49089e4af406e80d1111e24ec52c808d176a2eb45dd8bb31c7e2ee2012c025003a094c00c402580a2000400e801905fa0b84012859b016d00960008051011e005400e82d105c2009484b82a701b6048431680350072038c447402580020054047801d05a2006417e8024802b0004028801d00fe022435a801905fa004417080370062053c980814d05a20b5c71c926d054e01ac961810f01aa000401882d1003a0bf4170801514d2398c01e803f14b100f6028803c807f014403d819e802b000402882fd05f24c0c2108015176d00ee02884208073022c01f8c01032230aa00cc0510376000401c4011803a004434c80890456088c07740118002014404780190022007401d82fd03b600dc314806101ba29a4210823518120754622403b80760004028801d05c24dbc05b403b803a4dbc01d403f8116302201dc00100a2006404781db003a0b8401d811914d2223c537892912d23d64395870f241e296201dc00100320044047801d004b0b84012403581862f045de819517850096534801512d2056c5e48bbd032e2f1a00ac051002900660008051011e0dec00e82e1006e0b3404e82f701d20e9c0af835902aa005e0798015810a223a008c0510002009400e801905fa00dc02c801503b6102c9b78e4d002e48c417f801105220004028801d05c200dc02c808f00a2037452c842101a2223c0fd8a6f1cfe0aa2012c001003a006417e82fb008a393430e92311cc6095200cc051006e019a00bc2a10416041200ac001006e2fb400e82e103ea00647664011a6de381c98e400182f629a4028888f00a200440d0817b0002023c01b8201002e02941d5806700de08ac624801509821ad200bc0110342000410081e507560a4401d8a59054e033c4b48e7f01c10056000801103420eac01d829108da023c01b82010abe31240a78357220600541d3850306ca47444af40158402000401b817b030e023c0668c788023085c000c001040225a2000c051012e0094101801702ee05ec000801514d2080421091a51c0a1cc43b587f10022046c85581370a3200fa008c05102f629a4101801702ee080421091a50e5a1bec39786fd012e0044012c20314dd005e1018a6f00a2223c522817b14d2005c9408a811456008693389b6802f02fc1bc91b70e5e1bf439686fb0023000436e81e708da05ec534855f00e6072c0f084650d86148427381570025000601080010022015446e817b040214c4292852f1f9e2af420085ff1f72130c26290030b5a419c183801704ee035c21e92e9015208b200bc05102f6080400b4021a0420042000c011004a014402b801100aa23740bd8201000201a409888b91f9e408455e8401009217fc3208307002f0be40578c768003014402b801100aa23740bd8a69040200045f6818700a622e4758906f1d9a3a741f183290b5a2af4200925515f64b8c058803480030144160805502f608047e79021157a10042ff8fb9002e178412d8c4900820b5c9618eeb196a16f493787c10f7e1cdc32881ed0002008406c405791ba021c0a78c4900ae00440bd805300bd021e0288087056a0cb41948525038a21cc02b801100aa05ec100902105764b9414782af2639021e02b801102f6297c02fc3e30b5e169c33e4057802200960bd8fcf20422af420085ff0d610046043817b14d2004446e820114c602b48dd4011810e05ec534801100a214bc5628dad03ce1a8c35382f925ba015a008c08711ba05ec53482010a4a14bc0089003015a101c11a8c788023014446e8087189200940a5930f1f1200440f2932d014d00960d0817b14d2021c8c188dd18920804292852f1dc204cc0a280ad18f231d411a8407081631cc051823500be009486981ff18dd029e028817b040224a44478a59015a037a043c087014e08040bd906700a205ec100852f0616101c03340a7810e0804053817b17da237405a86791e7602aa05ac17b040214bc8338300810f0804053817b17da2374766808701570144100817b00b2054405087c30156065c22b8c128157115c5fe40a195c2343a043c17b04022fb40c380b5014206840538ecd05ca2374534840b02a21acc17f8a630a0633dc6608d1d010e1d7a053c0b50156079405340ab80a202ac0bd820120ce016446e8a6902a21f0c2818a62814306840f280a127de1ad205ac05102f6) (ReplayFast.packedGroup 5 0x25a000c0010399001e04b8a59011a254c02d8007148e0de4049923e800f025c03b81db14d228540e78af30e5d000e0008003030605f400480650802025c0018013001a005c46e8007002200544a98a2b061e003c67340158002025c0018017001223740068c49030605f40328007003231d42058c7b002a179c04b80510002060c0be840b18f6101c63985bb002e31e477592e51c122f140fb9167003612a4188801d100206740634021817e025a00cc0970026005c46e8159145500565c080968027000404b800d002e002446e818302fa0194003809908023e145348ac50cfe0244031400d8002060c0be800900ca001c04c81570802004c00690668027000404b80070012005c0c1817d00ca10040ab8099056e0a6c018800d800229bc03189690d6e15bc33f81a925f2296416c84f50e66059c5314009812e0004003818302fa005c010801904f601b4006809700a2005c0048ee2801b000404b8051030605f40e6801700123c3c041806e800f00445228097000e00bc1b68a590f1e025c4f282e705aa26dc05d829922121bfc8d44007812e014400b82d301d5000e0088015000e000c52380970042004404c81b700ee3da48de801303ae0104534809b11ba009428181428007001c00a8003004200344958013813205d40e9807703b60bd47b491bd1fe6075c66f86b900ca01cc8e1400d812e026c46e892b013206dc03b804100462482001c0970002001c00a8011069e000c13d8027031e00340d38a5924761c3c3b6925b00262b4c3d5802500e201e4516402580a2074c01280b317b5004e02882ef007d00360008051031e000c13d8021001a0bbc009400d801a025a013c015000e000c03988dc802700f452c400d85aa02ec6f68a5880070d3c010800d004e237401a80370006075c107804100ca04e2001c00100a2025c0018035006e004c1588021002202640be8065045609a413f8439085601347e082af27e618641cd80bb2429009e010818f006601940eb809914dd003604b800100a20084008809b11ba00cc03281d7013201c401f807915a628b40f583670055001e04b8015004224a4016809b008e237401c8033012e014401c809b004e00340038043103e039a013c09700a200e4032809b11ba0a443608f4f00ea00a400f8001004200640248389004e011413493690962088c30b861b1c2e242a019c00100a2095c01980a08073000404b827b034e296491d872315e602ec16a8038804f00040288e7115a61eac8228026809300040eb81cd04f61a9c02487d327b90126028800103ae05f413d81af04d210ac01485412846039c27681de805b0054494802d008f)) (q (ReplayFast.packedGroup 3 0x79c032800b14b2009c00a872b0e5e1cb4387870d0e3600644948013072600ac5158159000a00240148198800b003c00289b68017009c02380030dba007c0058929044225a401d8709002a1cbc3868012801729a400f8a59004e001c00c80250e1e02ec01d876d224a00b4515400791ba00445348077000600bc4b4801712521b7415f81e70016075c52c8093000e0ffc00d402f806a29a2016c34f019500ae30e933280530d7c87f402780a20be2012cded012d008e0b08096802f005c04b401f80a2007a00ec0510299006e91f8096803348ec04b4015a36e025a009c0f1012d003e14c8096801b023404b400981da) (q (ReplayFast.packedGroup 2 0x260da8002800f000c36e81d70001001653480030dba06fc5348047000e000c36e802714b2002c0078005044224a400680190e461c34004400f8dba02ec0108969044244947ef89291456055c006854f00320c3c39187210f161c6c01183af0332046409182ab14c500160238a69000625a41b580070dba) (ReplayFast.packedGroup 1 0x186dd0002001c005800511ba027c0044005841e298c0c18929000a140c595400b8102001c52c8183125200341078a63000a237400e850317a5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29947 : (runProg 6 (evenMask 217) (s29947,get4 s29947 0) p29947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h68 h80 h84 h92 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4713 u56 56) u62 62) u120 120) u126 126)
  have u81 := (R (R (R (R Z4714 u56 56) u62 62) u120 120) u126 126)
  have u33 := (R (R (R (R Z4715 u56 56) u62 62) u120 120) u126 126)
  have u97 := (R (R (R (R Z4716 u56 56) u62 62) u120 120) u126 126)
  have good : Claims4 f s29947 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4742,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R (R Z5613 u56 56) u120 120),Z936,Z936⟩,⟨(R u68 Z1851 68),(R Z7046 u108 108),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4874 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,Z6070,Z1190,Z1190⟩,⟨Z2048,(R (R Z7305 u16 16) u80 80),Z2048,Z2048⟩,Z3018⟩,⟨⟨(R u68 Z392 68),Z5117,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R Z1407 u92 92),(R (R Z6342 u16 16) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2244,(R (R Z7452 u16 16) u80 80),Z2244,Z2244⟩,Z3339⟩,⟨⟨Z558,Z5437,Z558,Z558⟩,⟨(R u93 Z1583 93),Z6580,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,Z7661,Z2435,Z2435⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1022 84),Z5679,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1937,(R (R Z7078 u16 16) u80 80),Z1937,Z1937⟩,(R u49 Z2682 49)⟩,⟨⟨Z286,Z4953,Z286,Z286⟩,⟨(R u84 Z1232 84),Z6180,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z2121 109),Z7375,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3051⟩,⟨⟨Z471,(R (R Z5174 u56 56) u120 120),Z471,Z471⟩,⟨(R u29 Z1474 29),(R Z6408 u92 92),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3454⟩,⟨⟨(R (R Z591 u4 4) u16 16),Z5466,(R (R Z591 u4 4) u16 16),(R (R Z591 u4 4) u16 16)⟩,⟨Z1647,Z6660,Z1647,Z1647⟩,⟨(R u49 Z2496 49),(R Z7710 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4816,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1098,(R (R Z5741 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1969,Z7148,Z1969,Z1969⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u39 Z310 39),(R (R Z5008 u56 56) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1307,Z6256,Z1307,Z1307⟩,⟨Z2182,(R (R (R Z7416 u16 16) u80 80) u108 108),Z2182,Z2182⟩,Z3211⟩,⟨⟨Z501,Z5246,Z501,Z501⟩,⟨(R u93 Z1496 93),Z6462,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z7503,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3498⟩,⟨⟨Z714,(R (R Z5519 u62 62) u126 126),Z714,Z714⟩,⟨Z1753,(R Z6906 u92 92),Z1753,Z1753⟩,⟨(R u49 Z2528 49),(R Z7753 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4842,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1148,(R (R Z5841 u62 62) u126 126),Z1148,Z1148⟩,⟨(R u39 Z1996 39),(R Z7227 u92 92),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z353,(R (R Z5056 u62 62) u126 126),Z353,Z353⟩,⟨Z1358,(R (R Z6304 u16 16) u80 80),Z1358,Z1358⟩,⟨Z2210,(R (R (R Z7434 u16 16) u80 80) u92 92),Z2210,Z2210⟩,(R u124 Z3296 124)⟩,⟨⟨Z536,(R (R Z5296 u62 62) u126 126),Z536,Z536⟩,⟨(R u93 Z1534 93),(R Z6524 u92 92),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),(R Z7633 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3582⟩,⟨⟨(R Z773 u80 80),(R (R Z5575 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1815 u97 97),Z6973,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2575,Z7804,Z2575,Z2575⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4750,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5641 u62 62) u126 126),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u68 Z1860 68),(R Z7061 u108 108),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z256,Z4888,Z256,Z256⟩,⟨Z1197,(R (R Z6110 u16 16) u80 80),Z1197,Z1197⟩,⟨Z2074,(R Z7325 u108 108),Z2074,Z2074⟩,(R u124 Z3026 124)⟩,⟨⟨Z429,(R (R Z5136 u62 62) u126 126),Z429,Z429⟩,⟨(R Z1411 u92 92),(R (R Z6348 u16 16) u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2251,(R (R Z7458 u16 16) u80 80),Z2251,Z2251⟩,Z3384⟩,⟨⟨Z562,Z5443,Z562,Z562⟩,⟨(R u93 Z1593 93),Z6592,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2459 u16 16),(R Z7667 u108 108),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4782 u62 62) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u84 (R u68 Z1031 68) 84),(R (R Z5696 u62 62) u126 126),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1948,Z7110,Z1948,Z1948⟩,(R u113 Z2719 113)⟩,⟨⟨Z290,(R (R Z4964 u62 62) u126 126),Z290,Z290⟩,⟨(R u84 Z1239 84),Z6200,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2136,(R (R Z7399 u16 16) u80 80),Z2136,Z2136⟩,(R u124 Z3089 124)⟩,⟨⟨Z483,(R (R (R (R Z5188 u56 56) u62 62) u120 120) u126 126),Z483,Z483⟩,⟨(R u93 Z1484 93),Z6418,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3460⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5479 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1656 u80 80),Z6692,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2507 113),Z7738,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4822 u56 56) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,(R (R Z5752 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1973,(R (R Z7173 u16 16) u80 80),Z1973,Z1973⟩,Z2831⟩,⟨⟨Z329,(R (R Z5019 u62 62) u126 126),Z329,Z329⟩,⟨Z1323,(R Z6268 u108 108),Z1323,Z1323⟩,⟨(R Z2186 u108 108),(R (R Z7422 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3235⟩,⟨⟨Z505,(R (R Z5254 u56 56) u120 120),Z505,Z505⟩,⟨Z1500,Z6470,Z1500,Z1500⟩,⟨(R u45 Z2333 45),Z7538,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3505⟩,⟨⟨(R Z721 u80 80),(R (R Z5528 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1760 u97 97),(R Z6925 u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2532 49),Z7774,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4850,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1167,(R (R (R (R Z5858 u56 56) u62 62) u120 120) u126 126),Z1167,Z1167⟩,⟨(R u39 Z2001 39),(R Z7265 u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2946⟩,⟨⟨Z369,Z5088,Z369,Z369⟩,⟨Z1368,(R (R Z6314 u16 16) u80 80),Z1368,Z1368⟩,⟨Z2229,(R (R (R Z7438 u16 16) u80 80) u92 92),Z2229,Z2229⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z543,(R (R (R (R Z5308 u56 56) u62 62) u120 120) u126 126),Z543,Z543⟩,⟨(R u29 Z1555 29),Z6538,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7637 u92 92),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3613⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5586 u62 62) u126 126),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1820,(R Z6994 u108 108),Z1820,Z1820⟩,(R u49 Z2579 49),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4755,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z970 84),Z5654,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7070 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨⟨Z267,(R (R Z4900 u56 56) u120 120),Z267,Z267⟩,⟨Z1201,Z6122,Z1201,Z1201⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z7343 u92 92),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z5144 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,(R Z6360 u92 92),Z1425,Z1425⟩,⟨(R Z2263 u60 60),(R (R Z7462 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3399⟩,⟨⟨Z568,Z5453,Z568,Z568⟩,⟨Z1606,Z6616,Z1606,Z1606⟩,⟨Z2475,(R Z7689 u92 92),Z2475,Z2475⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4803,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,Z7129,Z1957,Z1957⟩,(R Z2757 u56 56)⟩,⟨⟨Z294,(R (R Z4977 u62 62) u126 126),Z294,Z294⟩,⟨(R u29 Z1255 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R (R Z7405 u16 16) u80 80),Z2156,Z2156⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z491,(R (R Z5220 u62 62) u126 126),Z491,Z491⟩,⟨(R u93 Z1488 93),Z6428,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5493,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1723,(R (R Z6886 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z7742,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R (R Z5777 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u39 Z1978 39),(R (R Z7192 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z340,(R (R Z5038 u56 56) u120 120),Z340,Z340⟩,⟨Z1343,Z6284,Z1343,Z1343⟩,⟨Z2197,(R (R Z7426 u16 16) u80 80),Z2197,Z2197⟩,Z3246⟩,⟨⟨Z509,Z5262,Z509,Z509⟩,⟨(R u29 Z1505 29),Z6488,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z7588,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3540⟩,⟨⟨(R Z746 u16 16),(R (R Z5538 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1765,(R (R Z6938 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R Z7781 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3841⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4858,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1173,Z6030,Z1173,Z1173⟩,⟨(R u39 Z2032 39),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z2975 124)⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z5096,(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1380,(R (R (R Z6322 u16 16) u80 80) u108 108),Z1380,Z1380⟩,⟨Z2233,(R (R (R Z7443 u16 16) u80 80) u92 92),Z2233,Z2233⟩,Z3320⟩,⟨⟨Z547,Z5425,Z547,Z547⟩,⟨(R u29 Z1565 29),Z6552,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7646,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3617⟩,⟨⟨(R u84 Z921 84),Z5597,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1826,Z7011,Z1826,Z1826⟩,(R u49 Z2591 49),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4764 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z988 u81 81),Z5662,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7074 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u124 Z2668 124)⟩,⟨⟨Z281,(R (R Z4919 u62 62) u126 126),Z281,Z281⟩,⟨Z1215,Z6146,Z1215,Z1215⟩,⟨(R u45 Z2096 45),Z7362,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u124 Z3035 124)⟩,⟨⟨Z459,(R (R Z5153 u56 56) u120 120),Z459,Z459⟩,⟨(R u29 Z1469 29),(R Z6376 u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),(R (R Z7466 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3427⟩,⟨⟨(R (R Z586 u4 4) u16 16),(R (R Z5460 u56 56) u120 120),(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨(R Z1629 u16 16),(R Z6636 u108 108),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7697 u92 92),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4812,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z5724,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,Z7139,Z1963,Z1963⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z299,(R (R Z4989 u62 62) u126 126),Z299,Z299⟩,⟨(R u93 Z1292 93),Z6244,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,(R (R Z7410 u16 16) u80 80),Z2171,Z2171⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z497,(R (R Z5233 u62 62) u126 126),Z497,Z497⟩,⟨(R u93 Z1492 93),Z6444,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R (R Z7485 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3491⟩,⟨⟨(R Z693 u16 16),(R (R Z5505 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1737 u33 33),(R Z6894 u108 108),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2524 49),Z7747,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4837,(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1144,(R (R (R (R Z5812 u56 56) u62 62) u120 120) u126 126),Z1144,Z1144⟩,⟨(R u39 Z1987 39),(R (R Z7198 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2916⟩,⟨⟨(R Z349 u103 103),(R (R Z5045 u62 62) u126 126),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1354 u92 92),(R (R Z6300 u16 16) u80 80),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2204,(R (R Z7430 u16 16) u80 80),Z2204,Z2204⟩,Z3261⟩,⟨⟨Z518,Z5278,Z518,Z518⟩,⟨(R u93 Z1528 93),(R Z6504 u92 92),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),(R Z7605 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3572⟩,⟨⟨Z767,(R (R Z5557 u62 62) u126 126),Z767,Z767⟩,⟨Z1799,(R (R Z6944 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u113 Z2556 113),(R Z7799 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4864 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1181,Z6056,Z1181,Z1181⟩,⟨(R u39 Z2039 39),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u68 Z385 68),Z5109,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1400,(R (R Z6330 u16 16) u80 80),Z1400,Z1400⟩,⟨(R Z2238 u108 108),(R (R Z7447 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3328⟩,⟨⟨Z554,Z5432,Z554,Z554⟩,⟨(R u29 Z1569 29),Z6570,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),Z7654,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3632⟩,⟨⟨Z926,(R (R Z5604 u56 56) u120 120),Z926,Z926⟩,⟨Z1835,Z7035,Z1835,Z1835⟩,(R u113 Z2612 113),Z4736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4744,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5615 u62 62) u126 126),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u68 Z1854 68),Z7049,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z233 65),Z4875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,Z6084,Z1193,Z1193⟩,⟨Z2067,(R (R Z7306 u16 16) u80 80),Z2067,Z2067⟩,(R Z3022 u60 60)⟩,⟨⟨Z395,(R (R Z5123 u56 56) u120 120),Z395,Z395⟩,⟨(R Z1408 u92 92),(R (R Z6343 u16 16) u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2246,(R (R Z7453 u16 16) u80 80),Z2246,Z2246⟩,Z3341⟩,⟨⟨Z559,(R (R Z5439 u56 56) u120 120),Z559,Z559⟩,⟨(R u93 Z1590 93),Z6584,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2456,Z7662,Z2456,Z2456⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4774,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u84 (R u68 Z1025 68) 84),(R (R Z5691 u62 62) u126 126),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1940,(R (R Z7080 u16 16) u80 80),Z1940,Z1940⟩,(R u113 Z2708 113)⟩,⟨⟨Z287,Z4954,Z287,Z287⟩,⟨(R u84 Z1233 84),Z6184,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u109 Z2122 109),(R Z7378 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3079 124)⟩,⟨⟨Z472,(R (R Z5176 u62 62) u126 126),Z472,Z472⟩,⟨(R u29 Z1475 29),Z6410,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3455⟩,⟨⟨(R u68 Z593 68),(R (R Z5469 u56 56) u120 120),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R (R Z1653 u80 80) u92 92),Z6664,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2499 49),(R Z7711 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4817,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1107,(R (R Z5745 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1970,(R Z7152 u108 108),Z1970,Z1970⟩,Z2787⟩,⟨⟨(R u39 Z320 39),(R (R Z5010 u62 62) u126 126),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1309,Z6260,Z1309,Z1309⟩,⟨(R Z2183 u108 108),(R (R Z7418 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3216⟩,⟨⟨Z502,Z5247,Z502,Z502⟩,⟨(R u93 Z1497 93),Z6464,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z7522,Z2329,Z2329⟩,Z3500⟩,⟨⟨(R Z718 u80 80),Z5521,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1755,(R Z6910 u108 108),Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z7767,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R (R Z4845 u56 56) u120 120),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1154,(R (R (R (R Z5848 u56 56) u62 62) u120 120) u126 126),Z1154,Z1154⟩,⟨(R u39 Z1998 39),Z7230,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z356,(R (R Z5069 u56 56) u120 120),Z356,Z356⟩,⟨(R Z1359 u92 92),(R (R (R Z6308 u16 16) u80 80) u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2211,(R (R (R Z7435 u16 16) u80 80) u92 92),Z2211,Z2211⟩,(R u124 Z3297 124)⟩,⟨⟨Z539,(R (R Z5299 u56 56) u120 120),Z539,Z539⟩,⟨(R Z1552 u126 126),(R Z6528 u92 92),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7634 u92 92),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3585⟩,⟨⟨(R Z774 u80 80),(R (R Z5577 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6974,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2576 49),Z7816,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4751,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z967 84),(R (R (R (R Z5648 u56 56) u62 62) u120 120) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u68 Z1863 68),Z7067,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨⟨Z261,(R (R Z4890 u56 56) u120 120),Z261,Z261⟩,⟨Z1198,Z6114,Z1198,Z1198⟩,⟨(R Z2078 u103 103),(R Z7332 u92 92),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u65 Z434 65),Z5137,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,Z6350,Z1414,Z1414⟩,⟨Z2253,(R (R Z7459 u16 16) u80 80),Z2253,Z2253⟩,Z3393⟩,⟨⟨Z563,Z5448,Z563,Z563⟩,⟨(R u93 Z1594 93),Z6596,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2460 u16 16),(R Z7672 u108 108),(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4783,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R u68 Z1034 68) 84),(R (R (R (R Z5703 u56 56) u62 62) u120 120) u126 126),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z1951,(R (R Z7121 u92 92) u108 108),Z1951,Z1951⟩,(R u113 Z2720 113)⟩,⟨⟨Z291,Z4965,Z291,Z291⟩,⟨Z1241,Z6202,Z1241,Z1241⟩,⟨Z2150,(R (R Z7402 u16 16) u80 80),Z2150,Z2150⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z486,(R (R Z5189 u56 56) u120 120),Z486,Z486⟩,⟨(R u93 Z1485 93),Z6420,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3462⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5480,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6696,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2508 113),Z7739,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4824 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1116,(R (R Z5757 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1974,Z7176,Z1974,Z1974⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z331,Z5022,Z331,Z331⟩,⟨Z1327,Z6272,Z1327,Z1327⟩,⟨Z2187,(R (R (R Z7423 u16 16) u80 80) u92 92),Z2187,Z2187⟩,Z3237⟩,⟨⟨Z506,(R (R Z5256 u62 62) u126 126),Z506,Z506⟩,⟨(R u29 Z1501 29),Z6472,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),(R Z7551 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3506⟩,⟨⟨Z722,(R (R Z5530 u62 62) u126 126),Z722,Z722⟩,⟨(R Z1761 u97 97),(R (R Z6932 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2549 113),Z7775,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4852,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1169,(R (R Z5859 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u39 Z2002 39),Z7267,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z5089,(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1369,(R (R Z6316 u16 16) u80 80),Z1369,Z1369⟩,⟨Z2230,(R (R (R Z7439 u16 16) u80 80) u92 92),Z2230,Z2230⟩,Z3317⟩,⟨⟨Z544,(R (R Z5309 u56 56) u120 120),Z544,Z544⟩,⟨(R u29 Z1556 29),(R Z6544 u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),Z7643,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3614⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5587,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1821,Z7004,Z1821,Z1821⟩,(R u49 Z2588 49),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4756,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z971 84),Z5657,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u109 Z1905 109),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨⟨Z270,(R (R Z4903 u62 62) u126 126),Z270,Z270⟩,⟨Z1203,Z6130,Z1203,Z1203⟩,⟨(R Z2082 u120 120),(R (R Z7346 u92 92) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z5146 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6362,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2265 u60 60),(R (R Z7463 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3410⟩,⟨⟨Z569,Z5454,Z569,Z569⟩,⟨Z1624,Z6620,Z1624,Z1624⟩,⟨(R Z2482 u108 108),(R (R Z7690 u92 92) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4804,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),Z5718,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,(R Z7130 u108 108),Z1960,Z1960⟩,(R Z2759 u62 62)⟩,⟨⟨Z295,Z4980,Z295,Z295⟩,⟨(R u93 Z1281 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2158,(R (R Z7406 u16 16) u80 80),Z2158,Z2158⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨Z492,Z5221,Z492,Z492⟩,⟨(R u93 Z1489 93),Z6434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3467⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5495 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1733 u33 33),Z6891,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7743,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4831,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R (R (R (R Z5784 u56 56) u62 62) u120 120) u126 126),Z1140,Z1140⟩,⟨(R u39 Z1980 39),(R (R Z7193 u16 16) u80 80),(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z343,(R (R Z5040 u62 62) u126 126),Z343,Z343⟩,⟨Z1350,Z6288,Z1350,Z1350⟩,⟨Z2198,(R (R (R Z7427 u16 16) u80 80) u108 108),Z2198,Z2198⟩,Z3258⟩,⟨⟨Z510,(R (R Z5264 u56 56) u120 120),Z510,Z510⟩,⟨(R u29 Z1506 29),(R Z6496 u92 92),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),Z7589,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3542⟩,⟨⟨(R Z747 u16 16),(R (R Z5540 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u39 Z1770 39),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2553 113),Z7795,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4859,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1175,(R (R Z6042 u16 16) u80 80),Z1175,Z1175⟩,⟨(R u39 Z2034 39),(R (R Z7297 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z2976 124)⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R (R Z5098 u56 56) u120 120),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1381,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1381,Z1381⟩,⟨Z2235,(R (R Z7444 u16 16) u80 80),Z2235,Z2235⟩,Z3323⟩,⟨⟨Z548,(R (R Z5427 u56 56) u120 120),Z548,Z548⟩,⟨(R u29 Z1566 29),Z6556,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z7651,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3618⟩,⟨⟨(R u84 Z922 84),Z5598,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1829,Z7015,Z1829,Z1829⟩,(R u113 Z2602 113),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4766 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z5666,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1924,(R (R (R Z7075 u16 16) u80 80) u108 108),Z1924,Z1924⟩,(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨Z282,Z4928,Z282,Z282⟩,⟨(R u84 Z1228 84),Z6154,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2110 109),(R Z7363 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3037⟩,⟨⟨Z460,(R (R Z5155 u62 62) u126 126),Z460,Z460⟩,⟨(R u29 Z1470 29),Z6378,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),(R (R Z7467 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3434⟩,⟨⟨(R (R Z587 u4 4) u16 16),(R (R Z5462 u62 62) u126 126),(R (R Z587 u4 4) u16 16),(R (R Z587 u4 4) u16 16)⟩,⟨(R Z1630 u16 16),(R Z6640 u108 108),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7698 u92 92) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4813,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1088 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1966,Z7144,Z1966,Z1966⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z300,Z4996,Z300,Z300⟩,⟨(R u93 Z1293 93),Z6246,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2172,(R (R Z7411 u16 16) u80 80),Z2172,Z2172⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z498,Z5234,Z498,Z498⟩,⟨(R u93 Z1493 93),Z6456,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3493⟩,⟨⟨(R Z694 u16 16),(R (R Z5508 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1749,Z6895,Z1749,Z1749⟩,⟨(R u49 Z2525 49),(R Z7748 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4838,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1145,(R (R Z5813 u56 56) u120 120),Z1145,Z1145⟩,⟨(R u39 Z1989 39),(R (R Z7199 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z350 u103 103),(R (R Z5047 u56 56) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1355 u92 92),(R (R Z6301 u16 16) u80 80),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2205,(R (R Z7431 u16 16) u80 80),Z2205,Z2205⟩,Z3263⟩,⟨⟨Z519,(R (R Z5281 u56 56) u120 120),Z519,Z519⟩,⟨(R u93 Z1529 93),(R (R Z6508 u92 92) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),Z7606,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3575⟩,⟨⟨Z768,(R (R Z5568 u56 56) u120 120),Z768,Z768⟩,⟨Z1800,(R (R Z6945 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u113 Z2557 113),(R Z7801 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4866 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1183,Z6062,Z1183,Z1183⟩,⟨Z2041,(R (R Z7301 u16 16) u80 80),Z2041,Z2041⟩,Z2992⟩,⟨⟨(R u68 Z386 68),(R (R Z5111 u56 56) u120 120),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1402,(R (R Z6336 u16 16) u80 80),Z1402,Z1402⟩,⟨(R Z2239 u108 108),(R (R Z7448 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3333⟩,⟨⟨Z555,Z5433,Z555,Z555⟩,⟨(R u93 Z1580 93),Z6572,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),Z7655,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3633⟩,⟨⟨Z927,(R (R Z5606 u62 62) u126 126),Z927,Z927⟩,⟨Z1847,Z7037,Z1847,Z1847⟩,(R u113 Z2613 113),Z4737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4747 u56 56) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5623 u62 62) u126 126),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1856,(R (R Z7053 u16 16) u80 80),Z1856,Z1856⟩,Z2626⟩,⟨⟨Z244,(R (R Z4885 u56 56) u120 120),Z244,Z244⟩,⟨Z1195,Z6106,Z1195,Z1195⟩,⟨Z2069,(R Z7313 u108 108),Z2069,Z2069⟩,(R Z3023 u60 60)⟩,⟨⟨(R u68 Z398 68),(R (R Z5125 u62 62) u126 126),(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R Z1409 u92 92),(R (R Z6344 u16 16) u80 80),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2247,(R (R (R Z7454 u16 16) u80 80) u108 108),Z2247,Z2247⟩,Z3373⟩,⟨⟨Z560,(R (R Z5441 u62 62) u126 126),Z560,Z560⟩,⟨(R u93 Z1591 93),Z6586,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2457 u16 16),Z7663,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4777,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u84 (R u68 Z1027 68) 84),Z5692,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨Z1943,(R (R Z7081 u16 16) u80 80),Z1943,Z1943⟩,(R u113 Z2713 113)⟩,⟨⟨Z288,Z4959,Z288,Z288⟩,⟨Z1235,(R Z6192 u92 92),Z1235,Z1235⟩,⟨(R u109 Z2128 109),(R Z7380 u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3080 124)⟩,⟨⟨Z475,(R (R Z5179 u56 56) u120 120),Z475,Z475⟩,⟨(R u29 Z1476 29),Z6412,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2313 109),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3456⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z5472,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R Z1654 u92 92),Z6668,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7733,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4819,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,(R (R (R (R Z5748 u56 56) u62 62) u120 120) u126 126),Z1108,Z1108⟩,⟨Z1971,(R Z7154 u108 108),Z1971,Z1971⟩,(R u39 Z2807 39)⟩,⟨⟨Z321,Z5014,Z321,Z321⟩,⟨Z1321,Z6264,Z1321,Z1321⟩,⟨(R Z2184 u108 108),(R (R Z7419 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3232⟩,⟨⟨Z503,Z5249,Z503,Z503⟩,⟨(R u93 Z1498 93),(R Z6466 u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),Z7530,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3501⟩,⟨⟨(R Z719 u80 80),Z5522,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1756,(R (R Z6917 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z7769 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z180 68),(R (R Z4847 u62 62) u126 126),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1155,(R (R Z5849 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u39 Z1999 39),(R Z7231 u108 108),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u113 Z2939 113)⟩,⟨⟨Z357,(R (R Z5071 u62 62) u126 126),Z357,Z357⟩,⟨Z1360,(R (R Z6310 u16 16) u80 80),Z1360,Z1360⟩,⟨Z2212,(R (R (R Z7436 u16 16) u80 80) u92 92),Z2212,Z2212⟩,Z3300⟩,⟨⟨Z541,(R (R Z5301 u62 62) u126 126),Z541,Z541⟩,⟨Z1553,Z6534,Z1553,Z1553⟩,⟨(R u45 Z2385 45),(R Z7635 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3589⟩,⟨⟨Z776,(R (R (R (R Z5582 u56 56) u62 62) u120 120) u126 126),Z776,Z776⟩,⟨Z1818,Z6981,Z1818,Z1818⟩,⟨(R u49 Z2577 49),(R Z7829 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4753,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z968 84),(R (R Z5649 u56 56) u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1865 u108 108),(R (R Z7068 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z262,(R (R Z4894 u56 56) u120 120),Z262,Z262⟩,⟨Z1199,Z6118,Z1199,Z1199⟩,⟨(R (R Z2079 u103 103) u120 120),Z7335,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u65 Z440 65),Z5141,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1416,Z6352,Z1416,Z1416⟩,⟨Z2255,(R (R Z7460 u16 16) u80 80),Z2255,Z2255⟩,Z3395⟩,⟨⟨Z564,(R (R Z5450 u56 56) u120 120),Z564,Z564⟩,⟨(R u93 Z1595 93),(R Z6604 u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2461 u16 16),Z7684,(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R Z5704 u56 56) u120 120),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1953,(R Z7124 u92 92),Z1953,Z1953⟩,Z2731⟩,⟨⟨Z292,Z4967,Z292,Z292⟩,⟨(R u84 Z1244 84),(R Z6208 u108 108),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2151,(R (R Z7403 u16 16) u80 80),Z2151,Z2151⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨Z488,(R (R Z5192 u62 62) u126 126),Z488,Z488⟩,⟨(R u93 Z1486 93),(R Z6424 u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5490 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6884,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2511 113),Z7740,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R (R Z5770 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1975,(R (R Z7190 u16 16) u80 80),Z1975,Z1975⟩,(R Z2835 u120 120)⟩,⟨⟨Z332,(R (R Z5025 u56 56) u120 120),Z332,Z332⟩,⟨Z1330,Z6276,Z1330,Z1330⟩,⟨(R Z2188 u108 108),(R (R Z7424 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3242⟩,⟨⟨Z507,Z5257,Z507,Z507⟩,⟨(R u29 Z1502 29),Z6476,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),Z7570,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3528⟩,⟨⟨Z724,Z5531,Z724,Z724⟩,⟨(R Z1762 u97 97),(R (R Z6934 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2550 113),(R Z7776 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),(R (R Z4855 u56 56) u120 120),(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1171,(R (R (R (R Z5864 u56 56) u62 62) u120 120) u126 126),Z1171,Z1171⟩,⟨Z2030,Z7271,Z2030,Z2030⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z5092,(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨Z1370,(R (R Z6318 u16 16) u80 80),Z1370,Z1370⟩,⟨Z2231,(R (R (R Z7440 u16 16) u80 80) u92 92),Z2231,Z2231⟩,Z3318⟩,⟨⟨Z545,(R (R Z5312 u62 62) u126 126),Z545,Z545⟩,⟨(R u29 Z1557 29),Z6546,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),Z7644,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3615⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5594 u56 56) u120 120),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1823,(R Z7009 u108 108),Z1823,Z1823⟩,(R u49 Z2589 49),Z3883⟩⟩⟩,⟨⟨⟨⟨Z35,Z4758,Z35,Z35⟩,⟨Z979,(R (R Z5659 u56 56) u120 120),Z979,Z979⟩,⟨(R u109 Z1906 109),(R (R Z7072 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z2662 124)⟩,⟨⟨Z275,Z4911,Z275,Z275⟩,⟨Z1204,Z6134,Z1204,Z1204⟩,⟨Z2083,(R Z7355 u108 108),Z2083,Z2083⟩,(R u124 Z3033 124)⟩,⟨⟨(R u65 Z452 65),Z5147,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6366,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2266 u60 60),(R (R Z7464 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3417⟩,⟨⟨Z575,Z5457,Z575,Z575⟩,⟨(R Z1627 u16 16),Z6624,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7695 u92 92),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4809 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1961,Z7131,Z1961,Z1961⟩,Z2770⟩,⟨⟨Z296,Z4981,Z296,Z296⟩,⟨(R u93 Z1286 93),Z6240,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,(R (R Z7407 u16 16) u80 80),Z2159,Z2159⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨Z495,Z5224,Z495,Z495⟩,⟨(R u93 Z1490 93),Z6436,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),(R (R Z7482 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3488⟩,⟨⟨Z671,(R (R Z5497 u62 62) u126 126),Z671,Z671⟩,⟨(R Z1735 u33 33),Z6892,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2522,Z7744,Z2522,Z2522⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4834 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,(R (R Z5800 u62 62) u126 126),Z1142,Z1142⟩,⟨(R u39 Z1983 39),(R (R Z7194 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z2839 u103 103)⟩,⟨⟨Z347,Z5041,Z347,Z347⟩,⟨Z1352,(R (R Z6294 u16 16) u80 80),Z1352,Z1352⟩,⟨Z2199,(R (R Z7428 u16 16) u80 80),Z2199,Z2199⟩,Z3259⟩,⟨⟨Z511,(R (R Z5266 u62 62) u126 126),Z511,Z511⟩,⟨(R u29 Z1508 29),(R Z6500 u92 92),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),(R Z7590 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3543⟩,⟨⟨(R Z748 u16 16),Z5541,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1773,(R (R Z6940 u16 16) u80 80),Z1773,Z1773⟩,⟨(R u113 Z2554 113),(R Z7797 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u68 Z189 68),Z4861,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1177,Z6048,Z1177,Z1177⟩,⟨(R u39 Z2035 39),(R (R Z7298 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u68 Z380 68),(R (R Z5100 u62 62) u126 126),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1383,(R (R Z6326 u16 16) u80 80),Z1383,Z1383⟩,⟨(R Z2236 u108 108),(R (R Z7445 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3324⟩,⟨⟨Z550,(R (R Z5429 u62 62) u126 126),Z550,Z550⟩,⟨(R u29 Z1567 29),Z6560,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z7652,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3619⟩,⟨⟨(R u84 Z923 84),Z5601,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1830,(R Z7017 u108 108),Z1830,Z1830⟩,(R u113 Z2603 113),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4770,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1019 84),(R (R Z5670 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1931,(R (R Z7076 u16 16) u80 80),Z1931,Z1931⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨Z283,Z4930,Z283,Z283⟩,⟨Z1229,Z6156,Z1229,Z1229⟩,⟨(R u109 Z2115 109),Z7369,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3042⟩,⟨⟨Z469,(R (R Z5161 u56 56) u120 120),Z469,Z469⟩,⟨(R u29 Z1472 29),Z6384,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3451⟩,⟨⟨(R Z588 u16 16),Z5463,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1631 u16 16),(R Z6644 u108 108),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2490 49),(R (R Z7705 u92 92) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4814,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1091 u81 81),(R (R Z5736 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1967,(R Z7145 u108 108),Z1967,Z1967⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z308,(R (R Z5000 u62 62) u126 126),Z308,Z308⟩,⟨(R u93 Z1299 93),Z6248,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2179,(R (R Z7414 u16 16) u80 80),Z2179,Z2179⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z499,(R (R Z5243 u56 56) u120 120),Z499,Z499⟩,⟨(R u93 Z1494 93),Z6458,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R (R Z7487 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3495⟩,⟨⟨(R Z695 u16 16),Z5514,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1751,Z6901,Z1751,Z1751⟩,⟨(R u49 Z2526 49),(R Z7749 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4839,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1146,(R (R Z5816 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u39 Z1990 39),(R (R Z7200 u16 16) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z351 u103 103),(R (R (R (R Z5052 u56 56) u62 62) u120 120) u126 126),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1356 u92 92),(R (R Z6302 u16 16) u80 80),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2207,(R (R Z7432 u16 16) u80 80),Z2207,Z2207⟩,Z3264⟩,⟨⟨Z522,(R (R Z5283 u62 62) u126 126),Z522,Z522⟩,⟨(R u93 Z1531 93),(R Z6512 u92 92),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2381 u126 126),Z7608,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3579⟩,⟨⟨(R Z771 u80 80),Z5571,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6950,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2558 113),(R Z7802 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4869,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1184,Z6066,Z1184,Z1184⟩,⟨Z2043,(R (R Z7303 u16 16) u80 80),Z2043,Z2043⟩,(R Z2997 u126 126)⟩,⟨⟨Z389,(R (R Z5113 u62 62) u126 126),Z389,Z389⟩,⟨Z1403,(R (R Z6340 u16 16) u80 80),Z1403,Z1403⟩,⟨(R Z2240 u108 108),(R (R Z7450 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3335⟩,⟨⟨Z556,Z5434,Z556,Z556⟩,⟨(R u93 Z1581 93),(R Z6574 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z7659,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3639⟩,⟨⟨Z929,Z5607,Z929,Z929⟩,⟨(R u68 Z1848 68),(R (R Z7038 u16 16) u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u113 Z2614 113),Z4738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4749 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5639 u56 56) u120 120),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u68 Z1857 68),(R Z7057 u92 92),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2628⟩,⟨⟨Z247,(R (R Z4887 u62 62) u126 126),Z247,Z247⟩,⟨Z1196,Z6108,Z1196,Z1196⟩,⟨Z2071,Z7322,Z2071,Z2071⟩,(R Z3024 u60 60)⟩,⟨⟨(R u1 Z408 1),Z5127,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1410 u92 92),(R (R Z6346 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2249,(R (R Z7455 u16 16) u80 80),Z2249,Z2249⟩,Z3375⟩,⟨⟨Z561,Z5442,Z561,Z561⟩,⟨(R u93 Z1592 93),Z6588,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2458 u16 16),Z7665,(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4780 u56 56) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u84 Z1028 84),(R (R Z5694 u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1946,Z7099,Z1946,Z1946⟩,(R u113 Z2714 113)⟩,⟨⟨Z289,(R (R Z4962 u56 56) u120 120),Z289,Z289⟩,⟨(R u84 Z1238 84),Z6194,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2133 u97 97),(R Z7382 u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z3083 124)⟩,⟨⟨Z478,(R (R Z5181 u62 62) u126 126),Z478,Z478⟩,⟨(R u29 Z1483 29),Z6416,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),(R (R (R Z7473 u16 16) u80 80) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3458⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5477 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6680,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2506 113),(R Z7734 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4820,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1111,(R (R Z5749 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1972,(R Z7157 u108 108),Z1972,Z1972⟩,Z2828⟩,⟨⟨Z328,(R (R Z5017 u56 56) u120 120),Z328,Z328⟩,⟨Z1322,(R Z6266 u108 108),Z1322,Z1322⟩,⟨(R Z2185 u108 108),(R (R Z7421 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3234⟩,⟨⟨Z504,Z5251,Z504,Z504⟩,⟨(R u93 Z1499 93),(R Z6468 u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),Z7534,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3503⟩,⟨⟨(R Z720 u80 80),Z5525,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1759 u97 97),(R Z6921 u92 92),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2531 49),Z7770,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4848,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1158,(R (R Z5852 u62 62) u126 126),Z1158,Z1158⟩,⟨(R u39 Z2000 39),(R Z7240 u92 92),(R u39 Z2000 39),(R u39 Z2000 39)⟩,Z2942⟩,⟨⟨Z363,Z5072,Z363,Z363⟩,⟨Z1362,(R (R Z6312 u16 16) u80 80),Z1362,Z1362⟩,⟨Z2215,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z2215,Z2215⟩,(R u124 Z3309 124)⟩,⟨⟨Z542,Z5302,Z542,Z542⟩,⟨(R u29 Z1554 29),Z6536,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),(R (R Z7636 u92 92) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3594⟩,⟨⟨Z883,(R (R Z5583 u56 56) u120 120),Z883,Z883⟩,⟨Z1819,(R Z6984 u92 92),Z1819,Z1819⟩,⟨(R u49 Z2578 49),(R Z7831 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z969 84),(R (R Z5652 u62 62) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7069 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z263,(R (R (R (R Z4899 u56 56) u62 62) u120 120) u126 126),Z263,Z263⟩,⟨Z1200,Z6120,Z1200,Z1200⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z7336 u108 108),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u65 Z441 65),Z5142,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,Z6356,Z1419,Z1419⟩,⟨Z2260,(R (R (R Z7461 u16 16) u80 80) u108 108),Z2260,Z2260⟩,Z3397⟩,⟨⟨Z565,(R (R Z5452 u62 62) u126 126),Z565,Z565⟩,⟨Z1604,Z6614,Z1604,Z1604⟩,⟨Z2469,(R Z7688 u92 92),Z2469,Z2469⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),(R (R Z5707 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1956,Z7128,Z1956,Z1956⟩,Z2734⟩,⟨⟨Z293,(R (R Z4975 u56 56) u120 120),Z293,Z293⟩,⟨(R Z1251 u120 120),Z6224,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2152,(R (R (R Z7404 u16 16) u80 80) u108 108),Z2152,Z2152⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨Z489,(R (R Z5218 u56 56) u120 120),Z489,Z489⟩,⟨(R u93 Z1487 93),Z6426,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R (R Z7478 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3464⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5492 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1712,Z6885,Z1712,Z1712⟩,⟨(R u113 Z2512 113),(R Z7741 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,(R (R Z5772 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1976,(R (R (R Z7191 u16 16) u80 80) u92 92),Z1976,Z1976⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z334,(R (R Z5027 u62 62) u126 126),Z334,Z334⟩,⟨Z1341,Z6280,Z1341,Z1341⟩,⟨Z2189,(R (R Z7425 u16 16) u80 80),Z2189,Z2189⟩,Z3245⟩,⟨⟨Z508,Z5259,Z508,Z508⟩,⟨(R u29 Z1503 29),Z6478,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),(R Z7578 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3536⟩,⟨⟨(R Z745 u16 16),Z5536,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1763 u97 97),(R (R Z6936 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2551 113),(R Z7778 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z185 68),(R (R Z4857 u62 62) u126 126),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1172,(R (R (R (R Z5871 u56 56) u62 62) u120 120) u126 126),Z1172,Z1172⟩,⟨(R u39 Z2031 39),(R (R Z7293 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R Z377 u16 16),Z5095,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1376,(R (R Z6320 u16 16) u80 80),Z1376,Z1376⟩,⟨Z2232,(R (R (R Z7442 u16 16) u80 80) u92 92),Z2232,Z2232⟩,Z3319⟩,⟨⟨Z546,Z5418,Z546,Z546⟩,⟨(R u29 Z1564 29),Z6548,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7645 u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3616⟩,⟨⟨(R u84 Z920 84),(R (R Z5596 u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1824,Z7010,Z1824,Z1824⟩,(R u49 Z2590 49),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R (R Z5661 u62 62) u126 126),Z980,Z980⟩,⟨(R u109 Z1917 109),(R (R Z7073 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨Z277,(R (R Z4917 u56 56) u120 120),Z277,Z277⟩,⟨Z1209,Z6138,Z1209,Z1209⟩,⟨(R u45 Z2084 45),Z7361,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3034 124)⟩,⟨⟨Z455,Z5150,Z455,Z455⟩,⟨(R u29 Z1468 29),Z6368,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2268 u60 60),(R (R Z7465 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3422⟩,⟨⟨Z581,Z5458,Z581,Z581⟩,⟨Z1628,(R Z6632 u108 108),Z1628,Z1628⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7696 u92 92),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4811 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R (R Z5723 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,(R Z7138 u108 108),Z1962,Z1962⟩,Z2779⟩,⟨⟨Z297,(R (R Z4987 u56 56) u120 120),Z297,Z297⟩,⟨(R u93 Z1287 93),Z6242,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,(R (R Z7409 u16 16) u80 80),Z2170,Z2170⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z496,(R (R Z5231 u56 56) u120 120),Z496,Z496⟩,⟨(R u93 Z1491 93),Z6440,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R (R Z7484 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3489⟩,⟨⟨(R Z692 u16 16),(R (R (R (R Z5504 u56 56) u62 62) u120 120) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1736 u33 33),Z6893,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2523 49),Z7746,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4836 u62 62) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1143,Z5801,Z1143,Z1143⟩,⟨(R u39 Z1984 39),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z348 u103 103),(R (R Z5043 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1353,(R (R Z6296 u16 16) u80 80),Z1353,Z1353⟩,⟨Z2203,(R (R Z7429 u16 16) u80 80),Z2203,Z2203⟩,Z3260⟩,⟨⟨Z512,Z5267,Z512,Z512⟩,⟨(R u93 Z1527 93),(R Z6502 u92 92),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),Z7596,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3566⟩,⟨⟨Z750,(R (R Z5555 u56 56) u120 120),Z750,Z750⟩,⟨(R Z1789 u33 33),(R (R Z6941 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2555 113),(R Z7798 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3850⟩⟩,⟨⟨⟨Z194,Z4862,Z194,Z194⟩,⟨Z1180,Z6050,Z1180,Z1180⟩,⟨(R u39 Z2037 39),(R (R Z7299 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u124 Z2987 124)⟩,⟨⟨Z382,Z5101,Z382,Z382⟩,⟨Z1386,(R (R Z6328 u16 16) u80 80),Z1386,Z1386⟩,⟨(R Z2237 u108 108),(R (R (R Z7446 u16 16) u80 80) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3325⟩,⟨⟨Z551,Z5431,Z551,Z551⟩,⟨(R u29 Z1568 29),Z6564,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),(R Z7653 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3620⟩,⟨⟨(R u84 Z924 84),Z5602,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1832,Z7030,Z1832,Z1832⟩,(R u113 Z2604 113),Z4734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4772,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R u68 Z1021 68) 84),(R (R Z5678 u62 62) u126 126),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨Z1936,(R (R Z7077 u16 16) u80 80),Z1936,Z1936⟩,Z2681⟩,⟨⟨Z284,(R (R Z4933 u56 56) u120 120),Z284,Z284⟩,⟨Z1230,(R (R Z6176 u16 16) u80 80),Z1230,Z1230⟩,⟨(R u109 Z2116 109),(R Z7370 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3044⟩,⟨⟨Z470,(R (R Z5163 u62 62) u126 126),Z470,Z470⟩,⟨(R u29 Z1473 29),Z6392,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3452⟩,⟨⟨(R (R Z590 u4 4) u16 16),Z5464,(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨(R Z1632 u16 16),(R Z6648 u108 108),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2492 49),(R Z7707 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4815,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R (R Z5739 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1968,Z7146,Z1968,Z1968⟩,(R Z2785 u126 126)⟩,⟨⟨(R u39 Z309 39),Z5003,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1304 u81 81),(R Z6252 u92 92),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2180,(R (R Z7415 u16 16) u80 80),Z2180,Z2180⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z500,(R (R Z5245 u62 62) u126 126),Z500,Z500⟩,⟨(R u93 Z1495 93),Z6460,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),(R (R Z7488 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3496⟩,⟨⟨Z696,(R (R Z5517 u56 56) u120 120),Z696,Z696⟩,⟨Z1752,(R (R Z6902 u16 16) u80 80),Z1752,Z1752⟩,⟨(R u49 Z2527 49),(R Z7752 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4840,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1147,(R (R Z5839 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u39 Z1993 39),(R (R Z7201 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z352 u103 103),(R (R Z5053 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1357 u92 92),(R (R Z6303 u16 16) u80 80),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2209,(R (R Z7433 u16 16) u80 80),Z2209,Z2209⟩,Z3274⟩,⟨⟨Z531,(R (R Z5294 u56 56) u120 120),Z531,Z531⟩,⟨(R u93 Z1532 93),(R Z6520 u92 92),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,(R Z7617 u108 108),Z2382,Z2382⟩,Z3581⟩,⟨⟨(R Z772 u80 80),(R (R Z5573 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6958,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2574,Z7803,Z2574,Z2574⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4872 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,Z6068,Z1186,Z1186⟩,⟨Z2045,(R (R Z7304 u16 16) u80 80),Z2045,Z2045⟩,Z2999⟩,⟨⟨(R u68 Z391 68),Z5115,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1406,(R (R Z6341 u16 16) u80 80),Z1406,Z1406⟩,⟨Z2243,(R (R Z7451 u16 16) u80 80),Z2243,Z2243⟩,Z3337⟩,⟨⟨Z557,Z5436,Z557,Z557⟩,⟨(R u93 Z1582 93),(R Z6576 u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2424 109),(R Z7660 u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3641⟩,⟨⟨(R Z934 u81 81),Z5610,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1850,(R Z7042 u92 92),Z1850,Z1850⟩,(R u113 Z2615 113),Z4741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29947 ok29947)
