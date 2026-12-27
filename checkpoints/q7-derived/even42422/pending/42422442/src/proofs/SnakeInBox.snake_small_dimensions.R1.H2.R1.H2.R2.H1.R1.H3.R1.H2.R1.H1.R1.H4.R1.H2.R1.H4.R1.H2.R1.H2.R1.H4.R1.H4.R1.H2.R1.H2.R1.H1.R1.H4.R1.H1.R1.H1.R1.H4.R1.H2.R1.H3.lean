import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s24641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144003926154002462) (lf 57349) (lf 57349)) (node (lf 1450149) (lf 123156845821996) (lf 1450149) (lf 1450149)) (node (lf 102158438002440724053245970) (lf 1071953478740197424) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2023543)) (node (node (lf 13490004103) (lf 116553870237760) (lf 13490004103) (lf 13490004103)) (node (lf 35737416605713) (lf 1008922871206674496) (lf 35737416605713) (lf 35737416605713)) (node (lf 1007711) (lf 17180983304) (lf 1007711) (lf 1007711)) (lf 3449251)) (node (node (lf 10035389090457605750792) (lf 9297861653864642740240) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362592303) (lf 1130494775330652172) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 130851950936086) (lf 140752589668572) (lf 140752589668572)) (lf 3195205)) (node (node (lf 153937533648904) (lf 1008892084880932892) (lf 153937533648904) (lf 153937533648904)) (node (lf 57729259970569) (lf 1130538756467507222) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 891820484265033796) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 13087637548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 9298113871936450363438) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726248130400518164) (lf 936857584546742342) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2023669)) (node (node (lf 9731940491) (lf 963880277192015939) (lf 9731940491) (lf 9731940491)) (node (lf 64324987297813) (lf 123158724870216) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056395) (lf 1107960283043397640) (lf 2056395) (lf 2056395)) (lf 3424537)) (node (node (lf 12013707411) (lf 79168461504528) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028272) (lf 1130538755796418572) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925315) (lf 108863462883376) (lf 1925315) (lf 1925315)) (lf 3424599)) (node (node (lf 990895282651873428) (lf 6420241643651337650206) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 936859236700815496) (lf 1007704) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980484331) (lf 1071984262045827160) (lf 16980484331) (lf 16980484331)) (lf 963859940119330832))) (node (node (node (lf 11074117765) (lf 109964249595956) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511117) (lf 13422362676) (lf 103915728511117) (lf 103915728511117)) (node (lf 65426781003799) (lf 1098992668690514000) (lf 65426781003799) (lf 65426781003799)) (lf 14020088513050675347516)) (node (node (lf 2080514063) (lf 1144030864524427348) (lf 2080514063) (lf 2080514063)) (node (lf 417835) (lf 9372081019704308629600) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 108861181181966) (lf 14832803997) (lf 14832803997)) (lf 3309861)) (node (node (lf 117108525670547) (lf 9298113855443775946768) (lf 117108525670547) (lf 117108525670547)) (node (lf 13490495621) (lf 1044920335231418382) (lf 13490495621) (lf 13490495621)) (node (lf 16443613413) (lf 114362497499206) (lf 16443613413) (lf 16443613413)) (lf 3162467)) (node (node (lf 319523) (lf 963857187447767070) (lf 319523) (lf 319523)) (node (lf 14027366541) (lf 792723704772952100) (lf 14027366541) (lf 14027366541)) (lf 131407344877742) (lf 85766403784732))) (node (node (node (lf 9597689991) (lf 13086752822) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 138546787123254) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798001593970114710) (lf 76974940848136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099734106334)) (node (node (lf 783713206245908618) (lf 1135030259721961539) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362575925) (lf 85221278679048) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 135249863294996) (lf 17114603743) (lf 17114603743)) (lf 3359031)) (node (node (lf 30238650327059) (lf 8264925057125391384604) (lf 30238650327059) (lf 30238650327059)) (node (lf 1646665) (lf 1071941933398343700) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 130857453863016) (lf 7986798631) (lf 7986798631)) (lf 3195253)) (node (node (lf 1368103) (lf 954857684640104492) (lf 1368103) (lf 1368103)) (node (lf 12322848423588385046542) (lf 1130512369261789222) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 68727329300565) (lf 86865915314206)))) (node (node (node (node (lf 1204357) (lf 783720897659125804) (lf 1204357) (lf 1204357)) (node (lf 1450121) (lf 11677368366) (lf 1450121) (lf 1450121)) (node (lf 16309215443) (lf 140754334122032) (lf 16309215443) (lf 16309215443)) (lf 69826975031351)) (node (node (lf 1006739467) (lf 123151745310784) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 1008923970718318656) (lf 11879702673) (lf 11879702673)) (node (lf 1827037) (lf 8560172030501967134728) (lf 1827037) (lf 1827037)) (lf 3178761)) (node (node (lf 114908697059469) (lf 711647910256951312) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228309023) (lf 891797947766325260) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 96768029491236) (lf 843877) (lf 843877)) (lf 3162439)) (node (node (lf 221195) (lf 7822320292945868685340) (lf 221195) (lf 221195)) (node (lf 57730333745161) (lf 16845684774) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908967) (lf 140750642413636) (lf 1908967) (lf 1908967)) (lf 3506559))) (node (node (node (lf 2483101701) (lf 900827139535339566) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 9371954891426951331886) (lf 1417261) (lf 1417261)) (node (lf 121510330671253) (lf 1062958374113345606) (lf 121510330671253) (lf 121510330671253)) (lf 17248985321)) (node (node (lf 86321394720901) (lf 1135017065582231619) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633258023) (lf 9371909876321398472788) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321749) (lf 81373255860236) (lf 6510321749) (lf 6510321749)) (lf 3490077)) (node (node (lf 14161436819) (lf 9664118800) (lf 14161436819) (lf 14161436819)) (node (lf 614467) (lf 10403037198) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 129754184122416) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391835)) (node (node (lf 10551816850382935736334) (lf 783713200876404766) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1663051) (lf 15838961772) (lf 1663051) (lf 1663051)) (lf 139104127590573) (lf 9664225296))) (node (node (node (lf 13221798021) (lf 117658683621428) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 1144030862041055284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151126) (lf 130852286480472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224719085)) (node (node (lf 3154370575) (lf 14362632278) (lf 3154370575) (lf 3154370575)) (node (lf 1548459) (lf 698136016694919176) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 130851414065166) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 116558702747794) (lf 138548129792016) (lf 116558702747794) (lf 116558702747794)) (node (lf 8412670170696942895236) (lf 1098963530759962638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 135253218738246) (lf 16443547813) (lf 16443547813)) (lf 3309923)) (node (node (lf 1368227) (lf 116558836432926) (lf 1368227) (lf 1368227)) (node (lf 15906414733) (lf 90170356072484) (lf 15906414733) (lf 15906414733)) (lf 7986913395) (lf 954870333855924252))) (node (node (node (lf 10134610055) (lf 117660831105078) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971407) (lf 14362001462) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510288983) (lf 82472499068936) (lf 6510288983) (lf 6510288983)) (lf 9408965512754617893054)) (node (node (lf 9346855575561) (lf 16912449603) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074925) (lf 1071941932593037320) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 1153018271562596372) (lf 17114587295) (lf 17114587295)) (lf 3391803)) (node (node (lf 86871553228934) (lf 900805692213329948) (lf 86871553228934) (lf 86871553228934)) (node (lf 40136939708425) (lf 747682760361295894) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 17181802604) (lf 15638257863) (lf 15638257863)) (lf 3252619)) (node (node (lf 11745419399) (lf 11543167020) (lf 11745419399) (lf 11745419399)) (node (lf 1712209) (lf 1044926383417786406) (lf 1712209) (lf 1712209)) (lf 13724936101522781798484) (lf 954852741804097566)))) (node (node (node (node (lf 1204359) (lf 900814494413422636) (lf 1204359) (lf 1204359)) (node (lf 1044931881714614408) (lf 963865983540789294) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 64327403610181) (lf 107762542116932) (lf 64327403610181) (lf 64327403610181)) (lf 16577880279)) (node (node (lf 11476787339) (lf 548928) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 15033172032) (lf 3691421747) (lf 3691421747)) (node (lf 1810587) (lf 8560181037701221892104) (lf 1810587) (lf 1810587)) (lf 3457291)) (node (node (lf 114908697043081) (lf 9297870661063897497616) (lf 114908697043081) (lf 114908697043081)) (node (lf 8523341855) (lf 137998105247756) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 130852890460196) (lf 1892581) (lf 1892581)) (lf 3359055)) (node (node (lf 1269899) (lf 9298113862040845713436) (lf 1269899) (lf 1269899)) (node (lf 110514274869385) (lf 16845766704) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 1153035867104346182) (lf 16040960235) (lf 16040960235)) (lf 783715955024183312))) (node (node (node (lf 2483200005) (lf 11677491246) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 442420) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269653364884) (lf 1107994370387132486) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140753999134952)) (node (node (lf 11611021453) (lf 963886874261880899) (lf 11611021453) (lf 11611021453)) (node (lf 516157) (lf 138552693194836) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 129751768203276) (lf 6241820701) (lf 6241820701)) (lf 3440927)) (node (node (lf 29139004465171) (lf 954842291477413904) (lf 29139004465171) (lf 29139004465171)) (node (lf 1663171) (lf 792718756098211854) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 17181311024) (lf 7047258149) (lf 7047258149)) (lf 3318163)) (node (node (lf 86441664369572064459407374) (lf 95668115193886) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663115) (lf 16509747227) (lf 1663115) (lf 1663115)) (lf 1957999) (lf 734173611149213724))) (node (node (node (lf 1543577607) (lf 426019) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 1144037459110920244) (lf 1433647) (lf 1433647)) (node (lf 135804653068487) (lf 17181139032) (lf 135804653068487) (lf 135804653068487)) (lf 9445872513899808129212)) (node (node (lf 87420906365063) (lf 1135024766928781398) (lf 87420906365063) (lf 87420906365063)) (node (lf 1564827) (lf 738675560167014408) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 9002686729286012026900) (lf 6510338079) (lf 6510338079)) (lf 3359023)) (node (node (lf 1237015) (lf 711654506655629340) (lf 1237015) (lf 1237015)) (node (lf 127008023060679) (lf 698140415546802196) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 130855843250256) (lf 7449944167) (lf 7449944167)) (lf 3228009)) (node (node (lf 29140078338053) (lf 123155906297886) (lf 29140078338053) (lf 29140078338053)) (node (lf 1062970472298791052) (lf 1130533259848810532) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 16443662547) (lf 1008913529384468508))) (node (node (node (lf 13355901063) (lf 1335350) (lf 13355901063) (lf 13355901063)) (node (lf 8781442908838841073806) (lf 1144037459110920246) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5973385289) (lf 107761266884616) (lf 5973385289) (lf 5973385289)) (lf 17249050849)) (node (node (lf 44531361898505) (lf 17047249022) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107757) (lf 698136016963354636) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348696) (lf 91269531746326) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375425)) (node (node (lf 117658348609670) (lf 1134992876326256668) (lf 117658348609670) (lf 117658348609670)) (node (lf 57730333745223) (lf 891797948437413910) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 17181868148) (lf 16577781959) (lf 16577781959)) (lf 3219847)) (node (node (lf 1368229) (lf 1144008871808335916) (lf 1368229) (lf 1368229)) (node (lf 53331750363153) (lf 1130538757541249062) (lf 53331750363153) (lf 53331750363153)) (lf 16980549875) (lf 1008895937332641822)))) (node (node (node (node (lf 1335435) (lf 1008900885470511148) (lf 1335435) (lf 1335435)) (node (lf 7181017131) (lf 7896107279136445759534) (lf 7181017131) (lf 7181017131)) (node (lf 102762974726248130400632900) (lf 1071964473856475204) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140204310421719)) (node (node (lf 24740152582155) (lf 139646432993344) (lf 24740152582155) (lf 24740152582155)) (node (lf 29140480991253) (lf 17046683712) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826971) (lf 1153035862943596552) (lf 1826971) (lf 1826971)) (lf 3457297)) (node (node (lf 7674638247921714299016) (lf 7379481334988652527632) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1441187619047702576) (lf 1071941932861472780) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990887) (lf 130853024677926) (lf 1990887) (lf 1990887)) (lf 3375445)) (node (node (lf 10478164998020038606860) (lf 123155772080156) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 128107132035269) (lf 16845946950) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 1071971067906162768) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 79169334018064))) (node (node (node (lf 10000343173) (lf 10939269172) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 524340) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 138002668650576) (lf 1761367) (lf 1761367)) (lf 2089211)) (node (node (lf 11611119757) (lf 14227767363) (lf 11611119757) (lf 11611119757)) (node (lf 1007677) (lf 139652339056726) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 90169483231246) (lf 16980386013) (lf 16980386013)) (lf 3178789)) (node (node (lf 3556941829) (lf 7896107262643771342864) (lf 3556941829) (lf 3556941829)) (node (lf 97926681115941660810297348) (lf 1130512367651176462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 127556503011396) (lf 7852564517) (lf 7852564517)) (lf 3473761)) (node (node (lf 999903581552459926) (lf 963857187447685150) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15906463941) (lf 2097275) (lf 15906463941) (lf 15906463941)) (lf 140203773485231) (lf 89620667072540))) (node (node (node (lf 4764852231) (lf 138549404860468) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060967) (lf 109955995140150) (lf 61026184060967) (lf 61026184060967)) (node (lf 999917328870719638) (lf 1130534364192292972) (lf 999917328870719638) (lf 999917328870719638)) (lf 14093884496544902398014)) (node (node (lf 96217938911367) (lf 15033720928) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056363) (lf 1130511267736879112) (lf 2056363) (lf 2056363)) (node (lf 1040479) (lf 114359142055956) (lf 1040479) (lf 1040479)) (lf 3244337)) (node (node (lf 3691241495) (lf 9297870667660967264284) (lf 3691241495) (lf 3691241495)) (node (lf 963880284776317062) (lf 1130511268542185492) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986864231) (lf 15972810840) (lf 7986864231) (lf 7986864231)) (lf 3244397)) (node (node (lf 10773348927598900822020) (lf 95669054717996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436399631) (lf 1130538757407031332) (lf 5436399631) (lf 5436399631)) (lf 16309182643) (lf 1135014318951071772))) (node (node (node (lf 4899086345) (lf 139651063988278) (lf 4899086345) (lf 4899086345)) (node (lf 1450033) (lf 963880277192015936) (lf 1450033) (lf 1450033)) (node (lf 761931) (lf 127552476479496) (lf 761931) (lf 761931)) (lf 3293443)) (node (node (lf 44533509398541) (lf 702640710331105296) (lf 44533509398541) (lf 44533509398541)) (node (lf 16980091037) (lf 16845471756) (lf 16980091037) (lf 16980091037)) (node (lf 141302345490641) (lf 114359276273686) (lf 141302345490641) (lf 141302345490641)) (lf 3506497)) (node (node (lf 5972877321) (lf 1144000075715231772) (lf 5972877321) (lf 5972877321)) (node (lf 57729796874309) (lf 1044920335768289302) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1153035865627951152) (lf 1908841) (lf 1908841)) (lf 3441021)) (node (node (lf 11879637129) (lf 116559775957036) (lf 11879637129) (lf 11879637129)) (node (lf 15101206673) (lf 96767425839152) (lf 15101206673) (lf 15101206673)) (lf 16980549845) (lf 13087522846))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144001175226966046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351817) (lf 138550008840236) (lf 1351817) (lf 1351817)) (node (lf 14430150867) (lf 1098975076504469552) (lf 14430150867) (lf 14430150867)) (lf 69826975260727)) (node (node (lf 110510650499205) (lf 116561319460928) (lf 110510650499205) (lf 110510650499205)) (node (lf 1369121227842879504) (lf 14227767360) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 778267) (lf 738665111585325064) (lf 778267) (lf 778267)) (lf 3482023)) (node (node (lf 10035389090457605734408) (lf 6346391609265000529936) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362592287) (lf 792718755963994124) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 135249997512726) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227973)) (node (node (lf 153937533632520) (lf 10469507100) (lf 153937533632520) (lf 153937533632520)) (node (lf 57730333810761) (lf 11007123492) (lf 57730333810761) (lf 57730333810761)) (node (lf 197919140266056) (lf 936856480538820676) (lf 197919140266056) (lf 197919140266056)) (lf 3408255))) (node (node (node (lf 1089541) (lf 1135001675037114412) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 117659421818926) (lf 15772016811) (lf 15772016811)) (node (lf 134704470319301) (lf 108862053744710) (lf 134704470319301) (lf 134704470319301)) (lf 17249001705)) (node (node (lf 95118293049483) (lf 13423108168) (lf 95118293049483) (lf 95118293049483)) (node (lf 11363464594523139899412) (lf 138551887888456) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1663131) (lf 140746615881736) (lf 1663131) (lf 1663131)) (lf 3375389)) (node (node (lf 14161191059) (lf 79169132593168) (lf 14161191059) (lf 14161191059)) (node (lf 175926223011888) (lf 140747891376140) (lf 175926223011888) (lf 175926223011888)) (node (lf 1925283) (lf 114361021104176) (lf 1925283) (lf 1925283)) (lf 3490135)) (node (node (lf 990895282651873420) (lf 774706001621647390) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1044945627757707400) (lf 2056280) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 140753058463832) (lf 139104127639725) (lf 139104127639725)) (lf 963849490866397200))) (node (node (node (lf 13221601413) (lf 116553870114851) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 1144024264971190324) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 1107999867945271376) (lf 65426780905495) (lf 65426780905495)) (lf 14020088513050675216444)) (node (node (lf 3154255887) (lf 1144030862041055299) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124558540946620442) (lf 139654889193596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2072797) (lf 114358739402766) (lf 2072797) (lf 2072797)) (lf 3326245)) (node (node (lf 117108525670533) (lf 9371900831738748370960) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111478853765) (lf 1062934733740933134) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 13288276038) (lf 15906676933) (lf 15906676933)) (lf 3195235)) (node (node (lf 352291) (lf 1008893184392560670) (lf 352291) (lf 352291)) (node (lf 15906513037) (lf 882795697320525860) (lf 15906513037) (lf 15906513037)) (lf 139654017663150) (lf 107212853215260))) (node (node (node (lf 10134560903) (lf 109955995164726) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122169894) (lf 13422362678) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332287348821) (lf 78074452492296) (lf 53332287348821) (lf 53332287348821)) (lf 9445881521099734106302)) (node (node (lf 783713206245908614) (lf 1135030264486920288) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4362575917) (lf 137997836812296) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 17181081620) (lf 15101321375) (lf 15101321375)) (lf 3408183)) (node (node (lf 47832447049751) (lf 95667980976156) (lf 47832447049751) (lf 47832447049751)) (node (lf 44535120453701) (lf 1130534358286712852) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 135255500439656) (lf 6912794663) (lf 6912794663)) (lf 3277173)) (node (node (lf 10846928735012479320070) (lf 11543150636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12322920488879407054862) (lf 936839992360697894) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 68727329300533) (lf 89620801306654)))) (node (node (node (node (lf 1335429) (lf 94568939159596) (lf 1335429) (lf 1335429)) (node (lf 1908913) (lf 1008901980485500974) (lf 1908913) (lf 1908913)) (node (lf 14430134419) (lf 891820488761327684) (lf 14430134419) (lf 14430134419)) (lf 13798732086116386390102)) (node (node (lf 80396297311661228071944203) (lf 123158389325888) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11879686289) (lf 14362001472) (lf 11879686289) (lf 11879686289)) (node (lf 1810643) (lf 1153029265873731592) (lf 1810643) (lf 1810643)) (lf 3211529)) (node (node (lf 97316511015049) (lf 7379409277394614468624) (lf 97316511015049) (lf 97316511015049)) (node (lf 8523341879) (lf 1130512367516958732) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 108862657576996) (lf 942181) (lf 942181)) (lf 3211591)) (node (node (lf 1286299) (lf 109961632350236) (lf 1286299) (lf 1286299)) (node (lf 99135164195684672269221896) (lf 11811553307) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908965) (lf 1153049061109858372) (lf 1908965) (lf 1908965)) (lf 3539327))) (node (node (node (lf 4630585349) (lf 1008901984982138926) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 138550143057966) (lf 26941055131661) (lf 26941055131661)) (node (lf 134704470204565) (lf 1071965573368102982) (lf 134704470204565) (lf 134704470204565)) (lf 2105589)) (node (node (lf 9731940485) (lf 1135017070347386952) (lf 9731940485) (lf 9731940485)) (node (lf 65424633159703) (lf 123159530176596) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 90169349013516) (lf 8389402717) (lf 8389402717)) (lf 3522845)) (node (node (lf 7748434236364146507923) (lf 1134986279256506384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 680003) (lf 738675560569667598) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 130853695766576) (lf 7315726437) (lf 7315726437)) (lf 3440987)) (node (node (lf 10551960965571011592206) (lf 7822203200455068467230) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 876619) (lf 15973179502) (lf 876619) (lf 876619)) (lf 15906676909) (lf 13087408144))) (node (node (node (lf 7231862348606289805445) (lf 123156241842228) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488486540) (lf 14362001460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038389123694614) (lf 138004682096728) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9445872513900345131228)) (node (node (lf 81604190059559036492267526) (lf 14362001475) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1548443) (lf 698139315229851656) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 135249460641806) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 116558232961156) (lf 139647641436176) (lf 116558232961156) (lf 116558232961156)) (node (lf 1630279) (lf 1107970730014720014) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 17181491270) (lf 15369543845) (lf 15369543845)) (lf 3342691)) (node (node (lf 1400995) (lf 8265105202209998159902) (lf 1400995) (lf 1400995)) (node (lf 1062970472298791108) (lf 137999715860516) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 7852679219) (lf 963859940924637212))) (node (node (node (lf 11208351879) (lf 123156241842230) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 1144031961552699446) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973401673) (lf 675614716802023432) (lf 5973401673) (lf 5973401673)) (lf 17249067261)) (node (node (lf 26939175854093) (lf 16913031292) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094074909) (lf 1130537656016338952) (lf 4094074909) (lf 4094074909)) (node (lf 1144037465621446814) (lf 936830092259754004) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3473723)) (node (node (lf 963857191810515078) (lf 954848888547082268) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 48933703852103) (lf 792718756635082774) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 135255903092846) (lf 16577847527) (lf 16577847527)) (lf 3277175)) (node (node (lf 15503581351) (lf 1144008871808253996) (lf 15503581351) (lf 15503581351)) (node (lf 6510223433) (lf 1062940781927301158) (lf 6510223433) (lf 6510223433)) (lf 13724936101522781667380) (lf 954849988058832926)))) (node (node (node (node (lf 1335431) (lf 900814488306475052) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1008901980485582894) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 138001863344196) (lf 48933972254741) (lf 48933972254741)) (lf 17114783975)) (node (node (lf 13624270987) (lf 1597504) (lf 13624270987) (lf 13624270987)) (node (lf 7717953587) (lf 1135030259721961536) (lf 7717953587) (lf 7717953587)) (node (lf 1827027) (lf 1153030365385375752) (lf 1827027) (lf 1827027)) (lf 3195149)) (node (node (lf 114910844559501) (lf 6420241635954756255760) (lf 114910844559501) (lf 114910844559501)) (node (lf 12819226783) (lf 1044920335097200652) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 135250937036836) (lf 1876163) (lf 1876163)) (lf 3457359)) (node (node (lf 1286173) (lf 9371900838335818137628) (lf 1286173) (lf 1286173)) (node (lf 128107132035271) (lf 13154607172) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 1044943972181147718) (lf 15906726091) (lf 15906726091)) (lf 878297594512916496))) (node (node (node (lf 4630683653) (lf 1135002774548742190) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 138546787041332) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098995421161226388) (lf 1130538759688732742) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1024123)) (node (node (lf 95118293049477) (lf 1008922875703066708) (lf 95118293049477) (lf 95118293049477)) (node (lf 499763) (lf 139652204838996) (lf 499763) (lf 499763)) (node (lf 8389369885) (lf 135249326424076) (lf 8389369885) (lf 8389369885)) (lf 3473695)) (node (node (lf 1946329093) (lf 9664200720) (lf 1946329093) (lf 1946329093)) (node (lf 1728707) (lf 882790748645785614) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 108864805060676) (lf 7852630117) (lf 7852630117)) (lf 3375457)) (node (node (lf 122606218043535) (lf 9371729702649489375262) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027415749) (lf 16510050422) (lf 14027415749) (lf 14027415749)) (lf 8523735147) (lf 774708756574732316))) (node (node (node (lf 2617319431) (lf 1335348) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 16912449588) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609976533143) (lf 17180876888) (lf 122609976533143) (lf 122609976533143)) (lf 9335178535360133824700)) (node (node (lf 96216999387271) (lf 1144031964036055126) (lf 96216999387271) (lf 96216999387271)) (node (lf 2056383) (lf 1130493675550572552) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 90169885884436) (lf 778327) (lf 778327)) (lf 3408175)) (node (node (lf 2080563219) (lf 7822131141761518780444) (lf 2080563219) (lf 2080563219)) (node (lf 118210990497927) (lf 738675560972320788) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 135253889826896) (lf 7986815079) (lf 7986815079)) (lf 3309929)) (node (node (lf 55528894341157) (lf 138549069316126) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062970471896088716) (lf 1071946881670430756) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16443662515) (lf 10940022812))) (node (node (node (lf 13356032135) (lf 1597494) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715651726) (lf 16912449590) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510288969) (lf 108860778528776) (lf 6510288969) (lf 6510288969)) (lf 141304291885280)) (node (node (lf 44533509398543) (lf 1144052856904466556) (lf 44533509398543) (lf 44533509398543)) (node (lf 8389107741) (lf 698139315498287116) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348688) (lf 96767089967126) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408193)) (node (node (lf 963857191810515078) (lf 1144000075715215388) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 48933166964745) (lf 936833944711200790) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 17181884534) (lf 16577781927) (lf 16577781927)) (lf 3375485)) (node (node (lf 11208532105) (lf 7822320301741961707564) (lf 11208532105) (lf 11208532105)) (node (lf 1513262256791027728) (lf 882802294390292528) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 16443662549) (lf 1008913529518686238)))) (node (node (node (node (lf 1597579) (lf 1008913530458210348) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 109962840309806) (lf 11745468587) (lf 11745468587)) (node (lf 102762089264516544363790356) (lf 1130534361507938372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140204310323415)) (node (node (lf 24740957921293) (lf 139651063988288) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 116561655005256) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728715) (lf 1044909887320686600) (lf 1728715) (lf 1728715)) (lf 3490065)) (node (node (lf 936845489248256136) (lf 7822203192758487072784) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1441187619047702576) (lf 1130534357749841932) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 135251071254566) (lf 1892547) (lf 1892547)) (lf 3424597)) (node (node (lf 103914386137229) (lf 9371954881531346681884) (lf 103914386137229) (lf 103914386137229)) (node (lf 114912455598217) (lf 13959913552) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 1098992666073038928) (lf 1941613) (lf 1941613)) (lf 107212047908880))) (node (node (node (lf 11074084997) (lf 4496818228) (lf 11074084997) (lf 11074084997)) (node (lf 90671650296583557193433100) (lf 138546787123252) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 65426915254343) (lf 1044949473161969744) (lf 65426915254343) (lf 65426915254343)) (lf 2056435)) (node (node (lf 6346382602072256233604) (lf 14228676692) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 516147) (lf 9372081014206750490710) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 91268994875406) (lf 15101304989) (lf 15101304989)) (lf 3195173)) (node (node (lf 5704687637) (lf 109960827043856) (lf 5704687637) (lf 5704687637)) (node (lf 11953940565910645915652) (lf 936833944174329870) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 134153572876356) (lf 6778560549) (lf 6778560549)) (lf 3490145)) (node (node (lf 999903581552459918) (lf 1008893184392478750) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13624713357) (lf 2097403) (lf 13624713357) (lf 13624713357)) (lf 140203773452463) (lf 89620667088924))) (node (node (node (lf 2617434119) (lf 138551552344116) (lf 2617434119) (lf 2617434119)) (node (lf 61026184060943) (lf 117653516058678) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108007568553951382) (lf 1130537662861443182) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 14093884496544365527102)) (node (node (lf 6420178585566483398790) (lf 15033172035) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2056347) (lf 891797947497889800) (lf 2056347) (lf 2056347)) (node (lf 778271) (lf 9932832788) (lf 778271) (lf 778271)) (lf 3391797)) (node (node (lf 5838725143) (lf 7379472334386467536924) (lf 5838725143) (lf 5838725143)) (node (lf 1035937878814244998) (lf 891797948303196180) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 16375513176) (lf 7449927751) (lf 7449927751)) (lf 3285391)) (node (node (lf 11611185285) (lf 9297942734051098345516) (lf 11611185285) (lf 11611185285)) (node (lf 7449747471) (lf 792724804284579878) (lf 7449747471) (lf 7449747471)) (lf 9224480056519836713138) (lf 1144021518205829148))) (node (node (node (lf 9740205138888510980100) (lf 109962102112320) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416622125) (lf 13422362688) (lf 35737416622125) (lf 35737416622125)) (node (lf 1007709) (lf 130851011411976) (lf 1007709) (lf 1007709)) (lf 3326211)) (node (node (lf 44533509398537) (lf 702640711002193936) (lf 44533509398537) (lf 44533509398537)) (node (lf 138551150084252) (lf 738675560435449868) (lf 138551150084252) (lf 138551150084252)) (node (lf 141302345474257) (lf 10067050518) (lf 141302345474257) (lf 141302345474257)) (lf 3522881)) (node (node (lf 5972860937) (lf 900805692213428252) (lf 5972860937) (lf 5972860937)) (node (lf 44535120437257) (lf 1071941933532561430) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353597059760200) (lf 140749300236336) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3506557)) (node (node (lf 1368201) (lf 9298113870836938735660) (lf 1368201) (lf 1368201)) (node (lf 123709085524113) (lf 138000521166896) (lf 123709085524113) (lf 123709085524113)) (lf 16443547861) (lf 1134996726899245086))))) (node (node (node (node (node (lf 1106053) (lf 1144021518340046878) (lf 1106053) (lf 1106053)) (node (lf 1908901) (lf 139649520484396) (lf 1908901) (lf 1908901)) (node (lf 16309199059) (lf 1107982275759226928) (lf 16309199059) (lf 16309199059)) (lf 69826975162455)) (node (node (lf 13490069641) (lf 117653516083264) (lf 13490069641) (lf 13490069641)) (node (lf 11879702701) (lf 1135023662652096576) (lf 11879702701) (lf 11879702701)) (node (lf 680011) (lf 7674728314962298044424) (lf 680011) (lf 680011)) (lf 3514795)) (node (node (lf 79724190736521) (lf 6420178585559972954128) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523358271) (lf 882790748511567884) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668560) (lf 17181098006) (lf 140752589668560) (lf 140752589668560)) (lf 3293509)) (node (node (lf 237595) (lf 1134992876326354972) (lf 237595) (lf 237595)) (node (lf 48933703852041) (lf 16845668388) (lf 48933703852041) (lf 48933703852041)) (node (lf 197919140249672) (lf 8560226106682844512324) (lf 197919140249672) (lf 197919140249672)) (lf 3441023))) (node (node (node (lf 872488965) (lf 95668450803758) (lf 872488965) (lf 872488965)) (node (lf 15771984011) (lf 123156980039726) (lf 15771984011) (lf 15771984011)) (node (lf 117112149942421) (lf 138001997561926) (lf 117112149942421) (lf 117112149942421)) (lf 2105591)) (node (node (lf 10537246859) (lf 13422362691) (lf 10537246859) (lf 10537246859)) (node (lf 11363716799950764785700) (lf 139651399532616) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9224371956932425629850) (lf 1153049057083326472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391773)) (node (node (lf 12013723795) (lf 9664102416) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 698139315632504846) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 11811881008) (lf 1990851) (lf 1990851)) (lf 3539287)) (node (node (lf 8117414155484147122316) (lf 94568603549726) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1044949476249747592) (lf 15570526312) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726061) (lf 140753998102616) (lf 15906726061) (lf 15906726061)) (lf 1008895936393117712))) (node (node (node (lf 11074183301) (lf 116559171977268) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 14227767348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511432038939215151174) (lf 127553751547992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14020088513050138345532)) (node (node (lf 2080497675) (lf 1144030866671910996) (lf 2080497675) (lf 2080497675)) (node (lf 1564861) (lf 698134917183275016) (lf 1564861) (lf 1564861)) (node (lf 1810589) (lf 9530179598) (lf 1810589) (lf 1810589)) (lf 3162407)) (node (node (lf 85771907383428) (lf 117657408552976) (lf 85771907383428) (lf 85771907383428)) (node (lf 15369674949) (lf 1071941932995690510) (lf 15369674949) (lf 15369674949)) (node (lf 15906676901) (lf 127556637229126) (lf 15906676901) (lf 15906676901)) (lf 3228003)) (node (node (lf 417827) (lf 10603724830) (lf 417827) (lf 417827)) (node (lf 15906611397) (lf 891802896575283236) (lf 15906611397) (lf 15906611397)) (lf 139654017630382) (lf 900827138327379996))) (node (node (node (lf 11208302727) (lf 116559171977270) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 14227767350) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973401685) (lf 81372987424776) (lf 5973401685) (lf 5973401685)) (lf 9445881521099733975230)) (node (node (lf 783713206178758790) (lf 1144037461594194016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362575901) (lf 1044920334828765192) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 9002758786880050085908) (lf 17114587351) (lf 17114587351)) (lf 3424567)) (node (node (lf 118208171532435) (lf 9297942725255005323292) (lf 118208171532435) (lf 118208171532435)) (node (lf 48933166964805) (lf 1098963531162615828) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 17181769832) (lf 16040927463) (lf 16040927463)) (lf 3162487)) (node (node (lf 10847144907794593103878) (lf 1135001672419278892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879407022094) (lf 91269867700262) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 68727329169461) (lf 86865915412510)))) (node (node (node (node (lf 1597573) (lf 94568939175980) (lf 1597573) (lf 1597573)) (node (lf 15637815433) (lf 11677384750) (lf 15637815433) (lf 15637815433)) (node (lf 8929188018558074372242) (lf 1130512371275055172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13798700558169410289718)) (node (node (lf 9597722763) (lf 524323) (lf 9597722763) (lf 9597722763)) (node (lf 97318457409680) (lf 1135024762163740736) (lf 97318457409680) (lf 97318457409680)) (node (lf 1810635) (lf 7674737322161552801800) (lf 1810635) (lf 1810635)) (lf 3293449)) (node (node (lf 114908697059465) (lf 7822131135164449013776) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228243487) (lf 936833944040112140) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 114360215797796) (lf 843843) (lf 843843)) (lf 3293511)) (node (node (lf 1302683) (lf 9371846795140289593372) (lf 1302683) (lf 1302683)) (node (lf 114912455614661) (lf 11812429872) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908937) (lf 936857580050448454) (lf 1908937) (lf 1908937)) (lf 734172510832263184))) (node (node (node (lf 2483134469) (lf 1008913530592428078) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 139649654702126) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269653364932) (lf 1130534361642156102) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2007273)) (node (node (lf 95118293082253) (lf 1144024264971190339) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437260579116744491030) (lf 9298167936022699835476) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321693) (lf 96766418878476) (lf 6510321693) (lf 6510321693)) (lf 3359007)) (node (node (lf 1220629) (lf 1143993478645465104) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 1130493675953225742) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 134152230699056) (lf 7852597349) (lf 7852597349)) (lf 3490139)) (node (node (lf 10551960982613777399830) (lf 7895990176750040891422) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614411) (lf 16846274670) (lf 614411) (lf 614411)) (lf 16980484269) (lf 1134996725959720976))) (node (node (node (lf 1105927) (lf 123151745310772) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 1144031961552699444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135804116164807) (lf 135250333057112) (lf 135804116164807) (lf 135804116164807)) (lf 9445872513900345131196)) (node (node (lf 87420906365067) (lf 14362894422) (lf 87420906365067) (lf 87420906365067)) (node (lf 2056381) (lf 10402988040) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 17181032462) (lf 794719) (lf 794719)) (lf 3326247)) (node (node (lf 954848892909928580) (lf 9372080975723843518480) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5839069255) (lf 1130538755930636302) (lf 5839069255) (lf 5839069255)) (node (lf 9003074085041038983332) (lf 13959364688) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178857)) (node (node (lf 1466531) (lf 117658348077086) (lf 1466531) (lf 1466531)) (node (lf 990906280788394124) (lf 1044925283906158628) (lf 990906280788394124) (lf 990906280788394124)) (lf 7986896979) (lf 963877533110681628))) (node (node (node (lf 13355835527) (lf 123151745310774) (lf 13355835527) (lf 13355835527)) (node (lf 7010555477762724118670) (lf 15033172022) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53332287332425) (lf 90169080578056) (lf 53332287332425) (lf 53332287332425)) (lf 141304359002337)) (node (node (lf 44531361898509) (lf 17046986878) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107765) (lf 1130538755527983112) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 9076897043945958047764) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 117658348609682) (lf 963856087936040988) (lf 117658348609682) (lf 117658348609682)) (node (lf 57729796874311) (lf 882790749182656534) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 17181818990) (lf 16040911047) (lf 16040911047)) (lf 3449251)) (node (node (lf 15503515783) (lf 1008900880973955116) (lf 15503515783) (lf 15503515783)) (node (lf 5436416017) (lf 1071947981182058534) (lf 5436416017) (lf 5436416017)) (lf 13724904574675183108148) (lf 963859941058854942)))) (node (node (node (node (lf 1597575) (lf 954857689941966892) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 11677466670) (lf 3154485291) (lf 3154485291)) (node (lf 64327403610133) (lf 1044942876092203076) (lf 64327403610133) (lf 64327403610133)) (lf 17114783959)) (node (node (lf 7453250302387237781643) (lf 138546787147840) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 1144037459110920256) (lf 16308920467) (lf 16308920467)) (node (lf 1827019) (lf 936823495189987336) (lf 1827019) (lf 1827019)) (lf 3244301)) (node (node (lf 792713258540826760) (lf 7379472327789397770256) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 17114325167) (lf 1062934733606715404) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 17181212708) (lf 1876131) (lf 1876131)) (lf 3244369)) (node (node (lf 10478020865789331144716) (lf 117658213859356) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 114912455614601) (lf 16845930564) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 140750776631366) (lf 16040943819) (lf 16040943819)) (lf 89619861766160))) (node (node (node (lf 4630814725) (lf 1135014320159031342) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 116553870213172) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002017000365523092) (lf 140750777180230) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1040507)) (node (node (lf 10537246853) (lf 14227767331) (lf 10537246853) (lf 10537246853)) (node (lf 499755) (lf 123159664394326) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 17181016076) (lf 15101305045) (lf 15101305045)) (lf 3490079)) (node (node (lf 3557007381) (lf 1134986279256588304) (lf 3557007381) (lf 3557007381)) (node (lf 1613893) (lf 1130511268139532302) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 114362363281476) (lf 7315693637) (lf 7315693637)) (lf 3408225)) (node (node (lf 855771350710796430) (lf 1008893184392462366) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15906513099) (lf 16509788278) (lf 15906513099) (lf 15906513099)) (lf 8523735143) (lf 783715955829489692))) (node (node (node (lf 4764803079) (lf 548916) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349391) (lf 17046683700) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804116066455) (lf 1071984265065775208) (lf 135804116066455) (lf 135804116066455)) (lf 2089087)) (node (node (lf 96217938927759) (lf 1144031961552699459) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466523) (lf 747682759421771784) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 96766955749396) (lf 8523604055) (lf 8523604055)) (lf 3457327)) (node (node (lf 3691175955) (lf 8264852999531353325596) (lf 3691175955) (lf 3691175955)) (node (lf 127008023044231) (lf 747682760227078164) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 17181573200) (lf 7047274567) (lf 7047274567)) (lf 3342697)) (node (node (lf 10773132750418740527108) (lf 139648580960286) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1062970472298741900) (lf 1130534359360454692) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16577880275) (lf 10469531676))) (node (node (node (lf 7305658333200028598407) (lf 138549404860470) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959783715618958) (lf 17046683702) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 778333) (lf 114358336749576) (lf 778333) (lf 778333)) (lf 3162371)) (node (node (lf 26939175837705) (lf 5829873768000938803216) (lf 26939175837705) (lf 26939175837705)) (node (lf 12684992669) (lf 698140415009931276) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315920) (lf 107762206408726) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440961)) (node (node (lf 1543675913) (lf 85766202376220) (lf 1543675913) (lf 1543675913)) (node (lf 57729259986953) (lf 85222218203158) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1153018272636338212) (lf 15503777959) (lf 15503777959)) (lf 3391869)) (node (node (lf 15637733541) (lf 109962706092076) (lf 15637733541) (lf 15637733541)) (node (lf 15101206729) (lf 891809493645049904) (lf 15101206729) (lf 15101206729)) (lf 139104664576213) (lf 10940039198)))) (node (node (node (node (lf 1335443) (lf 11544059948) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 8265096203806836424750) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400632852) (lf 1130537660042870852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17249001717)) (node (node (lf 80999653353768227677749252) (lf 954873085252239432) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64324987412501) (lf 9371900862525073948744) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056403) (lf 1071931485487562760) (lf 2056403) (lf 2056403)) (lf 3522833)) (node (node (lf 936845489248239752) (lf 7895990169053459496976) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 175926223028284) (lf 1098963530625744908) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892515) (lf 17181229094) (lf 1892515) (lf 1892515)) (lf 3359063)) (node (node (lf 846763051944411276) (lf 138548935098396) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128106595131529) (lf 720923) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429613) (lf 140751447720016) (lf 68726792429613) (lf 68726792429613)) (lf 954852740864573456))) (node (node (node (lf 13221568645) (lf 13086752820) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651620) (lf 139646432968756) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 1071971070926241872) (lf 48934106488855) (lf 48934106488855)) (lf 2056427)) (node (node (lf 1171471) (lf 1135023665269669972) (lf 1171471) (lf 1171471)) (node (lf 516123) (lf 138553498501216) (lf 516123) (lf 516123)) (node (lf 1810645) (lf 96766553096206) (lf 1810645) (lf 1810645)) (lf 3227941)) (node (node (lf 29139004465157) (lf 9298059812248247402512) (lf 29139004465157) (lf 29139004465157)) (node (lf 14295834821) (lf 85221681332238) (lf 14295834821) (lf 14295834821)) (node (lf 15906709733) (lf 135253084520516) (lf 15906709733) (lf 15906709733)) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 10603642910) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14832771269) (lf 747687708499165220) (lf 14832771269) (lf 14832771269)) (lf 139654017663206) (lf 107212853133340))) (node (node (node (lf 4764917767) (lf 139646432993332) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 123151745286198) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108003719927611542) (lf 1108016360619688046) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304358953199)) (node (node (lf 711647915559436422) (lf 15033983072) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9224227824150015983770) (lf 1130512367248523272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 127553281785876) (lf 8523603999) (lf 8523603999)) (lf 3424565)) (node (node (lf 3691175943) (lf 8264916049926136627228) (lf 3691175943) (lf 3691175943)) (node (lf 8486466154191170060422) (lf 936833944576983060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 16509747288) (lf 7449927719) (lf 7449927719)) (lf 3482023)) (node (node (lf 15369347237) (lf 94561624293420) (lf 15369347237) (lf 15369347237)) (node (lf 7449698319) (lf 882796796832153638) (lf 7449698319) (lf 7449698319)) (lf 2007157) (lf 774708756708950046))) (node (node (node (lf 9731907719) (lf 109955995164736) (lf 9731907719) (lf 9731907719)) (node (lf 26941189365777) (lf 1144024264971190336) (lf 26941189365777) (lf 26941189365777)) (node (lf 761883) (lf 134149546344456) (lf 761883) (lf 761883)) (lf 3350935)) (node (node (lf 10035244958226898321416) (lf 7822122127965194256400) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1564735) (lf 1130493675819008012) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 127553416003606) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3547567)) (node (node (lf 153933104447496) (lf 954848888547180572) (lf 153933104447496) (lf 153933104447496)) (node (lf 57730333745221) (lf 1130534358420930582) (lf 57730333745221) (lf 57730333745221)) (node (lf 197919140266084) (lf 1153049059767681072) (lf 197919140266084) (lf 197919140266084)) (lf 3539325)) (node (node (lf 1908903) (lf 9371900847131911159852) (lf 1908903) (lf 1908903)) (node (lf 123159329702032) (lf 1044931880975925296) (lf 123159329702032) (lf 123159329702032)) (lf 139104664461525) (lf 1134993975838007326))))) (node (node (node (node (node (lf 1138821) (lf 783720904101576748) (lf 1138821) (lf 1138821)) (node (lf 15637717129) (lf 95661135921198) (lf 15637717129) (lf 15637717129)) (node (lf 14295916691) (lf 140749300785200) (lf 14295916691) (lf 14295916691)) (lf 69826975162423)) (node (node (lf 900799099506311300) (lf 123156241842240) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318524526737) (lf 1144030862041055296) (lf 97318524526737) (lf 97318524526737)) (node (lf 104576584825608356753915930) (lf 882780299661443080) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567)) (node (node (lf 97316511015053) (lf 711647909451644944) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228309039) (lf 1130511268005314572) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652176) (lf 140747555405846) (lf 140752589652176) (lf 140752589652176)) (lf 3342661)) (node (node (lf 253979) (lf 1144000075715313692) (lf 253979) (lf 253979)) (node (lf 57729796874249) (lf 11141341222) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 1044942872669519940) (lf 15638257865) (lf 15638257865)) (lf 3473791))) (node (node (node (lf 1409359877) (lf 900815593925050414) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 9298167915131978907694) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007206597) (lf 1044943975603830854) (lf 134705007206597) (lf 134705007206597)) (lf 2023657)) (node (node (lf 11610988683) (lf 13423370312) (lf 11610988683) (lf 11610988683)) (node (lf 11363716799950764785684) (lf 117661971955796) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1810525) (lf 78074720927756) (lf 1810525) (lf 1810525)) (lf 3440925)) (node (node (lf 14161207443) (lf 79169132609552) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 698140415144149006) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 127555160834096) (lf 1990819) (lf 1990819)) (lf 3359067)) (node (node (lf 1302559) (lf 9297933719155262193694) (lf 1302559) (lf 1302559)) (node (lf 1044949476249731208) (lf 16846225512) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16980484325) (lf 10939924496))) (node (node (node (lf 13221666949) (lf 116553870237748) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 1135023662652096564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103366625961301253300994070) (lf 138004547862616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 114852565098911132447113276)) (node (node (lf 2080497671) (lf 1008923977362178134) (lf 2080497671) (lf 2080497671)) (node (lf 1548467) (lf 1130480481410842632) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 127552879132686) (lf 16980353181) (lf 16980353181)) (lf 3211559)) (node (node (lf 954848892909928580) (lf 123154966773776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14295801989) (lf 1130534357884059662) (lf 14295801989) (lf 14295801989)) (node (lf 16443547845) (lf 130855172161606) (lf 16443547845) (lf 16443547845)) (lf 3260771)) (node (node (lf 1351843) (lf 109961766567966) (lf 1351843) (lf 1351843)) (node (lf 14832672909) (lf 1130512369127571492) (lf 14832672909) (lf 14832672909)) (lf 1144045712696983726) (lf 954852741669879836))) (node (node (node (lf 13355786375) (lf 117658683621430) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221903) (lf 1144030862041055286) (lf 131403519221903) (lf 131403519221903)) (node (lf 53332287348809) (lf 666607517547266056) (lf 53332287348809) (lf 53332287348809)) (lf 9445881521099197104318)) (node (node (lf 1187857) (lf 16912769148) (lf 1187857) (lf 1187857)) (node (lf 8389140541) (lf 1130533257969762312) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 8560081965106489327636) (lf 14967038111) (lf 14967038111)) (lf 3359035)) (node (node (lf 118208171532423) (lf 85766202359836) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729259987013) (lf 738675561106538518) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 135255768875116) (lf 16577798375) (lf 16577798375)) (lf 3211639)) (node (node (lf 10847144912192639614982) (lf 1144008871808237612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879004368910) (lf 137999850078246) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 64328208916533) (lf 900806791725080606)))) (node (node (node (node (lf 1138823) (lf 94568939257900) (lf 1138823) (lf 1138823)) (node (lf 1908873) (lf 1135002771930923054) (lf 1908873) (lf 1908873)) (node (lf 1744981) (lf 936856485035114564) (lf 1744981) (lf 1744981)) (lf 17114783987)) (node (node (lf 13624254603) (lf 1335360) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1144031961552699456) (lf 1466419) (lf 1466419)) (node (lf 2056413) (lf 891787498916200456) (lf 2056413) (lf 2056413)) (lf 3326217)) (node (node (lf 114910844559503) (lf 86871082516496) (lf 114910844559503) (lf 114910844559503)) (node (lf 8523341871) (lf 85221547114508) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 129753378816036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457353)) (node (node (lf 1269907) (lf 116558702215196) (lf 1269907) (lf 1269907)) (node (lf 128106595147973) (lf 11812167728) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 8560226107782356140102) (lf 7449976939) (lf 7449976939)) (lf 774708755769425936))) (node (node (node (lf 4630618117) (lf 11678277678) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 4295409716) (lf 59926403964965) (lf 59926403964965)) (node (lf 990909030104334484) (lf 1098987171132375110) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105577)) (node (node (lf 10537279629) (lf 1144024269602144328) (lf 10537279629) (lf 10537279629)) (node (lf 11437512784544503578646) (lf 9371954912317672259668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8389369941) (lf 114358605185036) (lf 8389369941) (lf 8389369941)) (lf 3408159)) (node (node (lf 1946329107) (lf 900799095143661584) (lf 1946329107) (lf 1946329107)) (node (lf 1630403) (lf 747682759824424974) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 135251742343216) (lf 7047258181) (lf 7047258181)) (lf 3539291)) (node (node (lf 10551960982613777399822) (lf 8264925058224903012382) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1925323) (lf 16375570548) (lf 1925323) (lf 1925323)) (lf 1135037413930598572) (lf 1134986279256612880))) (node (node (node (lf 1006706695) (lf 123158389325876) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 15033172020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 118211661586583) (lf 138005219033176) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345000124)) (node (node (lf 96216999387275) (lf 1135024762163740739) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564843) (lf 16845438984) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 82473304375316) (lf 8523620447) (lf 8523620447)) (lf 3391789)) (node (node (lf 116558702747780) (lf 711654506521411612) (lf 116558702747780) (lf 116558702747780)) (node (lf 98531217821732469624815622) (lf 140747891392526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 127557308317776) (lf 1892455) (lf 1892455)) (lf 3211625)) (node (node (lf 1351717) (lf 9371909846634584522782) (lf 1351717) (lf 1351717)) (node (lf 1062963874826322060) (lf 1062939682415673380) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 16577896691) (lf 1008892084880957468))) (node (node (node (lf 11208417415) (lf 123158389325878) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715651750) (lf 1135030259721961526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510288981) (lf 96766150443016) (lf 6510288981) (lf 6510288981)) (lf 17249067233)) (node (node (lf 26939175854089) (lf 17046683715) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094009373) (lf 140747891343368) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 90170020102166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935)) (node (node (lf 117657878806662) (lf 10469408796) (lf 117657878806662) (lf 117657878806662)) (node (lf 44535120453641) (lf 1130511268676403222) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 135256305746036) (lf 16040911015) (lf 16040911015)) (lf 3187075)) (node (node (lf 1035923583015338118) (lf 11543248940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510223377) (lf 1107976778201088038) (lf 6510223377) (lf 6510223377)) (lf 13724936101521842143284) (lf 963857187447791646)))) (node (node (node (node (lf 1204363) (lf 954857684640227372) (lf 1204363) (lf 1204363)) (node (lf 3020251147) (lf 1144009971319963694) (lf 3020251147) (lf 3020251147)) (node (lf 64327135043605) (lf 1062957274601717828) (lf 64327135043605) (lf 64327135043605)) (lf 16577781975)) (node (node (lf 1155085) (lf 138551552344128) (lf 1155085) (lf 1155085)) (node (lf 133052920774802) (lf 16912449600) (lf 133052920774802) (lf 133052920774802)) (node (lf 2056415) (lf 8560226073697495678984) (lf 2056415) (lf 2056415)) (lf 3162383)) (node (node (lf 936828446616682632) (lf 94567664025616) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 17114325151) (lf 1130533258238197772) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 96768163708966) (lf 1925351) (lf 1925351)) (lf 3342675)) (node (node (lf 10478164998020038606868) (lf 9371909845535072895004) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128106595147913) (lf 13288824902) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 1044949469739286608) (lf 16040943787) (lf 16040943787)) (lf 89619861782544))) (node (node (node (lf 9463472261) (lf 1144009973803499566) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723173) (lf 123151745286196) (lf 59927477723173) (lf 59927477723173)) (node (lf 1098999269653250196) (lf 114359611883600) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2072827)) (node (node (lf 11610988677) (lf 14228414548) (lf 11610988677) (lf 11610988677)) (node (lf 499739) (lf 138552827412566) (lf 499739) (lf 499739)) (node (lf 1843421) (lf 82472901722126) (lf 1843421) (lf 1843421)) (lf 3522847)) (node (node (lf 5704491029) (lf 1143993478645547024) (lf 5704491029) (lf 5704491029)) (node (lf 11953940559313576148996) (lf 891797947900542990) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693605) (lf 13154058308) (lf 7315693605) (lf 7315693605)) (lf 3440993)) (node (node (lf 999886538786652302) (lf 10603626526) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14027415693) (lf 16846340214) (lf 14027415693) (lf 14027415693)) (lf 8523735087) (lf 878297595318222876))) (node (node (node (lf 2617368583) (lf 1597492) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 1144052852273938484) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108007568553951430) (lf 1108013062084804712) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 14093884496544902529086)) (node (node (lf 96217938911371) (lf 15033172003) (lf 96217938911371) (lf 96217938911371)) (node (lf 1400987) (lf 882790748243132424) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 107762072190996) (lf 6376054815) (lf 6376054815)) (lf 3211569)) (node (node (lf 2080563207) (lf 86871887822876) (lf 2080563207) (lf 2080563207)) (node (lf 1035945575462789314) (lf 882790749048438804) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 15570108504) (lf 7047274535) (lf 7047274535)) (lf 3195245)) (node (node (lf 10773348923200854310916) (lf 8264925065921484406828) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449747527) (lf 1130537657895387172) (lf 7449747527) (lf 7449747527)) (lf 16577880243) (lf 13087506460))) (node (node (node (lf 1122313) (lf 138546787147830) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 1144052852273938486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 761939) (lf 9127526408) (lf 761939) (lf 761939)) (lf 3187075)) (node (node (lf 44531361882121) (lf 702640710196887568) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091053) (lf 10403020812) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401323098192) (lf 108861718052886) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3473729)) (node (node (lf 5972877333) (lf 10469425180) (lf 5972877333) (lf 5972877333)) (node (lf 48933703852101) (lf 137998776336406) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266164902) (lf 1153029268558086192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479)) (node (node (lf 1450151) (lf 9298059827641410191404) (lf 1450151) (lf 1450151)) (node (lf 14027399313) (lf 936845489918836784) (lf 14027399313) (lf 14027399313)) (lf 16980549861) (lf 10603749406)))) (node (node (node (node (lf 1597587) (lf 11543273516) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 116559910174766) (lf 15772000427) (lf 15772000427)) (node (lf 102762974708232082422267924) (lf 1130538759554515012) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16577896681)) (node (node (lf 9887652990688889487364) (lf 963880282359513160) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325524299813) (lf 117661166649416) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728667) (lf 1098953083654438920) (lf 1728667) (lf 1728667)) (lf 3408153)) (node (node (lf 10134659219) (lf 95667175669776) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047702576) (lf 1107970729880502284) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 107763951239216) (lf 1990891) (lf 1990891)) (lf 3408215)) (node (node (lf 990878240020267148) (lf 139648446742556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1044949476249747652) (lf 1269848) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1639370194860933164) (lf 1153049061915164752) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 954842291477438480))) (node (node (node (lf 10000375941) (lf 109955995164724) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 954873077803057204) (lf 97318390292621) (lf 97318390292621)) (node (lf 65426915254295) (lf 1130534362313244752) (lf 65426915254295) (lf 65426915254295)) (lf 2072701)) (node (node (lf 25840603766799) (lf 1135023662652096579) (lf 25840603766799) (lf 25840603766799)) (node (lf 1007679) (lf 139653010145376) (lf 1007679) (lf 1007679)) (node (lf 16980353237) (lf 107761669537806) (lf 16980353237) (lf 16980353237)) (lf 3260709)) (node (node (lf 46732801187861) (lf 116557896908816) (lf 46732801187861) (lf 46732801187861)) (node (lf 15369576645) (lf 137998239465486) (lf 15369576645) (lf 15369576645)) (node (lf 15638241477) (lf 17181474884) (lf 15638241477) (lf 15638241477)) (lf 3539297)) (node (node (lf 303139) (lf 1144001175226859550) (lf 303139) (lf 303139)) (node (lf 15906513093) (lf 1130494776941264932) (lf 15906513093) (lf 15906513093)) (lf 1144045712696983726) (lf 89620667170844))) (node (node (node (lf 4765048839) (lf 4496818230) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 524342) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553853078) (lf 1130538762373087342) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304358887647)) (node (node (lf 783705509597364358) (lf 1135030262339436640) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1548349) (lf 936833943771676680) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 134150351650836) (lf 15101321431) (lf 15101321431)) (lf 3522869)) (node (node (lf 5838921751) (lf 94568469331996) (lf 5838921751) (lf 5838921751)) (node (lf 1035945575395639430) (lf 1044920335634071572) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 2097240) (lf 7986798663) (lf 7986798663)) (lf 3178869)) (node (node (lf 1026915284114751620) (lf 94562295382060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449665551) (lf 891803996086911014) (lf 7449665551) (lf 7449665551)) (lf 68727329415221) (lf 89620801290270))) (node (node (node (lf 110510650499207) (lf 116559171977280) (lf 110510650499207) (lf 110510650499207)) (node (lf 35737416622097) (lf 963886874261880896) (lf 35737416622097) (lf 35737416622097)) (node (lf 778323) (lf 135249057988616) (lf 778323) (lf 778323)) (lf 3416479)) (node (node (lf 10035389090457605750796) (lf 85771570872336) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362592311) (lf 747682759690207244) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095056) (lf 129752439291926) (lf 123709958095056) (lf 123709958095056)) (lf 3178821)) (node (node (lf 153937533648916) (lf 963856087936139292) (lf 153937533648916) (lf 153937533648916)) (node (lf 48933166948361) (lf 1107970730551590934) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621353597059760200) (lf 1153056756349190192) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3359103)) (node (node (lf 15637733513) (lf 117659287601196) (lf 15637733513) (lf 15637733513)) (node (lf 5839167571) (lf 1062946279485440048) (lf 5839167571) (lf 5839167571)) (lf 1135041812513980628) (lf 1135014319085289502))))))
set_option maxRecDepth 524288 in
private def p24641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3a226c45108990d76197807108aa0d72778c4bd08613bbe2b4835b865e019c1ad47578ee21d5a34bc76f0d2d3bb611a85350b3d1b9e3c086e705853b660e08ed88a3f147c2e04437865e15a41cb835a886710cc245843686930cb41a44eeb8982067a774c49b092a115a2cfc58f0b3d3b6e28d851d00413b4612880de878f0c9c1558ec71db63b4438643bb878e0eec252444d889a1292773c5910b7a3b9630785289dc7015476a47438ee21d0c28747658ede1d92770c32500560ce276fc5910b813b7635286ae9d1b088c16e47019d1a1c022b0c1c10ac20aac0f34edb8382158c0f34ed984ae079276bc25101c93b56193855f08760d3a769c74d0afd1d5618b86cd89d206e2120c7550d9908fe120823f05b93b4639886ca9d9f12541e54ecd9d021d32742c25903c9117e19783911d09117622e849308bd386e0398e1a9d97100c22d45478b9e151c2944ec988260ce22e2c32d0b89016e155805a8eab1bbc3aa857c9d8f157c221834e8d1b1cc4346405b8382016a762c009000a05a202dc55700b6079a1abc32f06ad3b0e036835a9477137c27f47678a1e182c3a187710ecd27960b88a3b05e2277a0b8c2e705c20b8c4f2416d82e200440b64c7d9ae234541508ce298db319463e82a118d93b0608f81449d7f12d427f4ebd802e02946e44ebb8aaa160275cc21504c93ade2a581de9d6b10942524eb3811a02ea0ddc2cb058a138c0dd41ef862607ba758c52700413abe08f816a9d5b18e40714dc384ca18d46e14eab8dde1d520ebc1bf005a08e40eb4ea9823e052a753c08d01bd141e04680da824f063409384a4843b037c10e808d0499141628384890a093a9627384568f0b0abc3c286e58eda1b920d1c18b03453a8e27184fe8ec31dc43b04ea1811a037274fc65d0b793a760e5821d00413a6e00985289d330c9c02f834e9d2f1afc3b1c75b0ec53a5616582d704893a4e0e4856f0a513a462e186889d1f01ec35dc6bb1d1b1dc434547518ea21b663b486d89d1715fc0f28e898b861d32743c07b0e121dbc344441988321de438dc76d0e353a1601e83488bab14a431d85d509491dd6180831a8cff1dd433f873509e13a0e172831c866f0c9419b4e818ede1c2273fc49109460f3273ec1bf03ad190631986409cf709b42e04e7983d217022e8c63b0ba139de192852f06f20cda73ac6950d7917462e884a49ce714bc1be85809ce3047c0a34e6f89d20c5c3334e639cc613c2736c4bd067a0f32735c187061205640d64e69830e0c3406481ae9c8b0c047224e6785ce12ac2658e6589e6398e18f8e618e761cf437c41b9831a06e272fc637097e17e43294e5d8892396e34086b09cb306142788415032d19462618650829f18dc32786510b9e15042944149829200240a74e57802e004427380dc86bf01c41af4e558c72183c33284930bb5394e279865b1ca31dfc39946a18eda1a821afc32f08aa15c41af4e4f862a19a2213c53103ad108e2118427094939362a885829c9712f41e84e49865e0e4c2b4835c9c8f011c0a54e4585ce0c7a721c76f0e993906114828c9c7f047c0b746698c7219a271ec32d038e01240104e3b8806129271cc38f1c5938de71985809c6b2d1c5a284a49c6738c43a747058e621c12718c7710d7538be1c98e2d8ad238aa361c045029519f633e86c2812b064404a4359865e0d62715c32f06b538962ba826e9c370cbc71246ad9c361ab23c3c3e10d061aca389c7870e2538a62c885bc9c4f18e40f7856f0ae619a2712c57506b5388e0e481ee9c43047c0b44e1f87ea13fa6d5c4bb1b55387610d828504e5386e3c087329c33050c0a080209c2f086c1394e15897a10ba709c5711c230cbc1af4df59bea13ca707c32f0aea0d7a706c4b707ea0f323acc7030d2b1da434a47118f021c4236fc7690eb11a1e34386de9c1718dc3284e098ee21c0238ec7810e39381e35287348d071a0c38946cf8eee1b3a6facdbb0e691c8e39e87228e4306346fa46818d021c82702c18b1be9380e38287310d81380626183d29bff16341d34dad898a36b26fec6dd0eda1a9a6fac4c71be9198e31c86629bf716046fcc7010ee21d3a6fbc18d032203726fac2f9034537ce2c885ae9be31b743b687789bdf086c1374ded843616ac0ee82469bd7146428f85bc9bd30c8c3bd4de7812e166c6f142b385660aba6f2c1cb039a0b726f1c21b04951b16362876f0dfd378649d828113e9377e1d884a49bbb18dc17b85ad0ca51d0631987409bb70bfc6e24dd99b960c726ebc6830d3203fa6eac6f30d4b1ddc352469b9b960c6a342c6850d3527de17382e313ed374e06c81ba824f049c0dc4dd18de61b6e3bb86da9b9f0cc419984a49b9b061425981969b9736ec3794dc98296067a6e3c26505820aba6e2c291055d1d0625986428b8b151c1a445c38ede1b12071c5c30a2e1712070c0e1001e038a37dc6870df519de33b87410a1d370e6e1865a8f0f1d743c34dc38f0e1b563ae86d48da31e043684dc1823e00826dfc18d037536f620184309b771ddc3ba4db980c203726dbc6f11b6b1e043564db38f121ad639e86b48eff1e043bf4db1863e36be3bf87810de136b60c580b91b570bd40d143238d0a1aa2190c4cd09e506860c581a085630c8c15883209b53061425682e5032d13de0c384d1060606b227ac4f708ea13d26d3c2ff0641) (q (ReplayFast.packedGroup 6 0xab27e6c4b51f313f2e17c8e0a9f93138433785009f8f189422e4fc58bca37c220ec71b08393f0e18286588e470bb42f2864288931c8c2244fc187f212dc27f4fbf84360a1c18a82729f7b1a6c3214fbb8862126c1e84fb981620472336c4e10cda14026f8c2ed1be2190a7dbc2af0dca1ac27d7c2f51f5d3ed63bf865a9f67138427f4fb181a609b27d7c4bb1f253eb620184589f570fe42824fa989723e627cbc3131f2d3e9e2b883569f4b166c1254fa38b6e196a7d0c135032d37c66f882a68e27196c38983e29f3f100c2164f9d8bf2193a7cdc6090cb13e6626f85009f2f03546e94f95896a140234fc69f02f91c8e39187889f2702b40d1469f8d4a1a7a7c8c07106b13e3e34c86b29f1b14ec7a94dc180d237027c5c56303c93e267a980f51d1d3e1e09082969f0b01ac79a4f838a6200a434586891c62170c21381d91bf60ba410a82c29f0300a407a8e8f1ee50b0e2ab80531bf63c04148830704ca1b541614f7f8aae3cf27bec07b0d1a1d4c75d4f7b89c219927bcc06d0e113dde2ab85808a3f146428f4f718a963dc279dc53b1e75174e2e982969bdb01ec34687531bd93dd62988eba88a7114c7084f738a623d4a78fc68d1e3d3db6379831c8b2f15541ba80290a623db2113c597044d38de29885511c6e3d4a779c5311de5115622a8eff804a013c77f4f7180920d227b7c0250aa203dc7b6c45500f53dae1d984a49ed309846fd45c5808e17127b3c5391ea53a162ae8e849ecb01cc71c4f638aba1cf27acc5691eb13d762ae802501d23d727b0c53b066d16661d785989ebf157402980f11ebb09847adc07b1d2207927acc3931d853d5e1b6857e9eab0184082808d1da13d4e01682311cf91d4614187510b053d462ba8f0c9e970df47a54f4f8aae3d027a6c03b04913d2e29d8e7d1c060ce27a4ce37084d242e49c815b12153d1e2988e369e8b38c43a7857c9e8713140d04f41806a14c42bf8f3f8e9e382419b4f3d8a62160279dc0350672103c0a54e298aae38a21eac6750dc60aba1e7c3cf091a0f5279cced11e6f005c0b74ed18ac6017c2e18ed103c93cd61358f338ade388a787c11f1e1e3aba77ec05d1df93cc62f885289e5f13c434887349a23159476f47598a6a02240178235013e1d6419b4d0b8c5e141265cccb91a1632e40338d0d07b638442b68d109e5b1bac3514f2b8ada3842714ce291c4d3ca67048f278e9e160a792c3171e4713a46df4f218e9a3aea78fc7530b053c760178e769e37057c1a74f198a5e1d6a78bc4c5033d3c56217849b0799161638a87028b07161428485829df7138c0db4d0b9a1634322e2c42b0b893b2603383589d8f13a40de4e8b8762025272ccbc5178e1292714ce891bd900ce6f6852f00661d3c70483389c4f015c77d4dfb8aae07926f6c52f0afd342e1ec8d0a9ba7138c6df4dc98aca38a23c0c52f1bf639da3bbc4bb033d1dc625b85028edf124c218476d8a5e3aea3b5c52b0af91da62568e588ebb062c6e4475b8aae3a2a3a5c5570b051d260e48e268e8f0dc474f4745809e3bea39ec0531db1151e1968546878f017c1e3473b864e3b1a213c1bf084d065e0c281968353061c0d441af830e06ba323c6330c8d07560df81d483b306fc0ec4199830a06620cac18503290cee192833a8363061c0d841ad830e06b20d5c1870355078e0e081e2869f0c9c1a741e583820792398c3131ba5195e31a86568cb318d432c472f850a37b2321c6330c85191631986448cb718d432d46fd86fa3b2235bc6fd0d6d1aae37e86aa8d3b1bf434e46e98e7a1ba2377c73d0e7519ee377867a8cf31cc433c470d8e621c32045c75d01151c3e3ae870e8d331d7434c46dd8eda1b72348c7770d2119d63bb86748dd71e0437546e18f021b82396c75b0ed51c563b487148d271dc434940038ede000a287c74b0a1d1cae3a4850e8e531d1c28747278e8a143a243c72f090d1c5e39584868dd71c9c24346e98e5a121a348c729090d100638b840085871bac16146758dd20b0a045c6910115000e33a80028cf319e4001467b8cf6000a775c18b1dd53c4e25d8ea29dc70dcc7714ec3865e3b0a0f7c1c903dd3ade0e38eb683af14dc0eb46518c6e1942734c4db1cd136ae0c58daa8257063c09545db8c76176a113c1cb044d198631c86608ccb18e433246678c72199a0cec18b0339067e0c5819e834b062c0d241df838e077a2ccc63d0b31193e31b864e8c9b18dc326464b8c6e192a14bc1cd052d1036199840c836f06340db41bd831a06f20dac18d0369194e31b86528e830bcc3a0435d8ae20d72737c6391cdd37762618ddc9e23100c22b4f0f819a0082739c37d1ce5093e2fc867283cf155c0e08f0503cd092612482c9049d3c361c88e2a9d9300cc7644e4380ce1c262b68e2a8ddb15543848e431d751aa635482c30e7a1bb2384c3270e120d3c785c43902dd3a2e0e082591d153c260b78f07802e037a2bdc52d0af5393e2728e4e9ce700cc7398df91d91394e2678e529e0b3a242c04ebd898a3af2764c3250a5e3b22781cdd506313bf61938efc9c1f01cc7074eb582461292214c4291d690ce619283389e0307040f34eff81d201ea77ec43d069d3a160e08e849df7155c76c4ef9811e129277bc06d1c213bd62978ef38aa215fa755c0f500f53a7e2968eba8d1f164474f44558d1e3aac2bf44519d56) (ReplayFast.packedGroup 6 0x389656d836715ad2b7e0258e2515be0e0c5704e259792012a5e7cbcf07020e1c6074bcf95be0de456b4bc987120e1c61b4ac580960d845c68f27158a0e241ba8b0f1e5231247128bc9167a08c47b98eed179d3ca625184990922127c72c8f2918552b167938b8d158a2ba45688f298aa214c47a28f729e4f012c0c781911c7a3c9c56b837d15c13c9e0c8818f1c7a071c1b08b8d07020dd4605832f00423c9c712c2d705a206440c680e51c4a3b0a793c04516ae306416b818b05a209cc599825b12c604d4504404b80962e7a76dc04f167938ce2e1874498bb09445ff4b6781f603d45864af381ea2bda2cbc0550b2d2b2e02f875a8ea319942de404b971a063c0c8804b0ea22b1456b8e3d15962b423a8cb8d0ea22c142c180f5004a1d3c3a98e310d1a3dcc03d8bc300a607c45ee4751971a062c3a8817902f62bd45798ad5808e3b023a8c75115973dcc7188f268ea306440c78e3d031e06340bc8b668dfb38cc76b404b80962e322b9c5730ade15ac5f7457398ba15cc5f6404b9e3e1d44794802b0a5e0cd437e8339081e2b2c07a807b0096014c0c5814916a9012e56580f500f601540c78191039207c456a8b5b00963b6a56ac18b02912b2e0c5814915e51d465628acb0a9e15442ab8ae915aa388c7c281f104a22b2456880eb04621d42565c02f0a5e063c0c585811ce61d3c5658e091c620ce47c6840f15a201140a64edb865e008276bc5530b013ac60c781910a4a3ac2617c18f03223b6a5afc60f1dae176a5a1c3df16612c565fa83d717ed1d662fc8430813b2e345d48b430946124480a809c8eaf0224075809e813b027456646d7972e0d9c5d2409d813a2bda22ac05503220634072826b15fe04be2b1901c813b1d5c5a1802301ea2c5461786d700aa02740978b4117fe09441358be90ac6079480e86c706d238c460a81d700922f32097c0550a560dd47be409d80aa0c9c07a82350046022422a8759182a01240238bcd16be06fc0eb86b90d7a000c34a812f01391d6607a83690eb1115629583750aaa115236bc023204203d411a8c2720561b1c36b828304a22ffc59b8e271e662f7a815c52b0946063c24c8491093e06447048e3103ae396471e8c0b07020cda810c4a3092215b4715838d07a5314678f8efe985f128c24883d0962b128c24883d1204214dc7a986c10d1a1d5c5a18023032206347178c2f1f123bfc02a8053166e2c545ef4c2f8c5a30bc1b9862f18a130be165823505ae092c6178491093e308c1bf8c0b008e2d6c21882a1082a2782811d02318420e14611502386de0dcc61b5021968608148104b658bca04fc5b25021894612441e9804716a605ec5e44701866e1c0403d50138322063458ac26b01c91d5e16b82d1204609cc1288b4303220634809902d004640843ab8ac5007a00ec5828b1515f614d41418e7d1ddb38c436b4757846a0a0c36b87571c623bb40eb902b009200f4568502b95ae00ec5e150218946124480a8ae8a027408c1288b430046408458a902b0a6e39f435e86d905060b5c168901304e540b607380dc96db3b145b6502b962a2bec5e980f505061b5c3ab8eed1786011c5a99029831e06340ba8b6782d22d9a811d0211706408c8108bab162a075c35e86d9179e06440c680e5165140965ff8114a047408c5a1902117562c540118afb158a14dc73e86b90b86409457f902780a63a12812cafb0a6e008c73e8e310e9e40940fe8b12a04b15442bf8389161d408e24884a31686405601e83d2979f096c0758282962b2f3c80a8b14979f08c411a8bce982f305c12d825717d9305e25184990922127c59782591c692ffe0c8818d01c92d0e16582d70496128c0c78491032206345a18bff160640845e0823907a60cb401081c90a3a1f745ed8c1703ae2fd435c856300be170c0f2825101ca032459850218946063c2488191204140665ee825716652d0e5a184a3031e12440c89019046608d457d90219c7a0f4a80fc2d705a239ea80ec191031a03946fb825101ce3d6a80dce9100f5406616582d70496063c0c8881d1042008280bc303063930a60868df69687063c0c88b15168600840e38bcf046230a276bc6290cc930a616582d70496207260bce2b17d70e441c7821096870b2c16b824b202e2fac58a8191031a0cb41978c17185200bc2b1805f1dae2f3c118853b1cfa2d0c35c4ed78a26077a5a1c5c31db2079476b8b42a02f128c0c7849103220724010832d07a540561198afaa027039c6fb501182b606aa807c5430a8210b2806c4ab1bb21912805c6e50de9402631e85958b2a1292803c1cb039209b2802c4c10126023425282cd0345400e2568fa0a003381401f8fb09fff05940b380209ffb100c2174ffb844209ca7fcc32d06620f2a6e1c215018609f418785b71b853fde2568fe91c0e13c27fac3ef099a12b47f48ff39c0e13ca7f8c6ad09e91a7607f869d0e7d3fbe05a81a49fdb126c24a845a9fd71ab42784fe985de026c0cc4fe7898219c42fc8fd985f2193a7e5c4c71f953ec62638fd885930b2416281e91f613f962a481de9fc70c5413ac61509ca1992138c275059e09c27f0c4e10cde3f7e18a86669fbb02bc7024fdb8ce214127ecc2f903413f5e2db82649fab02bc0cf4779896e3f2220ec41d0ef13f4e18884dd0cb53f4627085008227044c2824fcf80de3882371c6750dc6))) (q (ReplayFast.packedGroup 6 0x1347998b2f164e2bc42ab802500f61a2434685c30ea6016c2bf8b4b0a5a173c5a44f3380e63c7434485c31c4e2e1a78eceff15ed300e01d806d00e601c40098ba917b62cc45fe8b0316d62fdc2ab8025070e3d7c77f8c010d161a2434685910ada38242e187531e3a016c5f98c050a8e15ec6014f0d97c6095c59d4c078c5e301a776cae115e63ac61ef8c3c82170414085803a9d1f126424884fe9cb3063c0c885210a460082403c56b0b811ed612885c303c91a5e0128eff0112000e00186888a1b1ed404d880683c7063c0c881c900e600820b0c53b006a032e7478e7c8007070434b85c303ca078c065850d02c2000a6f6c3d9172d317626e81ae8b0b161419b4c298a5615fa5e7cbcf1bda303a5e2cbf7187a3a145f14b8396f605e46244b6789660bcc3224b619b6e0c725adcaf315c12c16379831895f70e1c2988f6e95e70f6c574c3d918552b8625184990922127c59d8e3507ae2cda56dc46b02b62dd2568cf731dda0a0a3c7c68f029d1af600980150aca408222ac56d1dbd027630a8456809700ec5c68af701d603d45948061159900ee22a804b007602741df8361171a2bdc1018ad0807702740258455077e0b2c16b803b048a076c61781dd038e3ac42d28529065e081c36b88a68077027402586bd0a8a00ec0ef46bd813a11541df8b93171a012c22a8af7005e2e0c1188f8d0d7a1a543ab878e95a32e0c5c980350a762b447c6478f98522ca236bc6d71725115602584a3092211540e4878f07992b46701833695933d1c7b949f3a066302a382c3d717551156382861f0e0a11540258e7f172e20461c88f788ea3128c24c8491093e2c241188e588e0b115416b90351736012c5c6809d05a209b43a88811182e344448a802d0462256c7b986bd0d821a5438289f31e3a40624f9c757166e00f46178f0c92b72d0412b8be8922b2ef412b8b2a90232e343a882d105ae09b422a82cb206a091402588110a3a201c1188bc51e1a39fa408c04b1cfe1e3e0c78191065a00f4010475185a20b5c13684551736012c5c68b0915fe2bc40798257065e063c0c88751185e008471580850f211d462518491007a0f32349c3d91655115622a82cb05ae40d41228b9b00962e34251849115ee1a4c1e680f9031e064401e80210ea220445c18231010a1e3a408c81104622e0a3a8c36d06d63112349c20f0095187e16b82d115e511562518491065a0f320eac3d91665012e16b82d1032206345648c5d03aa308430f8c3d009609bc07283df1675012e5648c5d171a012c0fe8692825f302c02a83d707b2306459985910aca1704135812f17b9075656484a3031e12440c881d508aa4054568445583aa317456d845507ae2ba222ac2cb05ae073c1228b8d013a012c5648c5d0d2614f42c887510b5d07565648c5d20462e345648b670096317434981d51612063c0c8891515f638f457083d716320f6422a8af0922b015404e853d05ae0b2c0e78029048a01ec3458e091ec22c141eb8b190b2216bc7998aff07b2158c80e8af083ab2b242518491079a40c4817832d05960b5c0e78245171a2b245b3818f03220754010811d0f1d075616582d7039e09145c68ac916ce31740c5804706820d1c48a895b13e604640ea813716b50756012805507ae3e2403d85090d1638c40ea901d027e2d5479a8b60a05f2e34564804b18ba1a4c04e84a305ae0b2c24c8491093e40dc1228e59004a14f41eb8bd30b2216bc73f8f33205d40de56490358946063c2488191202940ce1eb8c18a06300945c68ac90096317434984a3031e12440c88231202a128c24c8491093e39640fe902f80aa2ef41ec8563203a2caa799c32d0596124416a849f1e663a4a572c20517a51a4e251818f092206445898693046240ba349cb1315ca30ec6138b670946063c24881910d2640be80a8bcc8d2701541b78025032206341eb807b1f12315434585090d261d5c5a0901d01ca09ac5f4502d870a311262ec04b18ba2e92815c5f10c9d31760fe8c5ca04b4094608837b186d40961bf8385181d408629e82d5093e1644294862d0c4e176a80ace3d07993f9603d8e911d093df661e837b1831317656484a3092231741e64f338be2176c311864e9c7305ec5f24c5d9c722b240258b8d031e06445898ae518762fa462e8c151c7a084262ec05301ea00941bd807b0d161a2470485c3066e142439e81e518ba2d02794c37f18892b260258ac917493a1e5f68bdf17ff0f7c5974af384de2ffa570c02500562c12564cb8d15922bcc30f82d705a22b840fe826e95c3187c5c6902517fe2b8273ac91f1266389613d891695c3247c0fe8c169593187c57482d705a207f41378bff15920f7c7178ada813f39d404f475185961244317862d0c9d187e04e85910ea2187c5704b658052009457d461f8a7a16bc2b282cb09320b4424885bd0cd6193c30f866495c3012c5d24ad7808a3f923a8c04b0ea22e92420c0551d0e3b8a3a8c565013a164416582d7048a2b5c24c82d10c4e1d4424f85650322063c16582d7048a38f404e8545038e164424882d50c5210b42ed85290b7a0034314866b031e062c0a6858d113a22ac4208b650f892b7e21d88cc95af06440c78e3d06c21c245628adb15ae0d945704ac5958a0da41bf8c22958b302c1b98c10809702740258ac515be0efc1b087091c4a3c9e1c483811821) (q (ReplayFast.packedGroup 6 0x1d6a028c077017a37dc32e80e7021215445f18053179d00ce2a3816b065e01d403981e3007e01440738b8d01de00cc6fb8b2480672bdc19781e3008201cc29780ef0cba27cc2a8874f006638c45784af780e6404c5798bf715eb03bc59d4af387862ea2028c07502d60cbc0f1803f0a8e2ea402883c316b901460b580750a8e2ea4579832f03c600fc020852f00a201cc03d804f02f63b6c80989f39dea197625184990922127c71a85cf1879151e03a85470cba0014021803f008227cc57a852f0b060146002818d0e9e1d4c7048e310d1a0ce403d805115e23b145a84af195e240a257ac18d16ae05d45b64af1827607624f9c18d01ce03ec0788ea116611ed671c8b548f0314bc7bb465d8a8e05ac19780751752063c0c881e3079227cc3c087b500f61a2c3448e090b862bc473b8bc317ba071c3a2802100da19723dac18f032201340298021038e2ef23c0c0750a8e27cc0b5832f03c61ed43c049f39752062c0c880e701f602ec4f98e0315e11ed65d483c90d161a3470487531cee3dfc5ee478180f619260298b868a8f01d43858ba882d701d45d485470c9205ac385c02b07922e4a383cacb175119f6744874682d72ea40c5819102d61c2c3da80e7078602ec3c0822904861c1c33e8d0c8f6b1c2c5d487b500aa01ec579c68b1c121e065868aca8e1703ec385868b00f601545cb470b9c121c2c73b8b928e170f245d4416b97520014021803f008202ac0b58e09161a302c5658bc30b2f03ec2cb416b8f02063c0c6868b0e1601ec0778b970aaa0d3c21c8df702d62c940ba8b268f0306440c6805500a6013c5ef8b3704d6036a324cba917ea01543c0864900f61a2c7048af187860f245fb8e7717e527ce5d482290486109c5e04781975219240738ba9031606443c083c301760f245fb822904862fcc73b8bc10e0e19f633e84268f03010c5f9855517520f0c3c08bf68a8f01d45d4854713e630041e18b1493e72ea407d89f3078630f24f9cba9159600ac77a88418a5e3cfa3dacba9078630822a3c075031e06342a389f30f6a30ac4208ef50ea61a3403d804d00a205a45b8484190822ea23dacba900aa01ec345868d1c121d4c5788b0d0f692bc65d483d71dea2b2e1e183c9181d27ce0e48ba9031e0644011802b0f6a21041ef865d00d6008419683c307ae303a420c3c918151ed61e48c188cbb0f2459945cf821237da2a3c07505ae0b44137854717ea30041ef85cf1661192601583c917e5173e0c68b15021203822a3c54700ea2eac0298ba90eb614bc1e183c913e6303a2a3c07517522f7c5f683c307ae2f8a03acba90076012c02685cf00ea01ac0348649179219742a38aff17be2da4012855500f61a247408efd17c9151e01d807500d619245d485cf1792197403487b5004a2c0c584854716322b2c296862116391ed601d8069009a012c03d86890b8637ec3b6825916d605e45fc476d807601a45c1465d807601340258bfd16262fa462a80251fc919262e78ba9179201d45d48591007601a403585cf009a012c324865d16122f7c5b8802500f61a242e18dfb00b609444038c308cbb012c01d804d0b9e01d40358069175216443248af717521644012807b0d12170c740865d16d237ec128880716fe21045ba465d8aaa2ea42c8873b1dfa2f946fd8251100e3132324cc2716262fa45bc80250ac60f1c03d8c570d121ed4403454796262bd457f8b1f06ea0f1a03ac5cf00ea151c61345738ade19740a7456f89320b4416a849f0bb619243324547966e2fd45848ba916e63bfc34485c31c4e2f7c01d856f16122cdc5d48af3184231441c08b4480eb173c01d804d009601d41ba8555168201bc578802500f61a243468e810ea6151c5938efd1679151e01d806f17520f641ef85470ade2dea2a3c555009a2ea4009873b1dfa1db42a383bf1821151e0f085731752303c61e8c430b22151c74f8c4095e315541ba8af115ea3c743448e811dfa2c3a5a0c55506ea00ec0268ba905ae0b441368b41004a2c0c5788aff0e8a0f7c3658b190e1a16441a78807161e10ec58f4b4185a20b5c136803b06ea01340258ba909461264248849f00f61a242e18b4116622cbc7428e350b222f6c4038b4a97b7210459e4b4186ea00ec026804b00f61a242e182d105ae09b45d483df168230042c88807180a21045fc4b4186ea2ea47138e870b2217042b9884117c92c36297833680eb00ec026804b17fa2c4c5a08025161a01ec34485c300ea2de40378be90e7b158c39e4075968200ec2e7807702a22f6c03a465d8b2219742df4bdb97520f7c62a856f8ade164473c46938d2634325e4cb0d184e2dce1c3838118422d161df8c0a961b0dd41b98c448b9f00ec03b807304220b4401d806d05ae01cc136804d1752173c22a83bf161a30045f98bdb16622ff458183811eb92c365868b73168a2d045978f1916652dce78e86890d1a170c3a98b490e8a3d8c62a4b4997d22fb477a8bdc961b2ea41df8f270d2f3ca460a45cf80ee00ec03982d100da0b5c136804b0232300c2e78bc9205a30ea2e7c06d00e201cc02685cf16262de45a08be912b61a5a2e7c04d00e601c40368003031a173c60b890512320d4c48e8b0d02b62c9a586cf1d07b61a247198bec80072cec5b98b0d17c63c74012808904ae000a2e7c013175216442a280150ada14a4036807100e6) (ReplayFast.packedGroup 6 0x246448e8adb1209008e019803b00ce126424f806308b22ea435e8023040e0582011c0670045058601d806700c20b4403282d704da012c60b8161123224741a6875080670b545d48499093e0f0c0fa83c907be30bc033806500c2018c22c8cb903aa1b5c2b2803283ab06440c580bb045201440ea43df85aa0f7c04341e3975206440c580bb0b4a08a40fa86d703c2078c5e68c1500a314ec02843df85aa2ea40c8818b017616941e1806700ca018480f803285ab001401b803a83eb062c0c88243017507560ea8c0a83c7062c0c880bb0452063c61781e3004207d429780510f5637dc03a41f58f5637dc09741e39bee078a028c03500a107865e08bf3006a07820f1c1c9203e2d6c5708eb1184105ae7868bf682c3012c16b82cb1226081c12240338066128c24c8491093e30f461583d91c6900ce16b82d104de00ca097cc0f01e62cca03acd0d01e62caa011cbf5180201845a140039752000c0118ac5077e408a019c18d01c22d6c57083df1841008e0198003004600ec038856906c2126424f862708b60d5a011c00317520f2401980231eb24092011cba9065e008c0f1803305ae0b44136816b00062ea41e48af31efa2e6c1bd83db1665000e5c68023175200cc16b82d1000601d419781e307263d641368455182e286a001c00300eb01d45cb40038006008c5d4832f03c60f240fa812f1bee039c3248b93065e078c0c8818f0042071c0b0802b00f61a2c704901d0a120cda097c32f0046078c0978053009e2cba097c2d1065e008c0f182d704da2e340c8818f03ea00840e38e59000600cc5d483c90ad2170409741f5800600cc5d483c9065e008c0f18b8d05ae0b44026806d04da05ac102812e82d715a476f412f8bb604bc0b58c0f178a00ac80d412f97a604bc60c416b82c23a14365868d00f60f6c0158b3282c32ef45ee812f8052173a001c075171a008c01d804b025e013400a8c2103c601c40368002825f00ec009801500962e340118ba9006614f403b82d705a20584097856903c601b413681191232305c2c885bf0a8e14a2097c03b009a012c03a8b8d00662ea458486bd004a01ec34485c3025d058673f803b009a012c03a8b8d00662ea41c78b09004a01ec34485c3025e159416a806b00d22f7c5b88c350d1e1584618412f809a30ac7428bdf00d62d6a03ac03300ea04bc1028b64825f2ea438580759752156c1e1812f0ab60d2c5c68023006601d477681f50392063c0c8818d00d63a8401080e7065a1c1402a807b0d1638246078f611a1901d602a82d705a20634137807501c2039c03d86890b8615ba03ac34b15c22d6c03a8be2825f156c5c68ba9006614f42c88565025e16bc1e18229048605ac5d483c9078615942c880550b8209442b9826b0bb605840eac1d5181d176e07d8af48ae72ea41e483c300aa15cc07d8be315963e2c3628f608ae7015403d81610d122f742e18f8a82d7015468680fb00f61a242e183d90b822cac128826b1f162ef2097c0330aca2ea42c8855b00aa008c29e82d705a205ac2ed80e700f61a2c3448e090b8617041288f8b0c3e09b474981f5078604bc7b08692825f0cb45d4853d0b2215942b9834b025e303a30fc26b170d176e0c581910b5a02ea2b9c0151d3505ae2b285910a4a149c0b5455b80762ea4019855b05aa01a403580130a7a159400a85910a520154025807b0d123a042e185c10b7a09447c58b690e76183c5f742d58aca164416b82d11cf600ec009853d0aca00542c8852905aa127c2b985db0be207d474a85ae8ae7004c29e8565002a3b9a2adc055009601ec34485c300762e34019861f0ae601bc32e85090ab62c647c48ae48cbb015403d86891d020d3c32e8b7b087a312232ec3df164e10f459e461f80aa012c03d86891d02170c01d806b00d2187c1a7876d1d0a2da421e8be48c3f156c2b18bec8ae70d2c7438c171f1515be5d58e85170d151e24c82d105aa127c5af41e19752062c0c880bb0452090c5e0853b00a30cdc7018e7c8047008c6038032804700cc0fe802300a2001401d800b001a2ea4019853d0a8e00145ef8bed0c3e2ffa011c051000a00ec0218033175207840298ac50ade187c60b80230d12170c74281e50ac630aa011c02300f603bc594456f800a00ec005800d0a7a151e2c885650a52151c2c8800b001a05ae16584910b7a1e3c2b7407580a60784077807b0d12170c7428ae917890146002803b006605ac03a80530ad2010401f804300464094028857316a62d7407d85cf80f61a2c7048f608ae7010c81280530046173c34586891c12170c742833700822ea4284853b03ca2f4c12885728b9f01ec0bd80fb186d15ce005800d0a7a0b2c24885910a5216fc2b98547816e16ba028c05116ad05ae01981fd000a00ec01f87b480eb00140c78499093e0634724862702d2116a028c17b182100ce5d4807500660f24793803300ea2ea41e4869680672e9403a8ba90a8e00cc0158aca806701d42a387070a8e05ac03a8ba900660144026806d07862fdc3a28be280a300cc2a3816b00ea2ea402885cf17c6014c32e45cf85ae0b4422a85cf04d919762ab865c8e8b2cec077901b0e8919765d482d705a2115480e826c80a300cc29783350a8e01d40288af317ed01460288c170cba013c4f98af181de01ea4f9c6890d1a170c3a98dfb16911976597865d00a6)))) (q (q (ReplayFast.packedGroup 6 0x100c618c33d1c2930be2a085ae98572dac32d4c29839607241374c2781ba401a611c63d1d19308620184bd067a10b260cc5170b5d305e1848aca982b12f471d4227800a037a048c091044d2f76263818b1f9616845ee4c1188161292607c2e3063d302e3588aff8d4205fa509c0e715fd27b6038816e93af275c4f68a12980f04b47d8448389ae11942414c058d621a840be49ed84fe09f44f64263861e1b441314c03860a0c7a600c06902d12ffe27381bc8a0f141c0028eb297fb19cc6984bf99b961d025fbc30f01863f5a5fac4bd07952fce183830f14e12fbe19187888c8f1aac32345678aca159a5f6cdd506392fa606180fe97cb086c142824697bf12c45ef471389b21c4a5f1c4b105ca2f7e09b819697bb18dc16a8e6f09d215ac5b84bdb8a3614842de4bd385e63732241c3ff09052d6e18884dd16b63f4a566c06315992f1604b8bc48c8f1df43234bcf837201a46df42619a2e32f41308d2a8acf159c3344b4f806e021a591cb4f15de03a45914bcd89ae0c442b9816316b51a7e179869f1b992f2637086a2978b0c8c1214bc380c605ba5e0c00902dd2ef61b08580975736cc7e9418388e2060a157c159055d2ea61828ba5863e2e6e378877f16d92e5e26e8e6a8c0f180c30386771da52e1e17f831c970712f47dd4b7f9d2e17b23a4c4e9062e1d225bdc4e91cde0b540dc8dbf0b6218040a880bd1b8d2de67378f230b6202f41324b7585ce190a15ac2b506312dce0608b4496e3373c0a742cf859e09324aec3190ade0b944ae4b6d89b23e8a021c043085d2dae48c878a96d30c7c5b2c6f116bf36d45654b5d86062b2a5adcdb303592d5e245849b07a52d56352828116092d4e1828dd896a337a412142a98c7a087c16e42638552098a342c31902031a140804b4b817206724aac955017e25825a4c317017a3c8a5a2cdd70d65112e26d816307c20d34242844a87c30fb41a683e09687038465e4b3196620c625a0c4b30c892cf618681ae967736ec3224b3789660bcc59b81969633036458c4b379bd21d0212fc25f0dcd2cce6df808d15e92cc66db81a8965f36dc0d749af86020c0c4d74b2b82de06e2593c4a5164b0ec457a47498e9201ac7914b1f9c8a1bc46da8e68963b09fc5124b1981ae008258ac8dd11b214a2589c6151c9d1ed625e833d0f6a10b2342c6850df12c4602183a693770c0c17f89ba93af09fc14089d696130c045844b0f9baa0ac2584c2ff14152c0e18a8e1695ff038465e80c3018226ba57bcb611cd52bd60dc8dbf00d2037a579cdb706312ba6274831705aa06e46df861500d23c22572c4c51aaa2b861e181a295b703dc6404acd80c2077a565c0c109b606ba562c2811401201e16a88071cdd27ce27483170cd1256e2dd8528927309fc72245db8982176a48ec21f0b31246637d831c922b1d0409685dd0865244e17a80b90495242e05e8dbe904f058c26b81ac8f6b126c1e5454d89663fa219fc33f0a991e4e19e84328f2318d4729478f8aae30a23b6c18b20091d46173900c8e8b00d47a5473b8aaa3d5a398c3791c511c8e0038ebc8e1714b476b40518a720142383c27f1c491c1626c8dc28daf135c80846cb85d63e82362c0531ed1100602b8ed883130cac200408b8312022a2e7c4dd0b9d15ce185857284870bcc12146bd806a3d8234bc05f1f150b2614482c88d2712bc39144538ada114a347c2f51f2519b625c866c80bb017439d4545831a1cc2020c545008119762638fd88093012475b46578c6e062c17c86530b4e168425284090a5119261888db50efe13742e781ad0c02054422d461f89c614022edc1a10346023470c45cf862219622dfc4af026e0bcc0cb457389aa3e6a2b7c2e305020c622b0c74f1dad156e2588fe88a8f133c278453d82b213da251c4cb095a13c2248cb11161e1292241ce5d03590aa63bf865b0cae120c15486e687bf06bc7c78100878b135c0ad81ac877311a427a42b385660c621b1c4f11ca2196216ac4e9062e1992121c4b3033107d626281a283c716b432841e18c263b920efc3171d8d075617f83188083010412181de82e70ee41e284a482d7136c3c381aa82c304842e9412f80a637ea085ce091e7502061ce8eee80fb018c71f40758b2201962b685bc80a30a840ec403b867a0e9a019cf0503c9008e03481728007000c56680230066018408540339752008c019807d06c20b5401d8c2f07860f247158051184630841bb8c0a80a30144608836b181d01461b28363186d012e5c98b9f06ca2e5a019c02305aa2ea40c7819100fa00ec1e1808516522e6c0198021065e37b2019cb8d16520b440e49007104e095c5c3402385aa2ea40c78191006600ec1e183c900460724010832f03fe078a011c03300760634750803300760b545d481f500460d841e481e10322062c05d822907860b5c0c782d104da012c02889150f221e4c010405180460d845d482d5006600ec1e181f5079206440c580bb04520784025818f03aa0cbc3d38020809704bc028807480670204011cba905ae1264168849f006600ec025806700ca0184031826d08b2008c0b083df17fa2fd45b58bf902d610f449c43df806600ec02582d100ca0b5c030826d02c2008c0338499093e018c22c8ba9031a256c0b5890b16d2095c593416b8dae0efc0b5836d0706308a0b0c0670932127c0318459031a) (q (ReplayFast.packedGroup 6 0x183c34f482d8032004c613474992b6077455e82f70b522f9234fc0e7062a0a1410d863916063f7c6f7849903d2037400b829705ba0bdc55e45eb9376308a19fc33f05ce0c5434f86650cc6293c4cc88d911ba2744249848906062b2c53686af05221a946e18dcd0bd62aaa34fc31504ea18044dd8a4f13a22ad45368acb0522058c7db433f9302255419f45eb825a379c218433f896617ac51b429d81fa036409080e7053a18e418a818d0e9239bc2dc82d509d20a1410d82750d3e3c945e781b903c209ac0ee858b042218845e180090b560cfa3a4cde505ee237a34fc8e31582159e17b82dc853b036409080fd1cde0b54527899911b223742dc84e9050a0c540f081dd0b163c940dc826b02a2084403b869e81fb266452780fd1686036417b829d05621bcc352895c853b2a4c2598dea84bf039c57441e3897a0f4c6f483d081fb266454880fd1bf62c7450940fd949e06340908639062e37942748a9105ca37ec06c87491612078c4168a0b170e1bcc37b829d0d4a1a645138dc70b5a37742618a1d0bba2c742fe85f514de2fcc29481cf1e4a159c12480bd0422025c07e41e3952204846fd80d903c6097a556cb8f0dcd29be1d78c3d0551097e1728b0904fe0c7c37986a50de2039c12f429d8c661bcc6dd86a50de206141218dcd0e820a745a0425f8da21d240c28a6f155a2e3c68b829104be2c9a6fec0190026036a6fdc0d90242078c6fd4a5d802e004406f41e38cd6078a4e1c6151d9517ae4e18a5d061217ac0d48edd0d9537ee6fe8998964f12f42748317031a18e479280bd04ca084c16e8dfb164d37f65278abd096609e46f5c6cb0d4a1bcc6f58da7152137ae5058e4514b937a619e83fc9973166c1244c579bfa1b2a62ac2eb026a315c3654c3d9bf6129205bc0b7048904860908abe985717642058296824304845278a91060a0b84611c31d1c2e1bc25edc31118791f4614882a48b130c14615433f83ba084419f8086878f0e54043412181b2048417b82df14da0c2c527899915222af414cc4b31691048606c812103c607ae3158ddc8243036414c82850b120f1c06c829904360a146f1831302423874136859103d616f2090c0d90532086c14282450436071c0ed8b190ce637a409281211c4916263e8884f1116238c175830519723db21e3c8d911ba0a64189818d01b20a1410d872f016e029c1e38e1d04da37ac0f48bdb0042308c09281b4878f0a6406c821b050a02dc39786730626063458c829518aa37bc6f48125024238a42c88075079216f42c4856b1aca35cc68e8d051a9634fc1b383c69c530a6406c867317ca38961018e039902338c0ba8d049bd30c4c0c68bbb05b9315610d81eb04d614a42d28598852b18ec14a82dc9737147429185bc9583149400f8296955f1794257813b1be12ab66e382eb026a3734556495d85d6257455e4a6f85d625745374a958b1a00ea14cc299144929462fc8ddc933737343a0812d1c490a6614c80d91736266c5288a9505ca09fc18c86f30d4a2abc6eb8ac097ef0bdc0f14bf3852231525cdca91053209fc5cd82b09783371c6f48692955f0b9417b85ad1cbe2abc18f8dd51b8d2de61278ddc96932fb43654b43963a2a42538c4bf1f3928a655f85b71449275e0af878492bb04d46e640d99402266406c8e030cd62a44140895c936b2afc2b98ab481b303644cc423b8ca2078206cc9b513ae08ec56283130136039c4ae8cad1e4a13a413a8eb301b22f040dc49d793ae26d654889bb149e026c17789b493af08ec369827912bb026c177895d14e2294454a82ff136b04d42b78dd5032925765278a9112ba1bcc09a86a503292576182895c935f05cc2164651898619424aac0c113851b5e06086d68da739bc1338f248477280411d8a248ca3169c2fb864a84771b4c4eb80e7051a08ec4aa8b428a0f130c328864f0b42169c798423b93ae039c5c78215013632b42838cbd017e26d44e189af04761bcc2b746d38da628024b0c5f90c951b4e4eb8e0314521b4c4b08981042a0c042b786f11e4a1b4405e82650b6219ac73746d3949e289451489d71c0619ac3698301060e2972369ce6f0b62085404d8b791fd211ec11d86d3169209925bcc215062e1a8c3688b789453293c4eb8999144a026c1748a29026a0652514cbf3042a1a8c35286d10de615bc5fb8a9485332fcc505830b145103f603b80fc84770bbc0c286a50d9e19d40ca8299047538962ee8dbc9c2f36d460bc9d1182e29b257fcaff0d4d380e55e8999149e375c35286f3158a0ac45484dfb880e101414b4df785fe15ba134c2dd012309a40484785861618243c285729bdb0c44565469f826a1a7a6edcc31093639b26e8cdd11bb5379e2fd85f312b5375e25986ca9ba3402c18c4dc785d612c409f81969b8712cc09f8fc49a571bcc5c34cb985e612cc3528dbb1971209e18488269973090c6f38644853b0a7404b859b0dce084c1254c5d8d4a065a62bc6a70dba0a8a62ac3191ba20a92628c5fb0a51191e25982f30c8e090a626c49507993126199832d08592e5e0788c6e8bdf2e5c55f45eb9386056452e450b8bde142c2f5495b8b72256a5edc26d04e62f6c7494c4589ba0c440d64c4386223172620c4bd07a6126c21a4c3d863a36dc5cb4bfd958a2ff261dc221014a3a2a61bc22f0c812b165628a909397057c0ac89ca986b) (ReplayFast.packedGroup 6 0x1a45b14c5b80a63a147138b471bf6180402d857716fa01b45b18b1b1e3e00925b1c0530082023462c8e3d0f1e047c3a98b630d1a009c03d474798b638d214ece3500a63a1414e87530d1a00943a38c5b825e0944756474787822c6a14ec0531d0a37ec2a5832d1c6a081431e84a105b6125c24781c7053a15ac2b88c2d18961d1c3108c5a853b1e3c0298e851bf638e42b6829c9c730efc62c429d9bf604bc1288639053938d61028ba680cb18f431c80649c6730946098c4b0ada37ea714c3891849389630b84569c3b38741b3837118253876612837d1819171e2b685c69c2f15ac2e34dfb8c7a18ec0e3832d0a9614a26f7c5550aae2f826f5cbe717f6389c59f4c1d8a5e14b460e4de987ea3dc22c2c5350b0a0fca6e8c2331cf909061208e269b9b015c12b80338aae00ca6e1c30305c20a4418c81630de1363609b8aff17bd360e18184d11cc9302e06083ef0cf91d5e0ac8c0b1cd51a5620087570d2a1b22012c0251d553466014807a9973014c03d4cb78ac63a62657c3170371329e7818da8990f1a945e94c63896e3e62246c49b091a10b2630c4df1f59314624984fc987b12f42164c2782b20c244454c238ce2197260bc4b51b79301e5e98edd0359275e14889d6980b133c173830509e6300e48c873e847719ac156823b05a9300618a866297fb15a41ab4bdd895a23fa2ccc5a10b31169e2d385fd0ca5107634985e508392db617c8bdc8e47062c39145f785ee17da229c30f16d90146018805085af0bac801424b80e2114a001c2d70006166c165824a8ddb017c3764657898e195a5f9c0691e712f0e0348f0e852b063c14a4b03899e2c0c2784b97990e0de464d4b4b895612b43ec4b4385de066259dc2e716752d0618183c4967b0c0c7414b27817e2cf2592c73509e5258626886a30d4a36d439a81af01e613ca463c8c712c2318c07d8cc2963b133c7324b09893612342184b039f6a1cca574ce6105612b160918146848f071c1234ac1898e194a0c0c07903012a4e1c08d82950b05a422c4a7f85ca0662123c1cb048d29be1738c02942714fc1a449cb895612a454249b59b6e303a4d1c46f13252686237846914fd0d8e2678362932313141e540ab815600824b0c8c701de03cc63a435d93e60c5c1ae81b8921312ac25684a9132119a61628668920b36346cb83751929240e4818905195e03a463a490581da03c463049039986329c07b8c62918f32f45cb8d22911713447f581ac90370c0c59746cf8d9e206a437cdb51cd5096e12d82571a31206e4d189a904fa24223f9c2e71f7907d605781f48d9f1b3c4d0827f12051b3e13d8281120919f6268830309e61ab40d7464d96c206ba2f9c17909e90e2e239807907e20e2a080c1010561003e0078f368baf1304347458b802200140a64163861a061c0b1435f8be63142156c4bf12c1036e0c680db03790a3e0a48cd484bb0bcc3528dbb04862d0404b8cb882c736d437086e703520974156416188061922092c5dd0d9d03660b0863902c62d0c18a80d903162b1417a821b05ba0a3c0928279149e2a4460b82e10d5e1b6c4da42af86120aba133c4c10345058e1af8161062a09d40b1812504ce29b21afc163024a284a133c16d139633ca0b1c35f02c20c540b1866304ce09d40928a6d0c9a04940b689cb196d058e0b0835f062a09d4142812501b218e4300861302c6162c53689cb14dd162e0c582f91bca141a0b1c7f31036222c43788c7109e0c0c0b182e91ba1036e2eb82dc8047036c011435f81ce0a346d680d884bf036c600412581b204946d68ac4824b058418b84e9037209d45e7816f003a049416a860f1cde23747928f8504be09444ad835f0b16345c6908d270c421a5c692867d1a59097e12f8160944f0c5c0c5863905f237945ee412582c20c5c27480d90c72289c5e781b9024a08fe18b827502dd049617a818b024a047c11f819c94df29b45488abd05ce29ba513c16101ce289a537ca91149e28de17f8dd0844f001c11340db802e004406d464d818227422fbc5a90bee1932513c6d3051908ee2d0823a8baf04942eb8296943b12fc216478582c61e12505c30316d1260617a8b4a8d3f139c76545ef980a06b22f5c2e1054d058655f80d90bd62604548865d0bba0be45388a4f14da2aac1708a0b158a05844e882910bde04ec34f416184360be431b818b06260b740b08fb09417293c14882e10cba17741828a0a8bd72a444c080d90bd6293c53682e1170e0a4437986db149e0b845fe821b136b0bd405c8b4b048a04b40e782a28bd72a444c085eb01b117562ee85d48bd709e415886f31b761bc43bf828502e2293c55e8a6d0d2626d455585eb11ba236418984e7080613145e781b91b7e1db470c8fff016a067a505c3190de61b6c60382a693032a4458e82b10de21dfc1828b6d1449257617386448bab1804318425384a60ab22b8c5710ba9238e24a8b24855f1ac437282ae8e9308541748674855f0a4415746cf825a0a9a34fc6af0db60a9a19fc007002e052a14ec0e30aed08f67d890010295076e6dd864102431b3c33a829b047903f658786ca81b3036409080fd0cd62af207eca4f1522266425982e714da0bfc5a440b783b602da06cc0fd01b2048414e831501ce0cfc142882d0d3e238c332848911ba1d2455e895585ee40aa471c8dd0c1e1d2234fc3150cc6))) (q (q (ReplayFast.packedGroup 6 0x38e65ef82ef104138ce21f8e32998304142308cc107ae0f646644e3588c20cbc6a583d71ad919fe33f86449a8f0c3c2db80c30e253306230832f1a8233041ed8d4691bb12bc1ff813b0839006e00d88dc9c6711bc44e4e2995e62d0260dcc1b05ad012e06a804a98930cc41968c488c8f191c4754cd785de08d40cc4b4591e6191c3ed4805899e134440245bd86620cb426280b90799146e5a281ae88c3148428d84610b7931262628cd690c3130462444618036005446e409d81aa3c9200ac09d08c20c5c274801f002a2caa42bc2e71cc5118600a801f02d21184430866b0ff22184266887310ae23342348757026a1f5c09d82f914e222ea70bcb411a7736dc80b439f91d60e7c2668331065a02bc26283cd07d234ea700c4f70ff136361728d8c88c30cbc19984e50c2a1182430c4cd0ff238046db88609c03224c434c873183e23aa430ce6b10d20c0c4304d3b8ff2224c46688eb095634ea434ce6b078a21a26c1c46f117520d625682e51b051ede3db8647106937ee25684a90f9137e63358bf6995f08fc6574d3b88d234ec5a04df19c0e2f7a6ecc31704e9375609d87569ba3381c16b4d3b8d5a13ba21ac4bd08691e6e1f7879a9a6b37c43be82bb123109a614b826899af02bc1e64cb982b2333a62fc41119b52a16197801f002a0ccc5424c5b898a02bc0d24c5985f20692623c4c51fa930fe198832d0b5a02c4700469b85da1a6c3494c398c6e062c2638dce985b37540cb4c1f85ce2e1a60ec6a51819306e70384f497f722ac32387c497eb0544300845c97df0fbc3d54b958e6a36ec3494b6f97ea13c25a3c4cf1f85006e5a38fdb003623aa50ec3f50a091f366d685ae887f1f3421f832f041e2dbc1b28a1c96df0cbc1968d3906e234ca5b1c4e316b312ec2804adf8a6e374250ec37d1a89245630e8e6e8f9b1f345ac8d568f9b1f341b38b628f9b0cbc6a1462989ca1292311c5f9065a0ccc50e409d89ca027221fc32d087e188c1b9836518e1188e1978c73087e0cb4197837f1a6510fe197832d1a6e350c1b48c76873f191c3eb404b862636fa00dc647003612ec3eb401b968e191c282804b087e24545b786290a42146c197832d09fe3a8c1cf85bd09be188c00d87cd07ae35aa00dc5210a3616f41978d4707b6330400d87d68f9b0f641eb8cc91ab2006c21d87cc8c530cbc1968d4d1a8213fc1cf84df0c462b7c6a9401b865a0cbc1cf83a1003e0054006801b01ba04143ae862918912d1e1fa89158096229a21fc18b0f8a0fd4747404b865e0cb448a8b47009610fa5a3c32f17320d9c5ac8ba6887f2d1c5ca832f16b210fa5cac331066613e427d84a4968f24541978d4b06ca357a48acb47065e0cb448a46478c8e0cbc1968b59172a34cc69c83711a6d2e563238b59172a0d941b38d56972b191c1978b591a8a0df46a14b59865e2d643178d4a96b32d641b2862f1abd2d66196862f1a7d2456699836b1a6d213e09b8cda8c8f191c5fd8b59114d027619783330139191e32384b30642213c19687350d4a36ec5f78bd304861d045b3812d012e17742cd8c411175213e3238b4709660cb442789150e6a0c845fd484f9176191c5a384b31782213c26684f30e6a1a946dd8bd30e8210545b14b4798362d1c19684f909f62e545c98dce98370cb469a4b5987ea2d6238dc6a70e36106a606c735099a13c2602c3050639191e32383e917f62d6625b8b5897f7148428d85130a4a2c52323c3e9065a133432387350d4a36ec1218b67012e166c1e74bf5919a118c45d464787d22fd432388ba922b1a946dd891517a52fd6259846f09e12fbe3528dbb17a6105c3a04b7d8bba04b459b4b6f8c7213846e74b63865a34da5acc331065a3fe41e6859b16a3025c5a88b66968f0cb469f464786620cb419984bd085a2fd41e685dd0b36025c3234b11806e2c4259ac5c31d023c6c78040cb80aa00a4065443f966a355c6a6836d1a85104e2098cf7087e3522209c43d0876340a208c41319ae104466f4413882a104c69d4b35966a353c1b88d40966b0e0c1b58d44867300d419c474b86a2115a3a3c2f31bb22d9a31dc3911d91171e27f86728aff2fbc22944518aae03ec228403380a600ca2b8c0f500a63d6a2a5c5b715490a7614e8adc8a930dd4714452f8956301214ec37115c5009e0f88026808b011475440279712080c5678e35004e170c3a6829d06ea160c71a429d804e170c3a686c71c1238d4297829d066a15c461c8e33070e3932297c54b053b14bc60e829c8a5f18ec31b85490bfe103c2bf852f07023b822bfcc130ae30e243a5454b853a14ac2c1838905b70efc623429d8aae15f2013c0531c6a0804013838907020dd45fd8e851c65009e71a829d05b6009c3a542db80560b6a14ece35053a152c2b8802780a6080471a829d17221d4c34680250e9a3a047428e27025e094460d8b35160e02342bf805b16de01a42e38c0d196e3b4421c80e71c7e01ec0138b588b8f18f431c85c68aff306c31e86391c2e307a2b8ce35053a152c3a78e0900562c322a5cc1d1eed0b6e297863b0c6e15242ff840f067237e47bb429d84022e440298e35040a3a1414e8747187e03ec16d44518afe114465c42db80a63a147138b470a960cb42ab8f010c7a128416d8497091e071c62d8c5f0ae230b478f80251636010462c878f0e9a3a0465b815f16fa) (ReplayFast.packedGroup 6 0x154e1408b0f1fd1152e17b89550bee382c2d18064821f15ac7058591021d15260278af08a5301b41ac45258b2215b403244238ba2108c2ff40f19aa6332c0788c7e8a4312a4278450789be3c42250c4b707f2140a24bc76f1f2900360068dc08477003411d435f801a0d7a248c00d0a0d123e006895a883b00346f3434f801a2c6216dc00d0bb5078600681e085b3003432b429d801a3ffa0e0c00d1c3106fe0068bc2829f003474e410f801a053a032c00d0a510086006802080bb014c7c1802280b3139430a8660809b12ac267867e804f12bc20e40018fae01640878279004e149400080770421008e0298d188003016408785c70a4a2eec011854b0002018403287aa8003009c31586250f8a152c030800116422fc43db8bd8800301943e2827905b20b4c13780270aa615f43a780011c6206fc5df40018aa60b6413c82cd004e091403387c500ca1d3c3a68e310b86389c02e8521009a07047b98e7d1636000474241c18382009c5ea8bd704b2163c2e488090e85017616c8279059a009c122863d0c6e0efc02e85af1ea614447618b2c80c3019c199405d8942125c247849d09220df4583404d804e2f447b98333162d008e08780590b8e2eec011862b0f8a0a7470e8def004e01345e3857d0e9e38c47b983c11615013670e803d1bde09e401384a1092e123c24e8371179615f43a7874d1c62170c7b98deb092201843114023821e01642e38525177637bc013849705a6127431586250f8a115c3e1874f0e9a38c42e18e81009a2bb45f88bd9189e30cc71386971ee63bf45a6825116422e040868b33004501362a5849d092e115c01387c30e9e1d3471885c3009a2f1c5f08f731c4e2c2c59c8111006e0184043404d9d02170c13c805d009a2f9c6f58b77021a2fca026c02708763b5465b804d177e0ccc0dfcf73160101662e383e91776009c31281fb1c360b6c5698aed15ba06fc2988553064e0a743158ebb15d62b8c3a7874d0b9210ec74087650e861834305834f061601642d983ab0e250b6e70d8549177618940138b85176e2e645d185311dc63b3476b421d8aa639ca087cb911776171c2de87d90c4a1fe42c0810f04121f6a087c557004e0b341c4805306ea0e046278c251826019462582db0d8a079402d8b3f04a22ddc0878069051a0efc10e42db8b861d343b582da8fb7155c571837d15b21f6c718874f0ed60efc57347db877e2b9c0eb83c1158d16062ab85810e9e1d343a98e310b861a343ed8053005204bc68c842704a2039c72047f983ee2e223edc209159d1f6631587c48faf14945d345c78b8e2eea3e4c7490de51f1601385310a5a2f5a3e1cf770b02154c5f845c7892e123c31b86390b8d1ede7b985571e891eae0138b85175a2e9c71b8af88f37189422d4521804e1e6c2908bd08f3708cc1188b168c47041404345bd804e2e122a5c279004e08422a3c535006a08cc7a445258c5e2eea290c23515f9144e51185b7157110fe2a58a1a867300d47048e31067217940ec433382222d3a197c0eb028d049e0918127058a0682190c3ef06410cb618182e5095a066435289611609051e1188ad08157003405080aa803f268454084651511006e23789fc802b114c6d98e68801b006c0a387d70a4200344308d82801b1774289801f001a149400a814b1f6217fa00ac623002a151c290832f066611a4196885b11e6234417084cf060a0c74378877f087e3f0c3ff86011d490cb600a854709562dd43bd877d0dde1bec60f832d099e21e2196c32d17de13ca2a3c521028e1f0c23780151106226c3118861099e20f444b85dd05da12ac321877b0dde13cc196879a8a43224c724832d0f560c14267852110420a0417184eb1cc612a44758623117514862de85470f6e14823dec2e706391ede39f86fb10d1151e0a38b4b0fb2151c39f87bd0df6307a2dec4cf028e16f43998db50efe1f5c61c88730ae639ac46684e70ff116f62a384f5095216f431187c88a4316f427a44eb860a133c2558856828f064c00f800d09d6051c29088830c8f04dc2378cda8a4313ac6c1801511e212b42a3873f0df63932275c6230c8d132606a831304360a1c139446185c20c7221fcdb50efe13dc5fa8fc287971bec80b439f89ce012a196c43f065a006a198c4e10cc10cb64498461114e0054402839f0c461edc19683e907960cc4279432d873e188c3db8015100a0f2c5428489065a0cc63998db50efe13243e2432d865a0cbc1d087b7066213cc66083cc89930cbc7e1860108ba054470043cb802a201427684eb16de30e439a86a5187e1f5c71c88ba873f0f2c2448a85073d118623084890992139c29088a68f8b005431188c50e6a1a9461f8c491c721f6a290c7c506620cb41e5862307ee31241e6809716de1cd43528a7f0fad0f2e290851306620cb41fb83cb079a02c42d747c5803e003419683330f6e10bc62481448f6f31246fd4461831a0054230804b0f6e22bc41483050f8a2fec45584ab0b6e2eb45818dcf098238ca3e2c6371872373c3e284a7097e0b94719889d1be2151a3dbc04b031a1edc31b84c31b9d1ede00a8e350e661dfc62487b7168938d600a84cd09da31245a584f30ce638d2624c3f7189139361728c0484b702f412d4e49802a23c23dbc4530f6d39161e284691fe138f626684ee8b7b0fa42de425b84b6098271dc0ad0489)) (q (ReplayFast.packedGroup 6 0x1c1413b47df89c6004c00c8efb03720c4c06f4705896e138c70f45079f3e187428345d187ea28ea13bc88f092e103433780e70a3a072400581cb0026007400c85d1096e28ec06e8b9b07ea38ac3f6814b10fe06846d682c504ee1c122e8c7df0ba11036400840d09c6138425d8f99111e1f7c429440d89763e640c5800b003a149c7ca850302961d7420681a1059a0edc25248018ef2125c47387d310a62004447487f803a002c0a284970a2a149c2ff887f114e0fd41a4487f90fe20e442248a78f42317a44fc013003a138c657489d892e239a44dc28110391c1640e88ed0e0a20ba44bcfaf1039224e173901690cf12d47e4484984ba34aa41cc8bd0f8e195c46047ed89be004c00e81691f591f7e17087df0fda234c5ed88668fbf0b8470b87f48ba320e43ef88590ba22122441c0870421200632b88ec8557239c2f2888305562004445c3050f950aae0e48ce5002600740b487e319a2057c15587ed0c2a33b2441c3030f971a4c6e584608f4304dc09d87b8892f19c425c849705f23f2c5708504830701e40c1449790a6002c00e81451106125c3d087cb116d1e86175813f1116336c5ef84650d4636d433884b91f323f243d08ded11a5222e33884b9111611c42328f990a0a0fec44f488b827e336a3e5c671097217e4218888b18a1125e00e800b028a214c33884b9092e1f1c09d8cdb08ca3e643e5488b8ce20ab42fc83bf0865104e2098d431aba110c67d4883897219c430f87f4892f19c425c800b003a17e47f38145092d21e63388fa890e717e46de486984621eca430c2eb1691216e27289c290af062c31b82f91bc920f61fa8f128f67202c09a87b29037206c1584829846a343c1188d28846b08e411a8d088c37186c3304821869e3c923dbc3eb127509ce1398c29069d1c865b081ac8e2716b448947018c6612bc34846c5860609fc5798b268bb70c4c6e9459989a60fb41a683e484cf0c0c17287830f121e2c35286b50df6066462180eb063d088e11185988203297c0808a6d04ce24a42ed89bd181612ac4108a728bb7176c39f86fb14be1b1453a830508c228c22edc10114da099c49485db064212ac3908a728d8b1cfc37d87351b761b145068a5f020229b43808a73095625742cd82b104ce24a42ed8a5f04f20a044f482f51bc51c06438866b16d91b160808a6d04ce24a41f78a5f0bb60c0413f87130f6d099e52f882914ca28c413382f914e61c044de86c508c21dbe182830114ea027450646c5820229b42558a5f099a176c37986f91b761bbc4ae876f0b360fa41f586c5079d1c060808a6d04ce0be453985db105229945188a5f05ea27a417084c10606385c80b875114d21bc43808db5196a39a411a8a0d051234c2133c5db1052099c5324829820229b4266846f0a421cd46dd882114e61a4c5184713820229b42558a5f05ce0c7c7338e650df229a426786ef14ea13d418b810114da297c2378a650e2609d2410c5db1c09202656583ef16e520161f884f48d3b056c234888a8cff09fc5f445db815e297c6d689e90cfe040453685db137a133404b892907de1a7453a8305181e1be4377876e8d3b0fbc2668f25017a1a743b7467f94be02bc49482811b5a27a22edcdad0bb602bc49445db93d2297c2e3c28105c6282a080ca5f0976171c53a867f14e6176c494830510e2040413f8281141a27a417a8dab014602cc0d08623137a1ffe3ff8aca8c470c4c31141018cfe29cc52f85c714ea176c494830514de1bc46da8acb137a138c08047ff85ce34ea2f7c27b0ee9176e25d85db1f9229d22edc4bb14be17bc3ff8a690bb626f41fc8f128fff12ec3a145ef8a02138c26f85ee8b8f19bc2e3474389be1d0a3fccded0d5a0c823edc46909e11f66066800c8faf36fc5e782da8f8b132c290476f89ea13cc237876f14c9102e205816508b5186630d861900c9128e23484a28f870b9404d8b5516851ef617c84c702863fba3b7c4ad12ee12ac53982f908d229a4538876f14bd1ede7028a728edf100c3b78a730ce212fc2fc8a6d085a11cc36247ab85ca30b4726476f8e2625dc3b782e70806064c25e87910de6405c4de869f0c561daa3c8c6a51b76266a3b7c63f0c3a185453a86731c9a305c379812d190d1dae2188ad508591c4e2608700820312ec28081010e250f7e692820918ed040625d84ff07ea298c03c8dad13d20fa426c8705141a04044de831101820f7c1408a5e820312ec27f83f514c601e46d689e907d20c4c6e980bd14be0a0408047658b6e1e423a1c3f909fd1c4e3378a748e03100c0c588710c5618946de842d0e0229d431c84e5094a116c22b8071038238840498f248e03100c0c582e70c7e21c432a83050ce60c7426f85070de2116c3248071137a0704789876d071a15ac0008ef88d8b0cf4531466189ca19822f7c9bd14d205b40ad85ee8cff19c47e58e050786141232bc3050c7b0b8414c462389c6374c00681b88bdf137418881ad1a0e1abc35285ef14ca11945f18a6912ee182e26f8b588bdf137418881ad1b6a1bc42f787bd14e517be25a84dd062206b46da86f11fce29c4518897705be0bdc09a89e9063217bc140807712520fe427e8a9509be298c2358a688bb7297c3388a730ba30b9c70b45c789763f42241c15b090516f627080e28b0300ac1bd80530e0100fe046803f001915ae6df82c50345) (ReplayFast.packedGroup 6 0x27c73e450d85221e12130c88f0556014212dc25b04c2332412c8cba84ef058458a424d86062bcc41340198f4e006444741cd852217aa00cc277003207346d6889a839b0064702809710ae05840e682e3049a006442b83170bbe172a126c0191c0a025c42b82fd101236b43ee41cd85fa0c7c3788db5039a0bf435441cd8dee1a64378877f06260c5c206867e80331f4c0e586370032093418981cd031a0b7417b80e705be09dc35f84ad0e8a14340cc86a50e6a0c82286c4ad0e160fbc17f84cd1cc909363e9888f04ee093419687f4849b223c13b80e70d7e072c0e3809701360934076c2e50606134441a831f01da2cba00cc88f105e0c0413b80190c6e058407386bf105e14343d884ad0396071c2d787c3012e09363ee82f7049914360738dfd0396073426880bf0d8a2ca465e82df05ba1584146401981ce058435f85230a3a004c00c87d301be1704792850d17ee377412786fc8a1b039c0058019051a02ec28646fd84ee039c35f888f10a622dc17286fd027e329a13bc16104ed19fe472883707de19fa3a2c7bf1fea203a385c7bb01362032382c30516391bf61828301106d1afe13c82ab0f8d1aa656587f48a1b072465682610a19177e2ef888f04fe23b426783ef10e213cc39f86fb1b4d177e4478857095222dc2fc847d08f60bf413f82b110e2214c3798ddd05221d2440e45cb862620ba126c5ad049915862b082790b961e9c44787f509a2030440d45cb85fa09e43f888870f4a212c1708b688b5f0b9418f86f10de636d4352819908ea12b43f8882b164e1e922b0c561050e0bf413c8dad0fa6223c172831f0de236d44178e690fe9158614382791b5a1f4c447831711da0b9417e8ba5105d14f60b088de8a1f178c2ef850e8a171a9439a84a28a0f1f4c172850b0a7a22f442c8dc70d4a1bcc283831c8a7b214c5e084ad10c20bfc432450b82c21f4c46f884b178222ca283c2ff10e9125e2ee887a881b114c417433b896e3a8a11ec4e31f810846255832080b71e8418f40518392002c009801d038e006402d823d0176051419d862b0c4a18bc0288211010e0d842068cdf19ba334c6708ca90a721bf47b3440d8f660a043ca81350f190cee00e800b028a071c68a8d3119c621a465a423d80b60724005801d038e039c0a2823d1a2a34746988ce30f66141c01882310466103c65a8d6907860f246aa8d3f0a76160419d8c810dfe083c08285c31aca389c666423d80b618ac11e80519a5a016c00e800b028a3354283840f0f662e340e38d09171e2e2c5c888390a720a8402887b90d7e1d8c28585ed0c7e125c2e582fb1a5220a46f2822f04860bf435443399a1234b46978d2519aa14e42e4841505422dfc028423d8e8a058441c87050cae200418e86f30fa6214c35282d6821720a411a8cb080b707240058013003a071c085840d047a1f1c6988d171a5a3424312862f0a7234bc1088d27010e0d84385874f0e9a0ce42e18d1f00b62fac67986ed1a4108f6206823d081e042c3e381c90016004c0e38d311a5a3424312862f0a7234bc1088d270b92021c2f483610ec21582206c16110723f74206882310b2237c43a874505222e1c3788db50a7a1fec32b883304f608545c58aac881b18cc20681611096206441c886b10020a4432b887f10561d145c38b8b0f9110367ee85ae846b08d4206474585fe0c043f18657104916be2918515038e16bc40e88290e8a1d4417f876f0fc51d160e380af081b32ac1198cac847b058400e823d0016052c3a28c4708191d1641c879d0e8a202c425879710891e7641188df117a1e5e140846f1a491d162ff8633038e219440a88b305fe37dc14882810ea21bc45c58d09045e1b9a2ffc7cb05762aba206c7950f3a1eb43cb82ff0f9508761488aae8217007408585f90479042e28a85270bfe18ac310862d0e8a10341b0800b003a071c19e87c7043a35fc6bb8d751afa14ec08585608e8b02bc28a85270bfe103c0e38eeb0856345465a8d651a62357c69f82310e89227e2688e6a913b12ac5ba489797f20c72441c2e517da2f8a43fc81904f620aa3f1c30305fe1f8a43dc12d182d195e0e481cb0626195a41cc2e105c6202a400c84b10d626ec3f882e102b2136c39047ed899e196a10ecce91af635f46bf821d1aed1fa623785208f431be437783208a0f1e8428388448fbf131c62c47c7911e226c3d34705905e207413d888e8caf035413644978a4614542d7440d8392002c00981c70c5a220a155c5ad05ee091a13bc5230a3a14542938b1484e702c41224161911e002c00e827702c2052c623800b003a05840a585150a4e125c2ff885304ee06ec3ce82730276069c1554161913a09dc25d8fc905ce06ec47682731c2e405c46486f109be058213bc89d092e1454005801d0a4e051413b85ff10a6103409d8507826a1f1a206c013003a337c2f288390cde227c0b4886519721fa213bc4b51f9222743e988ed0cae214a139c85305c212ec7e487a7112e1fd44768f97105e09ec5d441bb84ee138c0c6840d0a3a004c25b84ff0e0a00043ef8e2b0376100c7b585068377103433780e704ee138c25b84ff0e0a2e6c0058013010e0fa424b85150396007429381c7003217fc0a5887f0eba068404b82c503762bd413980bd04f203fc429869918da1bdc03c82b110f51f7e13b80e7002600740b787de8e0b))))) (q (q (q (ReplayFast.packedGroup 6 0x33840188069021a359c035874f1c623dcc1e48cb280d731fc6b180f700d6352207bc02d1a36358c2ba80f7046215d41358ede821b31fc0168d1b1ac600c456f8e310e9e01ac6a4857501ee3cf42a88f851ad503de1b08ec280d70dd47ba4069805a346c6b182351c621d3c03482071a9101a60358f50809f01a40278c7f07220e6c07b404f80d20d840868d1300be358c0278f8103fe0442118cef31ad501a60868d13005a346c670803100d2359c56f8e310e9e017c6b18115040f14c42aa857c83ff017c6b1810d1a2633840188adf0d821a342a4814787123572034c10d1a26017c6b18531079201a465941159c363522086c107040631fa083c76119c103de6a483d91aa5017e6ae805f1a26338410380f582f631fa02fcce100be346c6ae817b03fe31fa02fc02d00be34ba079c0331ac60226016820b1a5d017e106876118fd01763a48d5c806700cc02f8c7e80670174659802d1a5e041c1e48d670a6202f45d88bb500520e1c3c780330e9e1d341288e310b86109c0ec8237045e0b0c1eb8d4900da3a9a02ec0bd005a2ec45da805f18fe014c1c380f715f6017202fc02d00af0824697402d805a352402f8c7f00ae34f40408d630112332c4088d6b04b203cc0738105028e32ca079c0571a7a017c63f802d1a9203be01e87948113017c63f802d1a92015c69e80811ac602246a982571c4e0cbc07986c919661b641e482830466359a044c05f18fe00b46a480571a7a02046b185570a6202241208cca8113017c63f802d1a92015c69e803d0722019c086808680af015c0448d5280af015c665805f18fe00b46a480ef1ad63de41b083971e9e358a077c05f18fe15740778f41041e358a077c02d1a92017c63f806706c20de47168d628113015c665803500be31fc0168d491eb219fc6b18d6b0112109c718874f1dea027e1be8d5c811308cc1188d67078632ca02bc05f18fe00d40168d4900ce015c6a98731086e358a02bc05f18fe02246598057005a352433f8d6b1d0a1b1c7188adf0786359a044c53b00d308c40758089013d017e02f8d3d00d204546b1805f1a7a14ec0148053005a35242b38cb301de332c7ac8d5301f61602077c0ef01e9045602f8d3d0a76014c0168d490aae0e042a381150eb6359c12884551ad5017e0148053005a352402f8d630a620d5c7428e271ad6332c7bc8361071a11446a9435780521b1c71882359ee62b7c088ccb30792359a02fc02900a600b46a4838f00be044466582570a921a2c3448e310b862b7c0f28d670a120f247a98cb2822300b46a48f591ef2354c3c68d6a80bf35741c2805f1aa503d629d80f515be04446b341158aae0e0409785c30f3904461e185811aa503d6360868d0a9201a61bf8d5c80bf00b46a48f59072615a413c80810a7e0f0408a8e2f000a18bc1fe83571f9a0d22016c069005a31fc1b98d5c805b01a40168d3d06ca3572016c069005a044402f402d80d200b402fcd5306d63572016c06906c2158c02f8279039e0efc1e08d67196608d40eb802d0d2a1ae466585c31d0a07946b5825101c2038c1fe866f05a901a639d8069041e31fa034c73b0ac6017c01484011aa601a4659856701ea15c429b878504a2359c6888d6a880300a439d856300be0f5c07d8d6b0046159434586891c62170c56f81e51ace094476f4069878234f403486ff0d7901a62b1805f0b863a140f284011ad6094466580e3021202340708ed100d21d5239dc05f1ac614c43cb873b18fe00a422885670e7a354a39dcd630f2e158c39d8d5315921e923cbc7971ac51e966b1873d0f2f0dc46ae473d9966158c02f879718fe1e742e1873d025e332c1288109011a037c0348b351a051e762988ed28f2f14c479085c31eaa389c665473b8ac60f64665820f1ac614c439d8ac90e9a3d5465941118ac604440868cb3199608c401686948f2b019c1c880868f1b03ec3c2c0231d22409a3b0c17b1ab91d260bd817919c200fc681474785f22b023a2c009000a05ba385c28b1f71142e28582d689ef0b9437886f31b6a1a9427b8177032d1bf61708e1680c30e54030402580a60092366c4bf10e5102e273840a8b4f130c2d346bf820225da354c5a5123919fe1ca8e428cbf0c1c5bd412185d2048232bc2f31335172e31b8b7084c718d413145af85c228da1f0c4d307c1159e0168f8886bb13a41ae453d87923812283c4e50c321992191c2e31c2d0bf670285f90533397c1e4842c84e719ac538426f85f22b947e54261860615ba12ec43307921f7a123c6f108c1091636687d91e49064e60184f082c3058440e8279111e09840c9882f04fe1e9a0e5c6370acd064e13c81c7039616bc13987d305be214c0c983010532239a0c9c279038e072c2d787d31066172c4124161911e207412e86bf048a09e40b082c505fa091c2cd874711cd0586122825d04f2239c25981610b362d9c3bd83230d96214a0b0c1cb039209bc0c981610016004c00e81c70492025c0a2850710a6090c25e86ab0efa1d042ee8c7d0ce636f432f8b2b105909160e581c704f209143e942ab96761bca12ec1cb038e09e42d787d304f2071c1728657202e1bc437986f91b6a1a9412e86ef055614f425684d109ee36a40bb84f08caf195c3fa45df862a0b722e5c2e51091091617a80b9048916be17a8e3a8ac316dc6b642738396071c139409f805a) (q (ReplayFast.packedGroup 6 0xa760388e2a821b0bd46d580a3034202cc086429b864a0cac34985e5083109de0738325064e01e463b8d3704ee350a0d7c0c1035d0a0e300844484ef00f4033808684bf135c0f98e5b168109761728f030d9507ee1fa81fa84b3057c2d7424d86863ff2125c20b04120e9a122c325065612c409b871b17c507ee0fd833b0fed071e19e81c70bba1ed4246859b16a239b2120c27f0ee908ee18282e70f56125c44b423783921c7c22342358bba19142cd87b48463138c25d8502835f0c9c19484db0f0e06ba0fdc1fb0ce228720fdc3f503f614120ffc18706560ca424386b7035907ee47484db0cde07fc0fd87d4840f021454a41fb91220b9c0c3832b0652081c3808231046a08340ad81fd03f60cf424a87a3015e383211ac4bb0f3e0fec51d88b10dfa211a118c89104530c0c3ff420d86061c82103c6f3112507fe319818706560ca425982f30dd61a4435186f10ee61abc5e98bdf0c8604b42ee81ff02b6405c4408c17110907fe62281ad060622620fec4b71c3d07ee25d85d083f3177461041f78f323f743e041f386560c9c0ad844683e3139c7d641ef883e11dc21041e7818603044d841e5813e06f20f0c5f904ba1d1a0ecc3b31d6a391a0e0c1c108f2351a0ebc6cb179237120e4c32906561a420e3c4bd166e1d04096877b178a3c52013c46f0d26009c3bd847f0dde1fa2093c18b024e12920e0c30f07de1d920dfc2e30e0906ee6ee867283470bd40d141b385223f12019c033026a04ec4c4403392d204dc51f400b801600ca018c00b006105860058506829b002c122403f801600fa0a3c00b0a4904560058618821f002c08741118016152a086c00b0c45041e005882081ef002c3eb40ab801602aa006c00b001903d6005823a81e7002c1af40f180161242074c00b091d032e005841c813f002c1a740898016172a040c00b05b501be00581e080d7002c16c406980160a72032c00b0381014600581be8043002c032401d8016008200cc2e10e09004e30a89f28017223c00580131b5a0142005c7d3111e004c005801d038e051442980190c56014411481610c4a0ce200cc13519c5004e291851d0a2a149c13b888f04f2004c00c882f060201a200cc289003101a63e984ad05ca1334653831f1cca04b437983e907d61a944518199012e376c5f188b68027004c7ee80188027239c447801904f20a2400988ed081a1e2c37d8a6e802701a43aa85230a3a006414485c113e6004c00e861502dd01a600c8289105e239c4478279163e1fd202fc2f904e501767358db71b4d015e2fc8c2080a70b84126404f85a21264333404589a21b1200cc01911ce011417982f10fa636b440e40458f4e01140dd88d8808b223c00c88e709561e9c13c805b05fe21c2020c313039500d60ee8be480670d7c018c4c1038236f2012c4c30ca5008e0128d63004634f404f803118fe008c69e802b006600942c18d62806700944208d628063013c02f80251ac600c43a780328063008c69e8035004a00c46b1403380461e0469e40319c122c32016c3ef127d00963178d728047008c63f804f004a358c0118c7f005a0834697402d804a358c0168040804b0114689802318fe014c1cd8d531aba0d840128d490aaa00c402b874d1d023bf41ec8d03199600cc68d81c903f200fc6978ac91965015e0228d130a62014c1b080251d763522022c031008a35bc2158ad71b5a0522022c05306c200946a485551aba01146818efd0e1a1d4c2bd4045804631fc02281f31a3501160118c7f00a600c408f80451ade14b40318361004a1bb46a4404588561b0a012c02318fe02041c880531ac5008e0118d63004a01061028d12804b008c6b180251a923d940448d1a804b009468d802303fa358a012c0310046358c6ae83730a7e011c5d98bb702f2340c0128d5307820e641df83b319660d246b384290a6e075c11c86b90196170c07380e90d2e332c12881b304bd00961ec80f31995008e0118d1b004a354c02081f11a2501060118d1b00ae35240fb85971a5d0096029805d0061008e02983610062155c011868b0d1238c4740833d004a0e341e083bf1aba35246598d671dfa075c68180451a250096029833d00461a242e1812f04a201dc0188047004a344c10080491a5e36b43858e27029a162c7838cca804b008c34687530aae014c1b08f3c8047014c1b08077006200946898023008201766ae81791a06047c023833d07820ef43ae8e708083354c01980f0804b014c1b082011a5e009465981c70082359c295805306c208046978dcd00ba332a02bc07300ae07dc697405780ae35742ba8279039200c402381791a06047c7e7802103de388c1a78ffa80af35742ba803102f2340c7e7824b03de3e146df4053806217146b7852d00a6344c0e38201040607c46ae8d2f18fe346c1c48f770e9a1d4c2e1868d1c4e009466587491965014e0298d1b03f631fc0188d5d00ae05e468140578392011c08f8fcf00de05bc01084e700ae109470d845680af011c3918e7080a7015c01885c51ade14b45d88bb50aae00b4697820918fe00a40298d5d1eee079c3a7874d1c62170c21381d903ca0a6c14f8307042a05e41ea405780ae346c0168d2f0412051c63f405783f631fc1ba8114809f07ec68d403199c2357407a8057009e00c402fc2031a25013e0838c7e8063013c665805f1ac6) (ReplayFast.packedGroup 6 0x233a087c02506ba12b426883290656061424386ab0332025c58481c90e6a13cc1f48e4a809f09cc08b8403097e0adc15584e50572403c0b0864f0bea043c330861b009d043e087814708ad058627282c50596199c80481608573139420184bf0c6e192c70585fd058a0b2c0b085950ccd0aae15588ee856f0aac15c4117804a045c15f82b705ca0af215fc11706060af215bc117057a0d742688025095a06141958329063a1bc437986eb0d4a065c08b82b7055619ac31588c3082a2eba15ec2ab05790ade1ae8025095a06ae5d08378822f0d7401284ad022e2ee41bc4117864e352c1928d3f004a045c1728890822f0d742688025095a06145dc83290656121c37d9017004a0d7425684d106520cac0c28bb9090e1aac0cc8097032e0adc1c881c90e6a13cc1f486b7022e0d742688025095a06145dc81c90e6a13cc56d8798822f045c1ae84d1017a05dc0d542b7804a0d7425684d106520cac0c28bb9090e1bec5fb82b705de405c1ae887d08da220215bc35d102e11b44094273856e0d741c9835d09a20aac01284ad030a0cac19482bf090e1bec3558273167a2262139c5f9097e00941ae84ad0cd609cc15682c505be065c09684330862150c24986650cce164403742bf855623bc3358bb8856f00941ae84ad06f20afc34e82ab11aa19ac62942ab804a0d7425682ab0d561b2c42a42ab804a0d74256818506560ca431a84cf090d091630b8611004107c61ae802508de0912044c025030a0cac19482da809f18e4333804f058a022425285931c15066e17a80ad034902060cd814305a600fc040806d03e107fe2738069037906be1558460804b06bc46d87d5004a07fc15b439388de11a4458438d814a02d400e41ff83fe0094474846908e60be472f85f9098238141c68c2111950e361e48f9f1141093619e83f7091a0f32123c38d1f6108de260816700d2019412641ff804a08dc15b81ff0c7e11cc2348247119613a4047861508060d0e16c8456848f22b404788d483ff12ac319832b065207fc401889910ba061c26883030dd6091a0ffc1ff095618cc19583290726061c26886eb0de20d0a1c9c4690fdd0d0e2348893110907fe255863310b6054426687f703fe0c0c44842f185ce12ac69a889c829b0c5c0a64237804a08dc23488ca859b16dc2c44237804a11cc237823711710ade23788b8846f133c255863306560ca415b818706221bac34887330f061abc11b84f2856f18fc15b830b060a1f940478862856f100c26084cf095618fc319832b06520b3437886f30efe1bac6dd8659056e190c30085dd0862050c1788c210fcd0bc620184e70d3e0b4c3b68068859b0bc4047883f08c221f2047c4e7080613040c5838d1b7a0684217819f0bf60b141668343084606e40478068871b139c201814102860b4c3b68069003a0d4c0f842d389ce100c260818b036e36fc2b5806905a63be2178c7e108c21f9211bc2f10cb50096012835d046e18d425584cf071908de474802506ba1f5417c8891046e07d41f787a8846f13d439f86fb046d06b6182846080b301a434f40258faa009402c81ad11210de61958329030e134479741ad91d206bc46d84ab099a06b202cc2b900b10d7e31b84030bf226bc72f405991de232c32e8fcb0a7a016215ec66b11310ae633588ee80b317c42a08325064e01640a38d80819b0344066801c84bf2d7c3994025804a1f520d6c32b065213c415e873305720adc375402586ba132c0d6802502be217c1bc88b902b61fdc0a8835f036a097c474435f82be0b1443b8fdd06be29c21bcc32b065218cc2558378871b0cac1948379973a3cba12fc2f904be02021abc30506ae11821afc2f91cbe19ac3d485ad11de207c1828281181e0d5e37c86ef07de13d2168c5dd1bb90af6195832903260af415f8f2e84bf01b41938d42835b22441ae83270656132c22386810e6e13d427884ab004a1f540d6825f05a2017c3fe833b07de1eba19dc1ef1e490b4645f834f0fd5097e1ae84cb064e0cac22387250df623bc11bc30508c221520fbc4ab09e106b6193832b0996111c39286b7030e097c0d682bf046e12ac0d580c103ed0a6e0328eea83e719cc06c41ef81a20b42012c1af03e60a6c3e78357035e009447084af035e0c941958b9d0676213438c813b083500960d78325098e0be40d08e05025a0f2401285dd03de1c643bf857310d90d5e1928d36853707cc5ce84a909aa18d419583291e5d07ce0f987d506ae23a4257829b0c6606bc19583291076213417384cb0a423cbc39f82bd12310d760d788da86af23bc3358a270fed0d3e3aa8e051f6200fc79241f3835e0cac194818704be135c0ad81f30e4a1a0435b81ad057e1c5c254888883ef07dc44a433b86560ca431a84d50dd50ce6338861e865f3f4c178c3db18850b6e5e984b31e5906be0d78890846f0cac193823685b33c947bc835c85a303340328c46858736ec3528bd3092e1d0214fc4df1d9507ee270866f094106be0d784b7053e0fe451d81fa853f08f41fc84b7053d07ee0fd88a508d6232a14fca3b1196097c3fb42778002129211dc67117ed06be3d481af0fee138c0c684b703f622941948fc904ee3a8c28088ef08e211ac1f486711a8e22e4465800111d220c4201823b0bb6151425287d501ae0ecc032842e835f07ec452830307da06ba11dc4b30475))) (q (q (ReplayFast.packedGroup 6 0x12b407589b683d7253c60584ab095225c4528896a808301040f3c1eb17ed01060208033095a0c8439f86fb05ca079c5c38a3283cf12b419087350d4a36ec399871105ca13345ba895d0bba14cc2978c2103ce0b6c5ef8a4885b710e432a86151e4a27cc01180bd0b6217241f183e50756157c16d41e797be210a020cdad12dd00ce6d6803317ba0104497892311f60fac26684f30e6a1a946e3893105d6294449a84bd0f21010601987b71b5a00cc492804117ba13346e884f280832f7447b84cd09e61cfc37d83c711f100ce0198a5107de00cc276804103cd0fb625584ad1309079e20183fd1aaa19cc272861510b6115c03887091626079a1a1c4ad0952263a019c3ef006509161b38d4a806736b427683fd1a9a13b41fe814919b211cc01941e781c2079a0ddc617048901061f784ed07fa139c6d6804106863552020c3ed17ee0fbc27683fd1a9a0fb41f883ef09da0ff40c68ddd037617c42058297083a086c020441d81c6354421f846d156616dc50f43f18cd637621f6c4ed07fa36b41f8814919b200cc2398d4c8687100c1a18673083a0bdc1f643438c2a0d0a20ec673049e12fc3b5441b978225220c7c18f182106ee30a861d0375053e47a8907121a2f0448840a7829e029c00e43f187e2290454d8a7b0bfe2a8a20cc6390436177a0f3c1e71985105618284cf032510361f484f2881316ac2d28020829f053c00e40b3814602ca203ce4700720e8a202c47308de2a720f2c31303c91006204845a804f04ec01343ed8d3e0fb472f43fba0121aa2122c40301e609141a28c3c829f053c74543ed8b52168c12240b3816601a21edc69315050d5601c87de83db0d540f68576878f0b845c343a180ce0f1a12fc4d104be13ca1bcc2e70e090d4e2378192813f139c1898dbf0372059404f42df86a60e820d1c5b10025020617a84c1034602040d04011802200140a542ab88de2aa211ac46f154d003e00781dd128a2a2c11a89cd06060de46da86f1060619c45fb856f13fd08d600781c903b907862fb806e83a712b460541d180de30020dfc1d103a60aaa03ec2f90cd6197432880f10be201f2088c66b0bee04444aa807d81d2184c600400f956a251411a8a8b001e01f44ff8ab9132a06f618284ad0f8501f64a283ef128a08d416f8a8b001e01f40ee8e05012e0e6c4ff8ab9139a303c37886f70df236d434c86ef188a17cc081407d928a0fbc4a281dd046a2a2c00782f905be27fc55c84cf060a06fc60784a90de21be4553877f0dde29c43de824f1cbe169c32d84f50b4211cc0f08a9f02820cf461e851309261014189809f037a00842c3807d13da0e8a007ca8b128a08d400789ff0b8e2732007c1dd0eaa0c5c274866b001e39bc16a865115ea0f5630780e880b3101c02c4393827605fa1aec30316c908d655a894507de36b41ae8ab9132a12b411a435d9bf2077216fc2df13fd0c9e25982670b9d0b7e1408a8a857b0d041e742b387d20f42155c2df064d07760ee8ab684e709cc0d486010d6636d419886d50de216c41554273860605640d486b11b6a1b9437882b283bb0774545894504e60af218fc60d0bc60e4a15ec9ff05ce0a0415e86f11b6a07c41bc42bd83e20c7a139c27303ba0af4545894506ba27fc1ea83db0de61a942a6899487b70a045378ab887ab138c2a285db017a035c14082b10dee1a641ea80970536292c55c888b154d0f5607f83e91e250d764a289ff05020d721e6c4d90b1107765458273057a07741e68dad132a12cc4308a4a879b0c1417f8a6a864b17b43b1832483bb0c542708639043619bc7bd8fdf0c1e03a41e681dd050a34c21e6c18b05ea26047c382dc83bb0b9c13c899514d20774424439b860a0c0c4e743998c1a0e4e396832483e30c0c0f8437995962732086c4bb02190d7633786d31a610af6545827314460af44a289390de21dfc2298ab8857b251413f830105ce0af454f80c300f20fb43424025804a143a196c0250c0d0cae012867a865300943934327804a1caa192c0250e510c1e012867685bf009433c42db804a1d9a165c303060226b215fc137180d0af625b83f51f650ae60bc8d0484e709cc55a42b785020ad65748210855f0c1c6e242ab856a0992154ce07042109ce4a28ab71516084439f86fb183e29a2129c7a11271036e15480db14ba0a5a11ac4cf09e61cd43528a4b05ae26520e0c3ef038107c617f89b881f308d432140ed85ce0112075c32d01da03ac07c867c839312e419c41ab8d5e1ac433a86e504a506661578e6a82c319c45b1411796f22fda08ac30505c6114c13d8db0821f0c0c13d89b51cd1022610d82850e2501660a08c30809f045402c40258556009445c81f11121009601288e901ea013a012c35d099a0094179863306ba12b40c2832b06521bac04486a30e661dcc096824309e61d04322809707d217742cd8b82809f1fdc012835d095a06ac1ae84d1004a12b40c2832b0652043c027863305e6121c37481c90d561dec39a87410ed222e2087c10f0c66013e02788e8821f013c1ae84d1004a12b40c2832b06521ba43bd8117021e17743a088e8828f054442d4117804a06141ae84d1095a0ca419584870d56013c09680891b522252087c025009e043c17282f31129043e2198025030a0ca4195835d095a1344374877b009e043c2cd8b67067a3bc4454840308ce) (ReplayFast.packedGroup 6 0xa0e1a6838a829b0d342cc83e10b62121414189f2822b093453c40d19be21fa2034c0bd03fd016e02d8a08809f0d1c1a2804e80b7045402d834f12de045402d830101ea0af202dc2db022a016c034830114a612ac173896f1b5a0cec06884cd1cc609ec4f1406985b6045402d896f1b5a02bc62384c5029a011c30a8013047201a41e982d91dd10b6e16d8301099a292c234843685b704541a0837905b629121a0c4e90c7206342018c15075e185400985c10ada115a15ec8831489045615e805b022a3f744b7411586020d0408a8973149a295c6d684cb08d212ac17389e704f6398a08ac4cf022a114c3c4878b0dde1bec20f8dad13ca2e1c4ee441f92e225b423481f686830c041a0897314ae02a425582e7099a0d4c5244341899e0d0408a84530f121bbc3f4896b1b5a27821a0c0a912e20b9c16642bd8a7a295211ac6a51b7614da112c27b12bd077e1fb81c681a311a411a4069802618541fb840b019a077c0b380ab079e0d0403483b11d1608941e8841f0b8103361fb80d1019a02ac15e4379899a0de4558453f8e123ba229ec2e50a790b6e26682da8a7b16dc29dc4cf0b1114de66b852089df0a340f48d3088cf09e47d243e38f4209020e8c9db1fea259202dc92500b6294c5188a0904fe0ac437886d10dc207040e88a5484af0fbc71e425587de0ee2129c4cb05fe0b9c25584ee835711cc402405b8956016c4908253140d016e17f82e709562824492827f00b506a60c38159035606a412b82550dc50dde1818e2886bf139458986150b7603ac005425d89660972153c29105d21bcc15386db0fa10a9e31986f10de61b9c6dd8c3684733b7c2888df283b70bb431981da83df0cf473683af079e30bc12640a983de02a203fc07f045708ac1f1852684570ddc1c183851911079e66d8ccf02f23192041cc97120a0dc4646407f972e325200ec08300fe0072078c1e701e105fe21d844302fd03c60788a90838b100c3b540f1940207140788a4e8447139c1af40f194da3f744cc8abf05220614182863505c60d544eb8ab50de21bcc37386a51b8e2aac366812d032a08ac078412185fe0b8c18c81210de5071607481c5157e289408a8a00838b280451281c5021e274418082e304461bc418d422394da28940e286d10dc2074633584668243061409a829101e31b6c3528197032a0a8c153847b047208b409040e9862a19ac32881d101e20b1c29880e904460082298c66b0be239520e8c5170b760742240c75f0bd10786240886e838b09ec5004111862a19ac08884891fbe19942dc81e08387070c0e286e6813f02340724043880612d427185450bb6035c04f806500860a6a297c30105221f24169452d96d63f0a293cd851b2e0dfc64b45258ada386c13840f785ea03da20cc18b05ea1062291c66f1fc5145628a86ca8a4312ac4ae451d85022ba223bc469099e0c2c304844908ee0d8a224c57302be112228ac13515fd143e1a68a588a13132c3ed41e983d239d2028c2f5015a0142283c30108c10abe0af82ae8a0704b40a1814102fe05440f240518eaa3c943a280510339130626082b1170e0a044f544f785022812228c45108c113be234819289830b8c17089e6894f0b5c4cf44498c12112208cc07f0231127e188869c864b1814192449d861a1a72223c30315ed09f617284ad09a20c0c13e8192863b111c18e40d38286050406780d3003909f6172827d202d126601389c8892b134424a44978fd2291224ac46f1ba9107e1a8841e892316dc4ea448f88de2aca126c4bd049909f625684f683d309f407381e8890f0fbc3db43fb85d60fea0f0c66b03c1118e23187c488ff119446e404186060102236c033001d119e18b865e88ab0bcc3c8445186020c1418189b2888f0bfc3b7444589560b9c0c94437895a0b940c94433826a301a217c2e10b110de63f48e0717c50d561728b86826f04dc51a42d385c617ba084c4e7080602a43b680d102120a6a054c4c109ce0b4c054856a852b12ac1bc427d942a09f44f741e98e0e0a044ec40b782ce1c2201bc03706a9029e10d80b704361cbc0f480e9052a029a215c6390c51109e2448ece884b100c2138425010d109e01e8039085d109603180671f59108e237898e8843005c0048a5d03fd107e24584891c49106e20d89b0883b127c20e441798be356c20b8d36883b127461582dc883707044ea43fb852204d415343e387120df464243cb88de04ec27782a30d0e1cfa122c2451ac90eae2378a8285b71fa470385be83d7030406189a8829f0ff46ce40eb8806115c0388eca80830c1417f89be806701044998041006603ac0a783ab14a225220a7cdad008223fa075cdad008203ac16d814f11fe2f7449f813f1bf20f8a0a7c14f03d60b8447e89010d260f2c3be42db85b60fc46d6804101d623fc5ee893f027e0f8e3d5894a85b736b402080eb11fe07ae20d893e81d72494020c0eb03d636b4020898281d728e4020c3ef1b5a010407581eb05b50eae6108b7d18690b6e16d82f7075612a44c785ad1cbd0eae605895685b70b6c255899c85b7133460584f30e7e1bec1e3895081d7010407581eb895a06ee6e8832081e70bfc43040eb89ce06340198dad01d6129c25480f305ee0d7c4c740f3894e139c0c68909080630841fd81bb0e9603ca075c04106421cfc37d83c70d7d01066d6804103d6)) (q (ReplayFast.packedGroup 6 0x2c05a80a7062e13a40c6800b0c72238c025850b026a003c2368c1503d20a3414740a78016029c05ac0e907da012c16b86a50e6a151a053c04b0a1611b4070893280fb0bec134405f80162672025c00b1305012618b866b05ee044416a860f01b5007e1ee890c803b13cc24381c7127d002e00580af003e01242558027003a13a419d804b0eaa287c6238ea90602011c23081af0df2166c26686ef081a0f3a00ec01f009218fc00580af00fa07bc26680a7003a017c0838a9f08e607c4222401d899a12ac05782e10596118422286f30df211cc6dd86ef0c8613cc2ee801d049a19340648a18814f012400f86fd04a626f203ec049004e007c03e89c90092009c00f800b098a02bc553861509560b842688303202e08340d786f902a2166c3778fed056613ca03ec63f0299017e18a84c505ea066c143821b01a609b40538fbe8093002c024805f03de2adc00f804900be002c19d80b68093002c024834f0eaa311c754804700fa2adc6238755023e13a418b8bcf1e4a36b4025834f098a02bc30a80130472033429f83d280fb311c3aa811f09d20c5c5e78f0a8093007c17080490716274c268830306f2064a024cfdd001736b403e84e9003e062c31c800b0092009c12b80b504a6040212bc0a505690126005807d09d2007c0c58639004e24fc02480b5801e100c60a83b1009d012600f8dad001601f4013893f095613a417084ed08d2142439a87370e7e36ec35086fb0c86191415885dd0b3607a428180b50f26150402483fd0a963432005cdad00fa0d3c274801f031618e414182570016280c14082b104ab1be4377825484af0d3c1c58a0306f20a0457482568017003c30a8c15002603ac1d783b11dd215b400542d98956132c17084690a12260405c84450e6a1cfc09682bb0db636ec37d82a30c8a0ac40e7859b04f20922141c07d069e252203ec07d003e36b416c8283121e0ad419ac28113490b6603e805f13a60a0e00f84d1028f0b8437e820d028e003a03ec2830066007c03e82610932097e255830304be17fc49f42619292274c215835d04c10a0e007801f00fa053637e8462816f1bf44e9401f816e007c0a681ef8c2a13940c586390806305422b83af076203ac00580650ada19a462d414d829a07ae0138a82829b2a5c7ee80b6803f02dc00f84e9062e1d545e78e3f188d041e1fb81ee803f007c54584ab08d227146138a5e81ff15444e2401f803e017c54b401f816e13b400f8fdd1396159427887351b760f6c2b18a8c816f062c31c81eb09d203fc30a80130752305442d83b11dd208dc05b40ff83d60d3c276800f01fe041c4998a9709560bb410887350e7236ec38786450b3602d419a833d050629ea083c1eb069e003c26580ff062e13a42768933152e285425582ed042211a439987350e221c746dd814d0c86191453d85dd0b360cf459983ea816b15241f580b505b2050408342d9886a1e4c24d83fd132107ae0c58639075207ac27286150806305407583b100ca0a6c1dd8e1483d70ea402f800f12662a5c16c89c481c303840f58440875301f45418027152d03fe03e8563001d01f6335807d1bf213ba052c93f050227e2034c097016a029403480fe803b02bc1f4834707520ec400e89cc85e31fa454142df87520ec400ecc35067a016400e82df00c9013e0c684e50c723054027848d1c2a04b42ee82f083a3074402283e0829b030c0a64491933a142c55b40db89d2036a224c13b131d110614681e919790fae24681e287bb030c4d542d989560b62022c2e1008904de166813686870d647c8806d03690b3609a813b12f903d602d850b08d2132c4b180f5133a260c180844481eb0b3402d850b12c611a4265898305c20c040c980f506850b3602d850b1306132c170850b133e0b344b1420787ee081a1e5c49113610ef65418bc1147106261f58a1a818f032432640c587ba031c06286eb065611042e68188848f135422441b3895e06ca047c247011d075617081d4843f0c0c2af41298252087a135c4a90795029e13580a683b30ef40ec4407880e052a0e3c3e9038d04fe17584a9027e12fa2b3c0c10b3112fe26884bf09e1159626584d11381158e2b18a8288c7274c4e48463136d158e2318a96885710ac6054463972a118a2afc311061a285a11ac4ad0469157635186a5065e2c922abc6a30ee6195a2aac7331b6a15467348a14865f36d43bf832e8a9733ac1508d9a8a93152406589f28a93032c48a41979fe6065a2a3c321126515162b98daf078d150e3bf854284d3147c1344225844a258a2a1c45312c515063c9848684c309844a4442b895612a44fd42ab899a3fda12fc3ef04bd088623482aa82331bc472640cf88e629ea050c3f70231025611080cf0762028404a43a987ee39b20b5c4e508b6115c215815106960ea40b544bf98ba1cd2111c4bf031a088a29bc36f1b2507fe6508c6b0886323a0b3c4ed07fa121c6aa40ab81aa0c4c5ff816702ca07fc05585368a7b0fa47368486809f100c0c684bd08560ebc027453784423a2a242c94b133e3fd4502443787d629ea1f0c91107c2269a20fc4bd08aa30321f0cff512b10e2e25584a915610de62378ab0816302c4124434787d6271a1a2c3ef121d0b6e3da848685b311a436b86ad04ad0af625584a91441087e2ec829681b718e40c68807043e036a02dc05b1471) (ReplayFast.packedGroup 6 0x266276800b00b618fc33984ab0162005421c89d7093e2714189850f0686352a045c1eb00b7016c0458099152d02f6111800e8133039c05880b5016e003a045c05b01ce0384236800f0756032c05889ef05d2133c17887370d421ce41f780150626223452f8a8306160a441c984a916060d8c135815102ba05542da85b30c062ffc0df80bd075a085c04c808a81c302c405bc9d7020102d617c8403098a0bf2054c2f908d2381472f83c307de353202dc01500b603b405480b701c102a6076805b01522a5c05780b10fbe04b408780b5138a033c05884cf0eae0402087c4cf1382296c3ab84730bf20452076c05b002a032c49980b79fba02da065c9c514be125454140b7873e2a32054c4c5126a251417c85f91c0a100c14c405b8162275c5308fdd124d008e72f8019879230f200ac01500b6008c06581ad0de61a9416b80190a861bc2048c2e1082900660058091002a016c27680e301da008c26780191fba19cc6b68513142a02a41828a1f057a02da00cc02301da002c0488015031a13b4236800f03d20a3448f84e707de006420180e90ce630246bc8c1507fa30c41d88c2100ca1884075401981220fbc00a805b143e12a400c8a1481db024400a805b099611a401189d701da3f7450a8305088a283a076c02308d2024400a805b123e0fbc07684f48047024401140ed8e7e1bec0d68a1481972854048c0cb0382032c00a805b01da0244229878b01ff1bec0d6898281eb015c4bd40ed8016038c06584ed01da3f74339856081db032c187801500b616dc3f6878b0df606b449940e1926a03a400740db801613b408b40cd85520b5a065c0cd002a016c06582ed0956002c1f18a98819b033400a805b019612ac00580b1060221844cf40cd819a032c255800b002a016c05885070df21bbc284802101522ae2066c01500b6032c013806e8197032c073800b002a016c06680db08da1212066c0cd0196039c005801501c2003c56180e985f2088a070c0cb002a016c05882550a0d036e005850b133d0336065801500b6002c55984a915320b841f140cb8016005402d80cb0162141c37986a5094d032e00580211fba2b0a037c00b1565005600a800b00de26cc2678a0913520b842c4800b079502462bf82d680df00544db806f099e00544e285b7085d01be00a80458016275200ac0cb002a28242688045095a0242022c045002a258a022c045002a032c0668a0909a2002c03780db016a285417084510df21624377800b087e11cc0c484f481b728240058a1105c2144c2c440cd819a12a450f40cd8622287c2688a090fd202dc2aa40cb802a008a063c00b14a9029e005899e802b005405340b785c20d4a053c00b014e02c205ac0af07ee0b7a058c00b1531029e52a830d09a20b8406340918aba0b5a025c00b095a12a44c940458016011420d804a80fb0b84120404b921e0116025804500de11b44ec85c7142901be50486fd1429011602581c10096002c52a80451531012e48f80150041008e0058a2c8043252c005c00b00fa008c010809d136d008600584cd0042012c52982e704fa01ba03ec0210016012c52984ab124a01f44f1828115d20c8203ec00b0042012c529846d04a628c202fcb130b72062c31c8c1507620d7a027c3031c89012e07480238016016c4db802300162824010830109a2012c13e8a5312de12ac24e8a4b03de29142378444809700840058a091bf2043c4f140238016016c4db800b14120084268802303d20a34698866b13ca1b1449240239bf200840058a09124a074c0768dad12e1008651c800b80fa0084256850b05ae1aac3be800b04fa218407e82bb04f231540e78023004e2d9c2cd82330096025405889a513fe013c4fc404b80160084256886106020b5c35286f3078e2832011c00b004212b4430830105ae1a9437983c704fa142c01180e914e5008e4d88a2307e228aa005c021026a142c005802301d22a5c59b85dd077a12f454584030ed6216a011c0210a16012c01183bd06822a2a025c0210a16008c54583f1152d008e01082d70d4636d407f402180fa002c0258091004202540118027131e013c0668994809f100c027402380460086048800b0042009c4c7834101ea2652010c02100bd0246005895700960b84268806f888e1afa011c0e900bd0086005804b0cd637e432882251a620ac410086f51a2a1a8404885f914e20ab46b882c7058a1684150853104ea01bc01089950046198c2b6817f1a9502460a4844919c501f600580a7016a0c5c3aa8f2502a201f4256850b026a0b5c43080fd0a2a003c23686a7057611bc00983f105f6024436e85eb014a10742ee80da80fb002c05a8f250eaa0c5c0c6863900fa03a4065800f08da004c0b282fb0122107416e85d3016e036e25e876a8197002c03e80e9014e032c066c2530d7d032e21c849080fb002c05a84e9062e2f3c7928755031a029c31c88e31666297411f866b0196003c236807d0025032e27680b703c614f42cd83b90e6a1cfc6dd86fb0a4211841808964816f2674013898e816b029c05a84ad04fa142c07e846d066a243a05ac0b701d2029c00580b5001e2c4c06684bd0806216c065876a819b02d42368261004e097c4a940b7814e02dc256827d0a1603f423686ce816f029c00580b508da13bc33588ff12ae0744268814704bd02d637e8956814f)))) (q (q (ReplayFast.packedGroup 6 0x11bc0208019009e008c4c582ed095600641fb80f901fe1df200ec0170036016403480cd00b2006c00b802100d2133c5e084ad05ae1a9439a801c80d312b40dd846908de11cc16b81dd128224f43538c210dba17741fd892a80b30084267801700360104176805908d2077400c846f009e01a4239898a80d312ac61085dd07de37d4321404f8032263a025c00b1585010600c899c804f002c2474017804e005c034801b08d2006402785f908e6012c610898a802f005c01384cf0036006402084ad05d611a41d585f900de1b34610812d086e065a037c473040e29e200bc02700de0c1400b84ad10c1005e037802700360b8460286f10efe2d1c30086f90dde133c00c8469001e130c23684ed009e17e420186cd184210b43b580471d9611740a28e5701de005c1fe8487017613cc4818bdc80df006c1d585f908d2003c61080ce808311a40204069895a0c144304041808225fa027c01908450106237847301ea25f2013c01b0016008402784ad05d611a416b846f08e61a9401386f310c20c74020404f8032002c4bc898713460a441e382e108d211cc379899701162632013c00b150e29f402b8a8e8043008c25682d70d4a1bcc39a832100dd006e01084cf009e0084013801b0032005435f847700960e7c4ab404b80322652013c04b004e13440c384ad05d604fc25f84f1027a04c40168732804f012c00c806909ea009c0d6832f0de101a6399873f1b6a1bec44f81ad12e9012e01184ad05d604d425f402d8efe36d431a8311188631147e985cf03860312010c02d0045006e00d84cf009e012c00dc01b0042008c25680690a16107c0ee406f801624dc1e3892c80d3002c4a683ef1835016600c88fe80430084267804f0042012e0258357004d012e00c8bdd012223ea010c01b004612b400580db0042012c2a980f313d5012e256800b01e624b2016c4cd009d006e00c801b009600640a4802c809f12b46e884f0809702441ab8bdc805b00641668cda804f00644c140238032029a010c0190016261c49b82ab13e1006e00c804b183a006400584a68033006c00c80230029006e00d80330036009c6d689e5005a013c20a8020805b12a42558a46804f3f7400cc0150032011400d802d004e11a4239800f09ce01645204027804e013c010802d003201a403782f9017a008400d805a80df006c4f1828109d6294a034c021003611b402dc4771461016661a8059046e050c0f2402d803600b4019c46f148900b6027801b004e00842678305005a1cfc37d856f00b600cc4f1405b8042133c0278305004e00b439f86fb0ade1cd46dd801b001e11dc4f1801b002a0bd410d8089017228cc27584670a41013e00d8a3880330064255801b004e031c3fc801b136d006600d8a53004e13b4005805b00d2006c17c8e0507de26dc137804f049e003c72f8403003101a602d801b00d2294c05480b5001d01a600d892280b7008401384cf003629143f4801b0e6636d46f689b6805b006c24b402780362492010c0c70037005400d8021004702bc04a81f505920a6a010c01b0142016c00a80270066008426781ad0de21be43bf86ef1f861804011802d008a01a40d5806f090e2a8c6f0829480df139c11b8eca80d306b437c86ef0de636ec2678305129212ac3a88b7509e6166c2ee83e905b5011606b8c3a805b133c1a284f30956274a011c02700360be411182f90036009c201800b014213b41a28e0504de093c0114021804e00cc005805b005a008456182b7140900b6013801b05f2088c0508044804f003c05b84690996016c005802712962b0c16c81f70a3a2812013c05b0036002c06d809907721cfc37d82b109ee252a00dc0a100b6005400d8027099e06b437c86ef0fd200b41cf89c8805b006c00a802d062603540da8c47023e00440b7402d804e133c02d81ad0df21bbc3f480a11391009e00d80a100160054013839f13a9009e0058ab3005a002c110805b05c212a40138abb0996064c17f8a76805b3f7400dc05b0036133c0d686f90dde1fa4016893f04222ac2016c01b099e016c0d686f90dde1fa40168033014a0b842c486f10efe3f0c2ac86f70d321bcc36d80a1002a18fc4e48313127e22d408082910c060fbc2d980690fbe04b40e682a30a720c1c240402d8036133c02d81ad0df21bbc3f4800f005a0ee200dc01b001601bc0138ac28037032c02d80a1008a139c00a831300660b8400584c5031618dc17c809901621bc437986f70df21b6c34c86ef09ea11bc00d840514ce250c05282ff052201a419087df08f611f409686e7039a0a8c109822d0bba107408187470b1a12940b98077076a0e9a058cb870161032e02d82e10016003c11084cb00de12a401387e903261cfc37d82ff1586005404480b18016130449640a180b60b8426884470201026600583ef1295022e36d8c35024a308202dc05b05da02c401384ab0c7e133c04c80e7011611a423981dd15060fbc27987351b76190c0fc8a7a8117026407384ed0016016c31f867305da02c425584cf09e21cd46dd86430bba022c0508a8b18420fbc0a740a18162275c52f409980b618fc04c8473126602bc04580a1020e29ea050c0af002a025426282870336034c03280a114f50266058805b05da12ac267801509e21ccc39a8db51b76190c2ee808b126602bc12680991516040444f839f1389) (q (ReplayFast.packedGroup 6 0x9ec053802301a60c5c27482ff05a61bc436886e101b602ac157860113e616c406c40db8de21b4400a80a9003a012c13d80a70046034c18b84e905fe068c06cc90b1d71034e00a80a9003a09ec10a825105c2005c16986f10016098a056cb5d0045029603780bb015202b42eb82f5033a029400c40d189b60832067c52506b5020e04180d1019e034c64740d7826e0b344b340d5969e3d32016c4dd0059034e068836d1935034604180cf07060dac64840cf870e0e1429b4083810624141c483731b1d03366ac8c7b02f23402065c2c5059d03261738376818f079c063817502f633ea063cc7702ee31a2062c9c515320c3426d80c9036216dc5d540bf803a271454c8a5f0a1a2a2a05ec4b7189a3f0205dc0b7006502d6182852c804302ec4a480210ce2008405d8949097202d430f890e817724cc31980b5121e008405d86f31b760074349893f017a23fc05f894500860204494891f03d20a3448b8b8b0a5d02fe4998021016a243c27180bb0de636ec00e8693127e02cc4a58545125102f605d86f3003a1a946eb40bb92660b9c5c38928816b007405a89450dfa24ca05ac933016a24a205cc1a9014d02d600e80b51292056414882ed0c6600845ed8b8712961bc42918163123d02d605c80b5128902e643c8020816b24cc37e801c816719bc7ca40a782b207546e181e10de1029609681b28133144460c406982b6057c4de402786f602d200ec02700d2294c25c801d067226da034ca3900d228c2047c46b030101a6013808f096a01a45258fc914aa15cc6d78c1e811f01a45258a45011e29541ff8465048e28c2047c01d136e009c33783170c7201a4525846509c61d545e7823f023e023c427896e811f138c25d8231024e0edc3bb4069804e01a405d8a39011e25bc51882ff1105023e0538069804e19bc013801d136e138c04c896f097628ec0348a45011e020402181091482109414681e9124a01e46374069804e00744db809912de12ec2078069014a028e17a810d1b56068405980a30022037c77d40a5804e00744db8a3900d224944f18281107a290403c847107bd026652a8a31061628e40138355110602643794069804e01a400ec01d12de009c51c830301720294525867114a602f452284d702b60afa05ec027017219c4529866f14aa00740528a4b09ae28e4181896f10a2103c0ad83c516b61abc35a8dbb0f122d9c3a08fc30b1e1724299832481773f3452240b9804e02e46318a4a817302e44928a3916ba02ec52a8a39003a25bc6da8118817702e4492802709c202f43b886b10d021acc341802707ea290406080bb0b620cc4300844b146102f605c892516ba28e205dc6b30d06159a05ccfab004d002e0058a28816f002c07840b580161612058c00b11ad02be00583f28157002c55a40a9801629b203fc00b15410076005807f149e12ec7cc8a4b003a29545e68a3080ff002c527807f124a28e4338822914a501fe03f8a38814f002c3058a4e80ff002c52784bb00fe1d0c525407f8016293c25d868f0646278a00ec00b149e19b400e403582b20c0c13f80bf04e500760058a4f09c219bc00e84a1124900760058a4f147228c40ac8a5305ce0c0c00e8a4b0a46282413f80bf166100760058035148a293c51c866f14a60b9c181801d09062824300808a806b002c5278a3914a60b9c25d80a714960ddc00e82811412278c20c807f05ea04a48078034814f002c52784e10cde12ec27e83e90316148c30a8403141202fc0b540a58016293c26f896f147219c43378a5314aa029452284b5080619242ab40a592de12cc172830310a20294492832704ce1f0c7e9855914622d4c301874116ce17842c783290dbe167a052c00b149e028626f8fc081330b0c522409799020ae46af409589be07f2048c2e51e062f8a03fc66f00fe022e18a8f7a80ff0f547f0406f80162662034c23d136d016e3388faa80b301b47954057801607ca027c07f0456013c293837b1b0d013e1c38a92809b002c06c404b80162802020c2ed06361fcc23e82a68067002c55e40278016293a011c00b13a100860058946803b135c362401b8016289200cc00b1555005e0058abe802b2a44005c01b099e007400c82f30046002c00b801501a228e4522853b097a16c426489e30042292c22a8a310de60d5200cc01b099e002c00a802301aa0c4c00e8017003228e452982e50986034452285f9004e292c0e28bfe804f005c02d801a8047005c4db801d002e09f451c402188d2128c27582350e69002e01384ab0c7e008400b800b09da19cc00d84cf003a0bcc011804113c611b423484f1009a1cd42cd86a51b762f4c1218741025a025c2ee8c41067a059a013c01d0042005c0138033004601044f1846908d901060de8a388067002c52b847308d2290c02b8a4c804f00740108017018e133c0118ff713c6036c5294023802e2492010c01700660074011801902920082011c4ad0036133c27887350d4a005c5f18a448043005c3238a34803b005c00c896e8037031c00bc017004212b400e801b002a11a423982d7026a1a9459b87350bba008c25e81df153e100c218842d008e02ac26684f3068e15740058aa48047005c010801b003a12b45e082d70046009c2678015073e15744e4402388d22f0455340178042005c16b86a50de6012c0d68a968043007400b801b08e6) (ReplayFast.packedGroup 6 0x28401b804b073601cc13c80911329033602580c981422a2a039c073001612ec7e480a1009600dc144808501c6144c0b680cc80e7002c02580a109763f2455380730512038c2898d5881430284005407d83f6002a025c07d02b6135c21c828b04f2013c07d80c90512012c06b821f020603f4219898681af00dc011816d0292035c667404b851209e403e800b0516013c07d80c9087200dc25d83f91f66012a081c311130610cc00e40fd8516259c4ef8a3d05de008c5178a351cd63b745ef40fb952e05c41bb407d80fa03ec07e803713a603fe00586710226381207ec03712ad03ee03e803712ae002c25d803707f23ecc4ea800b09760fe47d9828b0c7e03ec0b88279060a135418d86f10efe03fc32d407d806e271401b807d13920074258827901f901f600583f90512002c03e85bd1d7d01f60118207014e03fc104807c81ff0a2401b83ca80fb32746cc820b00fa368207dc037138903e600583f91a1503de5cf8b930036036a07ac62f009902266408d3f0112352a079c2e505c6257a078cc77013a31ca076cda300fa367206dcc7901b631da074c05d18ed03861d98428804b009409c832a804f03ec01340df994a02ac64540db815631c206ccca3194a027464940d3853e002a068c00b09be1dc2057c715015d025604a800a818b07f400540c389be305205ecec90a52046a05dc0a703fd02e62e1874d1779020e20884168103020c6a28d57010234e205bc0451a85020e041809d015634ca041cd43010634da059c4df08b2122c7e38f9880f70d8403d40af86c202ba058c361066d006e1bf801a815b0e0400d40ab86fa006a054c3850035029e235801a814b0dd400d40a386e6006a04ec3710035026e1b7801a811f0db400d408b86d6006a044c3690035020e1b3801a81030d9400d407f8712006a03ec387003501e61c1801a80570fe405e40278056009a01cc4bb0eee00e43ae4041932a2f4c55b4013939a00d44ca8a6900262a2a01ac00b0cde318a009c00b09c2004c05980348027002c33781590612022c3008627003a004c23a8198806b002c3378079143e00d4010804f156218cc020801c80f3002c337815906123634258847100361634009801c80e711c400d406f8c221002035c505001501961fa800a80bf12dc1248de907a1017603c801a80b712dc51d4057896e002a028c00b0aea01cc26f8e10809f016c05b404b942a012c062404d809e0e9c00d404b938a056c54540498036091469f4045869a006a009c0130baa075a021c3a50106006a020c29106060b8405c403398c6002a00dca7b00161de400d402390ce002a00dcaa50046271c00d804113ee00ca011c023004201044fa84d9008a0c142b786f30d4a15344c580230de21dfc1408043001e15cc5314043860a011432d800b0caa10fc0218a410d362a6a020c0410039011600d8aa2808301144e3830508c21bc46da8ded0081011600d8aa300460114007854514c5011601183050016011431e898b0976028a022c305010218f44c540418046008200dc01b05ca262c005804102c2271a020c01b05ca262c0d3804480370104022898b001612e401183050ce208ec4fa893b1bc2271c04d84dd16ba0304357851b0d4a0fa40ca855b003604b43ac8a9a808b008c6d6893b13ea171c4e340418392002a011c00b07f2008c5518fdb001500de11e800a80470b9c01189c700672f6c53140238016138c75f8a9b1116007200dc48b18a1006627f800a802f137c005401589ba0172009cc5707f5002e00e80a90016006c0098021002a006400b89d7073e02aa00cc00b0036004c010809d002b007400a82e10152008c0ac80d08027007400a80a905fe11843788db5015a02a400e80150026012c140812100de00cc17c84c7009a0bfc23086f50d421bcc36d82e1016219ac00b89d70156139c26c8589016a16cc30080e9003204ec0e681830bba179c03f832d0e8e16342058037034a339c1e183c9049500de2c687470296101c723803706a237fc1da806a806702a400e80150026012c140812100de013417f84610dea1a84005801b006619cc020821d09d2177400c805f0156057c0228793011e01fa022c04d0ce613a4054801d002a004c0258281024201bc005801b0066087400c805f0156011417f84610dea1a8428181430282019423581e5159a01c403f858d067a0e8a009c00b00360c4c00a801d01520bfc07380130156275c00b84e9009200cc31e821d00de03dc00c40138016006c054801505fe0074273801300a200cc31e821d00de017c00c405187e2004e00a801d01520bfc23086f30db6002c00d805700260224037401385a20fea005c01d002a0b8412880510046004c00b800b0799014600e82e101520bfc14880a704fe06a401086330175004e0698015002609fc01080bb01520bfc00e863d0149004e06980a9002a0bfc00e8013004202ec12e80a4802700540698051062e063431c8251003a039c061842100fa1bc4368801304a202a417f801d0b62147c13282970426072c16e803305ea0362028c01d05c202a417f80ab00a2008403e82590de21bcc37a87111b761a84024803304ba01bc00e847f003218044f985b10152057c4c0812d02fe05f426980c307ca0f9c03c83e908f203e403f405181520bfc00e80bb00a2036612e806e81a70054054801d0096))) (q (q (ReplayFast.packedGroup 6 0x287a009c013001a002400b800f016e01aa009c0650001002600b80cd02d9001e08080530039000e06280018002004c01c800d0002000c01e808700c602cc05640038002004c0404001801a000400780a7000603a401040039d92000602d80130066189431580010046009400c8003076a3fb4038801b001a082406a83a080070034009803500661894000862b0046002401280190292386c00b806f004e01d420483c303da00ac10483a10006001c00a844f00520374055825b0106033c00f891a8057005c07b8015089e031a013c01300661894000862b0046009400c805707a6018400d4019801a015c00b80ef077e0f041d980e300be032c0c78285004e01c400c4027801a03bc00b8e2b0a220d240038af502d20062012c0330c4a18ac000802300ae005c0128071089e38ac288802700560ecc1a484a5031a3b12015c0130035009e006801300660324312862b0002008c004802702920824077820300c2042c0274025802600cc06486250c5600040118009004e052400b80250f35009e1df80990149009600680c701de01845ab40098002005c00980bd0012019c00d400980660004312862b0046004c00680090002005c05e801a8047015c00b840301a603ac07e80310ed5006600b845b01a6023c06340138c5e028c0068205041e18b4313800f17fa003400e802100ba029c05d8c9f190605b43a282a100823b04633400d805a008c00680f91a9e358400983d71a89004e013800d014200aa006c0a1001a00640098085005e01f46e440238af20094011402f805a010a012c0a100260092015c63b0055004e016801300f60162012c579001a00640128391007d00960068025005700bc0508e0f002609c4082802a805f0064042802f001a00b4009811b18ea00dc0368c7307ae31ec6888042806f00dc01680130236027c08e403f805a004c025402f80ee009e0068025802600b408e806b079203d2006c02d006e016c0b6800d19f600b402d8046801b01140068019005a039c01f804902f233fc013804319ee081402a802519dd009e01f8045009205e4006802f19fe009c67a8013005a047408d808d006e0064036838f01ca33f4128852b0142383c77b8cf10a9e02e40974049808a00fc00c8c69012a011e01b8068807f00b401b805b02d900be009802d008a047408d8d4d18ea05e40bd8cf9007e3362006c02d0032004c0738d231a5200346938047073a0e5c68f8535009232f40828cad005e02c405787028093004c690802d07b2348a023c0131a4a00b408d811d18de026c0bd803f19a900360098d25003200b42bc804502360474637808d1622026c0bd800d19a901160428018804700b400c808500850016002839500d500160228023000a015c05a8049002e3b22022c20f0009008e00c800501de015c05a8017001e029c0224005800a01cc0118047009a367c0548ca4809b01fc03c8c98808f01cc01180ed1945008e0688bfc800b001402680011a0a380c2e2804702f2036457780230c61011e00c80911945001600c8005069602247018047142603ec00780a7017e189c6d240059a0a024c00281791925001604580051c5d024e04580051c5e3652045c08b1426006406080fb0126003a060ca1307660f0400c80011eb22ff40618b230041022e0458088817f110c21d8d06817b062c1e08f1701c20762056c019015a003a05bc6250825002e0058db8814b0d6c00d40a3802e015c31780b4812f027404b40538872275c05f805313a9026e67981791a49024e6af8d4b087a341201cc0a5007101be28c829d00dd01a60348a6902b22732014c1b703720c4c113401f8182007a012c02915be1aec012408f808e048c3ae8ac4811700cc5fe402380ae0ecc01140198032028476480f9005a024c00c80a11d92350c07c802d1aae023c6a6407380e6026c649808b1931026e05480a31b2101ce6ce8ca30136365200cc02d00ae00640398042803300b40098019002e02f2056c0a7016d013e04189f8809b01340278da3015a362201ccc791aae028c6a2400987420ccc00480388037036c00d807f015a34da00dcd57003634e2052c0f100fe02946a140ab997e33140558cc681fb015c0c88dde80e718bc035400b80e6002a00ac015001502ce059800a81f7318400540c38186002a01cc0390015017e02f800a805700ac005405b80b6002a079ca1d0015038e6f4800a81bf308c00540d789c2002a066c4e300150326338800a816b1404005409d89f2002a049c0931a8201e46a24093811602746a7405980b2046a048c05d004101ee0338f2a80e7024c0468e0c809f01fc00d8d8a809b037c6514045808a3652025c11d07920132020cb63001500b61fc800a804b00a403d4023889a3e9a00ac4fb04ed004e00980230516033400a80f3006e012c0508013081e09e41cd83190de21bcc6da86a5132a2ae44e68185188a054c0278ab7008212cc099802c802b0284025828b13fe004c011801d014200dc066804b0736009400a89cc804b02840258ab8802b061c13c80cd05621bcc36d86f10efe36d414580ff02e2012c31a84dd002a02d46228fd30386054c0ab855900e602442c7859d004a1b9c1498398804b0b0410b822f054a009415140919b76076c32082190b920c7a039c0a100962ada009c04b019200dc02580a100e6004c02580a1154e) (ReplayFast.packedGroup 2 0x1e00380010c5603ca003c00d0026005c00780cd01ae002c06f801500220cfc7088e1306b2037428885170b0e18c43e6809d084e117c01088c704f2001a00ac0130912124c7a1819f058e0024063812b00ce0e32005c013002e03340a4816d001a014400b80cd018e3b2403d863b01060824005827104b6)) (q (ReplayFast.packedGroup 1 0x400280711d5e30c2002c013000e002c002809700760002002c0170912124c31d8009085a18ac002400b800e004c00b848909262ff41c7862d0859) (ReplayFast.packedGroup 0 0x3002e03342498013000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24641 : (runProg 6 (evenMask 217) (s24641,get4 s24641 0) p24641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h39 h56 h64 h80 h84 h92 h102 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4250,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (R Z5499 u56 56) u120 120),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z2107,Z6478,Z2107,Z2107⟩,Z2999⟩,⟨⟨(R u84 Z177 84),(R Z4527 u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1215,(R Z5733 u96 96),Z1215,Z1215⟩,⟨(R u45 Z2304 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3333⟩,⟨⟨(R Z378 u16 16),Z4766,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1555 29),Z6052,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7303 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3633⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z5143 u96 96),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1834,Z6288,Z1834,Z1834⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7734 u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4356 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),Z5570,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2162,Z6570,Z2162,Z2162⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨(R u102 Z277 102),Z4567,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1327,(R (R Z5779 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u109 Z2325 109),(R Z6867 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3434⟩,⟨⟨(R u65 Z440 65),(R (R Z4826 u90 90) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6096,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3719⟩,⟨⟨(R Z720 u80 80),Z5208,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1866 u108 108),(R (R (R Z6323 u16 16) u80 80) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u102 Z2768 102),(R Z7819 u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4432 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1135,(R (R (R Z5613 u56 56) u90 90) u120 120),Z1135,Z1135⟩,⟨Z2205,Z6618,Z2205,Z2205⟩,(R Z3180 u64 64)⟩,⟨⟨(R u39 Z309 39),Z4670,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u29 Z1477 29),Z5868,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3495⟩,⟨⟨Z492,Z4887,Z492,Z492⟩,⟨(R u102 Z1751 102),Z6146,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2553 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5262 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1963 102),Z6354,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R (R Z2836 u103 103) u120 120),(R Z4147 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4472 u91 91) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R (R Z5661 u91 91) u96 96),Z1167,Z1167⟩,⟨Z2241,(R (R Z6716 u16 16) u80 80),Z2241,Z2241⟩,Z3258⟩,⟨⟨(R Z350 u103 103),Z4703,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1501 29),(R Z6002 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3572⟩,⟨⟨Z524,Z5110,Z524,Z524⟩,⟨Z1818,Z6218,Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3843⟩,⟨⟨Z936,(R Z5436 u90 90),Z936,Z936⟩,⟨(R u39 Z1999 39),Z6416,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2963,(R Z4203 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4315,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R (R Z5517 u56 56) u90 90) u120 120),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u109 Z2121 109),(R Z6492 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3018⟩,⟨⟨(R u1 Z195 1),(R Z4535 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1233 84),(R Z5738 u96 96),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u109 Z2313 109),Z6842,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3351⟩,⟨⟨Z383,(R Z4773 u96 96),Z383,Z383⟩,⟨(R u29 Z1565 29),Z6066,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3642⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5150,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1838,(R (R Z6300 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7753 u64 64) u108 108),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4384,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z5580,Z1095,Z1095⟩,⟨Z2180,Z6582,Z2180,Z2180⟩,(R u124 Z3089 124)⟩,⟨⟨Z284,Z4583,Z284,Z284⟩,⟨Z1375,Z5842,Z1375,Z1375⟩,⟨(R u45 Z2330 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3456⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4845 u56 56) u91 91) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6110 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3735⟩,⟨⟨(R Z745 u16 16),(R Z5224 u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1871,(R (R Z6330 u16 16) u80 80),Z1871,Z1871⟩,Z2778,(R (R Z4035 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4446 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1144,(R Z5637 u90 90),Z1144,Z1144⟩,⟨Z2212,(R Z6638 u108 108),Z2212,Z2212⟩,Z3195⟩,⟨⟨(R u39 Z320 39),(R (R Z4678 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1486 93),Z5958,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R (R Z7078 u16 16) u80 80),Z2382,Z2382⟩,Z3501⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4899 u56 56) u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1762,Z6158,Z1762,Z1762⟩,⟨(R u113 Z2557 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3773⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5294 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1969 102),(R Z6374 u108 108),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u49 Z2895 49),Z4164⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4492 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1190,(R (R (R Z5694 u56 56) u91 91) u120 120),Z1190,Z1190⟩,⟨(R u12 Z2249 12),(R (R Z6764 u16 16) u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3263⟩,⟨⟨Z354,(R (R Z4715 u56 56) u120 120),Z354,Z354⟩,⟨(R u29 Z1505 29),Z6014,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),(R Z7237 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3591⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z5117 u90 90),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1822,Z6242,Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3854⟩,⟨⟨(R u84 Z968 84),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z2030,Z6426,Z2030,Z2030⟩,(R Z2967 u60 60),Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4330,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1038 84),(R Z5536 u96 96),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2150,(R Z6542 u108 108),Z2150,Z2150⟩,(R u124 Z3028 124)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4539 u56 56) u96 96) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5743 u56 56) u96 96) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2317 109),Z6850,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3366⟩,⟨⟨Z392,Z4782,Z392,Z392⟩,⟨(R u29 Z1569 29),(R Z6076 u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3680⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5176,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1848,(R (R Z6304 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u113 Z2708 113),(R Z7775 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4407 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,(R (R (R (R Z5594 u56 56) u90 90) u91 91) u120 120),Z1107,Z1107⟩,⟨(R Z2185 u108 108),Z6594,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u102 Z289 102),Z4651,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u29 Z1468 29),(R (R Z5848 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3463⟩,⟨⟨Z465,(R Z4852 u96 96),Z465,Z465⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6122,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3756⟩,⟨⟨Z750,(R (R Z5231 u56 56) u120 120),Z750,Z750⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z6341 u16 16) u80 80),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,Z2787,Z4122⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4453 u56 56) u90 90) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,(R Z5646 u90 90),Z1148,Z1148⟩,⟨Z2232,(R (R Z6650 u64 64) u108 108),Z2232,Z2232⟩,Z3208⟩,⟨⟨Z331,Z4688,Z331,Z331⟩,⟨(R u93 Z1491 93),Z5974,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z7185,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3536⟩,⟨⟨Z512,(R Z5061 u91 91),Z512,Z512⟩,⟨Z1799,Z6170,Z1799,Z1799⟩,⟨(R u49 Z2576 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3795⟩,⟨⟨Z900,(R (R Z5303 u56 56) u120 120),Z900,Z900⟩,⟨(R u102 Z1974 102),Z6384,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u113 Z2927 113),Z4172⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4498 u56 56) u91 91) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1197,(R Z5701 u91 91),Z1197,Z1197⟩,⟨(R u12 Z2257 12),(R (R Z6783 u16 16) u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u124 Z3302 124)⟩,⟨⟨Z360,(R (R Z4720 u56 56) u120 120),Z360,Z360⟩,⟨(R u29 Z1509 29),Z6030,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7294 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3614⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R Z5125 u90 90),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨Z1826,Z6258,Z1826,Z1826⟩,⟨(R u113 Z2615 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3868⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z5463 u96 96),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z2048,Z6444,Z2048,Z2048⟩,(R u124 Z2973 124),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4350,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1051 29),Z5545,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2157,Z6554,Z2157,Z2157⟩,Z3037⟩,⟨⟨Z250,(R Z4551 u96 96),Z250,Z250⟩,⟨Z1315,(R (R (R Z5749 u56 56) u96 96) u120 120),Z1315,Z1315⟩,⟨(R u109 Z2321 109),(R Z6862 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3395⟩,⟨⟨Z402,Z4816,Z402,Z402⟩,⟨(R (R Z1627 u16 16) u28 28),Z6086,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2512 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3707⟩,⟨⟨(R Z695 u16 16),(R (R Z5183 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1856,(R (R Z6316 u16 16) u80 80),Z1856,Z1856⟩,⟨Z2731,(R Z7799 u108 108),Z2731,Z2731⟩,(R Z4007 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4426 u90 90) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R (R (R Z5604 u56 56) u90 90) u96 96) u120 120),Z1114,Z1114⟩,⟨Z2189,(R Z6604 u108 108),Z2189,Z2189⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u102 Z293 102),(R (R Z4659 u56 56) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u29 Z1472 29),(R (R Z5859 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3488⟩,⟨⟨(R u12 Z473 12),Z4862,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1736,Z6136,Z1736,Z1736⟩,⟨(R u49 Z2531 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3761⟩,⟨⟨(R Z773 u80 80),(R Z5252 u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1956 102),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z2828,(R Z4138 u90 90)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4462 u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1155,(R (R Z5653 u91 91) u96 96),Z1155,Z1155⟩,⟨(R Z2237 u108 108),Z6676,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3234 u64 64)⟩,⟨⟨Z343,(R (R Z4694 u56 56) u120 120),Z343,Z343⟩,⟨(R u93 Z1497 93),Z5992,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7194 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3547⟩,⟨⟨(R u12 Z518 12),Z5071,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1813 u103 103),Z6196,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2586 49),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3813⟩,⟨⟨(R Z907 u20 20),(R (R Z5427 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u39 Z1984 39),Z6396,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u113 Z2939 113),Z4184⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4512 u91 91),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1201,(R Z5711 u96 96),Z1201,Z1201⟩,⟨(R u45 Z2299 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3325⟩,⟨⟨Z369,(R Z4756 u91 91),Z369,Z369⟩,⟨(R u93 Z1536 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2469,(R (R Z7299 u16 16) u80 80),Z2469,Z2469⟩,Z3618⟩,⟨⟨(R u12 Z574 12),(R Z5137 u91 91),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1830,Z6270,Z1830,Z1830⟩,⟨Z2628,(R Z7666 u64 64),Z2628,Z2628⟩,Z3876⟩,⟨⟨(R u84 Z1021 84),(R (R Z5490 u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 Z2071 102),(R Z6466 u108 108),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u124 Z2984 124),(R (R Z4240 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4251,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (R Z5504 u56 56) u120 120),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u109 Z2110 109),Z6482,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3012⟩,⟨⟨Z180,(R Z4528 u96 96),Z180,Z180⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R (R Z5734 u56 56) u96 96) u120 120),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u45 Z2305 45),(R Z6799 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3335⟩,⟨⟨(R Z379 u16 16),Z4769,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1556 29),Z6054,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2485 u80 80),(R (R Z7305 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3635⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R Z5144 u56 56) u96 96) u120 120),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1835,(R (R Z6294 u16 16) u80 80),Z1835,Z1835⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z7741 u108 108),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3882⟩⟩,⟨⟨⟨Z35,Z4362,Z35,Z35⟩,⟨(R u93 Z1083 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2170,(R Z6574 u108 108),Z2170,Z2170⟩,(R u124 Z3083 124)⟩,⟨⟨Z281,(R (R Z4574 u56 56) u120 120),Z281,Z281⟩,⟨(R Z1328 u28 28),(R (R Z5784 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2326 109),(R (R Z6868 u64 64) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3451⟩,⟨⟨(R u65 Z441 65),(R (R Z4827 u90 90) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6098 u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3722⟩,⟨⟨(R Z721 u80 80),(R Z5211 u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1868 u108 108),(R (R (R Z6324 u16 16) u80 80) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2769,(R (R Z7822 u64 64) u108 108),Z2769,Z2769⟩,Z4027⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4441 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,(R Z5616 u90 90),Z1140,Z1140⟩,⟨Z2209,Z6622,Z2209,Z2209⟩,(R Z3181 u64 64)⟩,⟨⟨(R u39 Z310 39),Z4671,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1483 29),(R (R Z5871 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7074 u16 16) u80 80),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3496⟩,⟨⟨Z503,Z4888,Z503,Z503⟩,⟨Z1753,Z6150,Z1753,Z1753⟩,⟨(R u113 Z2554 113),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5263 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1966 102),Z6362,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R (R Z2837 u103 103) u120 120),(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4475 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1170,(R (R (R Z5668 u56 56) u91 91) u120 120),Z1170,Z1170⟩,⟨Z2243,(R (R Z6733 u16 16) u80 80),Z2243,Z2243⟩,Z3259⟩,⟨⟨(R Z351 u103 103),Z4704,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1502 29),(R Z6004 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3574⟩,⟨⟨Z531,(R (R Z5111 u56 56) u120 120),Z531,Z531⟩,⟨Z1819,Z6220,Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3847⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5439 u56 56) u90 90) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u39 Z2001 39),Z6418,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2964,(R Z4206 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4318 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R Z5527 u91 91),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u109 Z2122 109),Z6534,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3020 u60 60)⟩,⟨⟨Z218,(R Z4536 u96 96),Z218,Z218⟩,⟨(R u84 Z1239 84),(R (R (R Z5739 u56 56) u96 96) u120 120),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2314 109),(R Z6847 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩,⟨⟨Z385,Z4774,Z385,Z385⟩,⟨(R u29 Z1566 29),Z6068,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3644⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5153 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1840,(R (R Z6301 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7758 u64 64),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4402,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1098,(R (R Z5582 u56 56) u120 120),Z1098,Z1098⟩,⟨Z2182,Z6586,Z2182,Z2182⟩,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨(R u102 Z286 102),Z4584,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1380,(R (R Z5843 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u45 Z2332 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3458⟩,⟨⟨Z455,(R Z4847 u91 91),Z455,Z455⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6114,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z7430 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3737⟩,⟨⟨(R Z746 u16 16),Z5228,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6334 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u102 Z2779 102),(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,(R Z4450 u90 90),Z87,Z87⟩,⟨Z1145,(R (R (R Z5639 u56 56) u90 90) u120 120),Z1145,Z1145⟩,⟨Z2215,(R Z6640 u108 108),Z2215,Z2215⟩,Z3205⟩,⟨⟨Z321,(R (R Z4679 u56 56) u120 120),Z321,Z321⟩,⟨(R u93 Z1487 93),Z5962,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4900 u56 56) u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1765,Z6162,Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3774⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5298,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1971 102),(R Z6376 u108 108),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u49 Z2902 49),Z4166⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4494 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R Z5697 u91 91),Z1193,Z1193⟩,⟨(R u12 Z2251 12),(R Z6772 u108 108),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u124 Z3291 124)⟩,⟨⟨Z356,(R (R Z4716 u56 56) u120 120),Z356,Z356⟩,⟨(R u29 Z1506 29),Z6020,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2433 u103 103),(R Z7265 u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3594⟩,⟨⟨(R Z560 u76 76),(R Z5120 u90 90),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1823,Z6246,Z1823,Z1823⟩,⟨(R u113 Z2612 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3855⟩,⟨⟨(R u84 Z969 84),(R Z5453 u91 91),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u39 Z2035 39),Z6430,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R Z2969 u60 60),Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R Z5537 u96 96),Z1042,Z1042⟩,⟨Z2151,(R Z6544 u108 108),Z2151,Z2151⟩,(R u124 Z3030 124)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4540 u56 56) u96 96) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1261 29),(R Z5745 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2318 109),(R Z6855 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3373⟩,⟨⟨Z395,Z4799,Z395,Z395⟩,⟨(R u93 Z1593 93),Z6078,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3684⟩,⟨⟨Z671,Z5177,Z671,Z671⟩,⟨Z1850,(R (R Z6310 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2713 113),(R Z7776 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4414,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R (R Z5596 u90 90) u91 91),Z1108,Z1108⟩,⟨(R Z2186 u108 108),Z6596,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z290,Z4654,Z290,Z290⟩,⟨(R u29 Z1469 29),(R (R Z5849 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2339 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3464⟩,⟨⟨(R u12 Z470 12),(R (R (R Z4855 u56 56) u96 96) u120 120),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6130,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3758⟩,⟨⟨Z768,Z5234,Z768,Z768⟩,⟨(R u102 Z1951 102),(R (R Z6342 u16 16) u80 80),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u39 Z2801 39),Z4130⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4454 u56 56) u90 90) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1149,(R (R (R Z5648 u56 56) u90 90) u120 120),Z1149,Z1149⟩,⟨Z2233,(R (R Z6651 u64 64) u108 108),Z2233,Z2233⟩,Z3209⟩,⟨⟨Z332,Z4690,Z332,Z332⟩,⟨(R u93 Z1492 93),Z5976,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7188 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3538⟩,⟨⟨(R u12 Z513 12),Z5066,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1800,Z6178,Z1800,Z1800⟩,⟨(R u49 Z2577 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3799⟩,⟨⟨Z901,(R (R Z5308 u56 56) u120 120),Z901,Z901⟩,⟨(R u102 Z1975 102),Z6386,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u113 Z2928 113),(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4500 u56 56) u91 91) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1198,(R (R (R Z5703 u56 56) u91 91) u120 120),Z1198,Z1198⟩,⟨(R u12 Z2260 12),(R (R Z6784 u16 16) u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z363,Z4732,Z363,Z363⟩,⟨(R u29 Z1510 29),Z6034,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7295 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3615⟩,⟨⟨(R Z564 u91 91),(R Z5126 u90 90),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1827,Z6262,Z1827,Z1827⟩,⟨(R u113 Z2616 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3873⟩,⟨⟨(R u84 Z1018 84),Z5466,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6454,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R u124 Z2975 124),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4352,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2158,Z6556,Z2158,Z2158⟩,Z3042⟩,⟨⟨Z261,(R Z4552 u96 96),Z261,Z261⟩,⟨Z1316,(R (R Z5770 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u109 Z2322 109),(R Z6863 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3397⟩,⟨⟨(R Z404 u80 80),Z4819,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6088,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3710⟩,⟨⟨Z714,Z5186,Z714,Z714⟩,⟨Z1857,(R (R Z6318 u16 16) u80 80),Z1857,Z1857⟩,⟨Z2734,(R Z7800 u108 108),Z2734,Z2734⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4427 u90 90) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1116,(R (R Z5606 u90 90) u96 96),Z1116,Z1116⟩,⟨Z2197,Z6606,Z2197,Z2197⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z294,(R (R Z4660 u56 56) u120 120),Z294,Z294⟩,⟨(R u29 Z1473 29),Z5862,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3489⟩,⟨⟨(R u12 Z475 12),(R (R Z4864 u56 56) u120 120),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1737 u38 38),Z6138,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2532 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3762⟩,⟨⟨(R Z774 u80 80),(R Z5253 u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u102 Z1957 102),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2831,(R Z4142 u91 91)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4464 u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1158,(R (R Z5657 u91 91) u96 96),Z1158,Z1158⟩,⟨(R Z2238 u108 108),Z6692,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3235 u64 64)⟩,⟨⟨Z347,(R (R Z4695 u56 56) u120 120),Z347,Z347⟩,⟨(R u93 Z1498 93),Z5994,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3564⟩,⟨⟨(R u12 Z519 12),Z5092,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1814 u103 103),Z6198,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3823⟩,⟨⟨(R u84 Z921 84),Z5429,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u39 Z1987 39),Z6402,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2942,Z4188⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4514 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1203,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1203,Z1203⟩,⟨(R u45 Z2300 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3327⟩,⟨⟨Z372,(R Z4757 u96 96),Z372,Z372⟩,⟨(R (R Z1552 u90 90) u96 96),Z6046,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2475,(R (R (R Z7300 u16 16) u80 80) u108 108),Z2475,Z2475⟩,Z3619⟩,⟨⟨(R u12 Z580 12),(R Z5138 u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1831,Z6278,Z1831,Z1831⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7672 u64 64) u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3878⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),Z5492,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z2074,(R Z6468 u108 108),Z2074,Z2074⟩,(R u124 Z2986 124),Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4252,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R Z5505 u56 56) u120 120),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u109 Z2115 109),Z6486,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3016⟩,⟨⟨(R u84 Z186 84),(R Z4531 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1228 84),(R Z5736 u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 Z2306 45),Z6840,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3337⟩,⟨⟨Z380,Z4770,Z380,Z380⟩,⟨(R u29 Z1557 29),Z6062,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3639⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5146 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1836,(R (R Z6296 u16 16) u80 80),Z1836,Z1836⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7742,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4374 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1088 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2171,(R Z6576 u108 108),Z2171,Z2171⟩,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨(R u102 Z282 102),(R (R Z4575 u56 56) u120 120),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1329 u28 28),(R (R Z5785 u56 56) u120 120),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2328 109),(R Z6873 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3452⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4834 u56 56) u90 90) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6102,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3724⟩,⟨⟨Z722,(R (R Z5218 u56 56) u120 120),Z722,Z722⟩,⟨(R Z1869 u108 108),(R (R Z6326 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u102 Z2770 102),(R (R Z7832 u64 64) u108 108),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4442 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1142,(R (R (R Z5634 u56 56) u90 90) u120 120),Z1142,Z1142⟩,⟨Z2210,(R Z6630 u108 108),Z2210,Z2210⟩,(R Z3182 u64 64)⟩,⟨⟨(R u39 Z315 39),Z4672,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1484 93),Z5954,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3498⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4890 u56 56) u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u102 Z1755 102),Z6154,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2555 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3769⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5264 u56 56) u96 96) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1967 102),Z6366,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R (R Z2838 u103 103) u120 120),Z4152⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4486 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1172,(R (R (R Z5689 u56 56) u91 91) u120 120),Z1172,Z1172⟩,⟨(R u12 Z2246 12),(R (R Z6749 u16 16) u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3260⟩,⟨⟨(R Z352 u103 103),Z4706,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1503 29),Z6006,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),Z7224,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3575⟩,⟨⟨Z551,Z5113,Z551,Z551⟩,⟨Z1820,Z6222,Z1820,Z1820⟩,⟨(R u113 Z2602 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3850⟩,⟨⟨(R Z959 u20 20),(R Z5441 u90 90),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u39 Z2002 39),(R Z6422 u108 108),(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2965,(R Z4211 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4322 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1034 84),(R (R (R Z5528 u56 56) u91 91) u120 120),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2133,Z6536,Z2133,Z2133⟩,(R Z3023 u60 60)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4537 u56 56) u96 96) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z5741 u96 96),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R u109 Z2315 109),Z6848,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3357⟩,⟨⟨Z386,Z4777,Z386,Z386⟩,⟨(R u29 Z1567 29),Z6070,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3649⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5156,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1845,(R (R Z6302 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7769 u108 108),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4404,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,(R (R Z5583 u56 56) u120 120),Z1101,Z1101⟩,⟨(R Z2183 u108 108),Z6588,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨Z287,Z4587,Z287,Z287⟩,⟨(R Z1381 u28 28),Z5845,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2333 45),(R (R Z6934 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3460⟩,⟨⟨Z459,(R Z4848 u91 91),Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6116,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7431 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3739⟩,⟨⟨(R Z747 u16 16),Z5229,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6336 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u102 Z2780 102),Z4042⟩⟩,⟨⟨⟨Z88,(R Z4451 u90 90),Z88,Z88⟩,⟨Z1146,(R Z5642 u90 90),Z1146,Z1146⟩,⟨Z2229,(R Z6646 u108 108),Z2229,Z2229⟩,Z3206⟩,⟨⟨Z328,(R (R Z4680 u56 56) u120 120),Z328,Z328⟩,⟨(R u93 Z1488 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3506⟩,⟨⟨(R Z510 u90 90),Z4903,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u39 Z1770 39),Z6164,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2574,(R (R (R Z7461 u16 16) u80 80) u108 108),Z2574,Z2574⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5299 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1972 102),Z6378,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u49 Z2907 49),Z4168⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4495 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1195,(R (R (R Z5698 u56 56) u91 91) u120 120),Z1195,Z1195⟩,⟨Z2253,(R (R Z6779 u16 16) u80 80),Z2253,Z2253⟩,Z3293⟩,⟨⟨Z357,(R (R Z4718 u56 56) u120 120),Z357,Z357⟩,⟨(R u29 Z1507 29),Z6024,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z7290,Z2435,Z2435⟩,Z3595⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z5121 u90 90),(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨Z1824,Z6254,Z1824,Z1824⟩,⟨(R u113 Z2613 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3861⟩,⟨⟨(R u84 Z972 84),(R Z5459 u96 96),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u39 Z2037 39),Z6434,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R Z2970 u60 60),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4342,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5538 u56 56) u96 96) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2152,Z6546,Z2152,Z2152⟩,(R u124 Z3031 124)⟩,⟨⟨Z244,(R Z4547 u96 96),Z244,Z244⟩,⟨(R u93 Z1299 93),(R Z5746 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2319 109),(R Z6856 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3375⟩,⟨⟨(R Z400 u80 80),Z4803,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1594 93),Z6082,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3691⟩,⟨⟨(R Z692 u16 16),(R (R Z5179 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1851,(R (R Z6312 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u113 Z2719 113),(R (R Z7781 u64 64) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z3998 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4416,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,(R (R Z5601 u90 90) u96 96),Z1111,Z1111⟩,⟨Z2187,(R Z6598 u64 64),Z2187,Z2187⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u102 Z291 102),(R (R Z4657 u56 56) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u29 Z1470 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3465⟩,⟨⟨(R u12 Z471 12),(R Z4857 u96 96),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1712,Z6132,Z1712,Z1712⟩,⟨(R u49 Z2528 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3759⟩,⟨⟨(R Z771 u80 80),(R Z5242 u90 90),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u102 Z1953 102),(R (R Z6343 u16 16) u80 80),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u39 Z2804 39),Z4134⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4455 u56 56) u90 90) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1151,(R (R (R Z5649 u56 56) u90 90) u120 120),Z1151,Z1151⟩,⟨Z2235,Z6658,Z2235,Z2235⟩,Z3211⟩,⟨⟨Z334,Z4691,Z334,Z334⟩,⟨(R u93 Z1494 93),Z5978,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),(R (R Z7190 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3540⟩,⟨⟨(R u12 Z515 12),Z5068,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1811,Z6182,Z1811,Z1811⟩,⟨(R u49 Z2578 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3800⟩,⟨⟨(R Z904 u20 20),(R (R Z5309 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u102 Z1976 102),Z6388,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u113 Z2933 113),(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,(R Z4506 u91 91),Z139,Z139⟩,⟨Z1199,(R (R (R Z5704 u56 56) u91 91) u120 120),Z1199,Z1199⟩,⟨(R u45 Z2297 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3317⟩,⟨⟨Z365,Z4751,Z365,Z365⟩,⟨(R u93 Z1534 93),Z6038,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7297 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3616⟩,⟨⟨(R u12 Z567 12),(R (R Z5127 u91 91) u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1828,(R Z6266 u108 108),Z1828,Z1828⟩,⟨(R u113 Z2617 113),(R Z7511 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3874⟩,⟨⟨(R u84 Z1019 84),(R (R Z5469 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z2067 102),Z6458,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z2978,(R (R Z4238 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4354 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),Z5567,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2159,Z6560,Z2159,Z2159⟩,(R u124 Z3079 124)⟩,⟨⟨Z268,Z4564,Z268,Z268⟩,⟨Z1317,Z5773,Z1317,Z1317⟩,⟨(R u109 Z2323 109),(R Z6865 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3399⟩,⟨⟨(R Z405 u80 80),Z4820,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6090,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2514 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3716⟩,⟨⟨(R Z718 u80 80),(R (R Z5188 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1860,(R (R (R Z6321 u16 16) u80 80) u108 108),Z1860,Z1860⟩,⟨Z2752,(R (R Z7802 u64 64) u108 108),Z2752,Z2752⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4428 u90 90) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1117,(R (R Z5607 u90 90) u96 96),Z1117,Z1117⟩,⟨Z2198,Z6614,Z2198,Z2198⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z300,Z4666,Z300,Z300⟩,⟨(R u29 Z1475 29),(R (R Z5864 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7070 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3491⟩,⟨⟨Z476,Z4866,Z476,Z476⟩,⟨(R u102 Z1749 102),(R Z6142 u108 108),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2549 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3763⟩,⟨⟨Z776,(R (R (R Z5254 u56 56) u91 91) u120 120),Z776,Z776⟩,⟨(R u102 Z1961 102),Z6350,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R (R Z2834 u103 103) u120 120),(R Z4144 u91 91)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4467 u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1160,(R (R Z5658 u91 91) u96 96),Z1160,Z1160⟩,⟨(R Z2239 u108 108),Z6694,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3242⟩,⟨⟨(R Z348 u103 103),(R (R Z4696 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1499 93),Z5996,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3566⟩,⟨⟨(R u12 Z520 12),Z5097,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1815,Z6202,Z1815,Z1815⟩,⟨(R u49 Z2588 49),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3830⟩,⟨⟨(R u84 Z922 84),(R (R Z5431 u90 90) u91 91),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u39 Z1993 39),Z6410,(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z2946,Z4194⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4515 u96 96),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1204,(R Z5716 u96 96),Z1204,Z1204⟩,⟨(R u45 Z2301 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3328⟩,⟨⟨(R Z374 u16 16),Z4761,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1553,Z6048,Z1553,Z1553⟩,⟨(R Z2482 u108 108),(R (R Z7301 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3620⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5141 u96 96),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1832,Z6280,Z1832,Z1832⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z7677 u64 64),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3879⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),Z5493,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6470,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z2989,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4314,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1031 84),(R (R Z5509 u90 90) u91 91),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z2116 109),(R Z6490 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3017⟩,⟨⟨(R Z189 u76 76),(R Z4534 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1230,(R Z5737 u96 96),Z1230,Z1230⟩,⟨(R u45 Z2312 45),(R Z6841 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3339⟩,⟨⟨Z382,(R Z4771 u90 90),Z382,Z382⟩,⟨(R u29 Z1564 29),Z6064,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7382 u64 64) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3641⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5147 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1837,(R (R Z6298 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u124 Z2662 124),(R Z7748 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4382,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,Z5579,Z1091,Z1091⟩,⟨Z2179,Z6578,Z2179,Z2179⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R u102 Z283 102),(R (R Z4576 u56 56) u120 120),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1330 u28 28),(R (R Z5839 u56 56) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2329,(R (R Z6886 u16 16) u80 80),Z2329,Z2329⟩,Z3454⟩,⟨⟨(R u65 Z447 65),(R (R Z4838 u91 91) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6106,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3733⟩,⟨⟨Z724,Z5220,Z724,Z724⟩,⟨(R Z1870 u108 108),(R (R Z6328 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u102 Z2777 102),(R (R Z4034 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4443 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1143,(R Z5636 u90 90),Z1143,Z1143⟩,⟨Z2211,(R Z6636 u108 108),Z2211,Z2211⟩,Z3183⟩,⟨⟨(R u39 Z318 39),Z4676,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1485 93),Z5956,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3500⟩,⟨⟨(R Z507 u76 76),(R (R Z4894 u56 56) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u102 Z1756 102),Z6156,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2556 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3771⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5273 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1968 102),Z6368,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R Z2839 u103 103),Z4162⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4490 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1184,(R Z5692 u91 91),Z1184,Z1184⟩,⟨Z2247,(R Z6757 u108 108),Z2247,Z2247⟩,Z3261⟩,⟨⟨Z353,(R (R Z4714 u56 56) u120 120),Z353,Z353⟩,⟨(R u29 Z1504 29),Z6012,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),Z7232,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3589⟩,⟨⟨Z556,(R (R Z5116 u90 90) u96 96),Z556,Z556⟩,⟨Z1821,Z6238,Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3852⟩,⟨⟨(R Z960 u20 20),(R Z5442 u90 90),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u39 Z2003 39),(R Z6424 u108 108),(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2966,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4326 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R Z5530 u91 91),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z2136,Z6538,Z2136,Z2136⟩,(R u124 Z3026 124)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4538 u56 56) u96 96) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,(R Z5742 u96 96),Z1254,Z1254⟩,⟨(R u109 Z2316 109),(R Z6849 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3359⟩,⟨⟨Z389,(R (R Z4780 u56 56) u120 120),Z389,Z389⟩,⟨(R u29 Z1568 29),(R Z6074 u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3656⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5174 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1847,(R (R Z6303 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z7770,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4406 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,(R (R (R Z5587 u90 90) u91 91) u96 96),Z1102,Z1102⟩,⟨(R Z2184 u108 108),Z6590,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R u102 Z288 102),Z4588,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1383 u28 28),Z5846,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2335 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3462⟩,⟨⟨(R u12 Z460 12),(R Z4849 u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6118,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z7432 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3741⟩,⟨⟨(R Z748 u16 16),Z5230,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z6339 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R Z2782 u120 120),Z4043⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4452 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1147,(R (R (R Z5643 u56 56) u90 90) u120 120),Z1147,Z1147⟩,⟨Z2230,(R Z6648 u108 108),Z2230,Z2230⟩,Z3207⟩,⟨⟨Z329,Z4687,Z329,Z329⟩,⟨(R u93 Z1490 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3528⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5060 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1789,(R Z6166 u64 64),Z1789,Z1789⟩,⟨Z2575,(R (R Z7462 u16 16) u80 80),Z2575,Z2575⟩,Z3794⟩,⟨⟨Z883,Z5302,Z883,Z883⟩,⟨(R u102 Z1973 102),Z6382,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u113 Z2921 113),Z4171⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4496 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1196,(R Z5700 u91 91),Z1196,Z1196⟩,⟨(R u12 Z2255 12),(R (R Z6781 u16 16) u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u124 Z3296 124)⟩,⟨⟨Z359,(R (R Z4719 u56 56) u120 120),Z359,Z359⟩,⟨(R u29 Z1508 29),(R Z6026 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u16 16),(R (R Z7293 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3613⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R (R Z5123 u56 56) u90 90) u120 120),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1825,Z6256,Z1825,Z1825⟩,⟨(R u113 Z2614 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3866⟩,⟨⟨(R Z988 u91 91),(R (R (R Z5460 u56 56) u96 96) u120 120),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u39 Z2039 39),Z6442,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R Z2972 u60 60),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4343,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1050 29),(R Z5541 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2156,Z6550,Z2156,Z2156⟩,(R u124 Z3033 124)⟩,⟨⟨Z247,(R Z4548 u96 96),Z247,Z247⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R (R Z5748 u56 56) u96 96) u120 120),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u109 Z2320 109),Z6857,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3382⟩,⟨⟨(R Z401 u80 80),(R (R Z4809 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1595 93),Z6084,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3706⟩,⟨⟨(R Z694 u16 16),Z5182,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1854,(R (R Z6314 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u113 Z2720 113),(R Z7797 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4002 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4418,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,(R (R Z5603 u90 90) u96 96),Z1113,Z1113⟩,⟨(R Z2188 u108 108),(R Z6602 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u102 Z292 102),(R (R Z4658 u56 56) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u29 Z1471 29),(R (R Z5858 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7053 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3467⟩,⟨⟨(R u12 Z472 12),(R Z4858 u96 96),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1735 u38 38),Z6134,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2529 49),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3760⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5243 u56 56) u90 90) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u102 Z1954 102),(R (R Z6344 u16 16) u80 80),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u39 Z2807 39),Z4136⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4456 u56 56) u90 90) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,(R Z5652 u90 90),Z1154,Z1154⟩,⟨(R Z2236 u108 108),Z6666,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3233 u64 64)⟩,⟨⟨Z340,(R (R Z4693 u56 56) u120 120),Z340,Z340⟩,⟨(R u93 Z1496 93),Z5990,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3546⟩,⟨⟨(R u12 Z517 12),(R (R Z5069 u56 56) u120 120),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R Z1812 u103 103),Z6194,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3811⟩,⟨⟨(R Z906 u20 20),Z5426,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u39 Z1983 39),Z6392,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u113 Z2934 113),(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z4507 u91 91),Z141,Z141⟩,⟨Z1200,(R Z5707 u91 91),Z1200,Z1200⟩,⟨(R u45 Z2298 45),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3318⟩,⟨⟨Z366,(R Z4755 u90 90),Z366,Z366⟩,⟨(R u93 Z1535 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7298 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3617⟩,⟨⟨(R u12 Z569 12),(R (R (R Z5134 u56 56) u91 91) u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1829,(R Z6268 u108 108),Z1829,Z1829⟩,⟨Z2626,(R Z7651 u64 64),Z2626,Z2626⟩,Z3875⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),Z5471,(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨(R u102 Z2069 102),Z6462,(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u124 Z2983 124),(R (R Z4239 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4355 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2160,Z6564,Z2160,Z2160⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z270 u38 38),Z4566,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1325,(R (R Z5775 u56 56) u120 120),Z1325,Z1325⟩,⟨(R u109 Z2324 109),(R Z6866 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3433⟩,⟨⟨(R u65 Z434 65),(R (R Z4822 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6094,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3718⟩,⟨⟨(R Z719 u80 80),(R (R Z5189 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1865 u108 108),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z7807 u64 64),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,Z4023⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4431 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,(R Z5610 u90 90),Z1124,Z1124⟩,⟨Z2199,Z6616,Z2199,Z2199⟩,Z3158⟩,⟨⟨Z308,Z4667,Z308,Z308⟩,⟨(R u29 Z1476 29),(R (R Z5865 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2361 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3493⟩,⟨⟨Z478,(R (R Z4885 u56 56) u120 120),Z478,Z478⟩,⟨(R u102 Z1750 102),(R Z6144 u108 108),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2551 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3764⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5257 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1962 102),Z6352,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R Z2835 u120 120),(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4471 u91 91) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1161,(R (R (R (R Z5659 u56 56) u91 91) u96 96) u120 120),Z1161,Z1161⟩,⟨(R Z2240 u108 108),Z6696,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3245⟩,⟨⟨(R Z349 u103 103),Z4702,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1500,Z5998,Z1500,Z1500⟩,⟨(R u109 Z2409 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3570⟩,⟨⟨(R u12 Z522 12),(R (R Z5098 u56 56) u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1817 u103 103),Z6210,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3842⟩,⟨⟨(R Z934 u90 90),(R (R Z5432 u90 90) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u39 Z1996 39),Z6414,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2953,(R Z4202 u90 90)⟩⟩,⟨⟨⟨Z174,(R Z4526 u96 96),Z174,Z174⟩,⟨Z1209,(R Z5732 u96 96),Z1209,Z1209⟩,⟨(R u45 Z2302 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3331⟩,⟨⟨(R Z377 u16 16),(R (R Z4764 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1554 29),Z6050,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7302 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3632⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5142 u96 96),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1833,Z6286,Z1833,Z1833⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7687 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3880⟩,⟨⟨(R u84 Z1025 84),(R (R Z5495 u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u45 Z2084 45),Z6474,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2997 u90 90),Z4248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24641 ok24641)
