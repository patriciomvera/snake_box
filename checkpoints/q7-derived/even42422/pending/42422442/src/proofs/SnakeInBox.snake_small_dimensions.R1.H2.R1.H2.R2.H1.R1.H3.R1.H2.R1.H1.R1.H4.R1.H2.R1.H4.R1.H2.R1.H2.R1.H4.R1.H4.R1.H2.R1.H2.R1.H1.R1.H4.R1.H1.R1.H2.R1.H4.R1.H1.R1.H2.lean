import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s27665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 57349) (lf 57349)) (node (lf 15637880997) (lf 819749700382408748) (lf 15637880997) (lf 15637880997)) (node (lf 1613893) (lf 96767425511432) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 9445624760937472376854) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888523) (lf 112161126023244) (lf 24740957888523) (lf 24740957888523)) (node (lf 131404458745999) (lf 95667980976156) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886822541) (lf 1153006726691160084) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880243) (lf 8707800059272789360708) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 1008911880586788928) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258023) (lf 98967589650476) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164759) (lf 1107993270875504708) (lf 135804116164759) (lf 135804116164759)) (lf 9445872513900345131228)) (node (node (lf 4093878285) (lf 864785696119324716) (lf 4093878285) (lf 4093878285)) (node (lf 4362575901) (lf 7822338321638029361206) (lf 4362575901) (lf 4362575901)) (node (lf 1040479) (lf 936856480001851400) (lf 1040479) (lf 1040479)) (lf 3440927))) (node (node (node (lf 1335435) (lf 3309933) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 1144009973065302062) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 126457193447558) (lf 134150821412872) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577781959) (lf 9076861023945032040484) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552868493) (lf 10940022812) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702673) (lf 7822338307344378200092) (lf 11879702673) (lf 11879702673)) (node (lf 663629) (lf 1130517866685792292) (lf 663629) (lf 663629)) (node (lf 16443547829) (lf 9445831958406169002064) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525670533) (lf 1144030862041055299) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 9371900847131911159852) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 1153035864219058256) (lf 761883) (lf 761883)) (lf 9445881521099197104318)) (node (node (lf 999886538786652302) (lf 12080775220) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091053) (lf 7896161332227578953792) (lf 16980091053) (lf 16980091053)) (node (lf 141302345474257) (lf 1153035862406725640) (lf 141302345474257) (lf 141302345474257)) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 1008911879848591424) (lf 130303739125925) (lf 130303739125925)) (node (lf 565257) (lf 1044920335097200652) (lf 565257) (lf 565257)) (node (lf 68726792478765) (lf 9445615768031868780592) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 87420906365067) (lf 810742495423397932) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929043885775664726162) (lf 95668115193886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1071947981182058534) (lf 1744981) (lf 1744981)) (lf 140204310421687)) (node (node (lf 100615582834835) (lf 86871620321310) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 7896071250339426730030) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 882782497342062600) (lf 1663131) (lf 1663131)) (lf 17248821441)) (node (node (lf 1351717) (lf 1144019868133081152) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 9371900864724097204300) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 8707800028486463782924) (lf 1876163) (lf 1876163)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 105564056191040) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 1144037460855996512) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 1130531059349127182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 8781587028970692018232) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559501) (lf 13087653934) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702322573461) (lf 9298113863140357341214) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653364932) (lf 1130511270958104632) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140753999036600)) (node (node (lf 7896026205551422750854) (lf 918820095554846748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548443) (lf 100067638165556) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 1153011673150554120) (lf 15101304989) (lf 15101304989)) (lf 3293449)) (node (node (lf 10847144907794593103878) (lf 783712107270357020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197728433) (lf 9372081014206750490710) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693637) (lf 7674584206371291693076) (lf 7315693637) (lf 7315693637)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 127555698213028) (lf 963864888458526764) (lf 127555698213028) (lf 127555698213028)) (node (lf 117111747289221) (lf 107762541953032) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 7674593222366639472676) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797112474035109892) (lf 1335448) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8781505959783715651726) (lf 7896017197248293535772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 1062934734277804054) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329169461) (lf 9445831951809099235396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321931657363) (lf 13087801408) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 7896026213243641315372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 1130517868967493702) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9335178535360133824700)) (node (node (lf 121506572181645) (lf 1144008873016803372) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107765) (lf 116560447045686) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 1098986069003108360) (lf 17114603743) (lf 17114603743)) (lf 3277089))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 963869286505037876) (lf 59926672416811) (lf 59926672416811)) (node (lf 7047012421) (lf 140746078511112) (lf 7047012421) (lf 7047012421)) (node (lf 197919140266084) (lf 7305793449980110340134) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112711552966797) (lf 774706001822973982) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766673) (lf 117658213859356) (lf 106114751766673) (lf 106114751766673)) (node (lf 15034097868) (lf 1071946881670430756) (lf 15034097868) (lf 15034097868)) (node (lf 2023543) (lf 9076897092324469669996) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957885309074) (lf 1144031961552699459) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288719541) (lf 123156845821996) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 1130534363923857512) (lf 1810643) (lf 1810643)) (lf 70927023841345)) (node (node (lf 4362330141) (lf 918834389206007862) (lf 4362330141) (lf 4362330141)) (node (lf 4362592311) (lf 117660629778496) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668560) (lf 1099008059235991560) (lf 140752589668560) (lf 140752589668560)) (lf 3359023))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 963882480644571212) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047094281) (lf 1098963530625744908) (lf 7047094281) (lf 7047094281)) (node (lf 139104127639757) (lf 8560226095687728234544) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938927759) (lf 954857684640227372) (lf 96217938927759) (lf 96217938927759)) (node (lf 29140480991253) (lf 98966650126366) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 882802294390292528) (lf 64327135158293) (lf 64327135158293)) (lf 16577896633)) (node (node (lf 118208171548823) (lf 100065759854646) (lf 118208171548823) (lf 118208171548823)) (node (lf 1581241) (lf 112161863598126) (lf 1581241) (lf 1581241)) (node (lf 6510321741) (lf 891790796242665480) (lf 6510321741) (lf 6510321741)) (lf 3195139)) (node (node (lf 88255274414894044026257412) (lf 1144026465202847820) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 138552156323916) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 9445804899425009385484) (lf 1892547) (lf 1892547)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 117657408553027) (lf 13356032135) (lf 13356032135)) (node (lf 34637770711055) (lf 86871887822876) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939107644646129676) (lf 1153006726288506894) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773452463) (lf 9445795916415010439224) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114361021636750) (lf 963869282075697204) (lf 114361021636750) (lf 114361021636750)) (node (lf 6936804533563976614036) (lf 138549069316126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 1071957873766367259) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2072827)) (node (node (lf 101165338640532) (lf 783713206245113886) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564827) (lf 112162266251316) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 1153012772662198280) (lf 16980353229) (lf 16980353229)) (lf 3162383)) (node (node (lf 15503646887) (lf 1008892088639291420) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620231151800) (lf 129752774959212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 9445561709443177447444) (lf 6778560549) (lf 6778560549)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 810743600639279150) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276495052932) (lf 114359611817992) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 7305793448880598712356) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787531) (lf 139648178307139) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416622125) (lf 7896026204447548293148) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449698319) (lf 792723704772952100) (lf 7449698319) (lf 7449698319)) (node (lf 13724936101521842143284) (lf 8781713137456840015942) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 117108525670547) (lf 963882476215304259) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418967) (lf 7896071249239915102252) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553853078) (lf 1071965573368102982) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 115457138711704186634747966)) (node (node (lf 990895282651873420) (lf 954858788178526254) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559221) (lf 9298122883533751631926) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 1044943972181000200) (lf 17114587295) (lf 17114587295)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3342711) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 918834389742878774) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436399625) (lf 698136016963354636) (lf 5436399625) (lf 5436399625)) (node (lf 7449976939) (lf 9076861025044543668262) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980976582794) (lf 918821190502998046) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 138548935098396) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1153011674963247140) (lf 1728595) (lf 1728595)) (lf 16577880279)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 98967723868206) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 1071986464089030764) (lf 1827027) (lf 1827027)) (lf 141304359002337)) (node (node (lf 158336117375004) (lf 1135007171320184886) (lf 158336117375004) (lf 158336117375004)) (node (lf 4228309039) (lf 9298167925027583557696) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 7674512144379207122956) (lf 827427) (lf 827427)) (lf 3506479))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 6936768500368374268044) (lf 963886878691082324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 698139315632504846) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 9445795912016963928112) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 711647915559436422) (lf 13087637548) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325255864357) (lf 9371765731446508404766) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 1130517867491098672) (lf 64327135043605) (lf 64327135043605)) (lf 17248985321)) (node (node (lf 100615985488019) (lf 1245328) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007677) (lf 9371900848231422787630) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 891794094777597960) (lf 8389369941) (lf 8389369941)) (lf 3482023)) (node (node (lf 15369281669) (lf 14362476630) (lf 15369281669) (lf 15369281669)) (node (lf 9371810785588483047582) (lf 9371909876321398472788) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925283) (lf 8781442890692871716878) (lf 1925283) (lf 1925283)) (lf 3178809))) (node (node (node (lf 9597722763) (lf 139647641436227) (lf 9597722763) (lf 9597722763)) (node (lf 91277957880799342247591950) (lf 7527046286976412385308) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 112713566560397) (lf 882786895388696596) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017630382) (lf 7674737355146901635140) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10134659219) (lf 864791188510081078) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 7084333445201925619756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986667603) (lf 891820488761327684) (lf 7986667603) (lf 7986667603)) (lf 2072701)) (node (node (lf 237595) (lf 954849992085504030) (lf 237595) (lf 237595)) (node (lf 2056371) (lf 123157382692916) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1044931877552914440) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 8486322024707295297670) (lf 810734804546256926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 85222083428360) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 9076861015148939018260) (lf 15638241445) (lf 15638241445)) (lf 3490125)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 954858788715397166) (lf 15772000427) (lf 15772000427)) (node (lf 843847) (lf 129752774836232) (lf 843847) (lf 843847)) (node (lf 15638257831) (lf 9445624768634053771300) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 878307490923020316) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702701) (lf 7896071240443822080028) (lf 11879702701) (lf 11879702701)) (node (lf 12322920488879407054862) (lf 1130511269615927332) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16980549861) (lf 9445804931310846591046) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516071190661) (lf 1144026463994478659) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 112161729380396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794709) (lf 1153059506604736582) (lf 794709) (lf 794709)) (lf 140204310388959)) (node (node (lf 86441664369572064459407374) (lf 1144009972528431150) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 139650191573046) (lf 12685058221) (lf 12685058221)) (node (lf 794705) (lf 1107994367903711240) (lf 794705) (lf 794705)) (lf 3227943))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 1144014371111813174) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 663621) (lf 792718755963994124) (lf 663621) (lf 663621)) (node (lf 16040943819) (lf 9002839867066505691184) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750411) (lf 10940039198) (lf 25840603750411) (lf 25840603750411)) (node (lf 12148170899) (lf 94568603549726) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1130512369261789222) (lf 14295916691) (lf 14295916691)) (lf 17114783927)) (node (node (lf 10256777044239291965458) (lf 17046986878) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12416639129) (lf 100067235512366) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 1153051255569743899) (lf 1728715) (lf 1728715)) (lf 141304358772929)) (node (node (lf 1351843) (lf 963875883037933632) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 9372081002112122585152) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 6789194529629104635916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244337))) (node (node (node (lf 2617368583) (lf 86871082819614) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 14362542166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 792718756098211854) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 9445615772429915291704) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 783713206178758790) (lf 864786790463569966) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 7822338308443889827870) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319253) (lf 1098975076504469552) (lf 134704470319253) (lf 134704470319253)) (lf 140753999134952)) (node (node (lf 118209782210711) (lf 774704907478728732) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558540946620442) (lf 123156980039726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 882795691481792520) (lf 8389369885) (lf 8389369885)) (lf 3178761)) (node (node (lf 30239724199943) (lf 17046831230) (lf 30239724199943) (lf 30239724199943)) (node (lf 70922862534705) (lf 9372081013107238862932) (lf 70922862534705) (lf 70922862534705)) (node (lf 7315726437) (lf 8781532962685419290638) (lf 7315726437) (lf 7315726437)) (lf 3391803))) (node (node (node (lf 13624270987) (lf 95667712712750) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 9297933718055750565916) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724033677) (lf 1130531059751780372) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577896691) (lf 9002902928456405270596) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 954868679756505152) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796951) (lf 95669054717996) (lf 31339772796951) (lf 31339772796951)) (node (lf 47834326425623) (lf 1130531062973005892) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792889672658288700)) (node (node (lf 1269907) (lf 1134993977180651550) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 7822284278442500816950) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 1062950674377408520) (lf 6510338079) (lf 6510338079)) (lf 3490077)) (node (node (lf 15637815463) (lf 1134993977717522462) (lf 15637815463) (lf 15637815463)) (node (lf 1614019) (lf 90170355646472) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 7674638250666331865110) (lf 16443547845) (lf 16443547845)) (lf 3539279))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 15637881009) (lf 864785696656195628) (lf 15637881009) (lf 15637881009)) (node (lf 5704884293) (lf 138000520839176) (lf 5704884293) (lf 5704884293)) (node (lf 7449944167) (lf 9445669796933746163734) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888517) (lf 116558433779779) (lf 24740957888517) (lf 24740957888517)) (node (lf 7010555477762724118670) (lf 9297942725255005323292) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 738675561106538518) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224480056519836713138) (lf 9445669822222513602628) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981059645553156114) (lf 1008913531800387648) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 65424633159703) (lf 9297969755648862617644) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 1153029267149291588) (lf 135804653068487) (lf 135804653068487)) (lf 9445872513900345131196)) (node (node (lf 6241361933) (lf 918828891647868972) (lf 6241361933) (lf 6241361933)) (node (lf 8389140541) (lf 7896125297933001785398) (lf 8389140541) (lf 8389140541)) (node (lf 778271) (lf 1044942872669356040) (lf 778271) (lf 778271)) (lf 3473695))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 864790094702706740) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 138005084798984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 9445804912619148918820) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 10469531676) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783057) (lf 7896125283639350624284) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510223437) (lf 1044925283906158628) (lf 6510223437) (lf 6510223437)) (node (lf 16443416757) (lf 9076861061328427384936) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136348821) (lf 14362632278) (lf 117110136348821) (lf 117110136348821)) (node (lf 171527639580724) (lf 117659287601196) (lf 171527639580724) (lf 171527639580724)) (node (lf 778267) (lf 1153059507275825232) (lf 778267) (lf 778267)) (lf 9408965512754617893054)) (node (node (lf 999903581552459926) (lf 1135006071808557108) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980091037) (lf 116561118134336) (lf 16980091037) (lf 16980091037)) (node (lf 123709958095056) (lf 1062977062656868360) (lf 123709958095056) (lf 123709958095056)) (lf 3375405))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 12886147136) (lf 130303739125901) (lf 130303739125901)) (node (lf 7046995977) (lf 1130531059214909452) (lf 7046995977) (lf 7046995977)) (node (lf 68726792429613) (lf 7674737344151785357360) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96216999387275) (lf 864785690951942188) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 9297942726354516951070) (lf 1482805) (lf 1482805)) (node (lf 5704933445) (lf 1153012774474874918) (lf 5704933445) (lf 5704933445)) (lf 9372058511608756486326)) (node (node (lf 118207768879251) (lf 94568201715756) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515701) (lf 105564793733166) (lf 1515701) (lf 1515701)) (node (lf 9224371956932425629850) (lf 891789696731021320) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1157564759124213952)) (node (node (lf 10773132750418740527108) (lf 954875280852942924) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114341567) (lf 117661435084876) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 9002947933666353479692) (lf 1876131) (lf 1876131)) (lf 3424565))) (node (node (node (lf 13355835527) (lf 107215269789760) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 16912679036) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344237589254090412032012) (lf 1062934733740933134) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438291503) (lf 9076734934150581715000) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96766755192972) (lf 819754099167117364) (lf 96766755192972) (lf 96766755192972)) (node (lf 103916265447573) (lf 117658348077086) (lf 103916265447573) (lf 103916265447573)) (node (lf 990909030104334484) (lf 1130512370469748792) (lf 990909030104334484) (lf 990909030104334484)) (lf 140753864818872)) (node (node (lf 101715094462613) (lf 10470162460) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056381) (lf 7822284277342989189172) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 882796790993436680) (lf 14832804045) (lf 14832804045)) (lf 3195149)) (node (node (lf 10847144912192639614982) (lf 810733705034629148) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197695665) (lf 138553498501216) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 8707655917696434176020) (lf 7315693605) (lf 7315693605)) (lf 3375425)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127555698294950) (lf 11543969836) (lf 127555698294950) (lf 127555698294950)) (node (lf 1026937276964839618) (lf 138001863180296) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449927719) (lf 6789194542823244169252) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797121270128132100) (lf 1245251) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959783715618958) (lf 98966515908636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747527) (lf 1153006726825377814) (lf 7449747527) (lf 7449747527)) (node (lf 13724936101522781667380) (lf 8560226107782356140102) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 99516071190675) (lf 1144019869408149568) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730988573316399126) (lf 100067101294636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 1044943975603830854) (lf 999917328870719638) (lf 999917328870719638)) (lf 2089087)) (node (node (lf 846763051944411276) (lf 810743600102408238) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 9298113876334496874550) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 1107993268392067080) (lf 15101321375) (lf 15101321375)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3162487) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 12080840756) (lf 24741897609229) (lf 24741897609229)) (node (lf 4765294601) (lf 140747891277832) (lf 4765294601) (lf 4765294601)) (node (lf 1908967) (lf 9445615762534310641702) (lf 1908967) (lf 1908967))) (node (node (lf 6346382602072256233604) (lf 810734798842003486) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460881) (lf 9298122869240100470812) (lf 12953460881) (lf 12953460881)) (node (lf 14027423888) (lf 1130534359360454692) (lf 14027423888) (lf 14027423888)) (node (lf 69826975031351) (lf 9445840980998586548332) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822230218758660702340) (lf 15033172003) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107974297) (lf 138550008840236) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 1130537662458789992) (lf 1810635) (lf 1810635)) (lf 70927023611969)) (node (node (lf 6509813789) (lf 954863186225037366) (lf 6509813789) (lf 6509813789)) (node (lf 4362592303) (lf 9298122889031309770816) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652176) (lf 1108015258624950280) (lf 140752589652176) (lf 140752589652176)) (lf 3408175))) (node (node (node (lf 882795696851353733) (lf 3408255) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 130304007577741) (lf 13691453516) (lf 130304007577741) (lf 130304007577741)) (node (lf 860169) (lf 1107970729880502284) (lf 860169) (lf 860169)) (node (lf 139104127639725) (lf 8707800048277673082928) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911371) (lf 963864884029186092) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412517) (lf 9297969747952281223198) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433477) (lf 891809493645049904) (lf 7852433477) (lf 7852433477)) (lf 17249001705)) (node (node (lf 100615582834823) (lf 105563317993536) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526425) (lf 9298077843139431333934) (lf 12953526425) (lf 12953526425)) (node (lf 8389402717) (lf 1062927584632881160) (lf 8389402717) (lf 8389402717)) (lf 3219847)) (node (node (lf 12148121765) (lf 14228258900) (lf 12148121765) (lf 12148121765)) (node (lf 12819226783) (lf 139651667968076) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 9445831921022773657612) (lf 1892515) (lf 1892515)) (lf 3408183))) (node (node (node (lf 891803995751956615) (lf 1335440) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 61026049777679) (lf 6641602571436743295004) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 1153059502846640142) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654017663206) (lf 9076870042139403075640) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 114361021636748) (lf 12080930868) (lf 114361021636748) (lf 114361021636748)) (node (lf 9002857885867424759972) (lf 139648580960286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653250196) (lf 1153022668266995739) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2089211)) (node (node (lf 12349284502) (lf 810734804009386014) (lf 12349284502) (lf 12349284502)) (node (lf 2056383) (lf 116560312827956) (lf 2056383) (lf 2056383)) (node (lf 14832738461) (lf 882802288551657480) (lf 14832738461) (lf 14832738461)) (lf 3195157)) (node (node (lf 15503515783) (lf 10470227996) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231151792) (lf 85221546491912) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 9445624759837960749076) (lf 15906709733) (lf 15906709733)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 819750799894036526) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670172895966150788) (lf 138002668584968) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 7674728330355460833316) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 878288799225069596) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369129474381430828) (lf 100066027552796) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449665551) (lf 828752501791981604) (lf 7449665551) (lf 7449665551)) (node (lf 16980549875) (lf 9076861042636729712710) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657349) (lf 13691543628) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 105564659515436) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272597) (lf 1098987171132375110) (lf 6510272597) (lf 6510272597)) (lf 115457138711704186634616894)) (node (node (lf 8117414155484147122316) (lf 1008901983707070510) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 9371909859828724056118) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1062958370958917640) (lf 1843297) (lf 1843297)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 963870386016665654) (lf 59926672416781) (lf 59926672416781)) (node (lf 860231) (lf 698139315498287116) (lf 860231) (lf 860231)) (node (lf 16040960235) (lf 7231952435987167510576) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980775231620) (lf 954849988058832926) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691405331) (lf 139648446742556) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 1153059504323035172) (lf 5839167571) (lf 5839167571)) (lf 16577880247)) (node (node (lf 30238650327059) (lf 16912769148) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526455) (lf 7084369475098456277038) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 1099008061853302892) (lf 1827019) (lf 1827019)) (lf 141304359002305)) (node (node (lf 303139) (lf 1144014370574942262) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 9371954901322555981888) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 9445408582657800060940) (lf 942183) (lf 942183)) (lf 3522863))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 14228324436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 738675560569667598) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 9445804919216218685488) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783705509597364358) (lf 1144008871808360492) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864341) (lf 7896071241543333707806) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 1044931880975925296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17248985273)) (node (node (lf 118208171532435) (lf 138548666826876) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 117659421818926) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 1153002877057400840) (lf 6241820701) (lf 6241820701)) (lf 3514795)) (node (node (lf 99517413499013) (lf 15033565280) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 123159530176596) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 8707691943194918322190) (lf 1990851) (lf 1990851)) (lf 3211577))) (node (node (node (lf 11476770955) (lf 89620802109470) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 7895981168451274506268) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871693) (lf 882790749048438804) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983726) (lf 8560181070686570725444) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013707411) (lf 918834384642531382) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 7527055302971760164908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986667591) (lf 1130512371275055172) (lf 7986667591) (lf 7986667591)) (lf 70926889558125)) (node (node (lf 253979) (lf 963857191340261406) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 138550545711156) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 1153018270220419080) (lf 6510338135) (lf 6510338135)) (lf 3375389)) (node (node (lf 12416508069) (lf 864778000074801182) (lf 12416508069) (lf 12416508069)) (node (lf 581699) (lf 137998641561608) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9445831925420820168724) (lf 16443613413) (lf 16443613413)) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 963865987970154542) (lf 11745452171) (lf 11745452171)) (node (lf 581639) (lf 138004547862536) (lf 581639) (lf 581639)) (node (lf 16577847527) (lf 8560226089090658467876) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787525) (lf 963856087936163868) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751783085) (lf 105563585773596) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879407022094) (lf 891802896575283236) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16980549845) (lf 9445831952908610863174) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108257235077) (lf 14228414548) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 9298077842039919706156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 189122443133012) (lf 1044949473161969744) (lf 189122443133012) (lf 189122443133012)) (lf 9445881521099734106334)) (node (node (lf 105014031999119) (lf 864790094165835828) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058205) (lf 7822338327135587500096) (lf 12685058205) (lf 12685058205)) (node (lf 1056865) (lf 1153030364848504840) (lf 1056865) (lf 1056865)) (lf 3260711))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 918839887301017664) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094341) (lf 828747552983023628) (lf 7047094341) (lf 7047094341)) (node (lf 16040943787) (lf 9445561724836340236336) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750407) (lf 10603749406) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308936883) (lf 6715398556030482104350) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 1130531060959739942) (lf 16309215443) (lf 16309215443)) (lf 16577781975)) (node (node (lf 10256777044238822162438) (lf 17046683715) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526453) (lf 9371765740242601426990) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 1153059509154873452) (lf 2056403) (lf 2056403)) (lf 17249050849)) (node (node (lf 1368227) (lf 1008911879311720512) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 7896161338824648720460) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 8781478918390379118604) (lf 1892581) (lf 1892581)) (lf 3260721))) (node (node (node (lf 2617434119) (lf 94567664214060) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 1135024764043100246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 882790748645785614) (lf 59928551710733) (lf 59928551710733)) (node (lf 1067481769849749676) (lf 7674737348549831868472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 97316511015053) (lf 11677319203) (lf 97316511015053) (lf 97316511015053)) (node (lf 93091568025196665124454420) (lf 112160789856286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134705007206597) (lf 1107982275759226928) (lf 134705007206597) (lf 134705007206597)) (lf 1153056760913526968)) (node (node (lf 6715326495144419672198) (lf 783712106733486108) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564861) (lf 138550143057966) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 891802890870751240) (lf 15101305045) (lf 15101305045)) (lf 3211529)) (node (node (lf 56628540203047) (lf 1144052853481914492) (lf 56628540203047) (lf 56628540203047)) (node (lf 8657575993) (lf 123159664394326) (lf 8657575993) (lf 8657575993)) (node (lf 7852597349) (lf 9445615749340171108366) (lf 7852597349) (lf 7852597349)) (lf 3473723))) (node (node (node (lf 13624500363) (lf 100065759223862) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 6715398554930970476572) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323533) (lf 1062934734143586324) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662547) (lf 9076689904751377694788) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 954870336271843392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 7527082324569524437036) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 1062957274601717828) (lf 65426781003799) (lf 65426781003799)) (lf 114852675792889672121417788)) (node (node (lf 1269899) (lf 783720902826508332) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 7896071254737473241142) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 1071957873766367240) (lf 778327) (lf 778327)) (lf 3522845)) (node (node (lf 15637880999) (lf 1144001176972279838) (lf 15637880999) (lf 15637880999)) (node (lf 1630403) (lf 137999715434504) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 8707655918795945803798) (lf 16443547813) (lf 16443547813)) (lf 3375445))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 101166882275492) (lf 918828892184739884) (lf 101166882275492) (lf 101166882275492)) (node (lf 97926681115943859833552900) (lf 101165472088072) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 9076861016248450646038) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 117657945423939) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 9371729701549977747484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 1130512368188047382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 9445777908613570691140) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 12886237248) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93694038668630720082395158) (lf 9371756731943835041836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068439) (lf 1153059506470518852) (lf 135804653068439) (lf 135804653068439)) (lf 9445872513900345000124)) (node (node (lf 85837127663780156267462668) (lf 954857688666898476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 112162400469046) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 1062957271447273480) (lf 8523603999) (lf 8523603999)) (lf 3490079))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 918833290231250996) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035945575395639430) (lf 135250333057032) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 7674638259462424887334) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 1144000075715338268) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460909) (lf 112160655638556) (lf 12953460909) (lf 12953460909)) (node (lf 794705) (lf 1130531060825522212) (lf 794705) (lf 794705)) (node (lf 139104664330421) (lf 9076870070726705397868) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6641530511650192507012) (lf 14362001475) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 171528109367350) (lf 9298122878036193493036) (lf 171528109367350) (lf 171528109367350)) (node (lf 104576584825608356753915930) (lf 1062977065811017832) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2105473)) (node (node (lf 999903581552459918) (lf 1144013271063314484) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9298023808193998979228) (lf 9298113881832055013440) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140752589668572) (lf 1153049056546455560) (lf 140752589668572) (lf 140752589668572)) (lf 3391789))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 1135012669415194688) (lf 97318390243469) (lf 97318390243469)) (node (lf 860241) (lf 1062934733606715404) (lf 860241) (lf 860241)) (node (lf 68726792233005) (lf 8560181059691454447664) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87420906365063) (lf 918828892922937388) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579237) (lf 9371729702649489375262) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433491) (lf 1153059504457252902) (lf 7852433491) (lf 7852433491)) (lf 17249001717)) (node (node (lf 87421443301511) (lf 95667713343534) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416622745) (lf 9298023799943902789678) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 1152998479010824200) (lf 1810525) (lf 1810525)) (lf 3162371)) (node (node (lf 10773348923200854310916) (lf 13691387980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292335) (lf 9371909871923351961676) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 8781713105571002810380) (lf 1925351) (lf 1925351)) (lf 3473717))) (node (node (node (lf 11208417415) (lf 112159850332227) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 17046896766) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 1071941932995690510) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735087) (lf 9445669815625443835960) (lf 8523735087) (lf 8523735087))) (node (node (lf 114358941237388) (lf 864790088998453300) (lf 114358941237388) (lf 114358941237388)) (node (lf 103915996881045) (lf 9298122870339612098590) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364884) (lf 1130531062167699512) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1024123)) (node (node (lf 101165338640532) (lf 1134992877669023772) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 7896071253637961613364) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 891803990382395400) (lf 16980353237) (lf 16980353237)) (lf 3244301)) (node (node (lf 12282355879) (lf 864776900563173404) (lf 12282355879) (lf 12282355879)) (node (lf 869299194305118384) (lf 139653010145376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564549) (lf 7674674278363839266836) (lf 7852564549) (lf 7852564549)) (lf 3408193)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 127555698294948) (lf 1135001674298916908) (lf 127555698294948) (lf 127555698294948)) (node (lf 954875284410613892) (lf 108862053597192) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7986798663) (lf 7674674287159932289060) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321394720907) (lf 1597592) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 9371756723147742019612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436399631) (lf 747687708499165220) (lf 5436399631) (lf 5436399631)) (node (lf 13724904574675183108148) (lf 9445669823322025230406) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235091) (lf 1144019866924638272) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 7527136367765052981292) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 1130531063107223622) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70927023792239)) (node (node (lf 990878240020267148) (lf 864786795630952494) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107757) (lf 9371900852629469298742) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 1153029265336860680) (lf 17114587351) (lf 17114587351)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 1135006072345428020) (lf 59926403964941) (lf 59926403964941)) (node (lf 663623) (lf 140746079297544) (lf 663623) (lf 663623)) (node (lf 1908965) (lf 9445624769733565399078) (lf 1908965) (lf 1908965))) (node (node (lf 7526974222789667537028) (lf 864777994370547742) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 9371909845535072895004) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123159329734800) (lf 1130537657895387172) (lf 123159329734800) (lf 123159329734800)) (lf 13798700558169410289718)) (node (node (lf 7822230220957683957892) (lf 15033720928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 139649520484396) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 1130538761970434152) (lf 2056413) (lf 2056413)) (lf 70926889394241)) (node (node (lf 6510092319) (lf 1008906381753581622) (lf 6510092319) (lf 6510092319)) (node (lf 4362592287) (lf 9371909865326282195008) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 1153051255569743880) (lf 843877) (lf 843877)) (lf 3440943))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 130304812884133) (lf 1135019266484961356) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 1153006726154289164) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 8781587024572645507120) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911367) (lf 11544059948) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412501) (lf 7527091324072197799966) (lf 64324987412501) (lf 64324987412501)) (node (lf 5704818709) (lf 1130512369932877872) (lf 5704818709) (lf 5704818709)) (lf 17249001657)) (node (node (lf 118207768879239) (lf 112160387760204) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515673) (lf 7896161322331974303790) (lf 1515673) (lf 1515673)) (node (lf 6510321693) (lf 1071934784021839880) (lf 6510321693) (lf 6510321693)) (lf 3293443)) (node (node (lf 11611185285) (lf 1135023663994601556) (lf 11611185285) (lf 11611185285)) (node (lf 17114325167) (lf 117661971955796) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 7674638246268285353998) (lf 1990891) (lf 1990891)) (lf 3424567))) (node (node (node (lf 145136138895364) (lf 1179715) (lf 145136138895364) (lf 145136138895364)) (node (lf 91276186993368266130636814) (lf 6715389547731715719196) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724082885) (lf 747682760227078164) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344877742) (lf 9445804923614265196600) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1543675923) (lf 12080144436) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 9372080983420424912926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1153022670079524920) (lf 1761367) (lf 1761367)) (lf 2056435)) (node (node (lf 12349284500) (lf 864777999537930270) (lf 12349284500) (lf 12349284500)) (node (lf 1466539) (lf 117659824472116) (lf 1466539) (lf 1466539)) (node (lf 16980353181) (lf 891809487940616200) (lf 16980353181) (lf 16980353181)) (lf 3277077)) (node (node (lf 100617059360903) (lf 1134992878205894684) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231119024) (lf 137998104625160) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443580645) (lf 9002947938064399990804) (lf 16443580645) (lf 16443580645)) (lf 3375437)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 864786796167823406) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 127553751547912) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 9445615761434799013924) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 810737553593761820) (lf 112710479093899) (lf 112710479093899)) (node (lf 167129056133164) (lf 9297978754052024352796) (lf 167129056133164) (lf 167129056133164)) (node (lf 12322920488879407054918) (lf 1130504672546062372) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443662549) (lf 9445795924111591833670) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339658901) (lf 13690830915) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010591510958326464662) (lf 9298023798844391161900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 712789) (lf 1130537660177088582) (lf 712789) (lf 712789)) (lf 115457138711704186097745982)) (node (node (lf 1302559) (lf 11678122030) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 123157516910646) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 1071965570347876360) (lf 794719) (lf 794719)) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 12215058486) (lf 59926403915789) (lf 59926403915789)) (node (lf 581641) (lf 738675560435449868) (lf 581641) (lf 581641)) (node (lf 15906726091) (lf 8707691961886615994416) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980976582788) (lf 963857187447791646) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7717969971) (lf 9372080982320913285148) (lf 7717969971) (lf 7717969971)) (node (lf 14430150867) (lf 792724804284579878) (lf 14430150867) (lf 14430150867)) (lf 17114783975)) (node (node (lf 47832447049751) (lf 16912449603) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639129) (lf 7822239238048180518958) (lf 12416639129) (lf 12416639129)) (node (lf 2056415) (lf 1108015261108060268) (lf 2056415) (lf 2056415)) (lf 17249067233)) (node (node (lf 319523) (lf 918839886764146752) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 138551351017536) (lf 8523341879) (lf 8523341879)) (node (lf 843843) (lf 9445471633052583362572) (lf 843843) (lf 843843)) (lf 3178801))) (node (node (node (lf 4764803079) (lf 10939990160) (lf 4764803079) (lf 4764803079)) (node (lf 8707655931444491223180) (lf 1135023664531472468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772246155) (lf 1130493675953225742) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 7305793459875714990136) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206245908618) (lf 819750800632234030) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987297813) (lf 105563719991326) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 1130531061630828592) (lf 134704470319301) (lf 134704470319301)) (lf 16443580601)) (node (node (lf 100615985488007) (lf 139648178454654) (lf 100615985488007) (lf 100615985488007)) (node (lf 516139) (lf 9298122879135705120814) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 1062931982679457800) (lf 8389369933) (lf 8389369933)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 1144037460319125600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222010417) (lf 138552693194836) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990819) (lf 8781478919489890746382) (lf 1990819) (lf 1990819)) (lf 3277113))) (node (node (node (lf 13624254603) (lf 94568939978796) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 8264916049926136627228) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510062301381) (lf 891797948303196180) (lf 121510062301381) (lf 121510062301381)) (node (lf 1990771) (lf 8707755023276515573828) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 12215148598) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 7822203208151649861676) (lf 1499191) (lf 1499191)) (node (lf 5839052823) (lf 936856485035114564) (lf 5839052823) (lf 5839052823)) (lf 68727329366109)) (node (node (lf 1286299) (lf 1008893187614048286) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 139650057355316) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 882806686598234120) (lf 794719) (lf 794719)) (lf 3391773)) (node (node (lf 15637733541) (lf 1008893188150919198) (lf 15637733541) (lf 15637733541)) (node (lf 614467) (lf 85222217662472) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 7674584207470803320854) (lf 15906676933) (lf 15906676933)) (lf 3408207)))) (node (node (node (node (lf 1597575) (lf 3195245) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 11678187566) (lf 15772016811) (lf 15772016811)) (node (lf 126458200121538) (lf 130852286480392) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040911047) (lf 9002947946860493013028) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 1008895937198424092) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524526737) (lf 9298023790048298139676) (lf 97318524526737) (lf 97318524526737)) (node (lf 12322920488879004368910) (lf 1130512369127571492) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16980549813) (lf 9076861048134287851600) (lf 16980549813) (lf 16980549813))) (node (node (lf 117110136316053) (lf 14227767363) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 7896161321232462676012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 1130531063778312272) (lf 761931) (lf 761931)) (lf 9445881521099734106302)) (node (node (lf 122606218043535) (lf 918833289694380084) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091061) (lf 7896125303430559924288) (lf 16980091061) (lf 16980091061)) (node (lf 8657838161) (lf 1044949469739221000) (lf 8657838161) (lf 8657838161)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238057828838834188) (lf 954868684320047168) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436383241) (lf 882790748511567884) (lf 5436383241) (lf 5436383241)) (node (lf 9224444023324234301610) (lf 7305793455477668479024) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154370575) (lf 1144001175226966046) (lf 3154370575) (lf 3154370575)) (node (lf 12282388627) (lf 7084333437505344225310) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1062940778772611099) (lf 14430134419) (lf 14430134419)) (lf 16577781943)) (node (node (lf 10256777044239291965446) (lf 17047249022) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115288703129) (lf 7527136368864564609070) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 1153059509289091182) (lf 1728667) (lf 1728667)) (lf 17249050817)) (node (node (lf 1400995) (lf 12886081600) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 116561923440716) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 9445561705045130936332) (lf 1925349) (lf 1925349)) (lf 3309873))) (node (node (node (lf 4765048839) (lf 107214061830190) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 1144031963297857622) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 891797947900542990) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930401964) (lf 8781541992974418231352) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114908697059469) (lf 11678277678) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740181) (lf 9298077834343338311710) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 1153018272033013808) (lf 121510330671253) (lf 121510330671253)) (lf 140753999134904)) (node (node (lf 7895918115861830975622) (lf 810733704497758236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 139649654702126) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 936838887815544840) (lf 15101305037) (lf 15101305037)) (lf 3227913)) (node (node (lf 10846928735012479320070) (lf 711654513232298012) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8657575985) (lf 138552827412566) (lf 8657575985) (lf 8657575985)) (node (lf 7047258149) (lf 9076861011850404134926) (lf 7047258149) (lf 7047258149)) (lf 3506491))) (node (node (node (lf 7453250302387237781643) (lf 105563317362752) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 7822203199355556839452) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 1071941933398343700) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443662515) (lf 9445624786226239815748) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 963875879145463872) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 7822230229749414133804) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 1071964473856475204) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 114852565098911132447113276)) (node (node (lf 1286173) (lf 810742500590780460) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 105565330604086) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 1153022668266995720) (lf 8523604055) (lf 8523604055)) (lf 3359007)) (node (node (lf 12416589989) (lf 783720903363379244) (lf 12416589989) (lf 12416589989)) (node (lf 1663171) (lf 91269867290632) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 9445561710542689075222) (lf 15369543845) (lf 15369543845)) (lf 3424597))))) (node (node (node (node (node (lf 155655) (lf 3473755) (lf 155655) (lf 155655)) (node (lf 127555161342116) (lf 954857689203769388) (lf 127555161342116) (lf 127555161342116)) (node (lf 125908377247941) (lf 138001057775624) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 9445795897723312766998) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887652997285959254020) (lf 123156242301024) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8781442908838841073806) (lf 7527082315773431414812) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 1130531059885998102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329415253) (lf 9076861041537218084932) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182981059645553156100) (lf 12885450816) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93696104730989123407855654) (lf 7822239236948668891180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 936857584546742342) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513899808129212)) (node (node (lf 103914386137229) (lf 11543904300) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074909) (lf 7896161326730020814902) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 1071964470836232200) (lf 15101321431) (lf 15101321431)) (lf 3522847))) (node (node (node (lf 1597587) (lf 3195253) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 954862087250280500) (lf 26941055131661) (lf 26941055131661)) (node (lf 581701) (lf 138005219033096) (lf 581701) (lf 581701)) (node (lf 1908841) (lf 9445561719338782097446) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 774708756708950046) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 116558702215196) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556881) (lf 1062939682415673380) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298262528114529304756) (lf 9445804952201567518828) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7822122132367603810436) (lf 14362894422) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 171528109367348) (lf 9371909854331165917228) (lf 171528109367348) (lf 171528109367348)) (node (lf 1827037) (lf 1071984265065775208) (lf 1827037) (lf 1827037)) (lf 70927023841377)) (node (node (lf 8191210140077751713934) (lf 864791193677463606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 9371900858127027437632) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1071986461069115400) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457325))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 954875281389813836) (lf 130304007577765) (lf 130304007577765)) (node (lf 663561) (lf 1071941932861472780) (lf 663561) (lf 663561)) (node (lf 13429720636300764741676) (lf 9445624775231123537968) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 96216999387271) (lf 918841537910636588) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864371) (lf 7527082316872943042590) (lf 64325255864371) (lf 64325255864371)) (node (lf 46734814781461) (lf 828759098861748272) (lf 46734814781461) (lf 46734814781461)) (lf 16577896681)) (node (node (lf 100615985504407) (lf 98966248226868) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526425) (lf 9371810776238875213870) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 882783596853706760) (lf 6510321749) (lf 6510321749)) (lf 3187075)) (node (node (lf 10773348927598900822020) (lf 1135019265948090444) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292319) (lf 123158993305676) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 9076861010750892507148) (lf 1990887) (lf 1990887)) (lf 3522869))) (node (node (node (lf 13355901063) (lf 116557896908867) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 1144052854018785404) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 1130534357884059662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 9076861034940148318264) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 936845489248256140) (lf 954862087988478004) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702322458773) (lf 123155906297886) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098995421161226388) (lf 1062950677531951160) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1040507)) (node (node (lf 10268885140) (lf 1144000076923781148) (lf 10268885140) (lf 10268885140)) (node (lf 1564843) (lf 105565196386356) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 1062940778772611080) (lf 14832803997) (lf 14832803997)) (lf 3260685)) (node (node (lf 11745419399) (lf 918820096091717660) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 139654889193596) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564517) (lf 8707691946493453205524) (lf 7852564517) (lf 7852564517)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1144008873553674284) (lf 1400875) (lf 1400875)) (node (lf 1026932878448541828) (lf 138001997414408) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798631) (lf 9445561718239270469668) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743115) (lf 139648916717694) (lf 95117487743115) (lf 95117487743115)) (node (lf 1450033) (lf 7527091322972686172188) (lf 1450033) (lf 1450033)) (node (lf 7449747471) (lf 1130494776941264932) (lf 7449747471) (lf 7449747471)) (node (lf 112434676543674628493180980) (lf 8707908146763358076998) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 99516339626131) (lf 954875276826345539) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 7822284272944942678060) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 1062958374113345606) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 115457138711704186634747998)) (node (node (lf 990895282651873428) (lf 918829991159496750) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107741) (lf 117659958689846) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 936857579513495560) (lf 14967038111) (lf 14967038111)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3277175) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1144013271600185396) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094343) (lf 140754333728776) (lf 7047094343) (lf 7047094343)) (node (lf 1925227) (lf 9445669805729839185958) (lf 1925227) (lf 1925227))) (node (node (lf 7527046280383705464964) (lf 878307491057238046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 15034097808) (lf 1130538757407031332) (lf 15034097808) (lf 15034097808)) (lf 17114783987)) (node (node (lf 7822230220957885309060) (lf 15033172035) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526455) (lf 7822230230848925761582) (lf 12953526455) (lf 12953526455)) (node (lf 1810587) (lf 1153059508886437992) (lf 1810587) (lf 1810587)) (lf 17249067261)) (node (node (lf 6510092317) (lf 12214992950) (lf 6510092317) (lf 6510092317)) (node (lf 8523358271) (lf 123158187999296) (lf 8523358271) (lf 8523358271)) (node (lf 942181) (lf 1153055653616320520) (lf 942181) (lf 942181)) (lf 3457327))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 1144026465739718732) (lf 130303739076749) (lf 130303739076749)) (node (lf 630859) (lf 1153059502712422412) (lf 630859) (lf 630859)) (node (lf 139104127590605) (lf 9076861030542101807152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6420178585566483398790) (lf 11543273516) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 100066161770526) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433429) (lf 936845489918836784) (lf 7852433429) (lf 7852433429)) (lf 16577798329)) (node (node (lf 118209782161559) (lf 116558434271316) (lf 118209782161559) (lf 118209782161559)) (node (lf 499739) (lf 116559910174766) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 1152999578522468360) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 12148056197) (lf 1144030863249358932) (lf 12148056197) (lf 12148056197)) (node (lf 17114325151) (lf 9298122900026426048596) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 8707655914397899292686) (lf 1925315) (lf 1925315)) (lf 3473719))) (node (node (node (lf 1006739467) (lf 1597584) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 7084324429206577840156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 792718756500865044) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017663150) (lf 9445831945212029468728) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 3422740499) (lf 1144013269854871604) (lf 3422740499) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 6641611587432091074604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839151175) (lf 891820483057057819) (lf 5839151175) (lf 5839151175)) (lf 2056427)) (node (node (lf 1269787) (lf 918821195066474526) (lf 1269787) (lf 1269787)) (node (lf 1466523) (lf 9298122882434240004148) (lf 1466523) (lf 1466523)) (node (lf 9298167940976408625308) (lf 936845484885409800) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3162391)) (node (node (lf 127005875364007) (lf 1144000077460652060) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620096901296) (lf 85221680726024) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241477) (lf 9445669795834234535956) (lf 15638241477) (lf 15638241477)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 918829991696367662) (lf 11611234443) (lf 11611234443)) (node (lf 712775) (lf 138004279394312) (lf 712775) (lf 712775)) (node (lf 15638257863) (lf 7674737337554715590692) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720901) (lf 819744752848519196) (lf 86321394720901) (lf 86321394720901)) (node (lf 167130062790700) (lf 9371765730346996776988) (lf 167130062790700) (lf 167130062790700)) (node (lf 12322848423588385046542) (lf 882795697320525860) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443662517) (lf 9076870049835984470086) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525703317) (lf 13691805772) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925158) (lf 7822338316140471222316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794711) (lf 1153030364848939078) (lf 794711) (lf 794711)) (lf 115457101795695841518534718)) (node (node (lf 2080563215) (lf 1135002773273673774) (lf 2080563215) (lf 2080563215)) (node (lf 16980123837) (lf 138550679928886) (lf 16980123837) (lf 16980123837)) (node (lf 794717) (lf 1098987168514752520) (lf 794717) (lf 794717)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 90671650296583557193433100) (lf 1135007171857055798) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047012361) (lf 747682759690207244) (lf 7047012361) (lf 7047012361)) (node (lf 15906726059) (lf 8781478938181588418608) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 1008895937332641822) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 7084324430306089467934) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 882796796832153638) (lf 16309199059) (lf 16309199059)) (lf 17114783959)) (node (node (lf 10256632915856606773254) (lf 16913031292) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1515703) (lf 8264961095818015064110) (lf 1515703) (lf 1515703)) (node (lf 1826971) (lf 1130538762238869612) (lf 1826971) (lf 1826971)) (lf 17249067201)) (node (node (lf 352291) (lf 954868683783176256) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 139650862661696) (lf 4228243487) (lf 4228243487)) (node (lf 942187) (lf 9445480640251838119948) (lf 942187) (lf 942187)) (lf 3211569))) (node (node (node (lf 1543626759) (lf 89620667826204) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488486540) (lf 1144030863786229844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1053954476615417994) (lf 747682759824424974) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930598604) (lf 8707746009480191049784) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 783713206245908614) (lf 864786796906020910) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025198314593337380) (lf 9371810767442782191646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 1062946279485440048) (lf 117112149942421) (lf 117112149942421)) (lf 17248886969)) (node (node (lf 118208171532423) (lf 711654512695427100) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 9371909855430677545006) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 1153003976569045000) (lf 6241755165) (lf 6241755165)) (lf 3383707)) (node (node (lf 1368103) (lf 16912613500) (lf 1368103) (lf 1368103)) (node (lf 4362543153) (lf 139652204838996) (lf 4362543153) (lf 4362543153)) (node (lf 8929278100447367282850) (lf 9445561706144642564110) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035))) (node (node (node (lf 11476787339) (lf 95668451606574) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 94568469331996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323589) (lf 1044920335634071572) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986913395) (lf 8781541999571487998020) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 918839882200670272) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 7895990184446622285868) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986667543) (lf 1044942876092203076) (lf 7986667543) (lf 7986667543)) (lf 114852675792889672658419772)) (node (node (lf 1302683) (lf 10604380190) (lf 1302683) (lf 1302683)) (node (lf 2056347) (lf 7527136373262611120182) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 891813885987192840) (lf 8523620447) (lf 8523620447)) (lf 3473693)) (node (node (lf 12416589991) (lf 10604445726) (lf 12416589991) (lf 12416589991)) (node (lf 680003) (lf 137998775795720) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 6789194535126662774806) (lf 15906676901) (lf 15906676901)) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 1135002773810544686) (lf 15771984011) (lf 15771984011)) (node (lf 117661100425350) (lf 138004682096648) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040911015) (lf 9076734923155465437220) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 1008913529384468508) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460911) (lf 9371810766343270563868) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 936838892849070116) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 9445795929609149972560) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339626117) (lf 14228676692) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 116559775957036) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 1062963871671484496) (lf 1007709) (lf 1007709)) (lf 9445881521099733975230)) (node (node (lf 855771350710796430) (lf 954862086713409588) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 112163071557696) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 1062963868517138440) (lf 141302345490641) (lf 141302345490641)) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 963875883574804544) (lf 97318390292621) (lf 97318390292621)) (node (lf 860229) (lf 891797947766325260) (lf 860229) (lf 860229)) (node (lf 1941613) (lf 8560172052492199690288) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 783720904101576748) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 8264925058224903012382) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 1062940781927301158) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577650871)) (node (node (lf 87421443301523) (lf 85772108693532) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526453) (lf 7822284274044454305838) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 1153055655428358260) (lf 2056395) (lf 2056395)) (lf 141304224555201)) (node (node (lf 1466531) (lf 1135012668878323776) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 9298113888429124780108) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 9445624755439914237964) (lf 1990885) (lf 1990885)) (lf 3375413))) (node (node (node (lf 10134610055) (lf 98965710725172) (lf 10134610055) (lf 10134610055)) (node (lf 26941189316623) (lf 15033630816) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 1044920335231418382) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413527748780) (lf 9445624779629170049080) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 114910844559503) (lf 11677491246) (lf 114910844559503) (lf 114910844559503)) (node (lf 99517816152213) (lf 116558836432926) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 882806692436803640) (lf 134704470204565) (lf 134704470204565)) (lf 135256306679992)) (node (node (lf 7896026202252887867526) (lf 864776900026302492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 9372080992216517935150) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 1062939679260966920) (lf 16980386013) (lf 16980386013)) (lf 3260681)) (node (node (lf 10847144912193109418018) (lf 774704908015599644) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 96718788228421268288241712) (lf 139652339056726) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852630117) (lf 9003083042754686468110) (lf 7852630117) (lf 7852630117)) (lf 3522875))) (node (node (node (lf 1155085) (lf 107215269855296) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 7895990175650529263644) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 1098963531162615828) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880275) (lf 8560226106682844512324) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 963877535526600768) (lf 29139004465171) (lf 29139004465171)) (node (lf 30239992635415) (lf 7896017206044386557996) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 1098986071620747332) (lf 135804116164807) (lf 135804116164807)) (lf 141304224719085)) (node (node (lf 1946329101) (lf 819749699845537836) (lf 1946329101) (lf 1946329101)) (node (lf 4362575917) (lf 9371810780636921724982) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 891820483057057800) (lf 6376054815) (lf 6376054815)) (lf 3408159)) (node (node (lf 15637815461) (lf 810742501127651372) (lf 15637815461) (lf 15637815461)) (node (lf 1728707) (lf 137999849668616) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 9445615753738217619478) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p27665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fa670b87951c353f9e70d8e171fcb185c7f1c3fb084301a42104e179aba10d470b4fe185a63f7a40ec83710393f7e17e8f551ee91da641a87689f9b08cc2f0845f1f993f762d882949fb7007c06c47d790921f5c1ac441d8c2e10727ecc62d0bad3ede0da8fb69faf17ac7de4fd58b9a19b27e9c2fb1f713f0e7ba86770d5a3f0c3cf44eb8d7e0c6a273c4e70a5213aa7e8c6bf0a1d3f3e1fc84108f6b159c0c647978b7a19b23b7c36d050516c63da87968b5b20d43b7447f8b6216b417d81e285c70fe423f42dd85c60b741bc4f75836a3dd27e6c6310c8d3f2e1fd85eb08ff010c240840e88e311fc23885429f9313fc2a14fc7829e05aa7e2c6af0bad3f0e3f08830902720dc40985b8905720d44154fc180e2036c0694fbf836a014c7bac60f1ee93ef6319865a9e7718cc336416382c63cea7ddc21d06f1061e0c3812c9f7306d430881e29f6f097c0f04fb5879e09262c881a2847f092411f83789f6714cc241451184c20782287c50f0a621442792c0691e493ec625a850c9d930fe4764476186063ec218ec80d0ec10c6e18d836506393d5e0d98f569f6306d4302805b03c53ebe1fd841c9f5b06d407682fb03c604ec3cd877190461dc2179c06308410bbe179835d05dd3eae2ad8fa98b0e168a7d3c1490b1e14327d2c1170ace13927d1c38306fa0dfc5814fa18a5a149c1e4871e89b71ae426d4f9f81e2049232fc55b0b45197632f85bd0cb93e7642087a7904a1e9a7cdc21104e53e662fe81d49f2f135c2a140ab80e202aa0d2c36106b6162c0d24f95878a0c527c9c0f102b93b1613986e71d8907160d98037046a07127c8c071019d3e3e03880ae9f1b0ac47b1c3591ec620e2774c1771dd2150a7c0c1111f0107c631181f09f171d042d4446b877e11aa7c4c0d3042e01c412c45ab86920fb22d4c5ab0a4e16a27c3c8530fbf0d643f487de9f0b0c247c1c84d0f9b20cc3e64f818ace3aba0c8c17503213dfe1a483e49efb162c2d140ad82f605d40564f7b896e1a0a413c837104d3de603880d09eef06f410b80289eeb0bf40f1468f8036175a0e4c5e703921a3c7b9c7911053208c4144f7186c20dcc1284f6f8376187c2eb482d8cde1d623c6c78d106e1d6a3dcc82d0f711ed641a87b49edb11242178c0e9ed708541414f69907e1ff641987fc9ecf26f44b181a912ed3d962eb86ed0cfe150a7b1c8490fad3d861d583de9ebf0e0c37b4f5d8a5e15042424f5b8366071237bc6e50ded3d664a081a9129519ee376867b0a853d5e16785dd0076071a7aac3231ea71e5c41a87d08d4b1a943824f51889e152423140b58b220f3c39040b18162003c05a4ecb878e3b2a7a7c3c30dd61abc39b871e9e9b0e3432286fa834705dc0d1446b842a0a6c144446588ca14742354f4b8dd2159434d87088e0f0f0c3904679975e2f943948be287df15a4383412f8dd21c1438386790be6175a094c129002204ba1f6c3ef06b60fb23a5c04708191d26005874b0e913d2631c8456884b019c2124f478dd61abc38f85310d053d1614d8ef6884b0fec283862108493d0e1e687229e8317bc20544db87921c7226ac4d509b6150a211c3fb0c2e108a79fcf350fa53cf611182ac9e7703c40af47238dd61c8a3eac8230fa93ce61fc81b9009200a223ec5f508fa104a633c21504a11dae41b876a98cb319c63285429e6f17f4024840e8fd720343f54f35906e1e323cac6171e611d3e3a7879480fb05ec03e480190462002799c3fb083d3cc61fd84209e5f1874796c62505093c961fd8f249d8717dc32d47f79d861fda795c6330cd53ca63f988389e4f1bac0f8861f0c461c8a792c62508413c8e0dd81f08ef315843bc4f21873e063a78fc121022200a278ec10d023600a20c7c567031d3c6e2b184e29e33044c0144f178c423c561fd84249e1b05d47864f13837618940f84f118e6a1cdc3978bb08ecb20b43b24f0b8ace045c275481f82ea3c2a3f9c8490fe51db6411876c8f8f20b440f47558eaa1f1a787c6e90e0d1d463a887f68f4b20f43d24f0782ea3c1a786c56b1e170e540c840a98ad602a2784c14902d53c1e2b68f068e3b1bac38e4f0787460642782cefb1e0718cc32c4f01853e3bd277fc7c3106620fa77ec5c70b9a19aa77dc5bb0b7a19aa77cc84710713bde1c983e49deb0d1c1f24ef3867a3ac2778c1bd037e0de2777c21504ad3b4e37483a10caa1c22767c6e51d9d1e861d48ed28eeb20f43ba47479db60f7a109c7470f42084a776c1cb07320942775c0cd03493ba607c81a29dcf1f943e0c83d0f813b961fe83ff0a853b8e1fd861d1dc3019c2104edf856e3b7610a839906f13b6e41d87e49db30e6c76bc1151d5d3b56139835706113b4e15883089da30cd40b54ecf8ab21be2766c11d02d93b2e0bb814703453b262fc84108ce31e2c337c8350f2d035e33785c50ce1035606a801701ad3b1e42983df0fcf1d543f347b38eaa1eca408c747102216e2762cebb0e293b0e412884e9d830cd475fc14b02d53af61398ebb909e1ebe41287ae8f5321243d44eb981e200a275bc17703493ad625a84e4907720f441d477d90921df2759c8510f0b203c3c248479092211a3abc847109e1d5c3a888390fee1bec28e849886770cec758c39107c902a60ba80a90ef30e7c0c847538ea61de20c7c175022e063a757c175031d3ab631e83730a85) (q (ReplayFast.packedGroup 6 0x36ac8148e670c3e38c40178ddd009e097c704806d1d461d643378fb720af077430882fb1d2640d470250299b5637c48149044a09317f48244e098c3e38c46d5802f1bba013c6fa8e08a05336ac1008e21005e377402790292067179c16a806d0f1a071a7f1c58f1d6d187e30f8ea31bba3f8c72790591d0e07ec73390330bde415c16782d11be23aa426f80471f9d41662208daa8cfb19f416050579b5600c4027806d0eb63cd48158ea90ebe1f543688eab07b20c9a0c3c03f030d41562518a5ea0a7010c20650518bba4092827c5fd0092104a826c0751e91412e3dc8294844318ec1104fe38c3e07e4751461f902a187c8258fe31d25412e21b8daaa09301247e75047889636aa40acdab102a41162258ea2a08717bc81f48159b562054820c4351d253b260238ec8a07f010c412503d88ce40ee3f78804902b40c440a50399d3a111c6d5503383ea3882288c60b0a21205640a8ddca05f11047434fc19f8217bc0238201081e388422c822f01153f066d580310402388240acdab1f82371c40a802b006200cc7108e870be2111c4128e9ca0570b448174fc19b5600b440a4ea580da36aa40acdab1f82393c0278ea509263a4c3ca806900da38c43ac860b0cde20527e0cea51b5640ac7e08dc7005a07e4718860b206637741358df503c140de18e806ca06b019c3ca5033a04e3a4c818c61705e540be2f381c6a05b114431e4f3f9e7e0c8a815cdab00a607e47184fc19d4a07e4718860b1b56014c0ff8e210406399c81581e1204609741358e051f823772815cdab006237d27e0c05f1f813cf679e81c2a0531b547545027886a36aa812c037045e3d6a811c05b05f6078a810c5270a19407e0a180faa03b138c80dc5310b4540660bf8958a02f1f5419350159df21c52809c39307ca0d9c12b50119f0e1c42807cf35103618a2806c115073615ac7574f938f960c22770c0f11dc23e4a09bc0ed026d402e34985d6a0130cc41f24fff86f2090e12186371ffd401e15f8f7aa00b08742eb44f789ee1ab2801c4df082540062e286569fff01cc1104ffd8d9616a27fdc3c107d53fe63098f3a9fef157c3804ff586be06427f9c3cf1fe3164475b4fef872a3aba7f6c3c1033d3fae15c80fa9fc315ac0c64fdf8a66168a7e9c58b03413b2626f8ec89f8716440d34fad88a601f27a8cc9b193a150a704c0591c113d362fa840e9e4f02340144eeb8b163ada756c74107d91d9e037817f006a02240d887890ecd290639a85a893eb15840c649e98a6213922ecc5d90c51212652089f5035227a241ec9eb035e290a41bc0b90e911d5e37287568cf73b9433d41c98366072241ac0531fbd20ce0dd8f26905f1bbc756482587f23eb2411c2fd1f85205e0298fe0902b014c7db447f80b611fa407c05d1fa520363728f4c8d4b1ba4352480b89463d4237ec6e50df9070e0d981c2838f06cc0e3418582e20612202c3f108091e8619087a0833305cc0cc41dd836a07720f0c1b503c1077e0da81de8fd30f2c77547118dce1c4238bc6e70e2d1c4e37387128e1f1b9c38746f98dca1be237dc6e50df51c5637387148f0f1fa43c3477b8fd21dea3eec80f0fb91fc640787f08e9b20343a647ef904a1fba3e1c8330f851f6e41e87da8e8b20f43a248039092200a3e4c8490f912026411882e8f13208c3c44763906e1d8a005c835001516e640b85b8900f20542dc452590161492402c8070a49200e40185248fbb202429247db900a14921acc7dd06b11f663ed83588e8b1f641ac400b8e8a002a3a6c74d00153fa62e686588f6b05d43da4fe78c3a3eba7e4c5611ef93ee602e8fb885e70fec1794f9983723e627bdc6ed1ef507162f181c49e930ff47a443ef8dd20fba3a5c3f90e953d161df8f448e0f1bac383447d87f211f27a0c3f91e811de60ba877881f705e407d46838dda1a0a110c1bd04411c6e375871a8e3f1bac38f47218dd61c8222bc3fd08ad062e0ba818a831b05d40c6419382ea064a0eac1b903a910361fc840c88270fe4209463d8dde18f2382c6e90e091c0e37487028e031ba438042c1837e0b0225fc3ff097d06860bb81a0834f05dc0d3419f82ee067a384c6e90e113b3e1c78ece881f0fe4207440b87f2102a05ac6eb01693c4e0348f129e6f0fe479b4ed38ad23b4a7d6c479081d3e5e1b68367062d3d4e25a85089e8704fc0144ee1818200a212dc69b0e85095612a835f04b51f8629283590fc2202220fc3fb09da107a76fc61d1e61387e319865685c717d41714e1d878a3b7a3f0c80f0fb91e7e3f0879e9c3714a42844e178b1a3d0a709c1bb041119ee33d854301f212fa706c0f50a85357626e8f9683c706d40f141f180ca06ec18981f08823357422584108a2306d42884e098c0a3eda650c0750a85108631a85428823385c70d861707f632842088e1b0daa38743678e1f0cee108430781b500b613dc18186ad105e208c3cd81e29beb20b40364de18a063f22650cee11be9108670d8e170c2e0fec2108e08993f016c7d644ff8ac6139220ecf53064910467f38e091c1a385c1fd8e1b1aba014c7f4800d00ce37d417d841d1c3e183c27b84411f863eb47098e1d1bc217bc26f8410883b3fa400d800d1aba386c70b861707f6328464f84411c2617bc208840f0ac6107427f85030d62150c22885d6883b385c1fd841d1c353f0e029860f1f85) (ReplayFast.packedGroup 6 0x4352885c56d221544a61a682a12251448e1bf82912245425e1af835b03ce425a2fdc5fb03a944462b69110a253079c1025127879a0a2e35b858d0e3d0a1e1458367050d449608b87b4a1db0e6c8765123842208ea263c1730b06113c40184c708d144862598802a23f045c271511d83ca3e5c142511b8986200a88cc14d02d5445e2f881d4a22b162439a83cd0e41444e2b08ed8a2230454885510f813e3c1a886c73b0b51169e2af85890e62169a885c3a31d5d44261d18f0708f60fba883c09f03191ce61e1873921e93af63328ebd0e2d441608a816ca2071a2416c510186961cf41f44f01877e3c02364c739072e157c3648704a1ff0e5c39f8e04a1fb0efc1ca90fb86961d041f450dd8696437287cc7410b493ace2c283bb0d563aca87bc5610e7243c287ac391067a0fa2879c3bb0b0a1c52878c5890b4943be1df82a307c943b608a818a8f6709cc3d984989de70efc77950d787163f54344877b108a435a6e8c0bd1ba119fe33f84bea1d71a046d54eb3826a1c5c7598198a1d31f5c3d18238a1cf0cfc1f44f3d86923cf2872c6b90e3d1ec63c287b085930b240c250e38ab63f6a870c0fd0315437e0f28284a1bb0e541f450db8bf617dc38450d9813e3c32779c2a31de5435e32285550df943561d18f0ea1a7162439a85a4901b155440650d18746063a863c7a50f82431a112c357044a0b5a867c6cd0a1d43363448efe9e330d340b580e302da03c402f80c31e31432e2278466a1930d040b650c784760d5c16c50c58e764162861c5f31f79201e0f68f948e9b1d3440350c1875e1c4a804c3bd20113ab61a58eaca17f0e2434486f884970e4c1259082a17b072c15c82e8a177113c40150b980ce05aa85bc4a70aba168a85ac099011e00a2859c533090d42c624290af8bea3f3a856c7470df142ae1d0873b2153157c38250a78fe21182852c3091f073e0c38950a3814203aa850c44f08c1427e08e84e48ef315843bc509d8b121cc42d247798ef23abc01f8093021200a277fc3891dfe1be23c0c7cd0f0142561cf9094a13716242d15099897203ea84bc0c7050542562b08ea8a0fb160c83e46c9878616241f486c90e3d424e1e1873707260d2c1f4424b9e0e15b41258f0ea1230454176508f83960baa846c09d1e0d422e04e818aa113157c7ed5087889e12627efcfdf090d421608e82ec9d2716fc749508386960fb2840c4ab0b5141fe0508256a0fb02f40cc507b84be0c1283cc3bd06660f9283bc58b1d9541d67ce82389f0f1b9c35582b11f0d41ce1de833307d141c61cb90409f830f2c7e0506f8c423eba3fcc0bd0b061b9c33284990fea1fe43a887db0f0e213c0cc84fb0e2d41b63fb8494a0d716042279064a0d318fc23350678cca1c5282ed05d09293bfe77f82d8a0cb1c543fb8498a0c70db4129506180fe061282fc40101fa138a82ec7f70e2d048e0918eaea0b7191455850598d3a1c1282bc84b09621f6a823c7dd10a1411634d87049f0f3e1c38b504185460efc1f55039877e0a22817c6ab0e2540a63a08f56a04f156c7ab853109c13f6e2c385a49fab0e142a78085020206127e0c0c91dd53d5e2ad85a49e7f0d1c79ec2ab07d93ae615587410b553ac606482888f671ecc3fc47f18fe2210a755c8410fde119a754c09d03213a9612882190cad3a8e27284e11d3b011c7a64e938b9a195a194c3bd06523ac2743c3bb03321c4c0988e678d520c62727cab9010a29a2718c1e5050538862b081909c13019c7994e05877a0cc41f44df18bd2409240ad02b05a23cfa33dc04f00d9136629484d90cf5062601f812d02ea06242a14087902a021c41b90271d25377602f8eb89b8f18440f04dab81e60b0269bc05f1fb605823ecc2730f5e1f6269ac5890e3d20de0318ede8ed705b40af461f89321d444024187807e061c0968ef11e4d13762768fae810f36ac043902e826f1f5c3d1823a810f021c6e390471d46410c81c40879b56021c82240898b8e3f52043cdab208217bc04388150c26011c7e784d7011214cc3ca8faf00ce1432044c0870bde011c7e784dd081e20543098ddd1b5601bc016807f009e34dc69a84871aba3ebc2c6858701ae12bc12e82a100da393c3ad87590ec619bc7e090571ccd021e30f8e311b5637740278df1005e40a4733806d026e381404386110c0a3a4c81a8ea2810f187c7188dab2052399c6f8802f1bba013c03687590cde3edc72780871d461d6c79a81ff1c4240ac754905f0da20f6c75540879b5637746f890291cce187c7188e09009e00bc03687590cde078c7db8e4f0eb63cd47ab8e21106e3a1c04384491d39021e2fe80491b5600bc027806d0ebe1f543ad876b0ec603846e3817f00de021c044822308b24164209832120b920de2218daa826f1d642d6866f0eb606d481182fb01da16d40ee8837026d38267048e4f1be23cf475283d31b5640a4733802f1bba013c036875f0faa417c71090591d0e07fc82d5059809241647cc505f8ebe1f541678326a0bb1304083505b88863a8a82cc2c3064d3cf61118ea507a637c46d5861f1c6200bc6ee804f00da1d743dc8f3d1c9e097c1494f3d854a3a920e1c2cf03853a967048e4f1be236ac8148e67005e37748238ea31d4a1d6c3ac81ff1e6a19bc7109057059e097479e4ea59b56013c75250578c3e38c46d58ddd009e415c0f04e099be2))) (q (q (ReplayFast.packedGroup 6 0x70c23b8f4105e3197434d84e48387111c667405580aa300421a844b0386334a118c4411801070e3ca8cca80ab015460c80550462070c67d915b19f61e542158d0e838700ac024804711a2329c60c8c7b03860a5214bc05100d90a5633d84350896318c68790311a49070e622875b1e6a3d6c82881c30bce349467386d51a6501561b0837304ae08c414b805517d608cc76f8c0d052a117c2d88c09008e0bc420cc43318290bc622c852f0a7a3d043ae84e4852b015414b823117d63b7c6068233005605ec0bb84270b6207143c7876501162fbc14a80d0811701bc04542959dbe303407188a704ba09fc20d841917fa078433881c480ab0a5c02a84351dbe30fa02ac29704620bc414a8055005610dc2158cf70092328c0e285e3a06e1e4a14ac02b1dbe08cc68585e30eb61edc14a825d114e19ec62e45e38a8205e429b852f0a7a05ec79a81c51ea23ce42218cf0861b015403642f1861a08c43ca85e3086a0d84119837304ae344c0e083610a5e0dbc29e844119e2011c1788c7509ca0b542678afc8bc7178c8128793063a1e3c3b2823300561b04002c08b000a01b23b1c435088e341a360c36106e6095c360804704661d7622c8f4106c214dc1b486d10daa1a8c3638f4b07ce1c7c580875d19da2cac589872916591d762f082cf19011b0622f823306c20da436886d507ce340c66f85e187b22c4a186c233046200ac1b0837304ae15040bc852f02f60c342f08f39008a073c10084890d821d7422f8cdf196e014c03687590cde3dd43638d008ebb05d45388afb0a5e14f43ae810109c62c5a3aec44118e51b06297854109120d840ba853d0e1213a43608afb14e22c6c58b8689020231fa360c45f19be33fc63982d316011786119836106e6095c102834d14150c3614b81f5061a05ec0bb827f01b10c3611982310056314c186806f0d821d6c3b185e101151b06015867a8bc3116407184aa861b0d841b982570a8214bc24380e7082211744c14297852e0974118830d183a17845f546639e6a1eda2f0c233052a1edc40e8f351f9a07142d8cc0900922fe2186c37306d20a5c142828904ba08c401585b111a20c342f18f5b20961e3a2d8c37306d20a5c1428289046205ec0bc8f3904ba00ac2d885e104660a5481b87bc8bc330f421586628b6305ec0bc8f3900aa198c2f085b11a21198e2d88c3e8bc308cc14a87b7103a3f3467885b18c4a0bca186c02b0a8214dc297853d11a21b0414a87bd063a01b402a882e852f08c42f088d11042198c5fc82970b62323214bc5e10cc62fe4118882111a21b04791830d03f6324c460875d0f720f5c14b48c18056150429b852f0a7a19ec0368c5300aa40c47a8430d80562fe4360820d19460c34641805100da150429b852f0a7a1d743dc8af318a610dc417c2f31ea11b063128619193610dc65146638cc608c42f0882111a207143c787c70f722bcc7e6817b02ee1b0406c8c5a8d832344118804702f605dc06c836106e6095c0ba8c5101c6406233ac8a701c5198e1b0837304ae08c42f0882111a214bc29b85410a7a20bc0158c3517d6178c7ad878b0cde198c61b80530a21198e3188c350bc600ac7ad8793063a1e2c0d98013002a0d841b7844b188218640fd8f231876198c61e83f10d82204433a85d70bda312417582d116011b063048c3f206219ec6184663987630d40d98013002a0d841b780470bde30cc17485d7059e19d44608aef1022181c3318c4b0d822c12579c263052920866548c47005607143c9831d183a150429b852f0a7a05ec0bb867b01b231922f0c23106c20dcc12b854102f205d4297817b1e72011424485e119fa311c63e845f046605fc53845e18a5e15040bd81791e721224118836106e6095c022817b02f23ce401581cf187208cc2f08c09104232dc2d8c2610c16014c14a85b103c120860bd81791e7207d42258cf68bc308cc0ba845f0bc23f345798a7115f6208413087eb080a04046368bf103ea110c63b4c3982f605e479c8c3d08822faa468c8d122aa3112468c22f0466329a462c8c504c6097c66048c58a8214dc297853d18ae098463248a782f605dc06c423186c20dcc12b854102f214bc0bd81770462335c61c88d1192208d4462848907f200a40dd85cb114e32d479881c519961e2c308805d0cde078412e80d9017a3162462cc91046a05e40bd88c508be33241fc80290b86103a468c17902f606e479c8029118f33241fd8ccb08563002118d15902f205ec4638231046630d40dc802904660fec61f817b02f208c461a8f39187a10ac5f548c786c20dcc12b817902f623344688028918b05e40bd88c5118e00a28acc17902f631148ac80290372329c117836106e6095c466515b888634928acc3f919f60fec687842b1831455e3688708a2ab08c461a46a58aca0e7435251538bea17cc27051518dde18e42a1514f8ace01e4038854306c606428a6cf07007e442a8a5c1af127d45260a981570051451e2bb86e702e215343ed42e785ce17ea8a2c21b0511432e2a490ca82b30f1c2c781590345450e1e38147033d45062c78149034144fe2c78149034544f61dc86651d8944ee1e38155033d44e60528192a26f14e4299850c92bf257c0d5896ca26b39fc6ce842b1d1544ce2b3873b0d3644aa898c39b00fe3882897c63508ad44b615080e8a2570e8c38250d58ada) (ReplayFast.packedGroup 6 0x12bc39285a48b5b1da437f8cfb0c12003405f8d1f0b5a410c41280e10bfa081a2d6c609009a306403687590b5a065c3b48131016e01ac65f8c4501c601bc005826b1a6218747d784ed027a0bec6738203089634923b4c60900d216d237fc44118311afe12f82fb0cf620b40ee46098c1234942258c188d0f010c23c80ac8c131e542dacd0f086a3062099c17902f606ec0348028817f111c60c400b836a1da433781e103ba02fc2da81330015150600680d8891715641c786fa86df334c21b8cca860700e42458bef00c22ff402f8bf50a820c0c1008c0505f62fac6008609183208cc1b0837304ae0dbc1b4831516150c0e01c848b17de01842a0860918322fac0318c0d17fa017c5fa8bf9040a07143c5866f1f720c0c3678c248c13150401c848b17de018c606806117fa017c5fa8beb180214dc1b4836f0a7a18241178bf90402301418a82fb0a1619c627a8b8e8c13150401c848b17de017c5fa806117fa018c6068c01009a14dc29e8261183a184c319850b09ea2744063866c84c309847ee85108a8300e42458bef182a018c2198c0c891700e42458c0d00ce2fd4600806917fa097c1b480b706e60a0c2a045e59e6e11dc12b4541816e05dc071819712d1122e05b803901c61504032848b17f9150620a85370a7a05dc5fa850b032e13d44b9448b816e075c1b483730506300412f8493183a10545f58c0106e60d8429b853d0866105c60a861301ae3cec12b8c1904662bdc35b850883870ce40a786bf063103fe0d5890280ab1cbc38240398072179402a876318210156250805501fe00e42f286090a8205e4297817b0ce2070c5fc8f39090a122c7eb81b902f205ec48b88da838719c40e1448b891630320e1c5e5181a070c245c48b1839070e1b083730382094402a80ff0072179430485eb0c663f5c32c8f5d038619d61b0852f13060812338c0390bca1d8a0e1c3f906c214bc1b7853d03863dba304cc151a3610c468545e5807203fc3ca8c150bc3111c68d44e98d261c12178c6930d05098e0298df50a21070e34986830d961c1201cc2f101fe00e40e18c41118e349c1b9817906c20da40bd87bd0512317c13184e91e720944651822f01c625ea274c0ff007230541ecc44119ed0bc607f8039182a10d46854039918e0bc40e1837306d20a240bd817906c200e412881b9039a07d401488c501c62172178c36106e600e412888c706d2229c0fa828483f700b40198c3c8073231c02a82f100720dcc1b481fb07b20a220fdc8c7038613a433a88a706c20da40fd44e9914e070c07184d1932a26f4148898683f7265446281fb07c910160d48a8087b340c441742f18bd614bc29e84771d3a0bc42054039918e30741b9836900720a144538bef0393124c3ca8c0c8073070c46380550bd62fac0e4865d0cb218bc0bd81790ba2173c014803903f62fac0e181f517f208bc36885e08073302460e837306d20f6401c8bef0512098c268403988b240c4606860903f607d46028c210bca00e41f8836106de2fe417581b3045e0b448128b030f161e4c40887eb0d0e1012268cc2106c20dbc0fa81fb17f23014175822f05a22bba1eccc091842179460e837306c20da4297836f0a7a2ff41428261114e2fbc02c83d9008a08045f884e905da134460243d997fa2fe481286710a2107266048c1d06e60da40e481f5050a08040fa8bfd04c20f6437f88e687b330141b0836918560f9c1ec8b4291cf30140dc8c090a5e14f461088e7008a073c5f884e909a313441698b2e91cf05e40bd88e1005107265798bf911ce08bc378803903f630142f086ff15f63084168840303911786602836106d230ac1f385e095f71bfc61086770d963092579cbf9045e30741b9836917fa0a141308af891cf17a4473902493071b5c36a870491cf08bc01c878f0eca022c5f79031084e3032463c0550c66231c47385eb0cb2184c1b0853706d214bc335872f0e0a1b1c38f48e780aa231c36080ff182a33dc2158edf1a150b9e02282e6918f0d841b988c704a1236e0e6802891a314242798926918f05ec0bc8f391dbe20bc460cc0d084e3022417c441086a33c207fc05506e605e41b0817b01fe20bc4608f3904a21b02460cedf089630342148c08905f112c2228c1081ff112c07f46038a8214dc297853d1ea2180c68840ff81fe070c5f58c1d17f2180e30185dd201e414207fc17902f63ce407f8821887e302207fc17b02f23ce40dc81c3088610dc61e8cf107f600a407f87bd86e60da40bd817701b23cb417940ff808a31cc0168cfd06e605d41b4828918b601bc027826311be2a0446d81cf166203fc3a487b98eb601b23dbc0d901c51b062fa86c08ebb011c7cf46c188ee3ef22d8c6331edd117e6648ccf046317d411841c38386334c2258c008837171432d423188ee103a0e1c17b02f2070c118802907f2231a118c1c300aa06ec65a81b919220d841b982510ba217ac0bc817506d214bc1b782310cb6196423b841b0e0a1b54363869b0d3a331c18b8cdb025a0bf463782cf11c5106e66481b919220d84297836f0a7a1b4436b8cd909c2331c17584cb05a2239a118c1bb196a06e4648836106e609442e885eb06d214bc1b7865b0cb23d747e7869b19b21c1436b86cb198e0c5c1758cdb05a20bf447141c3838608c466441c380aa0dcc1b0804904a23004023852f0a7a)) (q (ReplayFast.packedGroup 6 0x3ada649c399023e028c0c54c9190723236423877884cb0bdc1324c89897e150a641c2df06f109961d882fd04ca4042640c4bf22a131fe15283ec98fb1ae433a445d8aaa117437d4c7b9ee61a32419c591079e20ca63bc591016a19d40d18eb70cc21aa409880b71da931d61ce872520b129d61c0837f14e931ce351811d05dd124e24984fc98df18fc11d4c6d9dca04ba632c1cf05dd318e2c09066820f017c0b34103820e000c0814c5f8a5214e42444c5d823a0ae46244c5b837e300262cc399079643b476b80930146149c29687e9188200a262bc5272165314e377821906f10c06180826e98a305147a14c4b879e02dc7f84c49827e4262623c4b51f49311641d86fa988305e415c8edc9833033460c4c3f83a604641774c3d823e44e261dc1c105d130e67c8800d1f1d30de75b807117d530d62c88eca9867043c08f8028957f0eac1d68abe9863114c5f54c25841207c40b54833906601847f847978b761e5a610c2190cd90db61b6835f06e62ff260ec36d06be0baa60cc0cb0051305608580289823068c774815e8d070aec3414931926224b42eb4c058d6e385a600c2b900512fe67578bf903212ff6778900506f12cde1d58b3697f300fc0574bf583223abc01f8f8e966f0ea459b4bf185760de25f7c06510652fae0d18eb700be034a5f4c04308252cbe00f815e960b19d407780b4960716441e7872295f719a42eb48218ace2082579c21920592bbe1e3837893bb1e9c89141238736048a4c1c11d09cd25ee2eb86bd03de0c5a35ec6b30d7a175a4b9c7a70475136629c84d892d300ec81941058076041235fc0530d7d245e0ba914e844b0e14112416f8bce05ba480c3972201239e25a911e91b7128c8654297805e0a5a463c39b212123161cc908e842701647db41b7836e084a3f5c5850fd51de61da87788a6f0e7429b405d80ba371a460c2a1212d22de2a890be914f0e7c75441238ace048a44fc55f213922761e08eea8fd305dc3f44369872a063a181c5f706d10b86170830284d317e413448998ada44aa443c0491f3121761e0913e905b162c2d248258322453405748219d5e06440388f1e902304840c947eb87761c4a3dec1e51f291de62be902e8ed316241e4871e8ec70e7c3bc4711813a43b2291c09f22490c0642387150e22148c18087d68dff0e6c0c746c185520faa347c3c51c6119d62c883cf0e3d17a6227854f0a4916d629385310b5b1a8c84f45378d3a1c0a288c39707824402247c39920c6423a22fc0471aba42ba224c56b0321106632a83ee87b31ad47e2436f879e3f0a1b4c041049e07521a8c351069e2012082c4cf05aa0412181c0f30cf909a6023900283f705e40bd85ac83931874335416f85aa071a099c00d1e6102b633586b720dd01a623b8656809b017c06c4033806601346088069060602fc0568c0d1f960f62056c033009a3044056826880d300cc0268c11088a3052026c0ad00660dcc1b4804d00d20a240998edf181904ce0198419009a00cc18190430f2a2302034c04d015a00cc05f80690266186479d8bef03923072099c033060602fc60a8449104101a60268033017e01a46068419006602fc02680ad17de01a460684931ff23072034c30308f61124604843f182a0fec0bc817b0bd616d40b780290cae06e433a404d80660c0c05f847b015a30041b9817506d205ec00e800d009a02cc111824f17f20b8c6048427087e01a46068c150f1604cc3378bfd050614441b78c1c815b00cc18180bf03f6003422f80dd0159117e01981fb00c630342168c1083f700cc18181771ef200cc18185370a5e037460885a30b3207ec1ecc439181107ee0bc817502f605dc1fc80431e7200a40dd868e81cf05840b44069807a17a47ad4033817e0f64019882f04621d8a019c45f07b201a405f837306d20fec09980330072018c141836f03f6039c462899483f70fec1ec8133017e08c40fd8441196d07ee034845f07f60f6409980330072018c05f836906e60a0c1b7823103f61104360403380d240c405f83fb07b204cc034837306d20a0c1b783d9017e0b8c37f80bf006607ec67a8c5b091e33f237fc0bf05c60fec1ec813308be110465b86c184c633f2347c887113a22dc10281a9068e24021b7c6171e7507ee018803302ea05ec11881fb192e11ec1b74687803a1a3a22fc3d9017e111c220845e8c1305d40bb8603835e06b44ee45e1835627921ecc3d9001a00e4021882e8b6b003401c804102f214dc29e8177084608141a686cf066e056c28643d9801a1e54034c44b00d202fc17183d88b5b06e40208028889317d481f436f849e02ca034c06906de10d468580bf0892341c221829519e10dbe03480bf1ee20dbc21a8d0b187e11242218d0719e21b043014069807201a410385ad017e0a5422583d88b5b112c2f0429588ee3cda134c48d17dd03fe07f81a9035a227a07fc0ff113102b623d80ac830717ac32d41819eb224fa0b7c17902f6173c2e8802881df186c33640bf8c1202fc63180630b6902fe30480bf1912019c2da40bf8dfe33ec304800d017e347c0778c19006200b46538c450bfa2092077c769197e06d437f8cfb0c12013405f8d1f17d205bc1b081750a6e14bc0bb85ad0d0e3114037819710b2255c0c0817f030631ec764870912f2306414a875b0eb21d2400580ef04d209943ef88450df6) (ReplayFast.packedGroup 6 0x2ef289cca4b141602144f5512b8ac613827b9c4111d420b44732468b9ee61a2a88fc73b1131440e2ad8eb4a203003c0068f6e8843454c32b86ef0841421615b832b2109427e34e909ea1cb0c841ef4f918e7a3e42865c6171f5d431e1dd8198861b00c41864c73870231ca328c3a10ca13fe61d98ff88f7b0cd43de41db8682076a624c10d1891318e1dc8c6282df156c416403b807605ba743c373006618fc1b08256898f153c26340578b0a3a1a005c0570015423e1c290c69f0f0ed47c347f987761fe2770c05f1dc140b61da8b3296770ebc1d583a916753f460a78fd081ff164c07f4c738716423a0e9c1d3205931161c18c44915f0d146394893802e003405942b982160ae207fc0ff115e06bc44950c387a20de2312c6250bad2b86572851315c12fa6021840e890312045f4421f843e18f285fc7e507bd42ce29c852b09c9427e1ce8708a13b0d941ad82ea815f007c00880aea12f15b4384509180ee0de2847c38f1629137e26f848495df05dc577506798663aba15cc4bd0571419679b840b0e9617e417748258ada3c1c0388824a0a3414420650638bde3f3a7c1c3b51f060c2a82cca3d0a2628fa52aca550a26296a550c98913320a444e049418a9a15242a38aa0927f25040d5893ea0a30e6c08f80430315412e1cd8c5b05da0bac0dc8c329c2706e4709504586823b32301c1b90c0540de20780130bad333e3228211199d407e04d802885730ae480f50338a9615244e34c1596060f3c21281a293e700fc60a4603837608122f0c6030bc2180c4f9502f8bea102a5f4c5f517d140b608c804aa04b452c4a5495f863e05aa4abc95f035e06b44ab50198a96152456e4c01873605d47788c0106f1112604f8448a023152c2a48547177d403e29480faa01725040d6894aa00b2bc41c68b44965f005c59750038ace229a0f4c3390c5607a27fdc019001a04b27fcc57f026a0662688c6951a2136e62b28db89fe30d6c38f46c187860e4c3604fdd9132430c86a45f38be6196a7b7cf1d02d9058e0b18f6e860f1f341834fd79df21bea7e6c2b11ee13f2e0a581ed06353f162f585f30db507a60f4820a91cf159c4734f978ace064265ac33703ca3e5c347448380ca3c8a0adc88703aa17dc24140cf819e056a654c2110fb11a061e781750dd60e8c7788cb48623028c089818a861f0f3c63e828b02bd08fe188868082c719d41ca8ca9079e16440d1830f192e3fcc05a81750dd61a041bc8221047e062c145816299b7003c66d4fc398a603ba381c00f001a0342067c01f0032033a328c6510d321c0a3d6c1d5008a05b2340c0f70a3d073e1a081cf0409147e34082c0846f0ac41c3817104220ec413987d90f561eb428f87750f4a1f340c28237059e0c227dec319026206627ddc34d02d531fe1a38c7e9f6f17cc3534f9f83161a2407e8efe9eff15ac0898f7e8f7b05043de4ec79d8e1de27cec383064222dc76dcedb1ec13e6635190849f2b04d43ef48118ace0e7c0518810827b0ed409e43558b1e3ec2115c38504560b4416283549f230e5c77242d986fa0b627c2c04504a13dfe052818c9ef70e0c37d44bb8d6212ec2844f799ae210cc6b64f658c423d92618c53318613dc610883850e893dbe1ca8ffa8f07442c8a6812a85971e943a282cb04711d363bf87830e8a1ebc157874d04d93d7677d8e1e9eb30d241f44d0397c6340c594441987421062274c3a109d13d462b184af090d336625b837886af0d5c1578cd904d93d0e00f801901a53ce635b8fb09e5b0afc18b4cf18b961744335470f8cc21c3a09ec57d19e104e609e80070271349e3548d269deb07341064ee58aca411276bced717c9029e0e680a704a93b5e3328b5885ef0bdc1374ed587823bd2764c2a51d7b0f041c98f7e9d530af418c4e318d561e8270bc337062d193e2b4864e80c30d7c0304e0b8d361b72382c0b504f23fca327c64f0d321c021f7c56907de1c14324864f2015371e30b85d69b731a6c3804d338e5e31f2625cc4b04e534c60eb80b705051ef615e87bc896f12e425b82c084f70de4110c27b04411f7e1da86ab1f0a1de21aac7df108a1bda13ac2bf0d2a3dea138c27506aa09c2693c6850db9349608091029a3f156408090cc9a3712d47d34d138c2a1b0a1f3c3bf05360f9a688c69f0bad343e29984849a170ffc1fc84e08d230e7482c468b8d2216bc3454afb8cce2bea030c289050a01847bc4d07802e0034057446588ca1fc44064d038c8a2f1a680c21b012a3eb22f6c5f10bda0bba67fc065050d33f67ce86f699f738d470582351b711e063c0830499ef3e7411e4cf58bee1962678c6ab0e2d3306660871499db0adc350869712f5339e3778fba82ab05540a8802897e31bb45f84055873a1a7402a4cdf879e30da66dc00d01a5088603b8220996b15b40ba90d5196a18cc05a4c3d8ad60e6c61e4cd983ae0c5266bc3c921c9334e1e38316999f0e3411d8f9d0df92bbe15b8aee86b31e141ac4c658b023af23a6c1d7062d0c061dc87a90601076e08c8c6483b3076c0ec874c82b7017c0ad4ccb8e6e31f2664c6191e45331e1e08eb699831d4c4284cbf842a0a641294cb78b024192403c14b100d32d63748675016a164430d8c6c99530f041f44ca78a66024c03e468389761ac434b8682994705242874c9b816a1b3458144298852363a64bc1a300be)))) (q (q (q (ReplayFast.packedGroup 6 0x112c69641dd8116112c0e3c44119f104ee09c81ff027632ec5ff8437197104ee09c81ff06e20dac18a813b05f62fdc6438437190904ee29a853b0a1607fc09d81b79a1a112c607413b83fe19c45fb8437190d04e6105862b0372082c099c5f10dde1bb404585d707f604160828c0b086a33ca082c4270882303a081c5e1109102b606a807c81171bbc37681b907f217f42eb406f9a1a33e42158c1680bb1cac860405b93ae19144e2403d872a062a004c39d0abe4312003c58b0782068a002c3991dba314c33640038d960014037800300161b1c004800703f211046b4403580de0a5c6cd40078d961b1c0058005000601bc0048441011636bc6b98d61007a001a004ce891c56363473e81f5206238546ed80310cf61e3481540038d961b1c005800500123a2400181ff00de363470a8e7d0062109401a88148007390402d8ddb00b2097c0378d8d1cfa10946ff82fb0d7e0774001879b0ee204ec276906e80b740c40378e7c806b0bec6ff40098d9611042138009084a366a004c6cb0016109c2208035001207fc6ab8d9b1ae640c417d805b1a9e097c0ee879b0faa0c941eb8d72806b1b2c36384411b5d0026365800b0996110400482d1015a355a004c6cb1ac100163658005001200d402e8da0811707d46b4405d888e3f946b440359c5e3f946d04009800a1b2c6d080050d96002469084471855002636586c7000a00240818035084a022c005862d0c2a041422384110372412479b84c1015a0b4c6f78faf07f20172082c0090d961b1c0028103006a109404583f9001618b430a8d610372412479b84c1015a0b4c6a98faf00bb1ac4281805d0bad02b617d83230fa202b4337847e82073a842238dae806b002c3658005084a022c17d862d05a2179c01a8fcf09820c8c056c7d30fa2209c33785b28117380c2238d5680bb11446ae403580562052004c0050d96348c2238c2e800b0fe431686150d96410c0029031006a00241b583630dda0dd43778c6b015a175c81b8d3d037206ec23b8259196633141468d3b046a09ac45f4009806a0014818842500161b1c36580091a7e322c6348fe5198630ac17d802d0d7e205466e81ff196100260028009000a18540994035800a410c36580351fca36da01ad0430d96002c00284251b6631343638dcb189e0bec004802b009220546da4009801218b436386151f9e103c23a846d1aba457a004c50320dd001e168902b0f221f5404540058d961b1c316800b000a410c003803500a601740168df5000e1b2c821805d0d8e18b40058005006a014c081800905ea1ae47dc81e303ba182c12e80d71d31040e016803500a6375c8248dbd006f178c8154009800e1b2c821805d005a1b1c316800b000a00d4004847708da11640298dd70c2a1024081806d0eb61d7c79a87d5205636f40ff803701160b0c0ea8e87086a014c68c82631aba1c6477e86c301ae141412e8e0105f60772081c4c10d961b1c6eb800b020600b402984351d2a01b42ef82d3005a1d6c79a882720561a346de85b7020a07fc01b4103886a37aa045c3d7064d017621a8dbe806f10d472340099bae103c79b802b1b7a40ac3c9831d001100d621a8e2c801300ac029806c800f1b2c3638dd70c5a002c00290430d9e35146b48d9b000e07fc6de82d10bce00dc07681c705ea0bec3c5878f0f22355c33787650eda017401a8f41081e130402380091aa500d601b845908ee36b411a808b08da09746158c2f1a9e00d46a980471f9e3574282819d1a6d00d6267800982fe040a003cd690c2235141028d73052a412479b8dad0982116423a846d046600246ab80071aa613fc75a803505a612e407682f50272353c02f876a8273084c04587650f310416119881d0c8d03b67aa8fb8800f30ac61780071ab9002627a880f05f61e6c3b887d5100204e419281ad0a35001e6b980f10a0a0fb41eb800700be06740b082f5083a3ee2003c0e3082e26e2002d04303ea07e46de8dd7000e011c7e7840f0462130422c8009006240ac3c787930eca0c7421a80311c8e36fc117800480130b442f38d731a8a36b40e2822f0f1e1e443e388290d1a16dc32340079afa001c6a98d45006a00ec40a87910012405a003c031000e40aa004c3a90f2220a43b6878b0bce075c3548007185230b46b98d531a8a0f542678105045e1a3400480ed056616dc6ab830b03e21f2c12e81b70e89001e3c9831d0f221db41868deb020a001c4b44dd79b5e10d474d42639c8e38b41318e989b43368421a84471d1936866d0842d1b3536f66b084351c31013e0278e8d087239f26bec2cf05a237ca14bc4411cf901be21384351b19013e20a842d1d05002e72c86cf0d8e1b2c737862d0016011c0248de91c1e35f401d84350f26397c18e8425052e37f2005cd7d088e10d47328e5f207e08c481884251fca36f47348dd71bfa389c016804f00de01b43ad87591e6a002c0e2825f1c1e07fc71d515f9d6a3eba811c3b11951396636786cb22be3962741ce83084e3a326f2c6f30d1516ce34685b320451a2e01e84cb05a21a2c81542d585aa37928b3ce55088235da8b2cfc10cd9458e0d48acea2c31574869515f888235f28aec72b16e9456e0d48ae8a2b335ac2138d6ca2ab35d42138d769acb35942138d62a2a736241688d74a2a335642138d5aa29f0a8c1f64f97872a3e5a8a5cb1f0c8a) (ReplayFast.packedGroup 6 0x1bbc37685ef0c531a1c7984625889630ba30ac02d0411184607a8ee906b63aba305c0150122407a300c015012e3c9a2fec0150bee16c20fdc01503f600e22f8c2150ba5179606491428bc3211c63145df842a0a7414445d387963ac22e7c58f07a917262c4871a8b830e3c0c245b785523b522d9c73d210516be04e82508b571c9c406453f853e13da28dc3952011141677c880c8a07075410643d581920f5214dcfd721e5077614d81dc89ef0e541f244dd81923fca117c22f016912e61e184b8899710dc6c044b98e6e437223fc417092911d603f88da88db0f3c14544438d3a1cf444c442b8d46260a20ec449211a107214acff3052a02d213dc2c104f510a6846865a883f18fc244441d8cb643520c9c3a303250ffe1e7913e87fb15ac88343fb869605b21fcc3cf17d50c9e1c190ac864b0e243a388b6863b0f04873430d907222da185c345220901762bb805c852b0324336422f8d962c0a0efc3c11fc50076117801d1be107761df8f6a820b0f6c08241b78b1604ee2b085a4820b0f7471940ff879644fa02cc5271d5d00763318292802b0fe41fd801d01da005421a844101fe459c02c803500061b4473d8e79061619dc220843507f60fe428b8519104638a40fa8e110062179c81582d118f503fe1a6888c81db10d422584411ce5008e21384331b0500761fd83f900460074213843f1b221b4401a8059802a166c1854023802a173c2e485c10ba6008c28b89308047249c2e083fb003a109c21f8d911b2e173c1fc83ff00460c3427085270aca142432b8003036e364a011c13b003b00541fc8295003a008c6b582ab095d008e1fc83fb1afe10cc6c180230da21b1c01a8d8b09e6249c1fc8d8b0b9e17241fd83ff0a12163433581dd1b0d008e2e085c9002a173c2e980230a3224c2011c28f07f20fec6bf84331b0600741a483ff07da1b2c6c5891f09c2149c468401d87f20fec6bf84331b06005400e83f9004635ac1fd8059006a35fc2198d830dae0f5c18e405987f20164011c3f907f635fc2198d8303fe45440fc8d63040635d400a801d07b600d400186d11b16454c17e80ec803b0fe41ff890310fe145c28c859b11fe23ec0018fa711ce03fa00ac01d07f2005421a842707f6041414a8c09064e00d401180599ad60f744844023803a0054213843507f210cc6c183fb020a0a546048327006a080c6ba83db1211007600a8427086a0fe42198d8307f6041414a8c09064e3cf41a483ed03f20a7c6b185cf0b9200741fc802301a619b46a38d8704d62382013c43f1b21005614a83f907f6041420f8c0d064e00d421480150b56242200ac3fb052a30341fc8d7f087e3644214832703f207fc6b29151083a0fec1018d7707f235fc2c985cf0b82009c00a80591b26077c6a483250cb2196c378800908b211ec3458d431e0e365c3b3869b025a3542192c2a510c5077e1fd8c0d003a008c0ef829901a5077e2e785c1003a0ff41ff80230cb2157c2a1858b01a101661fc83fb1afe00740118de51b2e1b1c6cc860f05fa0c943e8866f03be3dd412e805901a63522214c3fb07f235fc21f8d9107b60f748aa82031ad9107e14a83f907f60414417844b08820c9c73e8e73083e0f6c1ee9167040638f220fc86f083b3cf4484441b8d8a14221eac3cb1d6d0c9e1fe83ff0b3e16842a14295852a0fec1fc8326873b110c2144327864e35fc2168d80864f10e4191c4271b1d0a562208294863b0fec1fc9154861b158c685430b8b9e17242e085d312610a5e3bd85e8852b0fec1fc844704c310d47384245835627aa109caa515b606a45cf42018b76106a0fec5a30e850776386893c836f1bcc49b413b8996247a09cc247182d04ce2198c0e80933db460984371a1100b60168f25009200b40fa81b681171bbc37683fb0c4901be5d686651681012601681f5086a10cc60b402d80de00b40fe804906860dd41b1843f088a302c60985fd207e1794443406f8896012601683430402305c0fe81c7110e32ec123808b0c3a34a4111805304c23352016c139027607741098133041632ec0378d2d038e01240168263048a31e2016cd2d1f7e1e7418e802c84c70b9c36f4245902e20d469582c30bf501be29a8245037214b4377853f06ee01bc67c83f91eca091e21a8d0c80df100403742458bfa01be212806e826718ac0dc8132842707740dc8c170be218ac045810503c71bbc37683fb1b8d07760ee844b03c50776219808b0c0217f41fc8627041604ec377853f06ee14d41b5852d0dd60dc40dc844b17fe303c7b2861d062e309c60f82fd03ba2e6460d85d9103219bc33281de8277301c09d8ce1048a338c04586170425091609d8ce1011609143158ce4848b10dc603413b980e04ec2158ce282771bbc37681b907f604ec67285f11b8d04ee2218c06827304ec603813903fe084e2258ce4827704e40ff813b0426091c65d8c870c1e3efc3ce831d04c601bc41a82c3052a09142fd81d51a5616ec26e8822852b00340228c79083e327a131c1ff19763efc3ce831d048a221c1618834848b07fc65d802d80a609140168c42848f04e409d844b042500b6016806c83bb1bbc37481dc83931bbc37581c8842707fc60b8bff17ee1d8433788190f36202417e86050c5216bc27b41dd848e33d209dc13903fe04ec0ee8c17184e188404581e3887e302a0eec1dd0c42)) (q (ReplayFast.packedGroup 6 0x2f46ea47d58fa606a445047cb8e76157c7ed882d21a60d343e547d38abe1cec41688b88fa322e418f87d30ee11f2e2e58013003600942ea81610d8605a4705812c8ee31cec00980250b5224043e584a70ee21f423e9c31f0e76004c012835b1dca1f46096816c8f9721840d4885689d7053c27547c78a9e1e76227903c8f371cec84447998a12142c354813121491e4e2c68f38824f004c01281bf03720bac17486a3024d1e460e6820480b7016c4c3478f8b264154525478d804635fa215c42b1e6e22ba3b8c55b0d361cec38086711d3a409a3b0c017001a1d823afc2b706560bb23acc6e50aa21f6a3a3c7191526458c5be4719935e1d1c38c8b950ee21d7c5be8a3521da3c1c8928b61172e2e2445b8839108e06b4567878d1672318c5cc83cf227e1d623c6c75f16fa1c645ca81ad159e1dc451a91251712173c3ac47478ee21c645ca875f16fa1cb43a347718e322e543af8b7d11ea1dc45678a35135e025c04e808d013e176c5858b850f162ce414884a31f6a2e643b88acf135e023451a88f5012e176c3c58b390f1a037406d80d70cca39323c6c719172a45040cf8b8f06b6063c2898b888f170f2c064819e87f316441fc47718e322e543af81ad16f91c6638c89ae8edb0a447b04719946a1c643b68b890ac21c943af8b7d0b521694126849f094e15c42c5858717322e145678b8f0dce1ca42a7844f02e612cc5cb88051e0e43543f7807f20d11db6392875f16fa063c1d1824d172e1ca45cc4719a12a2c2c2b087191712063c89281170a460e8c03f8b85172e15544068645089e21043f7846708d2127c200901c8e331c645cc876b8e6a093238cc5610e322e5c28a8b8f0ed3161c3b2c73b0b491d862c585db018a068238cd11316c242545858561116e21043f787610e32162c56747618ac24254585911316c222dc42087ef0eca2e3c259883f0ffa20e434485510dce05cc2c1876110062e1422684a707fa027c07e84850802134a3b2c5870e311d862c181730dce12cc85d475f946a26bc1ca834b21de2ce43af873d172e1d945cc836917121d843b490ed0ec62d823b4ca35135e0e541a590ef16721d7c39e8b970eca2e6486c8b850ec202745858767807620323b2c7370ebd1d8e01d88b68ec31c943afcf3d135d1d760608014800f0e542b08e21000e3aba3adceb7192e0f623acc513171d14fe1a4853e800f001c35f889c8e8f3c1c5cb45fd842a0a0c77785fd04a11c6e1a2816889cb13943ae84e08bc317843f147198aa2168c24f84a7170a113c32285f388061182274c56d21aa226427485f2825f16242af871f025e1c82126c56121e10906120824d06f11c3681586770f1620ac35647098b12035a35fc071007e005235eceb70d1b0d6c0c8464b872243ba274c3a109d21944787864b011504be30d8f0f0c6604ba345c6b90ed11a1e0318f328cf7161c7a9467193d23d5a337c1410296182a335c0430902104c2fcc5f90e11198e31a807508ad005600a8ddc8cb700548804631802a419a314c0152095189e00a8c5a8c4b00547b74615802a3002302c01513e5178e00a8c328bbb00546884155802a05522edc01518a10fbe00a83ee8bb3005467645d7802a2bea2d8c015183110be00a8bfc86db00541b643e3802a31621ecc01510410dc600a83d8848f00542d84231802a1d8a0fec01512f507de00a86bc83c700548a441e1802a3c720e4c0151e3d061e00a8186838f005485a41c5802a3c6209cc0151dc104ce00a8f76825f0054097408b802a175a014c015005101b679885c508ad014e2c686b70e35014614f87428077178441c4031806204cc018862700761852024c4771d3900de5b98b010c8a2da2018c0370c4a014401d803103f201243688c2280932ffc0168bfb180e1bbc376836306d60dc434282d105d601243658c268093005435482fd062e238c0244031806e0144312803b03f200c40168c8f192a0dd41b58371088210d464c8c9d206207242f786cb03c631541468cab062e32bc13582fd11a900c601b80510c4a00ec0fc806d0da200c421a8d1519c632e481580530bc501b601b862d0dda185c377862880a300dc376803b0dde005430180498c563f6201bc02d0076082460b80490272071c0dd808b19ca321c028802d194a00c42fc80371a5501260dd8c1702721094045844119f217e436f403b8c4a196c024803b182e00b46528031038a33541f186d30d9a34ac69685e7086a34340e48d290c0e07dc65d805300da1d6c3ac8f350cde3d6c0f0822304ba09ac15680df18c107163388f25048d00ee01d81330cb619c2099cf25089604ca034c1ef0cd500ee01d844b180500ee3128049085e07f436986cd0bb6112c30286ef0dd2308c6138677086610fc6078c0b0392307c01d8f351036176460d85f500d100ee30281b300762fcc02382311836071431885d917da206c070886d1025176e22581f717fd10be016844b17f507f6369842e8093189432d804903fa198a217c02d0bba176c65640498c4a196c02481fd1e4a10ba0fec5350a5a1ba437583e303f910be66a8cd1085e3332024c65b0cf6012468e8c170862343233dc65b005a0a3c103cf25040d19c61478663805a081a32dc6d70c49191e5a9866517bd18963128d19086a30ba312c6251a0a110461746258c8e185c31246478c8e18963128d2e8c8f) (ReplayFast.packedGroup 6 0x9222e8c0130d7d172e00987608b87004c33744e9802613a2097c013025d16c6009875a800f004c003453f8026180223dc0130c15005600980148853004c32d43ef802618c21f1c0130c490f66009860486e3004c2f14357802617720aac01302a90d0e00985da864f004c1f7431b802614fa18ac0130bad0bae00985b0852b004c1f1427380260d5a11ac01307b108c6009837083fb004c0fe41f7802607da0f1c01303c5078600981e08393004c0e441c78026071a0e2c013038906fe00982308273004c09c408b8026022a014c013005106f62ae85a30a66148c04f90b102b906ee0c5818d06b606e629381a2824f1adc581402587723b12009c013100100862b08fa880370e6c224401390d60aac009890510d6006c3e581bd221e222430188a080370c9c009c905037621ac14785d10b960a9c15088cd0cda237410883ab05d6004c40b8025127206fc332884f0f5e09cc05b801b024e0694224401b920a06e43e58743013e388c11a8dc8802721ac15085d10b9619b42e182a70cb206ec01288dd120a24cc1c180130036008449c81bf0cca212c753883b0e8620ac37b812706861a14314402585d63ed42e885cb10d60a843368b030036009441486b7052a057a175c5c30ba224142e585d5117206b4444831512610a5643585d10b960a5426e866d16061b2c45041bd85d606f218ac3270852444c09341bb837621ac1558673064e11ea0ddc31b10d60aac39281bb049a0c52339c5d10b96170c2ea8673126106ee2e885cb0b8617540dd8930837b06f40dc809d111d22861a68e12912f3fcc3a14895871a20343229074837706ec482488f873e0962446c04509cd22062b381c91d6921fe39d8ff690ef02bc3c1405980b2068a0cdcf250415033e02f80cf01a6066c84845258aaa113c29244658c8a1192238c1750b1a12d423888e680071b7400186e290eb0e8c84b468d8342067c293868c90e70044006815e90df0a9c851486382f2071c74345d981fa061229fc32d0bb10906016824088770efc29f431d87220c72011c43500450e7621d839c89b314c426c48298d7220a2275c33909d50f9e1c983e690c31614863436d86ce0db2345c7191525198e39a868a88e711cc33148578c9a2bca165c3b118ed09961c282ca845708d411541d984d609920dac1b503b1215664b8c1086af1ba4636435386a60d5a180c6e7060107f61e281fc838b0a840e245d9878a1762424c57d1f0d1fe60b987f88c630e6c3184835871e349229ec3b918c9136629e84d89047164460a4821824641421bac3451f310db61ba836c8ebb1cbc772428b87861cdc145424984921d747f9412f8e6204ba40ac3a10caa41fa407c3cd06f116be1cf85ae86870d0c21447cb925a06bc450441d85623e5218dc725101e1f2c48283970636107445c81ab1141203e2e885cb0b86175440783271261203e1e987250ce621ac14a81ad11710a562e885cb0529107643585d10b8610723e8c32105620b623e5c327101d19ce41189048c070e8c2b685d10306455c86a4327801210a218dc1770dd2205218ac12712090bae2e885c3211a02a432b42e98e4e1de20ddc72d1265049e44488a1035222e421483451e12228409381a91171049e09385cb0e6a02d42e8916510d5049e49c88a1024e0c7c49981a9117221ac394842907023f040dd884b037f318c46e41bb8ab206fc0dc877510761be424586850c7e0bbc17580fd0732061403f87d102bb129c30141279266228409381a902ba41dc45c415d914210a40938345035224e41d787290376057443541bb8ab20e040de81bf03720e6417582e90d0a03f437c832710860a3c3a9906104a1057639483af07020f4c0ae83df10423f0445c415d8fc6211c47a87791245049e21488a10b9606ec00d80250baa06fc18d86c3065a049c1ad831502ba10a409383990ba2172c009802110ea223c42a882f1f8219cc44080b310ee19940428dba863710a41a18025003610a418d815f1142049c1ad81a910e6162c0d1431b83760cb43e5831a905f162c85b482b88521d0a400c801111120a60dd81bf0792385a413c5770e29208e3958938832715b40c9482191ba23341488904903b199405e8eb2903708447b148199096318a40bc8cd12661914489481587820e5c778480f8ba2172c2e185d51261202620784e28f9706ec00d8025037e0574669815e885310a4444447b920a11ec49946038aba3f7a214c86b069a10a430182ab120910a621487cb12651f4e1a6816c8f971f2c43587d3117241dc7e0880f0e6a23ac47a88dd127220241908383102717847b0480fa0ee162c09d816f11d6228447a891b05620c8468f47d38ba2172c392847b052a22e23e5c7cb10d606a43e9831f032a10a42e1801b0baa008447589391142180c1508cf102da237406c81170cca02f4353891b0d12377a3e9c7350d16093444a8321112d1f2e3e581a9075a21ac404838307be1f9441d88eb11420c9484a87d3123520261478801869a180a3e5c1a90f951f562ad90d28fa7148c3e8c8cd101a244a3e5c72508f6093445047718e6a11b223dc729127110a639d855f0ee20e8c86a85a9032211ec435873b21aa17442e184288f3b05cc2c1879c8ee322242af873b105a1f4486987d30f960ce487f87d510020f143b84801921617442e5801b0042235c33980d90cca))) (q (q (ReplayFast.packedGroup 6 0x1fb4231807f119d0a5614a85950b3616643fd854b12f618fc450845902e6216c1a884cf02e6216c827859b1186010c04982ef120a22ca177c54b0b360d3c37c8685116e23b408a82ee86a3232446988a90a260ffc46542958b2a166c2cc87fb0a96228437283f107ee0fd4472807f08c61fb43f7880306a21be43428f0b02e60a54267c921117a144c45b8929125a23ba14ac3f102e623dc08a8ed918e2149c26788c91166024c38883cf052a2faa47bc983123923962cd85990ff6233e8768983224a2472124c3cf04911fee2a588a107e20fd442087ef08c601fc89290ed123a152c47687fb01fa062c1cf88ce9187449482790ed02e6152c46188e5115222ac1cf90e10ff5239628983cf227e2492461d125119222cc1cf82591f6a062c10b811306850bbe1a282ee8ff70fc41fb8689116e3da4269458d92362bec1ff858d0af20a2c456458d87fe16342a586e507e20fdc1fa828b11f223dc456856b015240340b988c311ca200c35b838d0d121fec41c84d30df203f43928ff11d5d2bee48d8919121a15ac7bf8f0d1fde0254084834b13d34464014491b905612e44948513124121a628b886881a7034c4f4485b9e42063c892885b123622a2432c90f11622194549c18f224a246e1ae835b012e023448d49e98a2e24922fac3fd013e15ac2fa48b58a961b941fb83f51072200c0b988b513d2027c43449e98ad63f8444288690beb3dfc08485f492f70fc41fb83f508c21fbc42083510df5217e434851310cd216645a8513116520ae47e851311f1034e44587270aee152c37283f707ea034c1b4818f1e424494623835b06f601fc342913f0df220e440181731056027c42c40d391161c9c2bb891d12f6052489f914103760d6c1d383cb125a27a403180d300e20644294885f1f4d27a639385770a1e217e3548713109620ec45b885e92f725ec18587270aee152c37283f707ea217c45b89e9107125ee39385770a9625ec5498af3822a0ae48768167029a14fa549c7270aee152c37283f707ea27cc4018839116e23940d688aa93e70fc41fb8173115622dc344883f0ffa134c4dcc0fd0fa525ee37283f707ea25ec4dc89e9900605cc45d49b99072260e45b88ec92f70cf48824969835a219c45981bb83764504089810912150dae2c784b50ace05d40d08eb70d7a078c1b58ca0927b084401248a18c8a228249cc39f211506ee0a4913f228206ec1b2835b018a3abc807853e9267163c48581a112661af249bc58f03be0f04783910b0ba2068a499c08d03c524c61f983f50aea1252496c149022a1c6a493c80d05223b6a491c4bd02a6043c7f5491f8282052c29f491b9892242c1a1819e91e7442c0848f0700fe45341f888e31226246c355880b11e5246e1f8880b12311a36485868c90570fc41fa88ad115222c4396882a8a8f151c2a4890e922b452c37d45f583220d6c485819f0d7a05142fa8342921703144854913a28623fc485c0c10051041e08b818f1efe44941ae809518920d0c014835b020e067a484c3cb05d6067a482c3431f69240e47f83c70ace067c75b81510a6614fc318866a91ff031489d48fb81b641e246ac4131fe519ae0e487b48beb14cc3184413818a2352134c3a30ada19ac0c9804704d2104c2fa887483730f040dc8fee91eb0c740b148eb904624ba471cfb51e0e442c2e88ff291c31cec41648dd8e8204ea450c3f107ea1554853880c904722844838eb910d91cc67f988371045169e2d387312211235606081c907f922960f080290812138a450c86d114a222c45088d5122a06f67bf81bc91432294450855d1229228646a8f7d1141235e622884a91ab22942538914919b00c42a148a5914a1dac4528735119923467d78f330b76003420748cd919a156c87888a4919b228c48e88cd0a2a2492466c8a50ee22352452c93b11a21cec2d488d70b1622942ad886d0b4a1c9446648d7893e1b9c46888a507ee0fd445d81730b0a235c77291331b720e84451863f119e155c042903c91af1cec468c88b11a2229449d88a1224a3c8403f893507e21ca446b88a90942119246bc5550dce0fc41fb83f502e6161440287ef0942118a46ac1a9117523462c588a50ab6116432f85a50e4a12ac466c49f07e60fd47e088df1276318c332858120d9218e37383f707ea218a457c55f0ec92296452891d115e21b245fc4ab1f9122e67d3850b0d760bca457c93b11160ebc37385151f82153c1f983f511be24948a080b70b0212843328497196e1fd4392866f036e05c445148a59276247437383f707ea153c4508561117605cc2c288030fda21b484a854f07e20fd44678515094224942308fdb0c8a1cec49a48a1917606a4451489b9f6a21545978f48911f1984444c735016922060a48fa70d9a05aa435c1710fb5218e6318581208d20ae406864510821fbc23448299222443c44d4825a076118a40bc3bf21f513f61fb83f30d5613f2400c5610b451f2e369816c8ec303f40b6475b914a246429188708def0f2409746bf893e16a2339c44f0ff119be1fa83f70fb5196e1e2911c8c6314fc7fa807c8c53042429f462585321a3a308c1472286059406080c503c1182e0ba86110a8518161d188248c0718fc39290d48c030e7c0c845e3856243322eed08d221e080486a45db81920a1a2ebc7350b91004e00988808bab004c43142498026) (ReplayFast.packedGroup 6 0x1e422b471f8e3e1c848758fc289d73f4479284ea9193128c4e144878a52408222fc4af090a117c24346cd8d8a1b3417648c3805a320a265d135073b0e742658e70917b0ebc1dc902c917728e41908a2e916701b42a14633896a0d5c31984072255222e5da8865916e2e8a42fc52b00f92046190868a84970534125474f8126222a398c367192e04ca067c1ab12c500f601e81ab019e258a2d6c44d00fe01f21f4c4b50ac616b2067c951019e21941f44461889e446c230403d807a25da125c1430051033e4a880cf07d20a2c12587f28d632bac3938ae8819f25441f4885f019e1ac238dc3b7017a0fda358c3e906d2272c4ca83e90516092c4eb89a10c031d8c4ec452d82660de2125c73d04950fa601e89bd02c706b44bb40cf822a0ae487680930052053438d403d82ee163c0ac874f073e02a401e83cb042a3adc0d180cb0e62078c0518c9303161804022852d04b20de47498daa807b1d3c1cf80cf126e0f04358872507d200f40b187f393b21c9c4eb46b18d620a2c4ec46b183be02dc0548995138a13f61dc83f685bf299416ec72714c500f62c783c10346054c64b8177192604cc61b881f007a14b416e40cf9162033c39289bd0e5611b44aa40cf91621d3c054839f02b2163c0bb894b128a25344a48549102202dc27e89550dd60f3c4718fb5192e254c3588947019e30dc2ba84a3089e062c16f8f890c7e3dec41c87f30932198409346b1879e16c44a788e30d62254a408c15912920e7c2c78eb7034220441b3815302ae253c4598029229a028c64989530316251c45ac68901fa0ac41908efe89fb0eac05484fd129922ce049807d0a561802408c81106d522c60a48fba915b1994835474f9d9222b22dcc74f0b7122b64de88ab835e258a454c1af13791c3e354870f050d0c0e2fd830310e9228e0f283351e59228688485a891230e84772488b814600a2328c72f0ca202d433a88858d5e0c52441c3c521bd1b0e31186c290fb0f2c10a839f0622016448482eb0686329c75b4059827e042402c487b872243ea43cc5bf1fd121c62ae859f119901de03b8cd90a8521b61c982a51da91d863b0818490d30d6c61b4867828a3eea415c3af10550c461cf831090cb0d2c7a248638cda2c0a42fc113014600f242dcc63155921666318bde836b1ca45ef40d381a606d22dcc0d30b711d2606987488a43414c3a589f484cb20ec3728f7b1ebe1484132482b87562d5a414c2eb1a01208e3938bde900b0f0c39b90e68ff71c9c5ee47f18e6e23d23c9c211017a14f23adc55f11c11cc688585d11e0d1ac634482b106423bfc07e8c3703151a0639b90828cdf1fc446d461b816e44f227ec0b707ef1994251906a87eb0ef419784f6825f0e8409743f38e7606da178c61b1e7614da177c0b72281034e43680d311d606bc340854d02e20bc41f982ef121a0fd443188d887eb0fdc1fa88eb01a6451c3ff8577035e21f43c585cf0bca04c447e84fd11e10bbe17883f301a623ac340854d02e20bbc49a873d0a2241c4448886310f10bbe17883f301a623ac340854d02fa05c41fb83f50dca19bc4488577228e218c3ee87ff10f2210c15183d50f16173c76785310a4e04c4442868509fa0bbc43d832909c919be1a5866f0d6116de1c985b68d631a0406988eb0a9a05c449d886311bd19be1e086e501a623ac2a6817107ee0fd415183d521de03242b8835f100a0a243a88661225a127c49843f381a623ac0d588ba85e3034c47581ab117623ac2ba80d3035e06ac340854d02e20fdc1f983f51fe602dc35880b50cea198435a849d0ea2201433782f11a2d1ac639b89068d03166c475466f851611b445642f19e2a1094031836e857f0afc17846338d761ac404545978c6a3c3a2cac1490f25052e0a580a48b1b05540cf41a78b1e078c0d340d39046034c49744719dce1f421a7c2eb1d6d034e06988a285df0bbc44140d381a624d44458471069e442c783859510be20ac314873d069642e42c6459588e2151c28c88668a8f3c1c885862907e305347dd434f88e20d3c1f8851912d10fc642f910b1e0e18a40338fba869f0d3c2bb86e708e20fc41fb83f307ea165442f8f07221e01fc2a3826919de19bc4018599035a212c3f6846310b2017447988288b2b3c1c03f83a30b2e16640d68595089221b22cac5770dce0fc41fb83f307ea09a4677866f1006212c3f6805d08c61aa465188b0869f24ec0698471126a16541a7872f00a6435430e8326869f1cbc3408859035a0d3c415432787461cbc02983270c6613a22cac72f0b190d3e48d834e8b1b43541f883f31e0e12042cd8e7c814b02540528028899f14fc783447181a624d4868888a86a3063c1ad913e81a7034c445434f9122220c14582ef8a26221214ac7310a11034e069854b0dca0fdc1fa85950b360a541a78839100605cc23882ef201a0d4428988b513e617d41ff887088e3152c1fa83f70dca1654069834f1072200c0b982950982063c892875b10ca0d8c238851711690d3e2cd854b069e0da40c7837b0df21a1462384cf0a2e23f2267c34f0a96166c0c7837b0df21a1462384c1052a06b4432852310d10d3e14a859b0b1a06b4177900d06a222dc1a788ee86a322cc2fa8866869f144c45b88e907fe22aa177c9191162243c1ff851312210a562cc859b0b2a152c37283f107ee0fd43fd82951006)) (q (ReplayFast.packedGroup 6 0x189e521872914c518562648a5285e316441e786eb113508861cd86eb079e164448b8fb5192e3fcc59788730c4e18541b88221016a1b34581411f9f6a23fc7f981510a7e047c485423f8ca20f3c05a86751f6a0bc4077823f18a524861ca8f5892070e548204823872241ca393cab30e4e2ac23fdc7fb10462f8211ac8ff1206030411a866b03920d7404b853f02aa426248ec90b01c5245e1cf809d122d246e39b8f3c9233452c5ea41d183a20c5248bcfb51fe621cc09c818a865b15b4374839b0659244606483d511fe1e2c293853302a218c41f7432d8d3a427c577832d0c6e3b0c60e470f854207943878cb488d724445aa43f58a262b7a123caf9101a2d6a0f9c2ab07e9077606483931e8a11ac0ee8efd1df6091c0f98cbe92233e445a6490f8ef2318c53d490d8e7a1a42483ca650e56290a2efc29d0bbe071c1d08efd0bf9004e009895088770dfc1be897c802710ec2c783d5002510ee4fb81ad1486004c21d824491f3298c7bd8a4282570e8c2b68f07229a442c772812a85bf0b7c3968ab48bef2ae43228ae88b3b07941044121873e027414e8eef0cae0e7c10a809d0bed0446090811109cb030c063802887d7100c85042df953a1c9c54f42dd94da203454a42d5872a3e5c7c0853e8203203453b401380260a2c08041df8c8a19ba080c101149504a605e8024820328740098101025224dc0ef82df016e13f4532412994ca004c080839502521c9416e90730ada110c4fb8951146a229c5158173017a282c45186650fea0b52094c71b13ed0406532801311da077c1e08907072e23e4392859d063a13941f589eb12a228ac0948a530552036c06f8101227236c247cc8f90025241e16f88ed14ca23e60ef88f7816e13f2476c9eb11b706ac4fb48d98e7a3cf2461c80d0c8a021433748b38c8a2f9a451c3b90dce3f32446c393055241e2438c9d7101a261a402c66515d51e66574880d15711d3e1c788ec8e67282c4068a6286770aac19d41f183e21422360ca810cca2aca35dc7330d8104ce099874e8a4b1c9443843038dca149216ac4a305a90b9617288c2808301041814679878a228a338c399217918ce35d86788c4b0df446c4609875a18ca15fc6b3057d14ee1c8880489b3085431244cd8a761362165c3cf059508ae372822a83b31b9c0ec446d8ab619c222ac0b700490fde1d583af075a2b121b7c3ab075a2b02009c78f00250b5e79b888c84d70a44505425986420ac47cf4013948606b400989f683c706b44fb4013907a290c304858f02b20dbc46d890700262cec0f18a1f142e28844a28a130aea1a9450883210562096450c84b50ace0dac3cc80c5018200c4459425987060c9434488b7051e3bfc41f8841099a1f0c3f790a110160b5c31f864500fe070412a89fc83c7004c521883d06de241c0ac81e3129a293c5188a4d0d4a318c512884b10a60c8441d87e7116e1db452390031409078e521815900262cec41e836f120e236c47b81590b1e1a94135825906d6031406082350cd60d6c04b81e30345096635281590b1e0fdc05b8eb703420d6c1b3815302ae14fc22a818b03c60114071828f08da22ec631884b107620347bd863f04b2280419089fe88db0e0c20d8f610bc211b21fbc8f907ee22ea47cc41b07ee11b651c8a2f14ae283c34482b1073e02748708efe84d728dc5168a6706420df415883f718c602dc426885303421f343f3813111f1004e521883d06de241c0ac846d024e3fcc13580130cc202dc3528a4b14c628ac52982d51e5222da483c7250e561cb42368a6686df05642c786e906dd23f60d789ea91f341ec7b0476d86fe1db243bc58f096a0dac48b80c501ba19aa20dc383124d04ae34880af0255004e392858f02ea12d42b380310a860dac06080c500da106c009436b8ace163c1b580970d791a962c789230d4a025c046890b03c60682352c58f1246047c34681e312161152305c1c704ad0dbe2b68f07229a0dbc135808d1266078c30584bd08e621d4362850c86df3c1c1d1856d06de1a44772803d10ed13962c78ee5096a1594352869b06b613940d1411f8736047c0c5436f8b1e1ba486a856d1e0e4534239860b126509ae135803d19b63e3c8128f0706dd23de01e895312aa250c4a2894d112f00ec2d5485f894626d222aceb706ce217c35e43578ace13842718357043e072221bc6830d42022a10fc455043d0dbe2c984ad055a233c47b426ba016225c397836f094a164c256803d055a13441358d6f1c86120c21b8e4886df129401e8f1306de09ae06b8593095a0ab42688dcd1c4a3934135899486df0dbc09381571dbd064e0ea80450082064a44bc593112d23de32e84d100b6392a296c51f0a590b562ba908684a304cc12842d185a20b5247ac347041519b62938fb284333cec10c866c83e307c428548f191e21432479c727179123c681a850891df122c37d88ed87122a2a475c5bb200123a633e851f0dbd2396752825491bf072c60e8eec90131a7c40448db8a96152452646db8c261b6a2fbc2570bee09423a7c0290e9e01f2241cf130d961864241850e91b30e241c38a9c91a7112c21f8d808d771aec395872d17cd1aee5db8727176918ce1d783a915a1165e2ba844f0946125a139c59704e50d561aa86bb0c6522e60a4858f1171233e25189c48433086412b480f8dd6085440748cb8c72) (ReplayFast.packedGroup 6 0x2abc1bf829122222dc411b8b9511460c8485f40419e0e442c8888041225218a211bcf07044f0d3448f816a820b04145d741e9a24a045c090c91f02d1041624c8237044e04145f281210c7e0afc12c872503d219e419342bf857e2b9a0f4cc3503d22b9a33cc2a702ea229c1cf8711013a149c12b818b06ce1c7a082c10517c913a63c580c9027e05140e3861489b30a740f287bd09b20cd4274447d89922aba082c1050243137457381d102420c9a082c2a7057e2b9c12c834d0cb60c9c1a682a7114e400c188847d17a6100c0824259857e096457342bf869a0afa12ccbe30aaa07a45ca832720060e7c388809d17a609645b841e9854e0f240f486b9064e19e437e4121873e1c44090880f013a17346d5818a8dff0f6c71b42bf854e3fcc7da8c3510660314060813f057d1bf615388a7073e0274293825718421c8a33cc8a70a4e3cec391422797ca126411b865d1a061bf4150834d044e196e1ee8678844f08dc6818be30aaa089c7bd44c78cb63942113c499046e19746818b290dfa13745738755172a0eb40b98be30aaa1b9426381a9155e089c1858b70844f113c42087ef10720dfc15887d7044e128423344c790821fbc41c834d054213745738e3503520c845578b710dfe43b408a8bd300fe131c6f147558932074437ec23717c62ca424c8b5907560a4410886fd15ce0ffc7f98c3517b602dc06280c1172a15ec22787550e4a02d433084a10f651d5620d831f06422dc43a6c10b02d91bf65ac823717c6065424c8d0316520dfc14882110ca21c943a6874702e60eac2aa834d03522abc37e910516e11bf637282b10fae04dc41c807f0dfa44943448bd28e9b0ce41e4817307562f8c37287498d72136c66b86610ae202f43ec874d055e3ef2328c17304220a441d585550dca0dfc20d8f7b112a06a441c8841155e1f5c3d382c5224619445b8467987b638d232dc3d71cd1074619c86b91f960a8465a81e50f7a081433c865b0186074401447018d963092328c07f21d908de11b85dfa11a2abc5f2823f099114de3c583cb019204fc0a285de89d3031c06182bf8f2200a211fc72f074205dc11f423789322f9411b84dd079a2b9c39782bf09d20c9e0d48aae846f2ca45ac82910e5e0c9c55780850c3e2e540d48ae71fe63ed433a80b5016e04c435486b50cc23cec11b853716e1187e69984c983522b9a193c72f16522d64148856d11c63c1c8858ed90992177486a889915ce01fc07e8b71172a0c9c31f8685017a0c845ed908f0efe3fe230ac2a101c513a60ba856d22163b641d185dd113213a4084867d19cd182e3a487b88217042c08c80288993177486a8f3b09b50afe66b86b909b60ce429885270cd2199c15f808b0d323f143804499800a25421f9c58711b90d5e2bd861e861f199449b42f18fea12620f7c4f9093906962af873f1fb500160028eb914bd0606264818482a71c947ed412f84220a4489e40f38c8a03cc406412984220a442c281288223324440640f393ba2102002ca4b1486254452f80f30222162c7e09095143a27ac1d581710aae0e04227800514ca1b9c3328581115e19445318c631096213c3ba883b0fb61d4447c8ecf0c7e11fc52c82a701ee02dc65b849f08ba197c30a818481ef3bac0d28fd306ce055c0a9860a800b42544f581710b1605dc3758ff31f6a0f3c39a86630ee2031409780b50cea3d5c1878a3514b2298c35a8a5301ee1b94002812b14561efc1588321106904ae2bd91208223254484a894313ed03ce4a88a5f01e604443788fc11496290c50e826b02562994328803b0e6504ae7e08a1d0756292c2aa8a0b0de21b942c58ff3079e02dc227812b0e661c9469a87210d721adc3308f5705e229647cd8a5313d615ec3d584b310d504ae7f980b70756282c41c87a9111e3e6a088ca630abe282c525858b113e299437383f30e7600244f58fdb1eae28ac52c8a530afa0a5a079c951149603cc378865d14be04ac5218a0b13ee250c50e85610222434c32841118ac227dc0b9864507061554372880d107220fc42088470f861fbc2278583100612c40c0849f08ce428403f8401080606444fa8a5306b60d7c1cd80fd022228ac86984e114ca1a1414d87d10cc228d414681ed03de0d5a0c0d09b1f52299452c84f10fd504ae37886e504d604ac1dc86271486282c4fb89430e660e0c3228211112a106c0b9883910821f5c16287a7145644c4891412b93ee29943b5894281e7292c52f80f312a604ac0c040f394c6297c49d86e712921ba42af8a4313ee250c50e81730b0a06a40ba83a3221603f439d80091fb644cc88f85dd14561e0c52c8a530d0a1a6434980f3096610bc2f483c50eaa1f4434549499276298c13589f71292282c004873b0772290c4a18a2b07b6199405e8f072216447c86a8f9b00fe03f4342863f211e1eaa135c26b1485252650589458b0a0844094c6650251250e52181a913d524ee532889f14c50bfe17f886088ff15ec22784a108fd0a5e0b88fd509660a5a49bc0bd196d24d650986ab143524ce2c590288f0f0f140f2833703ee3cb2181c787060524c61af821b17f1245e48b8fae925f0a74777492985421a3a095c73b0255249e73f84411b39249617980e8922f1a1c44d478d81da1e3244dc61d1e4a0a1a178c735016a1dc42b082f0901f05d41cf880e8d9b1adc2eb465194ca))))) (q (q (q (ReplayFast.packedGroup 6 0xf040a3831306311d261a98f23018a05147f647019f8a3c0a353cf7f07fa1124084835d100e1a9a1a9c34711ea081431687ac859315643728385010a0d4c406883910861f5c3a982c886273cf419786cb0e020c4c47a474785620ec47b88f928d77051c0b281090226244a269c3b720f90c4e19a8ed102da0c4c131441f82da0b9c371436f8ac622921a9c645010a33dc4064229877616140b986e50e2a0a6c42582290e890b66098835280830aac02042c59e7616ec781404180822eba12cc1350f023fe211cc1411d51070e31f8c5680832dc40028be3054e0a840e182d900820a3c11c832116522d6452f8b95042230d412c8be4847308e41be8b5907563d8419287e317a6211c46a8c6317c908e659486e506fa2d6455783ab1ec208440b883250fc61f5c52f8bd305620be45ca41c385b2010414782a705421aec190847d07fa03f4224835b06ba15ac04f817d157e1b941be8b2915ce2d641b7868b14be08440b988b70d1215440e18839107e210c5ed87d70ffa15fc25982c50fba134c11c844d0802107a35dcabf064a0dba353c029018634021b7cae717a606a452f8523155d0b665b880050c661c9414782a705420b647da80b50cea31f409886610d522cdc5948b59172a08443d087cf0f5e312a16cc00517c60a84153837d000a18cc392828f0dca2ca45738b5906de05cc10882d9066e0f243a442d9854e2ca41508b5904222b9c0b9836f0dca0df4020874707b606a41588a5f155e1f5c29183fd0f7e2f4c07e868905b10dae209836a84731b9487482c719fa08e207dc35d01f50046008800d02c11a4e06f8ff280830aac02045df8bbe234c49345df887211142238d828a8336742198d8e8487011c207421781121e5c353400f801e15020f5c2a70cb9029e06d8ff280ab050476840058bbe001452f80551da61a6434983a101421954497870b01ae215c04584190da21b4c15380a7041620540f58217048601541538815042e0e840508655125e1eda002c055000a1c8c02045df8d76177c02a8a6117661c8e15485b28d77177c02a86f11e22106435d80408e3f0aa480442b9a2820ae448543d9868614a429381a303420d94062890b07b203ea2efc5df00a90bfe1dd86e70422199405e874505fe09da22ad143028e23fc19584548e3b0b847ff4603870a084430146d991363cc215ec2bd021a4262327c57b052d1926107828280ab015446c8bae8c3f3aec631460b855641e22c6c3c70b1914f63c3808a864f0aac71b42ef8ad2243202ac723178e01543248ae701921e2c52f82cb828a04fc23d861483b318ac045405596520dfc3918bc716b21c7c108853d172a01543248ae714be443c557817117ca2d641d585690cca16041658b7118ea204c0ec8c6285971b9c15888490fb20bbc5ed405594be1c8c5e38b2916b21c7c29e8b95064e2b9c2c881770ad201541d5837f07fe3ed409f82cb0fc60f7c39280ef8cea02d435780ef0c163202165cb9516b21c7c3d487c90e5e0b2a02ac32100aa2dc229ecb2916b2084438f837f0e462f1c3248ae70c3e2f9452f86650dce0f1c1d5910f2286051c55780b702e20ce43ec853d055e399a324c723178e0c9e88783268c3f1c8c5e3910f0c3e2aba305c72f0c9e1d7434d8db906ba0d6c7a386490462022c38e86130db100be017860a8eab04340f0847b1f591c8e1e984590081064e1d1856d21b6064a38fc291165104f609e847f8fee11fa37fc8b92281194622786650a6d1846227812a8c071994424423b84220a443e287c10f4e1f9411d86030ed91156060810b02c90be619a861084cb0e0c1908265217d01060208bc683b3213c01287af03b209ba082cecb228615c422a4041975e041438580410c66126432882f917c62b9c2aa80ff0bca13a45ed8b951a06235c3bc42f98ca2041438580410e8618cc24c8ae716b20be45ac870b054e035c3328e53069a1a361eb8e6c85f32f8c2aa8383075e1b9c32e8d03165234e47bd841b04220a4441c82590fae211c5ca82f90ef2381c0a48bda82670274485868d028a04ca328c1050e1601043a186330932194437f86fd064d1bfe32e8d0305420d3426346fd873e0c4404e818b0c2a0424272418d82260632328c1050e160104319849917c62d64328832720061c445e9876316e119465f18d030ca22ca2020c041175d1a460478679849605aa29bc6e70966411c09e4227875e3b1a020c1050e1612641138041211a14dc23e448d85620c847ca4041893204141138041155e06a4573830181920afe254912c844f0ebc3858227211a0a9c5ac8aaf03522b9c06b8665069a0afc05b830107ba1bfa180c665089e128465b42bf81c602640478243868605aa113c70b0486089c53a8ae716b22ca45578291010a0d3415f8b9506020f6c06b86651b7638dc44980db01c245046ea8e6117b612343558e5d1e2e39aa180c211052205c41d786e70cca318c180884b109e1f8c3a287af05ee1db215fc2110dce3b2c0ac861104b2149c2b88bdb17a61c94348829716e1096676591430ae2186a113c3af0e161b9c78390d12222089c1a68ae716b22ca45e98b71172a06ec1bf82110a9e0ac41908bdb0b02035c259844f0cca33a43f042438dd21c2c0ca81a904b21c9455781751e0e442c88883a30212435444c8237048619f48614259835205cc1d78b591652) (q (ReplayFast.packedGroup 6 0xbac68081a68adf0cec01289f7035627ac09180a286070c0c26943e9835a290a19ec6370cb10cee177872f0ade009457181ab13a20cec52c871115510cee57181ab076e05cc1c88a59067a176419d8b2317ba2aa4372900d022a43b45e1807f07d11ac63be84d28bb323644e8433b8e4a43d41e187fa85df1cbc2b7802505de1164009833d067606ac2ec816505161ac439387968d6323642ecc33b03560edc0b9845900260cf41c8803d0516258c888811521da1fcc03f89d913ae261c37383e984221eda19dc45900260cf41c8897702ca1ee419d82a90f660f94392836507860fa219dc7b908b2004c19e897702ca0e441458a69157217641d3833a8bb305c43588549042202141c5879915d2210c37287530bb21eda3dcc8d912ed1ede406838d0c8a08f23d9c7b300790fa61ba8a6915d22bac56f85770e610bbe397856f07d21edc0d587bf0e4a43d41e182ef138a23643dc42efa01a0bbc39347bf83560a2c3df8aa5067a05944e247bfa01a06ac19e8ab318c621443c284d3026205aa3dcc8f31795059608a90ed011a025c12581648f6f0fa439789510026436412247b385520fb21f4c0250e922b6c1f487a78a322b7a2e8c5d102d51d2601289f6847b20e442087d70f4e0abc61d823c8e6305c42278c63109620ec3ac84c51d9d07c678981f085ff05cc631884b109e21443d7878505fd1c1e0d687068e5f00943978ba9035a2b8a397c0250e5e1d240d687308f5b146455347ab89462a923cbcaa50e362aca398c0130e622bcc4bb4749804a1cbc0d6872f0dc61cc60d78a688e5f2b543978013137a2bcc383472f95aa1b8c383c1ab15351b8e00d900b201a255a2dbcad505222ae22b7cb31143a009456081ab06162a02090c115024243b227bc21f0115040e00d8102804b009437184f7166208bc8228b530a262d3a08fcfb5027e16441e78c971fe61bac0bb87f10e6e3d3c1a585110e0e0f8c465856f1911009608f84f712360092077c59102ee03ba08fc11f0b6e2dd2311cb0116d220345b945b7804a1b8c27b85b70dc60094332885d09ee035c08f8b6d05560c4c3a4835316c23c4c31186ab082e3a5a371c11f145513be425884f228e1d44277452d91ee450227bc11f13410c460bb8311073e01647658c9719be1cc4296818b06f22c0c0448daa804b047c0128b6685730f0427b411f804a0ae4371811f0e5d1e0e3558b7c8f031de45be472f845e4114396cba90a262e8a371c2b90dc621744e883451d9a1cae28989ca8dc700944de46af9f3629da2b4c44f228e13be2778494857300944a88a43023f0f0419d40a38a26294a012c0a316620094051811f0d5e06bc15c8fb51fe603041a18b690ad22c040998a8a8ad3113c2518575016e0eac14882110f662a2c3308113193605b2077c72f0ad203ba357c025023e028c15c80d716ea45740d786af18c6199442987e70e562a2c0998f07229a1b8c046876d0686257a395d15d035e0f4c2c98743151604cc32e80371d4d1b8e5358aff21a2144c57e46af8376450454688f7150d04ce49c88a70622042429581328573009408f85f5014606bc545411f9456028e0518025023e1abc50e82b9208a06bc53f851314f91abe11780128d3b211c1eccb5d0ef22ce208fc025014606bc00d8a80814700940518591079e047c7f98c97065b0304110c10b2191047e357801311fa047c11042df852229da051c02501460b7c1ec81af211a0cb21ecd08d11f90b7e16f9111035e0cb611786e285bf0f4c4838a65035e1a74087801313d60cb443a8f070c7e01fc505912314b21a2c64687a2821f443c4f540a385be00940d7810f07a6164c3a182b9073208bc05186dc821f06bc16f802507b227ac49c809d1926043c48580e50b2612a21ecc0a913d50b7e01283d3035e0f64395872d05be0ae4533450590b6141455143d987b208bc15c81af0dc7411436ecaa90d67144c55343d9835e0f644f786a5024629742898a5687b306bc1ec86b313be1a940918a090a26281a359c6af00261acc0918c63109620ec4068a490a26291a359c1af0ece279a357c01b11f90f664f686a50246295215cced921da025c04683d8845f0ae408c80938292059a012c951035e024c012898b2222256a012c093035e2544117895d11c643444d2899f0cca00944be85cd807a0aea012c72b0aee0a441088025016e0fe68a082bb8a262742117d1111155024e0d789510126262c4ad892d0246274428989908127254411789a1035e0d140498962845f0eac0d7895107a60aec4d1897d12ba1cb414882110d6626947f980b707f2267420d880d112a0c7c41c81c10f523e6c330822f055a08321fccfb5027e3fcc1ff85910dd605dc2b5810707f2171e03c8543097e171c2e686af10c51ace108829113461cb4359876713391ace2bb89a30e5a199401280b7228227442898107133d0aee4a883d3068a0aec455900d21da3b648198527186e43b403f900d06ca0f3c46389db13122a844e48685199d0aee4a882bb06161aca174c5ab1df20ba2359c1af0e5625944ac889712c10aee3958577035e40344ac829104220aec30dc51713a10aee30d914084eb1acc13a40a3868a1a8c1ba90850dc61b7415d8d128127045487680a301260d0c0b2475d8bc21db230ac03f01c50c663c580c9225a185409f847b09510c4e83c835d065e) (ReplayFast.packedGroup 6 0x27342d586451d550c06174806f154e06bc28889b685d301bc180811e834f01bc15d411f92c601be044806f1fe60ffc06081a705d206bc2c9811f17450c5610883b105910ba655381a780de3fcc06083ff0112164c0d381af0a26047c5d441a780de0ffc2fe406f811201bc17481af034e0c54198885d17990cc65cd8ba1228203fc05b84fd167d0c565d3885d17a1069e17481af00de02244a0804f17ae2ef418a8599034e15cc2278b4f18c61994277431582e2013c5b18b0f010a0c5459f84fd0c0602dc8a18b78862b0e1c3c585e502622de415887790fbe212c18f87750ec10ba60378aa6830f0a44077c321044d01be0448941009e03bc0d7806f10ba15d4289818705d20c540d3851117ba435c3988af6862b21745e142e990ba2c9c5e290d70a222f820c3c3c102ee013c0c38024859724045a5406f8a262edc3738577062a01bc8a18159016e2e7427e8b4080df013c1748171059601bc588852d15e101be45e857702e23f543b9877b108e1c4c41386a90aee1b9c03785e909623e9a165cb77161a0b2c59e4315809e0ba40b880ff173a2c440428fd5089e1dcc3bb88030fde130c40542e9804a03fc5b240ef81de217436e41a7878205dc0c3c3d50f1603241518535028a04fc071818707f503be07782e901de069a189ca710a5a29ca077c0ff0db90226027808901de05c40d78313186a0c544c2899f136e26ac1c58511056227343728c3513563fcc05b8737210602d414787050cc2408c4c8431581120c4c1ff82ba862703bc04489cb060306bc0b8804f0a2627440ac885d01fe269c31b898113362634165c8a3103103be4b18089811203bc082c7371e7d03be04487ad0a220b2c0b880ef062a2f5c1808b1f04221994082828f06250c065eb885d0602009218ac2cb01de009442e83150657051c76843158aea05c418a83b90a26191c38a884b107622dc5c888a316490c562898bde86032c7c5c4860317990b2e0778519169d09ee198814702d503be3c580c90546051409f80cb88f6038a044c089035e032c1ff8ba3035e144c5d440cb819603bc04481af04f62d0a15bc2b1103509ee2ba8025176e0ee43328715109620ec44540899536032c0449143186a0b2a044c0ef0196013c1d280250c4a05dc0d386eb1fe63ed41e78131027e2a041d582df0d160ac419083df0fc61f2418486a91606022413d40ef81960adc0d780ef0602056439643018aea00940b88b43060244fc1d38bb70cca0c5438a4301976e2d0c0b88301062b212c58988a316f90c063c08858856f032c15b80ef9f6a0ffc09f80ee856f032c15b82e9a2860b2e05b8a9b15660ebc0c1884f0f5e2a0416f86650d5d0ade06581a79536009459d8ab30306214c3f381a705be2a020d3c37d10220f7a0c1cc631501032e3c580c90595013e195804f0196069c00989d1204a048c0c141a7a04a048c161856f2016069c4e881838a26253a027c0cb05d227dc06582c30ade0cac02789111079013e065832b14860b0c065856f0f160adc0098b2f07aa149c26e832b0b2623f41f7806500ce060c3a188210952013a0c1c2c30ade0f5429384dd11fa0e6c0c8812301920f2c134909f04023cac14685db043a03840c184ca856f032c195801b1079032e16180cb056e00943c58145068a0c04035874c8603164c06582b705860c0401242dda0b62a9215bc30b05d20cac073ca69035e2b52065c2e905860b7409180cb07ea039c325833a81cf40348768d07015e04541a282b7062a039a065ced90a4e0d1416180250796032c75b464b8a2625c21fac2dd0b324034888832b0b261d0c32e84ad00b63a7a16ec32b0586255c01283f50d46076c16e43f586560b0c4ab8025079644fc1fa463792ce06bc4e0432b85860cac2b7864b0c6d19a642386678ef21c6231bc95106570e44161832b1e0200921fac72b13a10cae195904505863bcc19d82e907e917b61c686f106362b6c42086451c9e25ca221c577076a4052195c97705d306540d581ad05d20cac4f286e30cd10cae18581ad03562a6c174c53b035a065431b86830dc6048c33386830246065431b86e3088606b435086c306562bcc2f68b0f17362e945bc82e9174117b634184430c6e1a843618af321da01fc0ca86e3035a1c1c2f6851303be2e72383c51317551b0e876807f032a1b8c0d689bf136a26040efc1df0b551a8609181ad13822e9c579851317591a5e07480c708f603aa341c1ad03562a6c31bc2c307220cfc31b856f21de254231bc30b07220654161833f0c6e15bc877893e8c6f06ac8228aa70586033c77985130675110e0d68195088618dc37191110cd3048c333c01320b118de383844383562364221896286371e6456d42b7822a0e6c0ba82b7078a0c6c3af432b865604822f6c513162110de56f851315c50c561a286830d6e30143348667062a10dc2f686de8bfb144c55445b580be33fa066c6970bf9032e06580cd0e990146106820900a218da1a7cb8b0ef22f6216ec3cb18ba16d41a740ed85ba2a3a035c21b0186114c048807c804f079c03540238f1a03b401180268c970cfc3254659802629622fec6a10bfa0c5405a405d9df2017218dcce7063518de36186e08bfb1a8434b86c50bf9132e25284ca8bfb0c5458145f181920f2c0bb829d042a0e642f880a117e217f22ecc21b1f59069e1e58923187a))) (q (q (ReplayFast.packedGroup 6 0x51c31b803b0b260ce421482cb09a20ab40d3869b05f101c625b82e11e35014603880ed06020f040288c31004a164c01d834b08520ba42a682f50ac6013c25784a5061201cc7f681690156137a039c34b085217ec257841100621a7c1c383c1120213b40bb813f0686382433e807700fe01cc0c29083059e1b1473184f31cb501de2b1817705be12140ce84d480e70e1c03f8073030a0de416783e11cc901c6180834b02d6014401280ed06020f04618803b069610a448082e9068601dc76a8363070e15342b18177009e164c25784a502b610441848313033a01c422f82d11bda05fc6e14077807603b4180834b08520d0c1e080511862009448082e9070e0f042a682f50ac605dc0278593006212bc252815b1ee60f841848313033a01da189ceb70a6213fc89580fd080e061403f82de80a3164c01d8301069610a41e0890105ea13b402782cb027e0d0c17585d91d6e01fc29883130d2a17ec14f90830da20142189c03b05d2153407684ff01fa0a7c76a837b030a0c263b988470ef22762180c0ed11520ba217cc4ed0b2630c40d1819f0a6202ac8958f5108ee12943438df909ea390a174c0ed12c50b7e7a8833d1f590b2e484810d02d109ce08d840909cd04067f980c1079e164464b80ee81db03b47f980c1079e164464b803b01df0d341f140ed81da040407782df0076091c549832b17062c244618a9081db03b4077810105be0cac5c288c3161503b6077831902020b7c01d86f115260cac54b80ed1072211c48741018076091c16f80ef02020c640128a9304e60b2c59183b50aee2f0c4068839108e191c38a42cb82e22c9c5e2831516ad09ce539850514fd04060778319004a09cc3bc884b1076213c3a883b505620b7c01d8a9302020b2c406836f15f10b2e07786e5004a0e2401d8a9305be20ec08081710e8a2d241088b1882030404552427381de0b7c01d8a9315662f2c4618b2c848f450406280c103c2024a077c0ef048e00ec19581af172e3e445be424786561a2a077c03b05be03bc13982cb048e0c047c8838b1621091e0d7803b152629cc2e78313048d0b2e07782730aee0b2c1da803b05d205c40d7831905f2228c42587130d52346c5ee8f9117510be626082f910ba44fc25a888106122d1217cc46b16810ba6077803b15260be41748f9115320e2e89f84b511020c261ad8ee485f303bc13982cb00760c8417c875d048d0be654982f8848f2a4c0bb8a7f048e2a0a17cc5cf15510b2e01d8a93009e00942e78a8916de3e440d78b6484e700ec07782f9152605dc5568ab5048f163c89f8149096a142c7d388810dd215941ad82730a8503be16f803b1526091c12e802505961de4425884f0ea20c2407781af07160dbc586438b8782240458d836f8cca128c198c5730ad103be53c8f9101de29ba184c03b1526091c1d8825d004a0ac4165877910961b9c7b88171070a061c54d83c112022ac2165c03b05960be60d78bb707820be2165ca931565091e198830915020cc43bc81af0612212c41d82df16860f04480824705950c261b782b10ef221343e686ab076a00ec2b983cb0f160324098814506123e0c18f81d707c6086c150828286df164c1838024866300ec18c8b5f1f2243445a381af15090c662c983078f16051418c42f992022f9a16fc03b05f2145c12f8b8f05be17d401d806f004a145c12f8bdf0772191c413884b1646228c0b88aa885bf00ec12f851700de2d4a077c37d01de06bc16f42738c4209ca180cb2510ba2c52174ca9d10ba2aaa12fc4b50dfd08ee1be80ee80df0f543c5806b0a62051409f836e807701bc01d89ca823f0c8420d403b80760ffc15d806f80de00ec7da813f1fe6242c08987d281133e7438c403b811200ec4e540898076047c044823b04be144c4e8806f228244fc1ad8bf50a5202dc0ac885d117a00942bb8fa70d521c4c425883b116e265c27e89c684bf01bc01d80890c0a0fe211dc03b01fe0aea0d3c0d709a20ab43a18e5301f719944ca40599efe016409f8829068501661e589090346042402c853101f5047e01d811f034e21744e041a780760aea08fc089007601bc28989d1228203fc0ac8605004a0f4c4ed899915423e744d94089807601bc2b582bb228244fc07f8f4306b606441f880a48077069c58f806f034e08ec04480250bea0e1408f8bd70076097c2d58bd484bf404448a8bbe823f047c0d38511174508ee0448b4e834f047c0378089004a06ec289823b034e2f7c3b18bdc834f06ec2888ba8823f01bc08f8089004a17d40dd837d16760ba40d38b2115ea2c7458b8b0718c61aac27e82b1064203bc426825f060d069e08f8089004a17d40dd8301170e2d345dd8321034e106c5e74301823e022401285f5169e069c1808b8d17021d9c5c5430185220df419080ef17b2106c5e042e980de06ec174851316450ba6037811f011200940dd85130476069c1748b930ec62e42174c29106423e743b685e117c108ee04481bb16a5069e0448025023e442c78380fd00fe1c640c6c21105220df4190823b0eda1f443f286850f4a31bc43a411f86721aea044c3d50f1603242938533028a04fc29f8631031a00a2037c06f034e261404480b10b26047c0d789c3119226dc0428511095a197402d8dc0834f0ba41ff81a685d301bc174898501122a9c4e18085139e2504464844f0602) (ReplayFast.packedGroup 6 0x13f457640518682042c338404b8076164c02582a900a2436404e807080a30144558803b00960e4c154834b1daa1a0487783e514d22acc54083650af202c43a780e7072643bc54082a9014221bc80980e3093e318c31f80b70cca1d5a073c71b154902c60a783750d6501c625480ea80a300ec391804b80760144846809d0e221bf41cf818b1e4203f40388b67009605cc5d18b43176a144c1db8ba9016222dc41f87c310720e24372868905620b6c3eb81c1041e0a9c2d7404b80962b54038c051007602741cf818b01fa3c84388908d009606b40388ae915be22dc3448513107e2b8c3e187d1016313ac3454071835a2b22028ca9b01ce012e01d8133153600ec099804b1fe60ffc06280c11552144c0778aa68097012c01d81330f5613a4076857515662a04552844f0306199427e884d109e02dc3e687512286450424a868b155213d427987a0809700ec0548a9b007602a40738459007602a4050817701da01441618ff31f6a0ffc1e78c3501820d0c025803b01521b72025c11b081209cc02580b100e2090212cc3b304b10bbe2a885e2828f005c0a342e986fa0be2013c0c7004d0b3e0098a48859716fc3c342bf8f1e126213bc3ad0595096e1ca90ee847f13b417741bd87261c7a0cec2c30add053e161833a828f007c3184105894e06f2028c03b01da13a40288a811566318c425883b116e2a9c123827680a304140d78b9f035e2ed40d78051007608fc01d84191da6164c12d88b10e5904165528ab1007619541d08f4b0f5903b62748024807700ec07681ab033903b601d80ed029e0da453b403b807603b40a78369062900ee01d81ab029e03b41a38593009e0aac1a98fbb00ca0f8c3e9810d02360da40a3820d0c56041479184eb04ef145c5544147910e0c640fa842500450416272806b057d00ee076814f06d200ec06780ed020a051c076814f06d200ec02782cf14d22ba4575817106022b0410883b905922b6c15582e906a60d7c7dd87d303ae01943aa80b7100a187c13b430180762bac167814f01da013c1df82a305be0d2c460830107c6079403580c3228a2b3c18d866108850c660fa826285d30b7c79f82ab068e182c1a98fbb0fa6019408d810d02c23c8c24185bb0a050b3e0768f91029f053c4c3814f05d20b3c07684b9072a0d2c86c90ef16322cb438d8af8829f14640a789ca862b00ec067c0cf12ed0b06160842e862717440b6414f81da0b3c1ca90d9007612e41a590ef029e2f5c56f8bbd0e362d3a0a7c2cf01da0d2c0b681130212053c1ca90ef097205f401d804f0a260c4c18a831913d213ac046881f0a52149c0f88300863303b486c8bc30e362d4a18ac04f007603b4167817d09720e541a590ef029e144c18985770dce05b4089810901fa436432e9011159210dc5748adb15820c6c1c289e909d6191410883b9107202343458847103e0ac42f187130a52149c3eb82fd03e232f2189caeb17be2dd45f38b5d02e613ac1c286e5116e08441db8f8d0d150c061558352859f146416782e980761e9a16fc34b21dd0b3e0d58aa6857703c40b0414f91b203b6076814f162503b6174831305be053c16780ed137e0aec18089b7022e239c3da840100fe217c232430180760b3c0a782df05d20c4c4df8645101a21043f788390dca15244b681730af2217c23042bb85be053c18982e9137e203442087ef0c8a03b415d8301136d0ba607682e9029e0b7c189803b009e2b545b38bb502e60e14372880d107213ac5be83b305621f5c1088fbb0fa62d0c0a6862903890ba6076830905d10c4e189814f13790c4e0768f07229a023419e80ed21a20ba60a7872c85bf0b3c5cf814f835a06740d6814f007625da0a7c1ad1f7600ec07682e90286053429f912515be0ba40a680ed028614fc0a7804f00760c64564837f05be1a2418a841b0fa6071407e817f06262aea18ac04f00760ba4564814f06422b3a16fc31505bd0cf61258fba86330c6416780ed009e00ec17481ad12de0cf41aac11711ce1ed4021808d06a3092c0b3433d95ba2b1c80c8ad9069a3f1c0b688b515990c660d682cf007625bc18ac0ed0a8e0ba2189c47105f10ba607682e90613045c3e94301822e11d43da42f98752439217ac33903d10ba60d6803b086d0b8619a859c85bf00ec57442d188f2138a030c35b00c10b3e16882cf13790b46167803b02c50b3e16780ed0a4614645d142cf81da148c01d81ad0f4d0b2e1dd83b7168d0af60b5827b81e204b20d3c2a10f7a1a5a0cec03b157105060a082bc82ff16dc56041478076013c56440ed807603b2083c12d02f23832076c0ed01cf06b407340ed953601460d580e6807700ec028859501da186a058cc5f1e3501460768051016221744e840b1820e00ec02880ed13a20d44058885f094606bc4b040b1820e00ec02880ed13a2163c0a48fb10d5212d42858415016215dc8a080b7227e03fc1d38713109e1d4424d86650b2e263a083c03b00a203b44e8856302ee163c0a484b50a163ec41aa86ef08a23782058c0ed13b102ae15883210fbd01de08b85671f4a138c34f8be880e719145da405180e600ec892807f21a20144076805b138a19bc438407385d2014418083c11202197407688cf0b2612b4058805b1b822714042898680a300ec083805104f601ca028c05101da26ba039c05101da0ba40d789a7078e)) (q (ReplayFast.packedGroup 6 0x29e09380a702c60aa475e41638076236c067415f804a00ec532412780762542067c03b13d600ec053818d12a1029e521803b814e040c067859b10da00ea025c59b0096258a067c59b0096033a081c59b00763c8402589cb0b3600ec02585cc819b173c51440938ef22e5a027c9f7008f173c52c403d86420bba012c0470dd6166c049804f020605dc2c883cf004a3ed47f987e909ba310470e82eb007a057c1a280cd187d040e049819d0b36164c0b1804b0206004a049c0470126049c26e8024824f166c049804b008e049c0d689f0824f166c049804b008e06745114093808e06742cd81270126070401d89468383011c01283cf0b2200f41cf887d13a216c42898a268127011c0ce8092824f25740d7899a8127266c0d6896a808f011c0ce883d033a166c049804711560674053c59b012626f2023c59b0382012c009809f07fa03bc05480a70b220f540388249008e296435b8127058a317c14a40a783ae06b42cd80a70383058c0e0895082c7058c0ebc59b03ae012c0ce8a4283af06744de41c1879e164416186eb0b3600ec43e831083572a9c3088aa481df166c077419f8b3601c400981c114360ff40ac80fd0fa2284a0cec7371e7a2544849819d0b3600ec4a88071051629620c6c59b0319067639b83c31242166c01d88ec831b4364009418382e60c0a0aac81d1351054605e8996829f0f4438e4123802209ea079c3430341032603180e28147113c09587ed07d501de03b912480e3012c03880251456004c2f8804e80e3004c02580710192235405140c980e213740798071079e164437584ed0026012c521851314a6158c665885508a21cdc58240718192004c28990d909da012c03881230f1501c606480130a2611241ad80a921b215cc276804b00e2067c091c13102fa294c11a8182819303cc09183890de21b942b980130096053c0b88513031a1e2c09880c90796290c5328a530546054451a82b1076a1de43558f831096075c324874482a3077415183d50a66149c3c5806b11fe41e40a8815506be11ec20485d31e0a12220c6c12301e6053c06b81710712152c37282c30026012c5218a65143a19941dc8c6310961dd441d88ef0df218fc0c68a0b0c063dc451a82cd058e0ccc0c28233064d06361c982a9111a028412b8a35041e21220a7c04b13d5048e009804b0246443c5314123847e012c46c8a6281e7012c47e40efa21e004a076c19d0e9206ac4f14071816e104c5038a3d143204bc52b405d948a06b44fc401380e2246c025801314b201c4079839501da0a8c12d9079067e0c7c02e804b01de2992076c04b033a28ac0258a4b01e6012c0918a6501da01740b9804b0dce0eec5318389029e063451a8a0b056e1cca0c6c9fd0222284a0a7c1f300e1048e079804b2006028a079c05d00960912077ca2b083a28d2076c071009603b47c880a281db012c32c407180ba012c1f4405d80e20aac03882a100b9029e02589f680bb048c02e804b047e01c44fb8ff3014e0304062866a80bb048c0258749047e01c44fb804b2006290c1478593046a0634076805d029e077c0778b3b0e8607ac1088645083603cc69c822b1129077e5078a03047628020a7ca4f147608ec518405d80ba2882038c0710247012c00980a314b103be0778a6680e3012c038812313ee164c0a78f91009613740ee8a4b14c6299489c81df1415077626e81dc824701c402589f7009613743c58131047e05f409182351456004c0c1ca5914862994055868a80e3012c4fb804b0e92164c0c18071029f0b54254814e80e3060c48d804b002609ac5328a5900960afc4f58071149509ae0258a1c8307012c009826b0dd63fcc7da8591079e0304062883d0ace08d40e4887303062152135c04b047e400c11a818d01da290c532826b00bb017450b418d8096400c521823500263c1c885807f01fa0b3c50d8a09031a28ca167c04b2006290c11a8a65143a09ae135823b146908fe025883c838327840d78a14829f031407440ef941a28dc522837f030d01760098a15143e27f449a805d101903b60098a1b147e282452d82cf105628cc108864505220992038c6650382318a025c04b035600ec04982a907260d2c1f2836700e2028412b863f074e16cc34082df1daa012c574848b1072211c120882715d501c601d809305521a041c98ed5009606ac575809300760aa41c98ed506960f9434085b305be012c0d5824101de0fec07e8575074e153438a807110960b0c076823f15c103be049803b05521a041c98ed5009606ac1a583e506ca053c1fd80fd15d601c6049803b05521a041c98ed505be09042ba834b07ca0e9c025854d0e2a212c03880ed90761dd41c7848b030a18fc03f901280e300ec04982a907263b54077804b0a9a1a042ba834b07ca0e9c2d982df04821c54427875110961dd456e807115960cc405b838715ca03b40714241900a2b02049c0930356012a0c1c5390a562024859409381260a9c01d414f87320dd2076c07f0132023c0a781848127024c0c18ad48127060c01d804b02fa03b416180310126145c5d441c19096213c3a88330820f22f45a383b116fd024e37f913f2282163c12380930a5214e425e835b06ce031408381c71f09060e0d7804a80a3007c028414f81fa0d42077c49f094603ac0508ada81cf19945a140b186860132038cac315ba) (ReplayFast.packedGroup 6 0x25400189d1008e161c2b085a50e4a1dac02c843b134200f402d806309d618244ec871906420ac44bb89cb064a0bbc2a8828f09a208a407e866113ea0184757403d808e1584001803d13a102564eb800313a215b43b4804680c7000c4e885870ad616948a08149227e03fc7a1835b00c6388202dc11700b5018e0528063219e446202dcf7f02ce3f8404a824a80b3000c4e880a9008e158401ec4ab1f51000e1858002804b20e431140039342011c01290fd008e1dac001803d027616a4298805b221202bc0c189d913ae1ca402c40af8ac2045c168912480b7011c840803d808e00f402d91250ac2045c3e584ff09ce14c423c85a280b7011c01e873b0e4a000c3b589d900b601660128059015d016e023876b00061c9439d805b13b100f61a6803c815f03540688666807b011c39d8725000613b401e88bf02b6054402d80d5015e03f40af40af815e27d20afc15f06420bbc4e5415f8a2a26aa02dc05b1769056e08b9125015f341c4fa8169015e058202dc8650cd220e201ec047037e05ac032805f02623c842b0839f1d5e03f401282150e761c94001876b05320a0c2da83a70cc2016c0be803d0afa1c5442687cd1c621c6206ac9b1091a25e201ec9db0d1600f45eb405b808e3c8439d87250ed62edc2be8715109620ec43285151749000e184805b008e056c2d491091efe02a419c8025078a1dac3de81e51d7e03540148e2104360d7418b815f02c60b84363818313b2000c39489d6830714545d1416383fe107a0afc1630509056e023908100b70c24023802509da016c7bf80a9067215840ba87bd1d7e03540148e2108a60d740ad40d1909620ec45b89ca80b7011c29081510e761c9419c8025078a41dc3b5856109da079475f81bf1e6619744988183031a016c5fa80d104f20d7410f8317059607f436286cb0bfd016e2be828d0cc206741d78715109620ec1be805b02be275a0cec515136d06360ff80228307158449881e5078a1a3c142870302c73bec0ea820482bf22dc37d8555138501a61e2807d05060a2431c806882b70f140f283170d9619fc104852502b505561e281ed0ede201a06ac7bd01a90546023876b13b1053e7fc8d310609052e0098b28820720745b04025808e444c01289a081f7004c5f1408999221be202ec01316e10096012804720ee001c2b0808900ba20b43b580fb0e4a13440938117167e2d4411d8b3480bb02240238561004a41dc02e882d0ed61c9445b869d1071033e5998779168d02260238561004a001c83b84ed019e040c0a58089105a1c942688127022e2f5c11d8b888113052c081802500ba011c2b0800720ee20b439284d10111052e0128047000e145409381171745049e2b0858b13ea21a47574103804a011c07dc867037d033e7da813f079e3fcc37585610b1605d461b8beb224a171a02ec047004a1d6c4eb4025804a25da01dc01315cd00964ca802500ba011c3b5812701f6009402e80471e420f4c15684d1022e27d43b586f109da040c06789d9025200ea067c117019e27d2081c65d00b602bc61c8d071b9e065c6fd8161067205b2067c339019d03ee02e802501f6049c0818994824f1ca44ec410381f6272c300802481f7004c3b589d281df05cc1c486e505620d647fc40ed8e4a1afa06acebf0149033e0a0814b02d103361528eac80bb25dc4ca8173008e00941c489bd072a43dc3a0834b1c0a01744ec80fb0076084442489ae80bb0e5470290f706d215fc05489cb096605ac098805d0306055202ec1831391009601289d68097004c5ac4025804a011c4bb83a31c4201fc86881730afe012c373873b21aa18fc45085a9093e272c4e284b30f8d012e88583a31c421ba41e9817500961cec44c90d50ed6053a025c3a30dee2762023c01313a500ee40e897e804b00ec023804b00ba2d6c012803b008e012c02e8395019a3814574866502a23acc5cb40cd80761d0402540478076012c02389d68097004c01d802517c60e5402540a780262f4a025c013132625d439e8e05103a26b201dc025007602a426882ad01aa25b438580d7131a03ec6e8403b804a013c5da8ad51e0e434439d90d50c7e01fc37389b7136a12cc2a785a9093e1e72012c04b004a12e45f3803b00bb1cfc8848f8a804b004c012804b176e169c066404b80ba029c025805c819b004c4dd40a789722f9a038c01317c901760098025009e227c5db404f80262eba025c4b90076011e39f90808077004c4ea402597621dac5dc4013807606bc009804713d5004e038859b0096004c023803b035a006c0128749019a27c2012c04b00e2011c01d81ad009e01742cd804b002601c402380cf01da00941b58a58804b166c02580130ad602a404f80250aee01c4023803b14322944503858f014d03b6012804b008e00ec1e9859b116e1a2441c883f108e1f0c631819e819f011c0f1803a80bb166c02580130ad602a404f80ef004a15dc038804700760f4c02e8a5b141a173c2c78a1f014f1af405b812e804b01c42cd804b0026011c01d81ad035e00944f789fb14ba03bc00d83fd06d605645338a2f01fa295c51c88bb05dd01c62cd804b008e00ec0d6807113ed012e4a88047807606bc081804a8077029c093803b0b36058c0388046814f00ec50e81630076049c067859b00e2029c52c815902be05f4076817118c6212c51a88a31415)))) (q (q (q (ReplayFast.packedGroup 6 0x94564858b02aa2a2c0a7813a82ab15440aa8b67070601740128ac920ee2d847e08b3107621b940b8817d01460ffc8a08b75016e20bc2c087290cca2da4631844f109632dc3ba883b0fb611740c08ece82ab3ae402e4025804a2a2c0d48b6702aa0172009c0131dad01060098040800b004c002415f8026340a0adc013125505460098bda827b004c0d841038026297a057c013178d01860098b94804b004c5b88561004a2db42c385a50e8202ba012c01316e200943b58b74804b28ac001814f00c208dc5158003029e018417a810316ce0544580817316e600943948129166100965b987290dce000c5b58551067204f4353802480c3040c5b38a2b000605445808b6102b60e8c5b9872902222da4291806082b71aac09a86e71456000c2bf8173031e11245b58b690a9e12cc22787db0a6e1dfc3ff849310c1040e0098b711456000c87b839512062dd470281031661055675c89a082a3004c5b89095134102be0578a2a829f004c5b8814f15921d04057414f828a2dac0dd851516d905164d0814515260da40578ac8828b004c5b881451592097c75c80a316cd05160098b710e822a2c0d48b66815f004c5b8873516ea1cec5b987250ac22684453814516020bd41aa852316c202bc5b6414580262dc439d8b7316d615442b086e50e6a2dd45b381730e4a229c5808129166205142c3859f16da04f441c86231ef6027c0e1413d908e04f43bc8b6916c20ce4353414580262dc45b98551216e168c5b48623006e127c22788410fde17ca0a0c013093104fe15380ea821b03ac07282a1009904062f58e1e81171bb4377808a81ab1cd406a83cd1a69035644291148197004c0518bae815704d43be87c9029d028e00980a308fa004c05580a317b6004c28a810117a502ae00980a3000a2f8c00983830156028c00280cb155e2f6c5b8863317ca2f4c2ac868901120cac5ca40ab8026028c0028be30026028c02080aa8197004c051847c8157047c05585590fa6046c0868fbb01aa051448580ca823f004c55740d580260e0400287d31f7603f4086811b12160d0c071807f011e06143bd884517ca004c3948d03091502ae00984c8814701a405590d30ab6028c06a40ab8e6a434c297889f0cc61bac7e083cf1f6a19d405a8b05027e147c31d837901560e9206acae30a2a2b7a051c1a900d2434c2ad811e80d301a4051855f0e761d6c2d485a5094e14c42b88151023e03542d484a70dce06a45718adb15be0a5c564413d8c222daa08fcaa90a2a2a9a051c0690146047c0b8837f17ce2dd437281a915d60cac7e0882f16762e645ae8bcb05620a4410880850c8a04da08fc069014604f45ee8b6d0e5206a4571832b1f8220bc5c78b53023e2f0a09ec1a90afa1b9c1bf81551f822ba4564872902b604f40a0415b95d215640b8822315b60c6c86b844f10862b7c3ee855b096202520aac1a902e205545748b7316b6180c1958b9682ab0ebc373817106fe088c394815b02aa20bc560817f18c6212c429883b1ee21f9c76782c707bd0556394815515822d2419581111671055639483af02e2088c14882110bda0b240aa415b95920cac4178b61015f04445b440a395662aa40518a69065602ba051ca8b15621ca4094848d15021a2c051813d894e069a051cab10e5212343458129150205cc2be86e7154a113c2aa880d10721df442388030fd613ec43080b70e1d01a603480a3164606a40558ae281a338247998ffb02cd02ae7e085cb06561f4c1538fbb069a04f409f812d0f22332477a40a380d2028c41780d1094e21ba051c06901561d6c06a86e70145054634d8ea31b71028e3ad80a301a306a455c40a38e7616a424f855f0eb622441d08f0f0c7e06a456f8adb02e2155c05140ab80d203440558b2d17ce2dd40a8872502de14545eb415186562e6415883211a3e2f5c09ec5cb0fa60a9c7dd80f10236071c48e40ab9f820cac0b8857d027a02ac3928729105a05bc5e48b5b172e15143288bd481573f041958b3b02aa0294055815116b5029619580a51615055619580a5170902ae2ac857d0dce3f041958b3b0b1605c40a88b3907b20c8415880ab1096213c2278d1f02621f6c3a88b4f1fa613e432f80b7093e125a0a8c5cb0fa60a9c7dd80f1038e038c07580b7093e22b209ecfc116d22d8459886650279034603480d101ab06a457540d180d20354068872922b5034606881a9157213640a040d581aa1c9439485a915d22f245ad849f0aae19ca06ac0d5042505060528ace81ab06a4560824108fe318a068c1a9159101a60348aa906561d6c057cab315162ac43458729014b02ac050c1311f7501a65548a6902e601a42af873b0b52127c2538ab314ee2a9437383a111223c3c553863f0a9e028a034c06915162ac41be84a70b521c945598a77091a0284345815d067218fc329864d03ee0294540829d078a08e434b40a58afe02f43328c630536213c28e8751082e1272034ca8b014a2ac455280690e522aca034c55502e62acc53b848d0d160ce4057814108520a7410a84e502aa071c0348028815f1b9455381ab061902965528ab115022acc3948ab30aaa1b942bf8173089e018e631884b109e21443ed87510f0a018a04ac559010a2034322844f1082210c3f7875308d2417c0c240638afa134c33280bd03dd018628a8b6a80b72b7c0d48aa6807b) (ReplayFast.packedGroup 6 0x20d2ce1b0b4906661538ef6832b06542238445085a36420cac541089610d474540e781ce2eda0c0c52920350576857815c825719dc2dc41278f2a40d400c800d02d6059c1a2812c8233157c0048769014503b65a18ad502322ea2031cad50b0601642278a9b0aae2ea45a18bb700c603b43fc4119976e20745be406380b22a6c5a18ad5176e2ea40b88557089e1b9c03140fb89a62a02066c277033102be2438fa8815b157468790b6814b00f4372800500b243b408a871100fe057c0a58211101a0e3411e40898cb6131a02cc14100af02bc02b80252226029400182130b9601645e5832d1fe501660578057004a444c02c80ad179202945cf8729019a2a942ac800304263f045a48b85070208bc5e18089044e1a1414782910682076c58c816b0686023c46f40cd815e015c012911300b202b45e486e5014a000c10985cb170a2a945cf838107b641141178fbb0fa62ef45e180f101fa046408584b3121609247758bcb06ce15f40c08778815b02bc02b80090049015e00180ad00ae2b6c06680af20ee2e1419082b1048e06ec5de8aa50dfe1d6c2948bc902a6347a066c003015e2f0c02b8adb20ee2e14056837d07a60b0c0518fc1212a06dc3b58b4916321c940c38bca80af02b41e980af032a05cc1d682130006425458c80cd178615fc3b58bcb0dce03ec5e48729091a04a45c28b4905ea0f1419c8bbd0aa222dc41c877d108e04ac860871509221aa402b82391f960d7429f8e2081f702bc5e191330a2a2ef2066c0ad07a6065410980af0ac2161c2d280cd0e762f22066c0af015a0f4c0ca82130ac2161c2d28725000613ac5c2832106aa2ef44dc82ee815b02bc5cf8eb9000502960018eb9015d016616180af20ee2b6c10980ad0e723bcc1c883291c0a06f45e58b49051e1c944a28b18808f444c00d8140807b001407d40078e763b92001c00713ae011c39d8047000e275c2af8003105a25da003c047000e26f401e872913b24584023803d0e4a16a4023800312ee001c4de803d0e522764392876b12c605c44e2877113a2162c7ab89cb09663fcc05b83cf0e42198424f857b089e1d64178403d807a274402c8515139501664a8834d02d6001c4de8951008e000c4bb9077135e00f44e8858b014a27643bc884d0f9a04c47189045004900f602c803d12c5016602c8025008e000c4bb877113b2001c4de8951068a44fc07f914106ca265405b858118c604bc425898710763b3c34288c4807b016401e802480b3000c4bb8159135e011c00389bd06420ac402c89cb05de347c4a880fd12c603fc0934059800625dc12f8950807b011c8898950800f25440018977008e0f04003887b0049001e0018977000e258c1e080470e8243ec499882d0726272c2ae898721ae2712001c04712a200f402c896300060fcc4e8405992a2011c01e80ad019a01644eb81a50aba156c4e289cb21ae31fc4c3405980b227444a88047007a0e5c0d388171329069e01e80470d9227644a890ff034d0696066805913a22544023803d0696434c4ec81a507260f9c7028995034f20744d741a592a2011c01e90d313b20694756828f130e1e4c0b741a5808e254401e8ead0696033402c89d10d521aac37089af077a38141ae81f9062d033601e8741008d0166023803d0b0e43e401e804712a206944eb80ad0ab6272c2ae89c521ae03344c3403d832a3d9c4de8951015a0b0c02c803d130d02b60128195008e02b44a891131ecd02b64a8833f02d6011c3a0839112a243d47028739077e26bc4ec8995015a20744e840ad92a20cfc0b680470e82254487a83bf029a00244eb911312c615641c789950262065407e810b015a06143588772815b011c3a08fdb0a5643d41df836700fe02b20d1c1a3009e1cf407d41a38e821cec5da40cb9fe6030448283ff0232044c065419fa2b2110421a8e3c833b3de421a844b1c8906462e5858b0ac218a4089890b0d790606425877510a205c42a987dd0b5a0612052c7351ead01de03b8ab9014a052c83b8a0a814b052c03b8ab90b1602947ab8b1f0a2a2c8a052cb0b00ee2ae4591814b0e4a1cd43a0873b165a2c4c595857d0ef20e0c42587751076029453b8171091615645058987014620bc8228b19163e12cc3ac845b03010296392814b0e6a2cb43a08b131416444c052802480ef01dc53b819103522c4a0c8c14b1d72261a03bc14b0ac22c8c2bf817321a62cb43738a0b0006444c0128eb9162601dc392873b091a2cac38c833905ea2c7c2598551116e20e4423880318c6113c57c86a7163101de0a58b23000615842d485a5094e14c403b8515163d063e75c8b12831b03f41774181937206120b7c29f055626520b4cb2d11662f2a0b1c5f715b5031616e8a76800f031400381630d4a01040c64163800e011a062c007008e0e54062816302d206442938cc701be41e2062c16f031e3fb40dc80c50c5206020c7c16f011a025c1a18180831b0d2415c4181a1b205020b7c3c1072a062c0c88527198e068c0608015022621ca0b4c007072a23fc0b1818b0322149c66380c106e201040754163872a025c04688fb0b19055636f90070c5a07620a7c09903a5051601d811f00bb06a4027400185fa19dc38686ad000220c43cf8f74804b01740a28b730abe00944708ac8828b28ac4d0805d004a2b242c5814f16d605147ab414f80ba)) (q (ReplayFast.packedGroup 6 0x140038082813b139414340838172001404184a7212a0e84058858b0196027400482bd0281032e0b681408173001405c90aa817703d407c80aa817300141d08007017102761538045013a185205cc1ad000a020c1d084a7034e4254058858700121b5401180d1028102d639d8004816300140d687648157059c0a0407988e6115c03c80e2814f0f7407340a5838e0942050c01f0032036204ec2a70132319c0074089862603aa041d10d000902062af801080f712cc1ab407191e21b82037c7410021018675c801080bb12d421040578faa0042029c55d0e4a20b2027c0410021012e43b8faa807b102c817803c809314cc2d240418e761a6c6dc846d204e01242d4403d8d3221fa01dc5a3002100be2c3801080373f04008401380f60de2008c103069a004400180130542012a009c05700c2014c02783a9000600f400882a702960e343728041000a0a3c009815b042201bc01d817300ba047c08a839b003643b4052815f0cba01fc06d83db1bce04dc6e98d79056602ec05c802e80df032c3e9405d80ba014e0088003008214ec009401180060044012801300ae014c1e784dd0b223ed47f98bef0182073c058405380de0514008830b00490046037804f007a0e0c372805700c20ea400982b1064201c408f80110e4a02040a581b1107220fc42287c30fce0ba43b6804b079a137401d81730fae083c11280ab0d0a1a240a88c47014d00460378071023e013c02b80610642004c0088e3b0102052c148804b00a6137401d405380de013c02b8061064201c408f80110102052c6758e3b00a6004a040c03d00ae018404e9003073e062c0c680a680a7015c0308321056200f41c186e507520a440d8804b10720f3489387d702a2083c055401180de013c1ee805700c2004c037804f00e2047c040803b000a014c8938151026a1bf40a58321058600f46fb801101060224379815f1c72027c2fd8cfa810701bc038811f009e015c0308321058600f4002865d10f2148c0538fb70d1238e2029c01300de013c038811f010200ec025817300ae018419082b1058600f41d480bd0106014c0a880ef04b20f741338e368107012c01e800500ae01841d486610106052c04e9003073e086410b86b50db5020e1c186e5052232a2040c005026613742fa80b5058a057c32d4071809e0b0c009817d01460ffc0a2406f8d02004e00180710142054402b8061002601bc39281ab02de010418e808280df004c01e80050142054402b806100e20ed4373877910961dd441d808100963bcc12d8f45004a1d3c08f814b056222dc0b8855909163b3c053874502be01bc116803b030a0b4c20e4081802602840a8807100ae0184040814b03320f04041c81d0075020602b806100e202840a88779109e1ebc425883b0eea004c01e857d076a1b9c108838d0222016486c811f02e215642458ecf0e8a228c32186410d0a0abc15a82b3004a0e4417680fd023a061405380810466020c25980d30eb209b4248826e802700f40028071014205442be805700c21aac1da86e7009e18cc1c190c11096213c42987af0fce03fc02581210296061c108829102221db40128059201a047c0b8874500260bda090c0ff000a18cc3a1804f054e035c009868d1ca503fe002863300e202840a8804f01fe047c0d48307007503fe2be805700c21aac860884b107600f437e814b03620444012801b00b1028602b806100e20ed437381210096000c002803d01fe00ec0b985850142013c3a18633070604bc0b286fd004a01040a582b1064238ec0d88839107e211c3eb87c32182349c11241b1807a203445b80590a46029a097c0ff0289028603881210096000c07f803b0b0a015c03083b51de605bc12d90ef1e8a06ac1af812f10721df442387150cc240e405b80a0825f00f408f8559004a00144778ecf116e057c34280a700d609cc33c4121824202dc8a080bd0075048612e8121051e000c0d58013025d06ae0028725210618ca097c1210006001412e807101ae318c4288785035600ec42e812e835701c4050c0a110c104be02787430d190486090812f10ba00ec00181ab0e4a3cfa0d5c0710b0a097402b806121e624f4427885102961ebc3c282a704e2218406b82fb1c6d04be090825d00e2013c0d587430c66000c06b8581025e394c153814a83570014001412184ba004a02bc1030362015c3928003000a00f4090802500820fb4027863303720f6c1ee86b909b60bd47d080a7114e1a243808e39011206dc10b4121800606c4411812108aa051202bc057000606c40908455007605140d588230652223439b804b051e052c4a2807080af0094001803d00821b940dd82f5014e154445b8839037a04cc05484eb0076015c0a881730c2106f601e82f5014e22dc41c87a9108e1df428d804f07121b940d8814b037a0f2461a803b02e60eb40e8804b0522084405e84d305b21f5a0dec51b009e00140d880710e86318c02586a702be197404441bb804a000c01e83890dca01040d8811f02e215640dc888d0d0206ac0a580710096035c00983b918c6212c3ba883b1ee2122c76782cd058e06141198e368373013c0518159028906de353815e83630ce408141af9e5e3cc20d5c1ab065e453a0d5c32f03ca06ac15186cb041506b62af800483570ccc1e290ef06ba079418b41a7881640bc2fc40018c1e) (ReplayFast.packedGroup 6 0x418c0ca40298022129c09785a9208a01ac24085df0bd60a9c36881ff0c7e036c03f80770e4a15747d48061068a00240b5909d183a3c0c0fc81310b860a34014884b10a220ec3c280fb0352122c5da402980c205ac0988085054e00a43be84d3080a0102014c061020e05b407e816b0262021415387730f4600a405e84d30f62004403082a7051e01f453b81a9031d00a602080a900522a02020d005019e010203ecf9b2246039a035c011094e4114042806a80ef0044253808500ee01ae072806b001e02b2035c011094e039403580c7044101de00884a70b521c9485b8571025e01fc03b82a70152021415090c904820fdc07e8a6915d633040144077810a018456a4069a1920d0485c810a80832dec5d68ad316220bfc5a0403d80020044253812f0aba3ea40428061020a047401e82a1040605ac09880410b8603b2020c061002204bc07384a70b521c9485b8571010a0a9c14780e5016e0104066878510a201568798bb680832af455b893d15ad00f6008855d094e3ea40ca8e091f7500b60118f4d002d004e050812c800300040098011008e050476890c909d60a847048009005900a60c281a90aa62b7a009c0110002198c0a0800100260cd400880611d82015476884eb019601a417a853f0226388420680291c120d741ad835f004607e418b8ffd01be01f4365804880270cd406584eb1da2004c01e874b1c12008a01ec011066a13ac150808500c207a40314013866a032c27580551d820a8400981e101ae0044020862b0c5a09d40f584f68027108c06582a1007a07ac0948012807b00440428061099e018a01bce77086a361a00bc0170866112c6c94021808200f200bcda3086a3a3a000c1370002050400b808502d6032c03382ba802f00040a082a100220214153816b019603c40b08017004216a408687251126011c08b873b002220043848589054e0a3c32e80130e3204a40b48037064208ec32381508043050400880cb000202140b581310542018415380ff0cba00b402381170ed6004c38c812902c605a4010803702e61b9c39480ef06421aac03b874716b500b6153865d00c200b406b81350026411408e80e71d2210d46d3402d854e197400880850faa0314009402181ae018408380e1010a0a9c147813502d204a40b180370dce3e8c0b98719064208ec17482b10c8e2c8c3f187d7045a36ea000c0010281004e3a581228003004404282a70f36004c0948093054e0214008879b0026058c05c81690b0a04a400080df00c20a84083816b029a04c406585870ac204ec579811302a600dc12581470a7207c4090820905ce1b7c3548713109a1f343d087188027000406f8011054e1e6c32e816b029a032c2c382a10026158409d83550226148412581470a7207c4090820905ce1b7c28380211b2610cc6d14013854e00443cd865d017e0214150806101720f440b58143029a161c043855b208a0f8c87184b5074a07c4090820911d200b40098542810f032c3a58087024700846c984271b09021e0938f13084a098c1044021888210d473a4001854e00443cd865d0196161c27682a11f5600842d4818103e21d2c09181ff0d961b4409a80870002367c2208e80800305642238d671abe00046d441599af210f472b4135810a0a9c062412381961d2c2ef41218f2a1b2c28440ff8022021439d80090b520384020816b01963c1c09140c58252024e0b181a9018902160ad80ff0022018415380590aae04d4029875b0fa60d347848c7301fa01dc04281850ee61dec4238845024216a45208725101a2f740498be6824303fc0ad80590aae0a9c030801100a61d6c63987d301fa0d347848077010a06143bb87ef0ee6211c2e5813502fa162c24f80e101be1a4c0ac8eb7023a027c1b3810b00fa1134024812108c61c945ee8403069d0566153815b0cba006c06b806101ce04a46e241358022056c83b814081ff0a9c07f8a77026a00442b08fa900ed03fe008858b216e006c0ae815f15020844559806115360164008828f02ca05643cd868b20b62ac439480ff004a08bc4f5416580c205740af8a9b00b2006c1538011155227ac2e5811901ae1b04799865d20b6105c748415f802204d47e4415d80221a4c52041519af639842188e5c82530184153810f962601cc02c40a987020dfc53b40718a4e14a4038409f88560472029c1510282027c0548a430c4e014c4fb81a9021e000a054c06112a1014e008814100a6027e00180111d7205040af89eb0152282c0ae89f7013e290c09482a11439027e0a0815f13d6027c00884a701d5057e52181a913ee05760a0815b905e00420a8ca65002245840a0414f869a08320a5cda5087e36320a2cd41084e350a09fc07508de115a09bc34d0281029634380e880a30e640e5834100a241940a780a4826b00442b0858b01c2037c35e41338b0e156c2d291030da6032a077c0ef175104be2c490b6824302143228466809314ac02440ad82ba02b2052c2a70149047e25090a082330f4c08c40ad894e02b2084c109032104761e980a2822b026409f405180320142083cb3b020d044615385d480130024008410381321a4207fc3a904c903de15380f681eb432c2ef40ef836a2f7206cc5ef0485034e0cf8f41033902e600886cd0e6a1adc7ed80831dc6121a058c5a90021020e2c381a4800f157400840058742))) (q (q (ReplayFast.packedGroup 6 0x2d402980870196041402180370002067c0b580f1007d00ce024813f0b8a021c03a806d1f5e019c89b86cb004304ac0a0401180ba02dc36b8011206a05ac0294011810e0044019805d016e1b5c03780b50e4a008405d80430002067c091805500a600fe330806501ce021c02c80cb007e127c0b5806b01da023408b810902fe05a433c809b025101ae06e80870d8206a412080f30292023c323809f0a2a2462032c0870002006c0a0816b0b6a14fc0e3809280ab1b4402180770002067c04386d7019601bc05a86cb0e4a02ec06e803701ae3bf412e801b196a05047dd8055029a040c29f809280ab021c0a080fd00fe000425f8161208a045c03280ad0146088c5da8ad505261bd43dd8789027a17043b9884700a900de05e8427006d01760298087025500ce043800f016d00460008011006618fc00881750086021c000806b004601e4449805c80f3021c08880671f760502035c0b700220ddc0bc817502f6010c04380010dae1b4406584e1007e062405981cb091d01760fd82070045004600880b68087021c8218001008601460188052808740fc2de813f0b760b8c79b90531e6223440178029096a00440ba836106e6094c4494031810e043a016c087006a003c091402b80f638fc2208d70803b01e41798faf1e62055c075400f819e23ac00e80cb1d3a003c2ef806b0d963ebc81a80ae801f003c255401d801e1b5c25581950bbe0394817400f819e18fc39280310086027405080d1001e007436b810f005a007e19b8872803b033c74980430c7e0004019809700e60044068801f001e12fc3928031013a02840668f5d0cba03b403780cb09ae1334011801d03ea0b5c12781cb01220494071811d1216018a00ec0cb01da00041028065038e038c46f801d121604e4272811d00c5007608d8140801f010c31f80010066025c039801101a2007c3928031019e027405080cd1eba1974076805d0a0240bc06980230bd61b5c3688657019601dc31781411e120534081805101c604b4007802b039a097407a80bd003a110473d8e551c22181c062401d828a35fc6bb8d5b07ae007207ac435084e362c6ac8d750c1a031200fc097003e03e4897801081a31c9401880cf0086027405080970c7e00040198e9300e6004405d80d1097e02ac07a84d70bd6008a07ac0ab0486008c36b816b028103463928031019e010c04e80a10c7e0004019805d0a1e40bc3658022814318fc00080330cba03b44758faf1e6201cc02e800d00ce37840a0816b02ce0d140684043819e0004475892500860284097404380863d32050c0cf0cba17ac08a840f00d7028403540e581ca234407a40bd806e11046ca407d817a01f2098c6c70da2020a097c12f088a0e72097d135085a10e4739405d805e038402e412b821e0d34000819a81a30344096802f01761432087c00100463cdc0a7405b80b62e8a049c093021d04a63238515169d011e5d1840300b100460238010823f04cc0084119a1520042024c0490021020e0418010815f02bc008411382320042086c8890021018e03180108213042400840d581aa0042083d115002104162eb801081ff172400840fb849a004207bc67b002103be44e801081db425400840eb9fa60042072cfab002103862ad801081bf162400840db8b160042067c73b0021033639a8010816f1694008409d8b42004204bc59f002102562b0801080f7112c21f8d6a80f3080400288ea80e718d403c40698c2e3c941798286809701a4008807300f6012c87180b5176901ee03d807380e622c4029407b9752014c0088bb70afa006c5a183b90b163b2c85b865f16fa016424f86ab01ce105c227905c80e7060c5d4404b8022006c5a18bb707721bc42c581770ab63eac87184b50096054c24f84a7008e2a6c0738059084211341c78cb7012a02dc07b8b1280d301cc5da80b900d101ce44f801080d3004444480110dca2ea47f980b70cc21dac54d81710ab200842ad855d1746016422784a100f500868698010802f004484a8b13094e01640008017018e037406189f51e0e38840e480730cba0d6c1af8521035e048a00bc011212a2c4c25380590002038c04b80690a42410c171840f00421f5477d8073050e3c9400b406980220004071807f00362b542c18173212a2c4c2b084a700b2113c24f90d300823c9436c891711360a1c0338fdb0f36054c79581a300e601a42324041802215848698bb70dce42545898059004601045d1913300e60272020c0110ac2153c2018825096212cc02085870a121b2c7ed40c98c3a3cc400080c8818b06cc2f3812b205502fe00080e88087000402140ad840a082c02291168153112c2208e848143111c21684391afd027632e81228087010c075409b8776113c187409180020272043c4a70021021600080ea80fb35342208dd880ef01dc6c484271b2d01de21a84411cf101ae03582611b0101ae220832280d301a40cb84411aa901a62208d4a808f1c942d088cc808329641848a5900822f745e68551008e00943448561114e2c8c1c2876b00023ab407786f910821fbc2a8810500b21914201811e80832964023876b0ac2229c783910f221643440c9826900b218a45e6873b0bba3f742018faf006e44a4323403d8f360042014d0e3002100060298011000200f40238011094e42dc014866d00d6024404d904500d2) (ReplayFast.packedGroup 5 0x35a005c08700b20184025800b000a00540098ba30a9e011c2278ad50b0605cc330849f00a200f405c8131176a2edc37283bb0036020c354871720ba212c21a87db098a362200dc02f0e4a048482b8714802b00440644013805203dc3658050801700140298011010e00040718837006203643e94005810e00843158011010e000400280df019a043407f81070e421b3c363862d04620d6c1b380fb0232015c024863d0cba3bb447280e30196011400940058c5a00140308011010e0004071903102821f4c7dd834d01b2017c01b819f01ce0f741eb802d001600d431f80970da202d400a86470a2a006c08480c10216047200dc63f00c2039c04382411a6e01340d4821f0d8205540768918802b3c2425d84f7009900262058243081e02ac065811f003d00160088001000a038c06180690012006c029800f8022000407180870fa63eec1a683e301b2005406981cd07ba00d400782548037004400080050c5a022c07180c300d2002401c8061010e05040e287d31f760d34085811301e202b405183a504fa079401784bb0581002600085b5004d00160308bb7000218b40028883043a14f2002c0610dce005c54d801d000a030c063801b000201a404381410fa63eec1a680f1004604c40b0400580c2021c02c8005007a00240278b13175200943278ba2804701840438bb502821f4c08583e301b2009402d868900ed007600080e30023021c24f800100fe037402180110ae2037c06d802f012e0074865819f006a0f74030805915aa05cc227804100c6050401182870fa63eec0f381e50575008e00880db0086037c017801d219600040cf8097006a008c1ee808700c2127c03f857100b2113c56a81730082018c5d48417176e0eec06e86611dfa3bec82e836d12521e0a011c011008600bc00e90cb012e00d4000819f07ba037c06e86130c3200dc143806101cd00760088097005e036c06f804301ba0004015802300660f747f3891700c22b545a180e700f90046008809d01c20254021808700ba007402a8034803b018401f801100ba038404a8087003a01560938140803b007402e809d01c2025404080430002067c09183dd176a016c37980770a2a1b543638071175100fe02e804301ba000400d8ff3034203bc06b903500a9007602e80810086037404380010202018401f801b1fe6007402ac19f014e00da01fc081010e1974047809900ba018407080950a8a010c03f849f000200fc81a819f07ba2ed402c80471536016c56a86e502e205042c1844f104a092c2598ba8807f3eec02940338152052a008c011010e413400080730086012439280330046048c36580610dae)) (q (ReplayFast.packedGroup 3 0x240ca80b100021b5c0448052800f03840039052801700140588053001a0014000800b0dae0222006c0050bbd002e00280be80130014000803b005e0292002c05d000a021c2f780d90fa60022002c005001a004a002c005001a005402886d70c5a184c06a8efd06da002c00880870002038c06580c7018609fc1408039040a05041728045001e445a00ac00501ae003406680138016000401a83dd033d003600a8004801701840258ad50b06127c0438059089e0014330800b1752105c24a87f502e600345db80d70dce0eec82e801709e22a6c2ab87da801b015c0c1400b800a0044000800b0032003405c80e309ca) (ReplayFast.packedGroup 0 0xc002800101d2002c0028085000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27665 : (runProg 6 (evenMask 217) (s27665,get4 s27665 0) p27665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h36 h39 h44 h56 h68 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1030 84),(R Z4954 u12 12),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1712,(R Z5982 u68 68),Z1712,Z1712⟩,⟨Z2575,Z7369,Z2575,Z2575⟩⟩,⟨⟨Z255,(R Z4086 u12 12),Z255,Z255⟩,⟨Z1194,(R (R Z5111 u56 56) u120 120),Z1194,Z1194⟩,⟨Z1969,Z6230,Z1969,Z1969⟩,⟨(R u113 Z2934 113),Z7743,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,Z4534,Z478,Z478⟩,⟨Z1375,(R (R Z5439 u56 56) u120 120),Z1375,Z1375⟩,⟨Z2231,Z6562,Z2231,Z2231⟩,Z3205⟩,⟨⟨(R u16 Z685 16),(R Z4802 u8 8),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u29 Z1503 29),Z5673,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6840 u68 68),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3816,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1091,(R Z4978 u12 12),Z1091,Z1091⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6018 u68 68),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2615 113),Z7559,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z289,(R (R Z4174 u56 56) u120 120),Z289,Z289⟩,⟨(R u84 Z1233 84),Z5158,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u39 (R u36 Z2031 36) 39),Z6372,(R u39 (R u36 Z2031 36) 39),(R u39 (R u36 Z2031 36) 39)⟩,⟨(R u124 Z2987 124),Z7816,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z503,Z4671,Z503,Z503⟩,⟨Z1414,Z5493,Z1414,Z1414⟩,⟨(R u45 Z2301 45),Z6626,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3261⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4834 u8 8) u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1535 93),Z5732,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2475,(R Z6862 u68 68),Z2475,Z2475⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,(R Z5007 u12 12),Z1128,Z1128⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6078,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2743,Z7651,Z2743,Z2743⟩⟩,⟨⟨Z328,Z4319,Z328,Z328⟩,⟨Z1304,(R (R Z5231 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2136,Z6434,Z2136,Z2136⟩,Z3038⟩,⟨⟨Z541,(R (R Z4734 u8 8) u12 12),Z541,Z541⟩,⟨(R u84 Z1453 84),Z5536,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2326 109),(R Z6721 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z883,(R Z4858 u8 8),Z883,Z883⟩,⟨(R u93 Z1582 93),Z5801,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z7011,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4006 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,(R Z5050 u12 12),Z1155,Z1155⟩,⟨Z1945,Z6148,Z1945,Z1945⟩,⟨Z2787,Z7708,Z2787,Z2787⟩⟩,⟨⟨Z395,(R (R Z4408 u56 56) u120 120),Z395,Z395⟩,⟨Z1343,Z5296,Z1343,Z1343⟩,⟨(R Z2183 u108 108),Z6496,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z564,(R Z4759 u8 8),Z564,Z564⟩,⟨(R u93 Z1487 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),(R Z6805 u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3357⟩,⟨⟨(R Z959 u20 20),(R Z4907 u12 12),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1647,Z5862,Z1647,Z1647⟩,⟨(R u49 Z2528 49),Z7207,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R Z4960 u12 12),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1756,(R Z5990 u68 68),Z1756,Z1756⟩,⟨(R u49 Z2587 49),Z7493,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z269 u8 8),(R (R (R Z4106 u12 12) u56 56) u120 120),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1198,Z5121,Z1198,Z1198⟩,⟨Z1975,Z6274,Z1975,Z1975⟩,⟨Z2965,Z7767,Z2965,Z2965⟩⟩,⟨⟨Z486,(R (R Z4540 u56 56) u120 120),Z486,Z486⟩,⟨Z1383,Z5448,Z1383,Z1383⟩,⟨(R Z2236 u108 108),Z6572,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3209⟩,⟨⟨Z715,(R Z4812 u8 8),Z715,Z715⟩,⟨(R u29 Z1507 29),(R (R Z5689 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),(R Z6845 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1099,(R Z4985 u12 12),Z1099,Z1099⟩,⟨(R u36 Z1821 36),(R Z6025 u68 68),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7588,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z293,Z4195,Z293,Z293⟩,⟨Z1241,(R (R Z5179 u56 56) u120 120),Z1241,Z1241⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6386,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z2999,Z7846,Z2999,Z2999⟩⟩,⟨⟨Z508,Z4691,Z508,Z508⟩,⟨Z1440,(R (R Z5499 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z6660,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3268⟩,⟨⟨(R u16 Z780 16),(R Z4840 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1554 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6875 u68 68),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1135,(R Z5023 u12 12),Z1135,Z1135⟩,⟨(R u36 Z1837 36),Z6090,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2768,Z7661,Z2768,Z2768⟩⟩,⟨⟨Z334,Z4343,Z334,Z334⟩,⟨Z1315,(R (R Z5243 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2146,Z6454,Z2146,Z2146⟩,(R u124 Z3082 124)⟩,⟨⟨Z545,(R (R Z4739 u8 8) u12 12),Z545,Z545⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5555 u56 56) u120 120),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2331 45),(R Z6739 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3319⟩,⟨⟨Z908,(R Z4875 u8 8),Z908,Z908⟩,⟨(R u93 Z1592 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z7033,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4027 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1165,(R (R Z5069 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1949,Z6166,Z1949,Z1949⟩,⟨Z2831,Z7726,Z2831,Z2831⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z4447,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1354,(R (R Z5308 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2187,Z6517,Z2187,Z2187⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4770 u8 8),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),(R Z6817 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3382⟩,⟨⟨(R u84 Z971 84),(R Z4916 u12 12),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1655 u80 80),Z5935,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),Z7247,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R Z4966 u12 12),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1762 u100 100),(R Z5998 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2591 49),Z7522,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z277,(R Z4119 u12 12),Z277,Z277⟩,⟨Z1203,Z5132,Z1203,Z1203⟩,⟨(R u39 Z1993 39),Z6354,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2972 u60 60),Z7787,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z492,Z4599,Z492,Z492⟩,⟨Z1402,Z5458,Z1402,Z1402⟩,⟨(R Z2240 u108 108),Z6586,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3233⟩,⟨⟨(R Z721 u80 80),(R Z4819 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),Z5696,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),(R Z6850 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3857,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R Z4993 u12 12),Z1108,Z1108⟩,⟨(R u36 Z1825 36),Z6030,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2682 49),Z7625,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z297,Z4219,Z297,Z297⟩,⟨(R u29 Z1255 29),(R (R Z5188 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z6398,Z2083,Z2083⟩,(R u124 Z3028 124)⟩,⟨⟨Z512,(R (R Z4696 u56 56) u120 120),Z512,Z512⟩,⟨Z1445,(R (R Z5517 u56 56) u120 120),Z1445,Z1445⟩,⟨(R u109 Z2318 109),Z6674,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3293⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R Z4847 u8 8),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u29 Z1564 29),Z5745,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),Z6909,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,(R Z5036 u12 12),Z1142,Z1142⟩,⟨(R u109 Z1905 109),Z6102,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,Z7681,Z2778,Z2778⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4356 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1322,Z5257,Z1322,Z1322⟩,⟨Z2156,Z6464,Z2156,Z2156⟩,(R u124 Z3089 124)⟩,⟨⟨Z550,(R (R (R (R Z4747 u8 8) u12 12) u56 56) u120 120),Z550,Z550⟩,⟨(R u29 Z1472 29),Z5571,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),(R Z6755 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3335⟩,⟨⟨(R u84 Z925 84),(R (R (R Z4890 u8 8) u56 56) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1604,Z5842,Z1604,Z1604⟩,⟨(R u113 Z2517 113),Z7114,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4047 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1171,Z5093,Z1171,Z1171⟩,⟨Z1957,Z6193,Z1957,Z1957⟩,⟨(R (R Z2838 u103 103) u120 120),Z7733,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4471,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z5420,Z1358,Z1358⟩,⟨(R u44 Z2192 44),Z6534,(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3158⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4777 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R Z6823 u68 68),Z2382,Z2382⟩,Z3427⟩,⟨⟨Z988,(R Z4924 u12 12),Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5962 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z7285,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),(R Z4972 u12 12),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 (R u36 Z1771 36) 39),(R Z6010 u68 68),(R u39 (R u36 Z1771 36) 39),(R u39 (R u36 Z1771 36) 39)⟩,⟨(R u113 Z2605 113),Z7538,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z4148,Z285,Z285⟩,⟨(R u84 Z1228 84),Z5142,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z2001 39),Z6364,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2983 124),Z7793,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z499,Z4619,Z499,Z499⟩,⟨Z1409,(R (R Z5477 u56 56) u120 120),Z1409,Z1409⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6600,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3254⟩,⟨⟨Z750,(R Z4825 u8 8),Z750,Z750⟩,⟨(R u93 Z1531 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z6854 u68 68),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1117,(R Z5001 u12 12),Z1117,Z1117⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6054,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2719 113),Z7640,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z314,(R (R Z4238 u56 56) u120 120),Z314,Z314⟩,⟨(R u93 Z1286 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z6416,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3032 124)⟩,⟨⟨(R Z535 u12 12),(R (R Z4718 u56 56) u120 120),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u124 Z1449 124),(R (R Z5528 u56 56) u120 120),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2322 109),Z6685,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3300⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4853 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z5752,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),Z6971,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3983 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,(R (R (R Z5043 u12 12) u56 56) u120 120),Z1146,Z1146⟩,⟨Z1924,Z6122,Z1924,Z1924⟩,⟨(R Z2782 u120 120),Z7696,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4379,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1330,Z5278,Z1330,Z1330⟩,⟨Z2172,Z6482,Z2172,Z2172⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z557,(R Z4753 u8 8),Z557,Z557⟩,⟨(R u29 Z1483 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),(R Z6796 u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3351⟩,⟨⟨Z953,(R (R (R Z4900 u8 8) u56 56) u120 120),Z953,Z953⟩,⟨Z1624,Z5852,Z1624,Z1624⟩,⟨(R u49 Z2523 49),Z7133,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4067 u12 12),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1184,Z5100,Z1184,Z1184⟩,⟨Z1963,Z6212,Z1963,Z1963⟩,⟨(R u113 Z2921 113),Z7738,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4527,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1363,(R (R Z5427 u56 56) u120 120),Z1363,Z1363⟩,⟨Z2204,Z6548,Z2204,Z2204⟩,Z3181⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4782 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),Z5656,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),(R Z6834 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3456⟩,⟨⟨(R u84 Z1022 84),(R Z4935 u12 12),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5974 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z7335,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1033 84),(R Z4955 u12 12),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u36 Z1723 36),(R Z5984 u68 68),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2576 49),Z7376,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z264,(R Z4095 u12 12),Z264,Z264⟩,⟨Z1195,Z5113,Z1195,Z1195⟩,⟨Z1971,Z6238,Z1971,Z1971⟩,⟨Z2942,Z7747,Z2942,Z2942⟩⟩,⟨⟨(R Z482 u12 12),Z4536,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1380,Z5441,Z1380,Z1380⟩,⟨Z2232,Z6566,Z2232,Z2232⟩,Z3206⟩,⟨⟨(R u16 Z686 16),(R Z4804 u8 8),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u29 Z1504 29),Z5674,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6842 u68 68),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,(R Z4980 u12 12),Z1095,Z1095⟩,⟨(R Z1815 u100 100),(R Z6020 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2616 113),Z7563,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,(R (R Z4175 u56 56) u120 120),Z290,Z290⟩,⟨Z1235,Z5159,Z1235,Z1235⟩,⟨(R u39 Z2032 39),Z6378,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2988 124),Z7835,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z504,(R (R Z4678 u56 56) u120 120),Z504,Z504⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5495 u56 56) u120 120),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2305 45),Z6628,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3263⟩,⟨⟨(R Z773 u80 80),(R Z4836 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6869 u68 68),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1131,(R (R (R Z5008 u12 12) u56 56) u120 120),Z1131,Z1131⟩,⟨(R u36 Z1834 36),Z6080,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2752,Z7652,Z2752,Z2752⟩⟩,⟨⟨Z329,Z4327,Z329,Z329⟩,⟨Z1307,Z5233,Z1307,Z1307⟩,⟨(R u44 Z2138 44),Z6446,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3051⟩,⟨⟨Z542,(R (R Z4736 u8 8) u12 12),Z542,Z542⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5538 u56 56) u120 120),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2328 109),(R Z6722 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z904 u20 20),(R Z4869 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1583 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),Z7013,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4008 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,(R (R (R Z5052 u12 12) u56 56) u120 120),Z1158,Z1158⟩,⟨Z1946,Z6150,Z1946,Z1946⟩,⟨Z2805,Z7710,Z2805,Z2805⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z4422,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1345,(R (R Z5299 u56 56) u120 120),Z1345,Z1345⟩,⟨(R Z2184 u108 108),Z6500,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z594,(R (R (R Z4764 u8 8) u56 56) u120 120),Z594,Z594⟩,⟨(R u93 Z1488 93),Z5601,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),(R Z6808 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3373⟩,⟨⟨(R Z960 u20 20),(R Z4908 u12 12),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1650,(R (R Z5864 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u49 Z2529 49),Z7233,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R Z1040 u68 68) 84),(R (R (R Z4962 u12 12) u56 56) u120 120),(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨(R Z1759 u100 100),(R Z5992 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2588 49),Z7501,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4107 u12 12) u56 56) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1199,(R (R Z5123 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u39 Z1983 39),Z6290,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2969 u60 60),Z7770,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z488,Z4550,Z488,Z488⟩,⟨Z1386,(R (R Z5450 u56 56) u120 120),Z1386,Z1386⟩,⟨(R Z2237 u108 108),Z6578,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3211⟩,⟨⟨(R Z718 u80 80),(R Z4813 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),Z5691,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),(R Z6846 u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3850,Z35,Z35⟩,⟨Z1101,(R (R (R Z4987 u12 12) u56 56) u120 120),Z1101,Z1101⟩,⟨(R u36 Z1822 36),(R Z6026 u68 68),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7596,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z294,Z4203,Z294,Z294⟩,⟨(R u84 Z1244 84),Z5181,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6388,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z3018,Z7848,Z3018,Z3018⟩⟩,⟨⟨Z509,(R (R Z4693 u56 56) u120 120),Z509,Z509⟩,⟨Z1442,(R (R Z5504 u56 56) u120 120),Z1442,Z1442⟩,⟨(R u109 Z2315 109),Z6664,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3274⟩,⟨⟨(R u16 Z781 16),(R Z4842 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1555 29),Z5741,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6876 u68 68),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3538⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3882,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1137,(R (R (R Z5025 u12 12) u56 56) u120 120),Z1137,Z1137⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6094,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2769,Z7662,Z2769,Z2769⟩⟩,⟨⟨Z340,Z4347,Z340,Z340⟩,⟨Z1316,Z5245,Z1316,Z1316⟩,⟨(R u44 Z2150 44),Z6458,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z3083 124)⟩,⟨⟨Z546,(R (R Z4740 u8 8) u12 12),Z546,Z546⟩,⟨(R u124 Z1458 124),Z5557,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2332 45),(R Z6743 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3320⟩,⟨⟨(R u84 Z920 84),(R (R (R Z4885 u8 8) u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1593 93),(R (R Z5813 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z7035,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3574⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R Z4034 u8 8) u56 56) u120 120),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1167,Z5089,Z1167,Z1167⟩,⟨Z1950,Z6168,Z1950,Z1950⟩,⟨(R (R Z2834 u103 103) u120 120),Z7728,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R (R Z4454 u56 56) u120 120),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1355,(R (R Z5309 u56 56) u120 120),Z1355,Z1355⟩,⟨(R Z2188 u108 108),Z6529,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z4771 u8 8),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1492 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2364 109),(R Z6819 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3413⟩,⟨⟨(R u84 Z972 84),(R (R (R Z4917 u12 12) u56 56) u120 120),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1656 u80 80),(R Z5954 u68 68),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2549 113),Z7264,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1065,(R Z4967 u12 12),Z1065,Z1065⟩,⟨Z1763,(R Z6000 u68 68),Z1763,Z1763⟩,⟨(R u113 Z2602 113),Z7523,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,Z4124,Z281,Z281⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5134 u56 56) u120 120),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u39 Z1996 39),Z6358,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2973 124),Z7789,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z496,(R (R Z4606 u56 56) u120 120),Z496,Z496⟩,⟨Z1406,(R (R Z5460 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u44 Z2243 44),Z6590,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3234⟩,⟨⟨Z722,(R Z4821 u8 8),Z722,Z722⟩,⟨(R u93 Z1528 93),Z5697,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,(R Z6851 u68 68),Z2435,Z2435⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,(R Z4996 u12 12),Z1111,Z1111⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6034,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2708 113),Z7633,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z298,Z4227,Z298,Z298⟩,⟨(R u29 Z1266 29),(R (R Z5189 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2084 45),Z6400,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3029 124)⟩,⟨⟨Z524,(R (R Z4714 u56 56) u120 120),Z524,Z524⟩,⟨(R u124 Z1446 124),Z5521,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2319 109),Z6678,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3294⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4848 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z5746,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),Z6931,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1143,(R (R (R Z5038 u12 12) u56 56) u120 120),Z1143,Z1143⟩,⟨(R u109 Z1906 109),Z6114,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,Z7684,Z2779,Z2779⟩⟩,⟨⟨(R Z349 u103 103),Z4367,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1323,Z5262,Z1323,Z1323⟩,⟨Z2161,Z6470,Z2161,Z2161⟩,(R u124 Z3091 124)⟩,⟨⟨Z551,(R (R Z4749 u8 8) u12 12),Z551,Z551⟩,⟨(R u29 Z1473 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),(R Z6763 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3337⟩,⟨⟨Z926,(R (R (R Z4894 u8 8) u56 56) u120 120),Z926,Z926⟩,⟨Z1606,(R (R Z5843 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2518 113),Z7123,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4054 u12 12),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1172,Z5096,Z1172,Z1172⟩,⟨Z1960,Z6194,Z1960,Z1960⟩,⟨(R Z2839 u103 103),Z7735,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4479,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,Z5422,Z1359,Z1359⟩,⟨(R u44 Z2197 44),Z6536,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3169⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4778 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R Z6828 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3451⟩,⟨⟨(R u84 Z1017 84),(R Z4926 u12 12),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5964 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z7291,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),(R Z4973 u12 12),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 (R u36 Z1772 36) 39),(R Z6012 u68 68),(R u39 (R u36 Z1772 36) 39),(R u39 (R u36 Z1772 36) 39)⟩,⟨(R u113 Z2612 113),Z7540,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z286,Z4167,Z286,Z286⟩,⟨Z1229,(R (R Z5144 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u39 Z2002 39),Z6366,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2984 124),Z7795,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z500,(R (R Z4658 u56 56) u120 120),Z500,Z500⟩,⟨Z1410,Z5479,Z1410,Z1410⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),Z6606,(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,Z3258⟩,⟨⟨Z767,(R Z4827 u8 8),Z767,Z767⟩,⟨(R u93 Z1532 93),Z5718,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z6855 u68 68),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,(R Z5003 u12 12),Z1119,Z1119⟩,⟨(R u36 Z1830 36),Z6058,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2720 113),Z7642,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z317,(R (R Z4239 u56 56) u120 120),Z317,Z317⟩,⟨(R u93 Z1287 93),Z5223,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6428,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z536 u12 12),(R (R Z4719 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u84 Z1450 84),Z5531,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2323 109),Z6688,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4854 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),Z5796,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z6988,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3991 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1147,(R Z5045 u12 12),Z1147,Z1147⟩,⟨Z1934,Z6130,Z1934,Z1934⟩,⟨(R Z2783 u120 120),Z7697,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z382,(R (R Z4405 u56 56) u120 120),Z382,Z382⟩,⟨Z1332,(R (R Z5281 u56 56) u120 120),Z1332,Z1332⟩,⟨Z2179,Z6486,Z2179,Z2179⟩,(R u124 Z3100 124)⟩,⟨⟨Z559,(R Z4754 u8 8),Z559,Z559⟩,⟨(R u93 Z1484 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R Z6797 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3352⟩,⟨⟨Z954,(R Z4903 u8 8),Z954,Z954⟩,⟨(R u16 Z1625 16),(R (R Z5853 u56 56) u120 120),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2524 49),Z7136,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4075 u12 12),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1190,Z5103,Z1190,Z1190⟩,⟨Z1966,Z6214,Z1966,Z1966⟩,⟨(R u113 Z2927 113),Z7739,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z455,Z4528,Z455,Z455⟩,⟨Z1368,Z5434,Z1368,Z1368⟩,⟨Z2205,Z6550,Z2205,Z2205⟩,Z3182⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4799 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,Z5657,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6835 u68 68),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3458⟩,⟨⟨(R u84 Z1024 84),(R Z4936 u12 12),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5976 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z7338,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 (R Z1036 u68 68) 84),(R Z4957 u12 12),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1737,(R Z5986 u68 68),Z1737,Z1737⟩,⟨(R u49 Z2579 49),Z7390,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,(R Z4099 u12 12),Z267,Z267⟩,⟨Z1196,Z5114,Z1196,Z1196⟩,⟨Z1972,Z6260,Z1972,Z1972⟩,⟨Z2946,Z7758,Z2946,Z2946⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4538 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1381,Z5442,Z1381,Z1381⟩,⟨Z2234,Z6568,Z2234,Z2234⟩,Z3207⟩,⟨⟨Z696,(R Z4806 u8 8),Z696,Z696⟩,⟨(R u29 Z1505 29),(R (R Z5676 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),(R Z6843 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1096,(R Z4982 u12 12),Z1096,Z1096⟩,⟨(R Z1817 u103 103),(R Z6022 u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z7570,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z291,Z4187,Z291,Z291⟩,⟨(R u84 Z1238 84),(R (R Z5161 u56 56) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u39 (R u36 Z2035 36) 39),Z6380,(R u39 (R u36 Z2035 36) 39),(R u39 (R u36 Z2035 36) 39)⟩,⟨Z2991,Z7844,Z2991,Z2991⟩⟩,⟨⟨Z506,(R (R Z4679 u56 56) u120 120),Z506,Z506⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5497,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2312 45),Z6654,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3264⟩,⟨⟨(R Z774 u80 80),(R Z4837 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1552,Z5736,Z1552,Z1552⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6873 u68 68),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,(R Z5010 u12 12),Z1133,Z1133⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6082,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2754,Z7654,Z2754,Z2754⟩⟩,⟨⟨Z331,Z4334,Z331,Z331⟩,⟨Z1309,Z5234,Z1309,Z1309⟩,⟨(R u44 Z2139 44),Z6448,(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u124 Z3079 124)⟩,⟨⟨Z543,(R (R Z4737 u8 8) u12 12),Z543,Z543⟩,⟨(R u124 Z1455 124),Z5540,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2329,(R Z6730 u68 68),Z2329,Z2329⟩,Z3317⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4872 u8 8) u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1590 93),Z5806,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z7027,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4015 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,(R (R (R Z5053 u12 12) u56 56) u120 120),Z1160,Z1160⟩,⟨Z1947,Z6154,Z1947,Z1947⟩,⟨(R u39 Z2807 39),Z7711,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4427,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1350,Z5301,Z1350,Z1350⟩,⟨(R Z2185 u108 108),Z6512,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4766 u8 8),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1489 93),Z5602,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),(R Z6809 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3375⟩,⟨⟨(R u84 Z967 84),(R Z4910 u12 12),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1653 u80 80),(R (R Z5865 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2530 49),Z7240,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 (R Z1041 u68 68) 84),(R Z4964 u12 12),(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R Z1760 u100 100),(R Z5994 u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2589 49),Z7514,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z275,(R (R (R Z4108 u12 12) u56 56) u120 120),Z275,Z275⟩,⟨Z1200,Z5126,Z1200,Z1200⟩,⟨(R u39 Z1984 39),Z6350,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2970 u60 60),Z7775,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z489,Z4551,Z489,Z489⟩,⟨Z1394,Z5455,Z1394,Z1394⟩,⟨(R Z2238 u108 108),Z6580,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3216⟩,⟨⟨(R Z719 u80 80),(R Z4815 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1509 29),Z5692,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),(R Z6847 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R Z4989 u12 12),Z1105,Z1105⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6027 u68 68),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7604,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z295,Z4211,Z295,Z295⟩,⟨(R Z1251 u120 120),Z5182,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6392,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R Z3023 u60 60)⟩,⟨⟨Z510,(R (R Z4694 u56 56) u120 120),Z510,Z510⟩,⟨(R u124 Z1443 124),(R (R Z5505 u56 56) u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2316 109),Z6668,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3280⟩,⟨⟨(R u16 Z787 16),(R Z4844 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1556 29),Z5742,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),(R Z6877 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3539⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1139,(R Z5027 u12 12),Z1139,Z1139⟩,⟨Z1871,Z6098,Z1871,Z1871⟩,⟨Z2770,Z7663,Z2770,Z2770⟩⟩,⟨⟨Z343,(R (R Z4354 u56 56) u120 120),Z343,Z343⟩,⟨Z1317,Z5249,Z1317,Z1317⟩,⟨(R u44 Z2151 44),Z6460,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z3085 124)⟩,⟨⟨Z547,(R (R Z4742 u8 8) u12 12),Z547,Z547⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5566,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2333 45),(R Z6744 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3325⟩,⟨⟨(R u84 Z921 84),(R Z4887 u8 8),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1594 93),(R (R Z5839 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z7110,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z4035 u8 8) u56 56) u120 120),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1169,Z5090,Z1169,Z1169⟩,⟨Z1951,Z6182,Z1951,Z1951⟩,⟨(R (R Z2836 u103 103) u120 120),Z7729,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4455 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,Z5312,Z1356,Z1356⟩,⟨Z2189,Z6530,Z2189,Z2189⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R Z4773 u8 8),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1493 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2365 109),(R Z6820 u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3417⟩,⟨⟨Z979,(R Z4919 u12 12),Z979,Z979⟩,⟨(R Z1657 u80 80),(R Z5956 u68 68),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2550 113),Z7269,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),(R Z4968 u12 12),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R Z6006 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z7530,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,Z4138,Z282,Z282⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5136,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u39 Z1998 39),Z6360,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2975 124),Z7790,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z497,(R (R Z4607 u56 56) u120 120),Z497,Z497⟩,⟨Z1407,Z5462,Z1407,Z1407⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6592,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3235⟩,⟨⟨Z724,(R (R (R Z4822 u8 8) u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1529 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u44 (R u16 Z2442 16) 44),(R Z6852 u68 68),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R (R (R Z4998 u12 12) u56 56) u120 120),Z1114,Z1114⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6046,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2713 113),Z7638,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z299,Z4231,Z299,Z299⟩,⟨(R u29 Z1267 29),Z5192,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2110 109),Z6402,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3030 124)⟩,⟨⟨Z531,(R (R Z4715 u56 56) u120 120),Z531,Z531⟩,⟨(R u84 Z1447 84),Z5525,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2320 109),Z6682,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4850 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2497 49),Z6958,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3974 u8 8) u12 12),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1144,(R Z5040 u12 12),Z1144,Z1144⟩,⟨(R u109 Z1917 109),Z6116,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,Z7688,Z2780,Z2780⟩⟩,⟨⟨(R Z350 u103 103),Z4374,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1327,(R (R Z5264 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2170,Z6472,Z2170,Z2170⟩,(R u124 Z3093 124)⟩,⟨⟨Z555,(R (R Z4750 u8 8) u12 12),Z555,Z555⟩,⟨(R u29 Z1474 29),Z5575,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),(R Z6774 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3339⟩,⟨⟨Z934,(R Z4897 u8 8),Z934,Z934⟩,⟨Z1617,(R (R Z5848 u56 56) u120 120),Z1617,Z1617⟩,⟨(R u113 Z2519 113),Z7124,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4062 u12 12),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1173,Z5097,Z1173,Z1173⟩,⟨Z1961,Z6198,Z1961,Z1961⟩,⟨Z2893,Z7736,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4498 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,Z5424,Z1360,Z1360⟩,⟨(R u44 Z2198 44),Z6538,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3175⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4779 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6829 u68 68),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3452⟩,⟨⟨(R u84 Z1019 84),(R Z4932 u12 12),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5966 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z7312,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3811,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4975 u12 12) u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6014 u68 68),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),Z7543,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z287,Z4170,Z287,Z287⟩,⟨Z1230,Z5146,Z1230,Z1230⟩,⟨(R u39 Z2003 39),Z6368,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2985 124),Z7810,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z501,(R (R Z4659 u56 56) u120 120),Z501,Z501⟩,⟨Z1411,Z5488,Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z6608,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3259⟩,⟨⟨Z768,(R Z4829 u8 8),Z768,Z768⟩,⟨(R u93 Z1533 93),Z5719,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u16 Z2455 16),(R Z6857 u68 68),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1120,(R Z5005 u12 12),Z1120,Z1120⟩,⟨(R u36 Z1831 36),Z6062,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2731,Z7643,Z2731,Z2731⟩⟩,⟨⟨(R u39 Z320 39),Z4251,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1292 93),Z5224,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z6429,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z537 u12 12),(R (R Z4720 u56 56) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1451,Z5533,Z1451,Z1451⟩,⟨(R u109 Z2324 109),Z6700,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4855 u8 8) u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6991,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3996 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,(R Z5046 u12 12),Z1148,Z1148⟩,⟨Z1940,Z6134,Z1940,Z1940⟩,⟨(R Z2784 u120 120),Z7701,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z383,(R (R Z4406 u56 56) u120 120),Z383,Z383⟩,⟨Z1336,Z5283,Z1336,Z1336⟩,⟨Z2180,Z6490,Z2180,Z2180⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z560,(R Z4755 u8 8),Z560,Z560⟩,⟨(R u93 Z1485 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),(R Z6798 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3353⟩,⟨⟨(R Z957 u20 20),(R Z4904 u12 12),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1626 16),(R (R Z5858 u56 56) u120 120),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2526 49),Z7165,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3595⟩⟩,⟨⟨⟨Z244,(R Z4079 u12 12),Z244,Z244⟩,⟨Z1191,Z5108,Z1191,Z1191⟩,⟨Z1967,Z6218,Z1967,Z1967⟩,⟨(R u113 Z2928 113),Z7740,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,Z4531,Z459,Z459⟩,⟨Z1369,Z5436,Z1369,Z1369⟩,⟨Z2215,Z6554,Z2215,Z2215⟩,Z3183⟩,⟨⟨Z671,(R Z4800 u8 8),Z671,Z671⟩,⟨(R u29 Z1501 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),(R Z6838 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3460⟩,⟨⟨(R u84 Z1026 84),(R Z4952 u12 12),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5978 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z7352,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 (R Z1038 u68 68) 84),(R Z4959 u12 12),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨Z1755,(R Z5988 u68 68),Z1755,Z1755⟩,⟨(R u49 Z2586 49),Z7391,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4102 u12 12),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1197,Z5118,Z1197,Z1197⟩,⟨Z1974,Z6272,Z1974,Z1974⟩,⟨Z2952,Z7761,Z2952,Z2952⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4539 u56 56) u120 120),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1382,Z5447,Z1382,Z1382⟩,⟨Z2235,Z6570,Z2235,Z2235⟩,Z3208⟩,⟨⟨Z714,(R (R (R Z4809 u8 8) u56 56) u120 120),Z714,Z714⟩,⟨(R u29 Z1506 29),Z5687,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R Z6844 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,(R Z4984 u12 12),Z1098,Z1098⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z6024 u68 68),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2628,Z7587,Z2628,Z2628⟩⟩,⟨⟨Z292,Z4194,Z292,Z292⟩,⟨(R u84 Z1239 84),(R (R Z5174 u56 56) u120 120),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2071,Z6382,Z2071,Z2071⟩,⟨Z2997,Z7845,Z2997,Z2997⟩⟩,⟨⟨Z507,(R (R Z4680 u56 56) u120 120),Z507,Z507⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5498,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2313 109),Z6658,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3267⟩,⟨⟨Z776,(R Z4838 u8 8),Z776,Z776⟩,⟨Z1553,Z5737,Z1553,Z1553⟩,⟨(R Z2485 u80 80),(R Z6874 u68 68),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1134,(R Z5022 u12 12),Z1134,Z1134⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6086,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R Z2757 u56 56),Z7659,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z332,Z4336,Z332,Z332⟩,⟨Z1311,Z5238,Z1311,Z1311⟩,⟨Z2145,Z6450,Z2145,Z2145⟩,(R u124 Z3080 124)⟩,⟨⟨Z544,(R (R Z4738 u8 8) u12 12),Z544,Z544⟩,⟨(R u84 Z1456 84),Z5541,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2330 45),(R Z6738 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3318⟩,⟨⟨(R Z907 u20 20),(R Z4874 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z7029,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4023 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1161,(R Z5056 u12 12),Z1161,Z1161⟩,⟨Z1948,Z6156,Z1948,Z1948⟩,⟨Z2828,Z7725,Z2828,Z2828⟩⟩,⟨⟨(R Z402 u68 68),Z4442,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1353,(R (R Z5303 u56 56) u120 120),Z1353,Z1353⟩,⟨(R Z2186 u108 108),Z6514,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z4767 u8 8),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1490 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),(R Z6813 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3376⟩,⟨⟨(R u84 Z968 84),(R Z4912 u12 12),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1654,(R (R Z5871 u56 56) u120 120),Z1654,Z1654⟩,⟨(R u49 Z2531 49),Z7243,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,(R Z4965 u12 12),Z1042,Z1042⟩,⟨(R Z1761 u100 100),(R Z5996 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2590 49),Z7521,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z276,(R Z4118 u12 12),Z276,Z276⟩,⟨Z1201,Z5129,Z1201,Z1201⟩,⟨(R u39 Z1987 39),Z6352,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2971,Z7782,Z2971,Z2971⟩⟩,⟨⟨Z491,Z4595,Z491,Z491⟩,⟨Z1396,Z5457,Z1396,Z1396⟩,⟨(R Z2239 u108 108),Z6582,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3232⟩,⟨⟨(R Z720 u80 80),(R Z4817 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),(R Z6848 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3855,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1107,(R Z4990 u12 12),Z1107,Z1107⟩,⟨(R u36 Z1824 36),(R Z6028 u68 68),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2681,Z7611,Z2681,Z2681⟩⟩,⟨⟨Z296,Z4212,Z296,Z296⟩,⟨Z1254,(R (R Z5183 u56 56) u120 120),Z1254,Z1254⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6396,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,(R u124 Z3026 124)⟩,⟨⟨Z511,(R (R Z4695 u56 56) u120 120),Z511,Z511⟩,⟨(R u84 Z1444 84),Z5514,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2317 109),Z6672,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u16 Z793 16),(R (R (R Z4845 u8 8) u56 56) u120 120),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1557 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2492 49),(R Z6882 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R Z5028 u12 12),Z1140,Z1140⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6100,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2777,Z7680,Z2777,Z2777⟩⟩,⟨⟨Z347,(R (R Z4355 u56 56) u120 120),Z347,Z347⟩,⟨Z1321,(R (R Z5254 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u44 Z2152 44),Z6462,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3087 124)⟩,⟨⟨Z548,(R (R Z4744 u8 8) u12 12),Z548,Z548⟩,⟨(R u29 Z1471 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),(R Z6747 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3328⟩,⟨⟨(R u84 Z923 84),(R Z4888 u8 8),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1595 93),Z5841,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2516 113),Z7113,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4036 u8 8) u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1170,Z5091,Z1170,Z1170⟩,⟨Z1954,Z6186,Z1954,Z1954⟩,⟨(R (R Z2837 u103 103) u120 120),Z7731,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4467,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1357,Z5418,Z1357,Z1357⟩,⟨(R u44 Z2191 44),Z6533,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z618,(R Z4775 u8 8),Z618,Z618⟩,⟨(R u93 Z1494 93),Z5641,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2381,(R Z6821 u68 68),Z2381,Z2381⟩,Z3422⟩,⟨⟨Z980,(R Z4920 u12 12),Z980,Z980⟩,⟨(R Z1658 u80 80),(R Z5958 u68 68),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2551 113),Z7271,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),(R Z4970 u12 12),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 (R u36 Z1770 36) 39),(R Z6008 u68 68),(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,⟨(R u113 Z2604 113),Z7531,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z284,Z4142,Z284,Z284⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5137,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u39 Z1999 39),Z6362,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2976 124),Z7792,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z498,(R (R Z4608 u56 56) u120 120),Z498,Z498⟩,⟨Z1408,Z5474,Z1408,Z1408⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6599,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3237⟩,⟨⟨(R u16 Z729 16),(R Z4824 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1530 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u44 (R u16 Z2448 16) 44),(R Z6853 u68 68),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1116,(R Z5000 u12 12),Z1116,Z1116⟩,⟨(R u36 Z1828 36),Z6050,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2714 113),Z7639,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z4234,Z300,Z300⟩,⟨(R u93 Z1281 93),Z5211,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z6410,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3031 124)⟩,⟨⟨(R Z533 u12 12),(R (R Z4716 u56 56) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5527,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2321 109),Z6684,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4852 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2499 49),Z6970,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3978 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1145,(R Z5041 u12 12),Z1145,Z1145⟩,⟨(R Z1920 u103 103),Z6118,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2781 u120 120),Z7692,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z351 u103 103),Z4378,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1329,Z5267,Z1329,Z1329⟩,⟨Z2171,Z6474,Z2171,Z2171⟩,(R u124 Z3096 124)⟩,⟨⟨Z556,(R Z4751 u8 8),Z556,Z556⟩,⟨(R u29 Z1477 29),Z5576,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),(R Z6778 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3341⟩,⟨⟨Z936,(R (R (R Z4899 u8 8) u56 56) u120 120),Z936,Z936⟩,⟨(R u16 Z1623 16),(R (R Z5849 u56 56) u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2521 113),Z7127,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4066 u12 12),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1174,(R (R Z5098 u56 56) u120 120),Z1174,Z1174⟩,⟨Z1962,Z6210,Z1962,Z1962⟩,⟨(R u49 Z2895 49),Z7737,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4519,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,Z5425,Z1362,Z1362⟩,⟨(R u44 Z2199 44),Z6546,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3180⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),Z5654,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),(R Z6830 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3455⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z4933 u12 12) u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5968 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z7332,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1088 93),(R Z4977 u12 12),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6016 u68 68),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2614 113),Z7544,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z288,Z4172,Z288,Z288⟩,⟨(R u84 Z1232 84),Z5147,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2030,Z6370,Z2030,Z2030⟩,⟨(R u124 Z2986 124),Z7811,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z502,(R (R Z4660 u56 56) u120 120),Z502,Z502⟩,⟨Z1413,(R (R Z5490 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2300 45),Z6610,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3260⟩,⟨⟨(R Z771 u80 80),(R Z4831 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2469,(R Z6858 u68 68),Z2469,Z2469⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,(R Z5006 u12 12),Z1124,Z1124⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6066,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2734,Z7646,Z2734,Z2734⟩⟩,⟨⟨(R Z321 u8 8),Z4314,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1293 93),Z5230,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z6430,Z2133,Z2133⟩,(R u124 Z3035 124)⟩,⟨⟨Z539,(R (R Z4733 u8 8) u12 12),Z539,Z539⟩,⟨(R u124 Z1452 124),Z5535,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2325 109),Z6706,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3306⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4857 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5800,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z7008,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3999 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,(R (R (R Z5047 u12 12) u56 56) u120 120),Z1154,Z1154⟩,⟨Z1943,Z6146,Z1943,Z1943⟩,⟨(R Z2786 u120 120),Z7704,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z389,(R (R Z4407 u56 56) u120 120),Z389,Z389⟩,⟨Z1341,(R (R Z5294 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2182,Z6494,Z2182,Z2182⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z562,(R Z4757 u8 8),Z562,Z562⟩,⟨(R u93 Z1486 93),Z5586,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R Z6801 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3355⟩,⟨⟨(R Z958 u20 20),(R Z4906 u12 12),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1628,(R (R Z5859 u56 56) u120 120),Z1628,Z1628⟩,⟨(R u49 Z2527 49),Z7167,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3596⟩⟩,⟨⟨⟨Z247,(R Z4080 u12 12),Z247,Z247⟩,⟨Z1193,Z5109,Z1193,Z1193⟩,⟨Z1968,Z6222,Z1968,Z1968⟩,⟨(R u113 Z2933 113),Z7742,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z465,Z4532,Z465,Z465⟩,⟨Z1374,Z5437,Z1374,Z1374⟩,⟨Z2229,Z6558,Z2229,Z2229⟩,Z3195⟩,⟨⟨(R u16 Z682 16),(R Z4801 u8 8),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1502 29),Z5662,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R Z6839 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3462⟩,⟨⟨(R u84 Z1028 84),(R Z4953 u12 12),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5980 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,Z7361,Z2574,Z2574⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27665 ok27665)
