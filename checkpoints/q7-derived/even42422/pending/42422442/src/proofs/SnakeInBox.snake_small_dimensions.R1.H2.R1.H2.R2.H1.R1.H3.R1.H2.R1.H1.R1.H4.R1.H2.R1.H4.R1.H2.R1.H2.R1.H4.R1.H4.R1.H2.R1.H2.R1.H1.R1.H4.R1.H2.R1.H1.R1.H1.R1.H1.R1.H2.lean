import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32129 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506477) (lf 8781695115361749106744) (lf 57349)) (node (lf 53330676293661) (lf 6641530507245635469328) (lf 53330676293661) (lf 53330676293661)) (node (lf 96716463925156082222497824) (lf 1144037459110920236) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 140752589668560) (lf 127552476479496) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 40134926016521) (lf 3490139) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416805) (lf 117657945423896) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 85221546655756) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 828743699054985236) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 107212584615960) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308936883) (lf 7896017197248293535772) (lf 16308936883) (lf 16308936883)) (node (lf 663625) (lf 127553751547936) (lf 663625) (lf 663625)) (node (lf 69826975162455) (lf 936845484885409824) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1237015) (lf 109962102112296) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 123157516910646) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778333) (lf 1098992668690514000) (lf 778333) (lf 778333)) (node (lf 2105537) (lf 8781695104366632828964) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597579) (lf 3391803) (lf 17181474884) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 123154966773776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 9371810779537410097204) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 90169349013516) (lf 1892515) (lf 1892515))) (node (node (lf 7379382255801213173892) (lf 3309929) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049777679) (lf 7822230218754297856024) (lf 61026049777679) (lf 61026049777679)) (node (lf 876619) (lf 698139315632504846) (lf 876619) (lf 876619)) (node (lf 8523735087) (lf 1153022669609173012) (lf 8523735087) (lf 8523735087))) (node (node (lf 82208726765350394861289480) (lf 878300893853155356) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 134702322573461) (lf 9371864809538799108124) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912656949392) (lf 792724802137096230) (lf 114912656949392) (lf 114912656949392)) (node (lf 140204310323415) (lf 1071971067906097184) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870386017198226) (lf 918829992434565166) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1007677) (lf 139651667968076) (lf 1007677) (lf 1007677)) (node (lf 1827019) (lf 639585916024897544) (lf 1827019) (lf 1827019)) (node (lf 3227913) (lf 108862791794726) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 1153049061244076102) (lf 13221568645)) (node (lf 1035927981531652258) (lf 6715425569931664982032) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713432342661) (lf 8265060184905422045248) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 1153049057351761932) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 3383707) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189365801) (lf 9371909843336049639448) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912724082885) (lf 747682760227078164) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315726417) (lf 7305649325995941199894) (lf 7315726417) (lf 7315726417))) (node (node (lf 936845489248239752) (lf 11677491246) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 30239992635415) (lf 11677319212) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509879316) (lf 1044931880975925296) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140753999134904) (lf 91270471270436) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10330428900450345582600) (lf 1008911880586788928) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1466523) (lf 1144009971319816232) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 140746615422984) (lf 15101304989) (lf 15101304989)) (node (lf 3522833) (lf 8707746005082144538672) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 17181802604) (lf 4765048839)) (node (lf 57727649128485) (lf 6641530511643681980440) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486466154191170060422) (lf 698134917183275016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 101164599672846) (lf 7986798631) (lf 7986798631))) (node (node (lf 7526974222789667537028) (lf 107212047745040) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416572945) (lf 918820090991149084) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436399631) (lf 882790749182656534) (lf 5436399631) (lf 5436399631)) (node (lf 1675403390463279188) (lf 135249997512726) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 86321931657363) (lf 13691805772) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 117659421818926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 1062957274601717828) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093884496544902398014) (lf 8707691955289546227748) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85835946946058649289785356) (lf 1144031966183538774) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564735) (lf 954862082686615596) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 7231916385199915925512) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 1153049059767681072) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 8781541999571487998020) (lf 77978150488493595035746308)) (node (lf 53330676293649) (lf 7822122127965194256400) (lf 53330676293649) (lf 53330676293649)) (node (lf 11806208975238511067168) (lf 8265006131814288850990) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 827427) (lf 135249057988616) (lf 827427) (lf 827427))) (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90673421238059478307651620) (lf 1008889885857480728) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035269) (lf 792710508485935116) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 6493992585651732906004) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 864774695835664408) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 7822239228152575868956) (lf 1482805) (lf 1482805)) (node (lf 663569) (lf 828752501791981604) (lf 663569) (lf 663569)) (node (lf 13798700558169410289718) (lf 1071953475719790624) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447000599) (lf 107214061027372) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 116561118134336) (lf 12416639157) (lf 12416639157)) (node (lf 761883) (lf 15973179502) (lf 761883) (lf 761883)) (node (lf 3187075) (lf 7231916401692590342182) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3350935) (lf 9003074065242245660740) (lf 1089541)) (node (lf 125355399856260) (lf 810727101253877776) (lf 125355399856260) (lf 125355399856260)) (node (lf 1614019) (lf 8265105214304626065460) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1153018271025725452) (lf 1990851) (lf 1990851))) (node (node (lf 900803498022609028) (lf 3457393) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 131403519221931) (lf 7527091320773662916632) (lf 131403519221931) (lf 131403519221931)) (node (lf 1053954476615417994) (lf 747682759824424974) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773452463) (lf 127553281785876) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 97316511015053) (lf 864776894858919964) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702859460773) (lf 9371954881531346681884) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 936839992360697894) (lf 1728595) (lf 1728595)) (node (lf 17249001717) (lf 15972810784) (lf 17249001717) (lf 17249001717))) (node (node (lf 1253401) (lf 918833285130903604) (lf 1253401) (lf 1253401)) (node (lf 1007679) (lf 123159664394326) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 6789068426640514777096) (lf 1663131) (lf 1663131)) (node (lf 3522827) (lf 17181229094) (lf 3522827) (lf 3522827)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 17181573200) (lf 11074183301)) (node (lf 26940786663461) (lf 7084369458605781860368) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 9371909865326282195008) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 936826793187606542) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622121) (lf 95667980976156) (lf 35737416622121) (lf 35737416622121)) (node (lf 130306155323589) (lf 891797948303196180) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657385143260479568) (lf 91269531746326) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14161191059) (lf 12215148598) (lf 14161191059) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 13422362668) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470319301) (lf 140749300785200) (lf 134704470319301) (lf 134704470319301)) (node (lf 1040507) (lf 6789194542823244169252) (lf 1040507) (lf 1040507))) (node (node (lf 101715094446217) (lf 918844288233209928) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575925) (lf 963875879145439272) (lf 4362575925) (lf 4362575925)) (node (lf 1810637) (lf 90169080578056) (lf 1810637) (lf 1810637)) (node (lf 3408153) (lf 114361021104176) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 1153051262549065832) (lf 13355786375)) (node (lf 31339370061833) (lf 7822122132363240767512) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259987013) (lf 792718755695558664) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 127552879132686) (lf 15638257863) (lf 15638257863))) (node (node (lf 918820095555379332) (lf 864770297789153296) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751783057) (lf 810733698323677212) (lf 106114751783057) (lf 106114751783057)) (node (lf 6375923727) (lf 1071941933532561430) (lf 6375923727) (lf 6375923727)) (node (lf 16443662517) (lf 828752495148040224) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339658901) (lf 14362001475) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 105565196386356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617996332616565440534) (lf 936857584546742342) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153061708850118878) (lf 8707745998485074772004) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 85837127663780156267462668) (lf 83572547584016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 900825483422728236) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 1153018270757289992) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326245) (lf 108863999754296) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 8707800059272789360708) (lf 1335429)) (node (lf 303139) (lf 95667175669776) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 9371954891426951331886) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892581) (lf 1153049057083326472) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432583) (lf 3514795) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 918817891967926296) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747652) (lf 936833944040112140) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315693613) (lf 1153011674492731412) (lf 7315693613) (lf 7315693613))) (node (node (lf 44533509398543) (lf 1144021517937393688) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638464533) (lf 7822284264148849655836) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 1044925283906158628) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783975) (lf 140749836845088) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615582834835) (lf 112161125400620) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703129) (lf 112163608428616) (lf 106115288703129) (lf 106115288703129)) (node (lf 680011) (lf 2097307) (lf 680011) (lf 680011)) (node (lf 3326211) (lf 9076590809066900946982) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 127556637229126) (lf 2483134469)) (node (lf 30239724216359) (lf 1143993478645350416) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 8560172032700990390284) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 7822284261949826400280) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 891797947900542990) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017663150) (lf 17181081620) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 114910844559503) (lf 1008913529384468508) (lf 114910844559503) (lf 114910844559503)) (node (lf 9002857885867424759956) (lf 12214255656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 1071947981182058534) (lf 14295916691) (lf 14295916691)) (node (lf 17249001657) (lf 1062977062656868384) (lf 17249001657) (lf 17249001657))) (node (node (lf 18143619768329) (lf 864791194952532022) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564861) (lf 105557411594280) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 82472499068936) (lf 6510321741) (lf 6510321741)) (node (lf 3260685) (lf 7674674293757002055728) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3440973) (lf 1153052360450097232) (lf 1105927)) (node (lf 31339370061863) (lf 9371810759746200797200) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172895966150788) (lf 8265096220299510841420) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 6493992582353198022670) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321394720907) (lf 878285499884830736) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362477615) (lf 109961632350236) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132676) (lf 1071941933398343700) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657384043480219696) (lf 101165136543766) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 15944596496403) (lf 12886237248) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802505339063) (lf 15033172012) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 12349300792) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753864851676) (lf 8560081973902582349860) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 101165338624136) (lf 1008918477656555596) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074909) (lf 1144030862041055272) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 6494001586253917896712) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 127555160834096) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 11208417415) (lf 11208417415)) (node (lf 89462576903014139050622984) (lf 10200907800) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729259986953) (lf 936833943771676680) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 17181032462) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387275) (lf 1008895936393117712) (lf 96216999387275) (lf 96216999387275)) (node (lf 105564995960976) (lf 1008892084880769052) (lf 105564995960976) (lf 105564995960976)) (node (lf 12322920488879407054862) (lf 90170355646496) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443547861) (lf 140748494503968) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136316053) (lf 15033983072) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 117659824472116) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804653068487) (lf 1071965573368102982) (lf 135804653068487) (lf 135804653068487)) (node (lf 1148553160883421374) (lf 9076689887159191650340) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 990895282651873428) (lf 6715299469142098378768) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 1008911876090232876) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457250336) (lf 107761266884616) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 8781587028970692018232) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 129755526299716) (lf 1335431)) (node (lf 1400995) (lf 109960827043856) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151792) (lf 7527136372163099492404) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876131) (lf 792710503452639244) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499205) (lf 3342691) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026184060967) (lf 7895990173451506008088) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476249747592) (lf 1071941932861472780) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307833233612) (lf 96766955749396) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 26940249612301) (lf 89620666974236) (lf 26940249612301) (lf 26940249612301)) (node (lf 93091568025198314593337380) (lf 7527172387765978988572) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724066449) (lf 1071946879522947108) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577781943) (lf 13288128544) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782161559) (lf 123158389325868) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 139651399532616) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 1099009161364930670) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 101166210285606) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 135253218738246) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 918813493921415184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 7527172407557188288576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1153035863212032012) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 7822338305145354944536) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 1062934733740933134) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976881) (lf 10066591766) (lf 7449976881) (lf 7449976881))) (node (node (lf 114910844559497) (lf 1597480) (lf 114910844559497) (lf 114910844559497)) (node (lf 1499191) (lf 14227767336) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 882802294390292528) (lf 1744981) (lf 1744981)) (node (lf 16443580601) (lf 6494001601647080685604) (lf 16443580601) (lf 16443580601))) (node (node (lf 31338296188949) (lf 900825483422752832) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564851) (lf 864786790262095912) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 828737101985218568) (lf 6241755165) (lf 6241755165)) (node (lf 3260687) (lf 8781478938181588418608) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 17181769832) (lf 4764803079)) (node (lf 57728185999399) (lf 85772107743256) (lf 57728185999399) (lf 57728185999399)) (node (lf 118210990497927) (lf 85221547401228) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 8560036925811680657422) (lf 7047274535) (lf 7047274535))) (node (node (lf 112709673787525) (lf 13087408144) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288703017) (lf 123155772080156) (lf 3288703017) (lf 3288703017)) (node (lf 8707854107422429315212) (lf 738675561106538518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 114359276273686) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 13422362691) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 105564793733166) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 936856485035114564) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134156258083004) (lf 1153018272636338212) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1269907) (lf 963886874261880899) (lf 1269907) (lf 1269907)) (node (lf 1581245) (lf 1144009971319816236) (lf 1581245) (lf 1581245)) (node (lf 8523604055) (lf 8560036922513145774088) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 135251742343216) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133852209159) (lf 3359067) (lf 40133852209159) (lf 40133852209159)) (node (lf 15772016811) (lf 105563317338136) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 140747891343368) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 6124994653782087483412) (lf 1908841) (lf 1908841))) (node (node (lf 95667176464522) (lf 878287699444989976) (lf 95667176464522) (lf 95667176464522)) (node (lf 3691421747) (lf 7895990175650529263644) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 107762541953056) (lf 6510223437) (lf 6510223437)) (node (lf 16443547829) (lf 11140382752) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309074) (lf 10939105320) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953542185) (lf 109963377180726) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951382) (lf 13959913552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249067233) (lf 130852890460196) (lf 17249067233) (lf 17249067233))) (node (node (lf 35736342732825) (lf 9371630615761105649680) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325167) (lf 1008922871206674476) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942032) (lf 108860778528776) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375405) (lf 130854232637496) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90119) (lf 3522861) (lf 1153052358839484472) (lf 90119)) (node (lf 35736342700049) (lf 6715317483540607893520) (lf 35736342700049) (lf 35736342700049)) (node (lf 11806208975238779568176) (lf 8264952088618760306734) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589652176) (lf 129751499767816) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 40134926082057) (lf 3539291) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416781) (lf 123155503644696) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 738675560435449868) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 9932374036) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 18143082831885) (lf 878300893584719896) (lf 18143082831885) (lf 18143082831885)) (node (lf 12282388627) (lf 8264952078723155656732) (lf 12282388627) (lf 12282388627)) (node (lf 5436416017) (lf 130852286480416) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 11811553312) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238247673875) (lf 112161125400616) (lf 30238247673875) (lf 30238247673875)) (node (lf 11511056563710483300376) (lf 139650191573046) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 761939) (lf 140751447654427) (lf 761939) (lf 761939)) (node (lf 17248821441) (lf 1153051257985663012) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3473723) (lf 8707908145663846449220) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 139647641436176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 7527172400960118521908) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 8707601870102859120652) (lf 1990891) (lf 1990891))) (node (node (lf 900799099506311300) (lf 3285391) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91277957943850287122169894) (lf 8264952076524132401176) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 614411) (lf 698140415144149006) (lf 614411) (lf 614411)) (node (lf 909359) (lf 107762072190996) (lf 909359) (lf 909359))) (node (node (lf 82209907429036952849072140) (lf 819740898585133084) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101716973625493) (lf 8265096193911231774748) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734800) (lf 828753601303609382) (lf 123159329734800) (lf 123159329734800)) (node (lf 140204310323383) (lf 140751447654432) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7896026202252887867526) (lf 1144009973803499566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 117661971955796) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 6051171642093026263048) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 127554489745446) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 1153052359779008582) (lf 10000375941)) (node (lf 1035923583015338118) (lf 7084360451406527102992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377247941) (lf 7896161332227578953792) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 1153051256375050252) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737416622125) (lf 9371954879332323426328) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082829) (lf 792718756500865044) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315726385) (lf 90170020102166) (lf 7315726385) (lf 7315726385))) (node (node (lf 1543675923) (lf 12080930868) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258023) (lf 12080021548) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308434414017740820) (lf 1062946279485440048) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135256306679992) (lf 8560036937906308562980) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 84122774184073) (lf 1008911876090257472) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 1008905279020367912) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 1153029268558086192) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 17181818990) (lf 9597689991)) (node (lf 31338833158153) (lf 6715317487938654404632) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 85221278220296) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 107761669537806) (lf 6912794663) (lf 6912794663))) (node (node (lf 918813498284261508) (lf 810727102260609040) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362477609) (lf 1008892084880736284) (lf 4362477609) (lf 4362477609)) (node (lf 7449747471) (lf 891797948437413910) (lf 7449747471) (lf 7449747471)) (node (lf 2007283) (lf 17181098006) (lf 2007283) (lf 2007283))) (node (node (lf 99516071190675) (lf 14228414548) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 123156980039726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 1071964473856475204) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544365527102) (lf 8781478931584518651940) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 85837127537679366701088780) (lf 1144037461594194016) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4362592311) (lf 1008905279020367916) (lf 4362592311) (lf 4362592311)) (node (lf 139653010940118) (lf 96766150443016) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227941) (lf 1153051258790969392) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 9002902928456405270596) (lf 1106053)) (node (lf 10625612834976674545680) (lf 9371648630159615164432) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 11806208974138999439392) (lf 8265060175009817395246) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 843843) (lf 17180983304) (lf 843843) (lf 843843))) (node (node (lf 79791760605869319544422404) (lf 3440993) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90673421184014633310388236) (lf 810731499300421656) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455598217) (lf 828747552983023628) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 90169885884436) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 918817891968114712) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579237) (lf 8264961085922410414108) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 882795697320525860) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783987) (lf 140749299908640) (lf 17114783987) (lf 17114783987))) (node (node (lf 47832446984211) (lf 107214463729708) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719513) (lf 117660629778496) (lf 106115288719513) (lf 106115288719513)) (node (lf 778323) (lf 16375832692) (lf 778323) (lf 778323)) (node (lf 3195139) (lf 96768163708966) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3375425) (lf 1153052359644790852) (lf 872488965)) (node (lf 1026919682161262724) (lf 819734300642836496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 9371954894725486215220) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 101164465455116) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 7896026202248525037592) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 792718756098211854) (lf 1679437) (lf 1679437)) (node (lf 139654017663206) (lf 129752305074196) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 114908697059469) (lf 954870333855924252) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322458773) (lf 360488) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 11141341222) (lf 5839167571) (lf 5839167571)) (node (lf 16577896681) (lf 16375513120) (lf 16577896681) (lf 16577896681))) (node (node (lf 18143619768341) (lf 918841538447507508) (lf 18143619768341) (lf 18143619768341)) (node (lf 417835) (lf 139652339056726) (lf 417835) (lf 417835)) (node (lf 999920077649821850) (lf 81372987424776) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3178765) (lf 1153052357631524902) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 8781695128555888640080) (lf 13221666949)) (node (lf 31338833174565) (lf 7527136352371890192400) (lf 31338833174565) (lf 31338833174565)) (node (lf 7822338331541218279556) (lf 9371864833728054919240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 9529720846) (lf 15906676901) (lf 15906676901))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189333009) (lf 98966515908636) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912724033677) (lf 936833944576983060) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577299093589848621104) (lf 6789194535126662774806) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 14161207443) (lf 12214362166) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 13690830892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 882806692436803640) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007731) (lf 7231916400593078714404) (lf 1007731) (lf 1007731))) (node (node (lf 84122707067016) (lf 954875276826345539) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575917) (lf 1008911876090232872) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 8560027915313891016712) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 8560226095687728234544) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3490133) (lf 1153052362060709992) (lf 10134610055)) (node (lf 57728186064937) (lf 7895909108658213191704) (lf 57728186064937) (lf 57728186064937)) (node (lf 40136939708425) (lf 828747552714588168) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 129751902421006) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 954842291477438480) (lf 1171471) (lf 1171471)) (node (lf 105564995960976) (lf 918820090991181852) (lf 105564995960976) (lf 105564995960976)) (node (lf 7449665551) (lf 140747554906134) (lf 7449665551) (lf 7449665551)) (node (lf 2007269) (lf 11006148640) (lf 2007269) (lf 2007269))) (node (node (lf 117108525703317) (lf 14362894422) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 109963242962996) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 13288824902) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153061708850118846) (lf 108862657576996) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 103914386137229) (lf 684626310882066448) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341879) (lf 918839882200645676) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600452128) (lf 7231952413996934955016) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162407) (lf 1153030368606601272) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 8781587035567761784900) (lf 1597573)) (node (lf 319523) (lf 98965710602256) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 7527091336166825705524) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925349) (lf 639588115048153100) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499207) (lf 3539297) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941189349415) (lf 954846689523761176) (lf 26941189349415) (lf 26941189349415)) (node (lf 936859236700815496) (lf 10403020812) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315497005) (lf 6494001592850987663380) (lf 7315497005) (lf 7315497005))) (node (node (lf 18143082815497) (lf 10940022812) (lf 18143082815497) (lf 18143082815497)) (node (lf 64325255864357) (lf 7896071240443822080028) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 1062939682415673380) (lf 6510223433) (lf 6510223433)) (node (lf 17114783959) (lf 936856480001851424) (lf 17114783959) (lf 17114783959))) (node (node (lf 118207768879251) (lf 112163272884268) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526453) (lf 116561655005256) (lf 12953526453) (lf 12953526453)) (node (lf 679963) (lf 1062977065811017832) (lf 679963) (lf 679963)) (node (lf 3350935) (lf 1153018272770555942) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 129755660517446) (lf 4630618117)) (node (lf 30239321546759) (lf 783705503087034384) (lf 30239321546759) (lf 30239321546759)) (node (lf 46734412161093) (lf 8265042165009354391606) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 8707745985290935238668) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3309943) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 7896071238244798824472) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 936833944174329870) (lf 59928820162573) (lf 59928820162573)) (node (lf 139654017630382) (lf 9076843000750429503508) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 97316510998665) (lf 1144021518205829148) (lf 97316510998665) (lf 97316510998665)) (node (lf 9002839869819446395028) (lf 12885426216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 1107976778201088038) (lf 16309215443) (lf 16309215443)) (node (lf 16577798329) (lf 140753058463776) (lf 16577798329) (lf 16577798329))) (node (node (lf 31338296188951) (lf 954863182198366262) (lf 31338296188951) (lf 31338296188951)) (node (lf 1548467) (lf 109955994976296) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 738665108095631368) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 101166881374256) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 129757942218856) (lf 1006706695)) (node (lf 26940786663433) (lf 7822338300747308433424) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 9371909871923351961676) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 90169483231246) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787531) (lf 878287698908119056) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288719377) (lf 112160655638556) (lf 3288719377) (lf 3288719377)) (node (lf 8117504253868195217548) (lf 1107970730417373204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 107762206408726) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465171) (lf 12885450816) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 17046683692) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 1044936279022436408) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140753864851644) (lf 8707655926492527198244) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1269787) (lf 1008918473160097859) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 1144037459110920232) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 6789149491433807593480) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 129754184122416) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 95667712540696) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 10402988040) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 1153049057485979662) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387271) (lf 1008885487811190800) (lf 96216999387271) (lf 96216999387271)) (node (lf 105564995960976) (lf 1144000075715149852) (lf 105564995960976) (lf 105564995960976)) (node (lf 12322920488879407022094) (lf 91269867290656) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16443547829) (lf 792724797103849504) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136348821) (lf 17046986878) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558569) (lf 123157382692916) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 1098987171132375110) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105599) (lf 114360215797796) (lf 2105599) (lf 2105599))) (node (node (lf 990895282651873420) (lf 7084234350616960499728) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114341567) (lf 1144019866924613676) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401323032608) (lf 8707745983091911983112) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309863) (lf 1153035866164822072) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 130855037943876) (lf 1597575)) (node (lf 1466531) (lf 112159850332176) (lf 1466531) (lf 1466531)) (node (lf 1153027620231119024) (lf 7822284277342989189172) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925351) (lf 936825693675978764) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370117) (lf 3178857) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060943) (lf 8264925054926368129048) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249731208) (lf 1098963530625744908) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 8560081965106489327636) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 107212853051420) (lf 44533509398541) (lf 44533509398541)) (node (lf 93091568025198314593337364) (lf 7822338307344378200092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556881) (lf 1107975678689460260) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577650871) (lf 13959299104) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145159) (lf 139651063988268) (lf 118209782145159) (lf 118209782145159)) (node (lf 516157) (lf 116561923440716) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 1108016360619688046) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 17181491270) (lf 9463472261)) (node (lf 100617059360903) (lf 954842291477250064) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 7822320312737077985344) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 127552744914956) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 7896125281440327368728) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827885064449117683724) (lf 1071941932995690510) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449944145) (lf 1044917583901622294) (lf 7449944145) (lf 7449944145))) (node (node (lf 792713258540826760) (lf 1335340) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339772698647) (lf 14362001448) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 891809493645049904) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248886969) (lf 6789149506826970382372) (lf 17248886969) (lf 17248886969))) (node (node (lf 31337759285257) (lf 918839882200670272) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 900815587817930792) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 936823494652723208) (lf 15101305045) (lf 15101305045)) (node (lf 3408145) (lf 9076626843361478115376) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543626759) (lf 3408207) (lf 130857722298476) (lf 1543626759)) (node (lf 57727112241161) (lf 702645107438092312) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575462789314) (lf 90170356359204) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 6789194530728616263694) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479126669) (lf 89619861667856) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416605713) (lf 139648446742556) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898083468) (lf 747682760361295894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880243) (lf 127553416003606) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 13423370312) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 109962840309806) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 13153894427) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 7305739405685070168100) (lf 2089087) (lf 2089087))) (node (node (lf 1269899) (lf 1008922871206674499) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 864790088797028396) (lf 12685058205) (lf 12685058205)) (node (lf 1040479) (lf 9002758780282980319240) (lf 1040479) (lf 1040479)) (node (lf 3244321) (lf 17181311024) (lf 3244321) (lf 3244321)))) (node (node (node (lf 40133852209157) (lf 3391835) (lf 40133852209157) (lf 40133852209157)) (node (lf 1053937981793255562) (lf 109961363914776) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12101424440460528091144) (lf 698136016963354636) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7047028777) (lf 6493929535256949604372) (lf 7047028777) (lf 7047028777))) (node (node (lf 95667176464518) (lf 10939990040) (lf 95667176464518) (lf 95667176464518)) (node (lf 3557187603) (lf 8264925057125391384604) (lf 3557187603) (lf 3557187603)) (node (lf 663629) (lf 108862053597216) (lf 663629) (lf 663629)) (node (lf 16443416757) (lf 1044926379994693664) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230218758660702340) (lf 13086588968) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542169) (lf 112162400469046) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108003719927611542) (lf 1044949473161969744) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249067201) (lf 135250937036836) (lf 17249067201) (lf 17249067201))) (node (node (lf 53328528777241) (lf 85771570872336) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 1144030862041055276) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 8781541966586139164680) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391789) (lf 135252279214136) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548871) (lf 3359023) (lf 108864805060676) (lf 548871)) (node (lf 53328528744465) (lf 7084252365015470014480) (lf 53328528744465) (lf 53328528744465)) (node (lf 11806208975238779568160) (lf 8264961095818015064110) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 843877) (lf 130851011411976) (lf 843877) (lf 843877))) (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 139648178307096) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 747682759690207244) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 1071938082556870676) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 819744752580083736) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308953267) (lf 9371756723147742019612) (lf 16308953267) (lf 16308953267)) (node (lf 794705) (lf 747687708499165220) (lf 794705) (lf 794705)) (node (lf 13798732086116386390102) (lf 1044931877552914464) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47830433718291) (lf 116561319460904) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115288719541) (lf 109964048269376) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 15570526312) (lf 761931) (lf 761931)) (node (lf 17248821441) (lf 1153052357497307172) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3506491) (lf 8781695121958818873412) (lf 1597587)) (node (lf 98967120789636) (lf 79167790317584) (lf 98967120789636) (lf 98967120789636)) (node (lf 614467) (lf 7822338320538517733428) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1153011673955860492) (lf 1925315) (lf 1925315))) (node (node (lf 900803497552822404) (lf 3375473) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91277957943850287122169870) (lf 9371756720948718764056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772262603) (lf 85221680873486) (lf 15772262603) (lf 15772262603)) (node (lf 8523735087) (lf 8560172037099036901396) (lf 8523735087) (lf 8523735087))) (node (node (lf 82209907429036952849055752) (lf 878301993364799516) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702591025317) (lf 9371900838335818137628) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329702032) (lf 882796796832153638) (lf 123159329702032) (lf 123159329702032)) (node (lf 140204310192311) (lf 15570108448) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386017198214) (lf 819754099167117364) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516139) (lf 123159530176596) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 6124958618387998687240) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 129753513033766) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 127557308317776) (lf 11074117765)) (node (lf 1035927981061849222) (lf 7822230214356251344912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289221) (lf 9371900858127027437632) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 82472901722126) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189365777) (lf 10469310492) (lf 26941189365777) (lf 26941189365777)) (node (lf 130305886871693) (lf 828747553519894548) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315529777) (lf 1153011674626949142) (lf 7315529777) (lf 7315529777))) (node (node (lf 10134659219) (lf 12080144436) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 12214255660) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 1071953478740197424) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753999036600) (lf 9002758795676143108132) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 101715094462613) (lf 1144019866924638272) (lf 101715094462613) (lf 101715094462613)) (node (lf 855787295240175770) (lf 1008906378532012072) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810645) (lf 6493992579054663139336) (lf 1810645) (lf 1810645)) (node (lf 3277079) (lf 108863462883376) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 17181868148) (lf 10134560903)) (node (lf 57728185999397) (lf 7084252369413516525592) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 738675560167014408) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 108861181181966) (lf 16040927463) (lf 16040927463))) (node (node (lf 918820095555379338) (lf 878300893047848976) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288670225) (lf 1144000075715117084) (lf 3288670225) (lf 3288670225)) (node (lf 5033746447) (lf 10403102742) (lf 5033746447) (lf 5033746447)) (node (lf 16443662517) (lf 747687700647411744) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108257235091) (lf 14227767363) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 139649654702126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1098986071620747332) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457101795695841518534718) (lf 1153022670682914852) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 85837127663781805736280084) (lf 1144037459110920259) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362592303) (lf 1144013269854748716) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 8560081958509419560968) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 1153052358302613552) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 1153030369411907652) (lf 1138821)) (node (lf 10625756950164750401552) (lf 9664004112) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 106115691389105) (lf 8265096203806836424750) (lf 106115691389105) (lf 106115691389105)) (node (lf 942147) (lf 8707908112678497615880) (lf 942147) (lf 942147))) (node (node (lf 79791760605869320014209030) (lf 3473761) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90673421238059478307651596) (lf 819738698689380376) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 882790748511567884) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071986469458493610) (lf 8707601874500905631764) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 26940249612303) (lf 954870333587488792) (lf 26940249612303) (lf 26940249612303)) (node (lf 31339638579221) (lf 7379562406379015110684) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436448841) (lf 891802896575283236) (lf 5436448841) (lf 5436448841)) (node (lf 16577880279) (lf 12348489760) (lf 16577880279) (lf 16577880279))) (node (node (lf 10256632912558071889926) (lf 105564055535660) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953526455) (lf 123158187999296) (lf 12953526455) (lf 12953526455)) (node (lf 778315) (lf 16510050422) (lf 778315) (lf 778315)) (node (lf 3219847) (lf 8560081975002093977638) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 114362497499206) (lf 2483101701)) (node (lf 1026919682161262724) (lf 864770297587630096) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 7527136373262611120182) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1153022669072302092) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 3342709) (lf 2885804043) (lf 2885804043)) (node (lf 97318524477583) (lf 8264961083723387158552) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 828747553117241358) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696983726) (lf 130851816718356) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 97316511015049) (lf 963856087936163868) (lf 97316511015049) (lf 97316511015049)) (node (lf 6936804533563976614036) (lf 11677319208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 1044926383417786406) (lf 14430150867) (lf 14430150867)) (node (lf 16577896633) (lf 16509747232) (lf 16577896633) (lf 16577896633))) (node (node (lf 13745439023113) (lf 954862082686738484) (lf 13745439023113) (lf 13745439023113)) (node (lf 1007659) (lf 139653010145376) (lf 1007659) (lf 1007659)) (node (lf 1810525) (lf 6051207670890045292552) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 7231952435987167510576) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 1153049061915164752) (lf 13221798021)) (node (lf 22542605918217) (lf 7822284257551779889168) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 8265105225299742343240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 140747018076174) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 139651063988259) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719401) (lf 100066027552796) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323533) (lf 10403086356) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260282928) (lf 96767089967126) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 14227767340) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 891813891691561016) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007723) (lf 7305703376888051138596) (lf 1007723) (lf 1007723))) (node (node (lf 101165338640532) (lf 954875284275494988) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575901) (lf 918844280247222312) (lf 4362575901) (lf 4362575901)) (node (lf 1810589) (lf 9002749773083725561864) (lf 1810589) (lf 1810589)) (node (lf 3490073) (lf 8781587024572645507120) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 1153052362329145452) (lf 11208351879)) (node (lf 57727649128457) (lf 9371648634557661675544) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874311) (lf 882790748243132424) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 130851414065166) (lf 16577847527) (lf 16577847527))) (node (node (lf 3154255887) (lf 954870333050617872) (lf 3154255887) (lf 3154255887)) (node (lf 12886352046) (lf 954848888547016732) (lf 12886352046) (lf 12886352046)) (node (lf 12322920488879407054918) (lf 140747891458070) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2007253) (lf 1044925280483049504) (lf 2007253) (lf 2007253))) (node (node (lf 99516071190661) (lf 15033720928) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 112162266251316) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164807) (lf 1044943975603830854) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153061708849987774) (lf 8560181053094384680996) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 846763051944411276) (lf 684626311150501904) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341871) (lf 954868679756480556) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348640) (lf 101164197019656) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211559) (lf 114361557975096) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 1153035866970128452) (lf 1138823)) (node (lf 1351843) (lf 100065222246416) (lf 1351843) (lf 1351843)) (node (lf 9445602264933595545776) (lf 8264961099116549947444) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990885) (lf 81373255860236) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370119) (lf 3162467) (lf 110511187370119) (lf 110511187370119)) (node (lf 34637904994343) (lf 963853888912719896) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560226109437932765320) (lf 1044920335097200652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726093) (lf 91269397528596) (lf 15906726093) (lf 15906726093))) (node (node (lf 26939175837705) (lf 10469531676) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987297813) (lf 8265006121918684200988) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223377) (lf 1071946878649925659) (lf 6510223377) (lf 6510223377)) (node (lf 17114783927) (lf 13153894432) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615582834823) (lf 116561319460908) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 117661166649416) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608356753915930) (lf 1071984265065775208) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3449251) (lf 7231952430489609371686) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 130855172161606) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 810727101253910544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 9371846809433940754486) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 108861046964236) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3342711) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 8265006119719660945432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 10403037198) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976937) (lf 1153056754470141972) (lf 7449976937) (lf 7449976937))) (node (node (lf 114908697043081) (lf 1335336) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857884217955877012) (lf 13422362664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 140748629696550) (lf 14430134419) (lf 14430134419)) (node (lf 17248985321) (lf 1071986461069115424) (lf 17248985321) (lf 17248985321))) (node (node (lf 31337759301641) (lf 954870335600754742) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 112155286667304) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 747672307484590088) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 8560118009296671146032) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3490125) (lf 130857453863016) (lf 1543577607)) (node (lf 57727649128487) (lf 9371864802941729341456) (lf 57727649128487) (lf 57727649128487)) (node (lf 5839069255) (lf 9371954912317672259668) (lf 5839069255) (lf 5839069255)) (node (lf 7986815079) (lf 8560027918612425900046) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093899) (lf 10939924496) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737416605737) (lf 116558702215196) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707800064226900869260) (lf 85222217744406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577896691) (lf 8707745990788493377558) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509587) (lf 13087801408) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669479) (lf 98967723868206) (lf 135802102669479) (lf 135802102669479)) (node (lf 990909030104334484) (lf 1071957876786708536) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753864720572) (lf 9002803831672416895012) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 237595) (lf 1144026463994478659) (lf 237595) (lf 237595)) (node (lf 12953559221) (lf 864786790262095916) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 7231871349203642138632) (lf 8523620447) (lf 8523620447)) (node (lf 3473693) (lf 130853695766576) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 13356032135) (lf 13356032135)) (node (lf 3154485291) (lf 98966247473176) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 1044920334828765192) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 675621310113693716) (lf 16577781927) (lf 16577781927))) (node (node (lf 783705509597364358) (lf 1143993478645571600) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12886352016) (lf 6641611578635998052380) (lf 12886352016) (lf 12886352016)) (node (lf 1712209) (lf 96767425511456) (lf 1712209) (lf 1712209)) (node (lf 16443416757) (lf 828753594659684384) (lf 16443416757) (lf 16443416757))) (node (node (lf 6641530511650192507012) (lf 17046683715) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 139650057355316) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951430) (lf 1107994370387132486) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249067233) (lf 127554355527716) (lf 17249067233) (lf 17249067233))) (node (node (lf 8117414155484147122316) (lf 7526956208386795044880) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 918844280247222316) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490641) (lf 8781532959386884407304) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326247) (lf 127555697705016) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 134153572876356) (lf 1204363)) (node (lf 1351717) (lf 116557896908816) (lf 1351717) (lf 1351717)) (node (lf 1153027620096901296) (lf 7896071253637961613364) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990887) (lf 1071933684510359564) (lf 1990887) (lf 1990887))) (node (node (lf 110511187435657) (lf 3211625) (lf 110511187435657) (lf 110511187435657)) (node (lf 25841409253391) (lf 7084360455804573614104) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 1107970729880502284) (lf 1663051) (lf 1663051)) (node (lf 909419) (lf 101165002326036) (lf 909419) (lf 909419))) (node (node (lf 26940249612297) (lf 783715955829489692) (lf 26940249612297) (lf 26940249612297)) (node (lf 93091568025196665124454420) (lf 7896125283639350624284) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085524113) (lf 140748495478820) (lf 123709085524113) (lf 123709085524113)) (node (lf 140204310421719) (lf 1044949469739221024) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 819738705199775878) (lf 864786796906020910) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 499755) (lf 117661435084876) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 630578716770140168) (lf 1810587) (lf 1810587)) (node (lf 3178761) (lf 1153022670817132582) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 8781695123058330501190) (lf 10000343173)) (node (lf 127005875364007) (lf 1143993478645383184) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 7822338327135587500096) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 129751768203276) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559947) (lf 3416479) (lf 15944059559947) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 9371864807339775852568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 140747891392526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944113) (lf 1098960780235374614) (lf 7449944113) (lf 7449944113))) (node (node (lf 7674638247921714299016) (lf 1597484) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 65424767508519) (lf 15033172008) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879364) (lf 936845489918836784) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140753999134952) (lf 7231871364596804927524) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 31338296188937) (lf 954868679756505152) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564827) (lf 918829986595848232) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 9127067656) (lf 15101305037) (lf 15101305037)) (node (lf 3440913) (lf 1153022671488221232) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617368583) (lf 3440975) (lf 134156257230956) (lf 2617368583)) (node (lf 31339370061861) (lf 702645107706527768) (lf 31339370061861) (lf 31339370061861)) (node (lf 963880284776317062) (lf 114359612170320) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 8781442890692871716878) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093893) (lf 89619861700624) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477613) (lf 85764860084252) (lf 4362477613) (lf 4362477613)) (node (lf 6376005703) (lf 792718756635082774) (lf 6376005703) (lf 6376005703)) (node (lf 1108019665060905138) (lf 129752439291926) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 29139004465157) (lf 13691543628) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968320663) (lf 112161863598126) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 13154607172) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14093884496544902529118) (lf 101166076067876) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1286173) (lf 1144030862041055299) (lf 1286173) (lf 1286173)) (node (lf 1548469) (lf 900818886352863276) (lf 1548469) (lf 1548469)) (node (lf 15101321431) (lf 1153012773199069192) (lf 15101321431) (lf 15101321431)) (node (lf 3277089) (lf 8707908134668730171440) (lf 3277089) (lf 3277089)))) (node (node (node (lf 22541666230281) (lf 3440987) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055131661) (lf 112160387203096) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614661) (lf 698139315498287116) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282128667113555558440) (lf 6789077440436839301140) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95667109314694) (lf 10201096216) (lf 95667109314694) (lf 95667109314694)) (node (lf 12282405043) (lf 7084360458003596869660) (lf 12282405043) (lf 12282405043)) (node (lf 5436448785) (lf 114359611818016) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 140748628738080) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 95668450738216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638497305) (lf 116560447045686) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108007568553853078) (lf 1062963871671484496) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304358772929) (lf 17181212708) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 35736342732817) (lf 702640709391581200) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738221944865) (lf 1008923970718318636) (lf 35738221944865) (lf 35738221944865)) (node (lf 140752589668572) (lf 1153030365385375752) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440941) (lf 17181376568) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155659) (lf 3408175) (lf 8560181070686570725444) (lf 155659)) (node (lf 53330676293657) (lf 7526974222785304559632) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806208975238779502624) (lf 9371765740242601426990) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 827459) (lf 134149546344456) (lf 827459) (lf 827459))) (node (node (lf 79791760533807327459983364) (lf 3375457) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90671650296583557193433100) (lf 864774695634141208) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147913) (lf 792718755963994124) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 6125057704176870785044) (lf 15906726091) (lf 15906726091))) (node (node (lf 18143082831881) (lf 864780748853870616) (lf 18143082831881) (lf 18143082831881)) (node (lf 8929043885775664726162) (lf 7527091322972686172188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223377) (lf 792723704772952100) (lf 6510223377) (lf 6510223377)) (node (lf 13798732086116386390070) (lf 1062946276330831904) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 47830433718279) (lf 95668450738220) (lf 47830433718279) (lf 47830433718279)) (node (lf 101717107974297) (lf 112163071557696) (lf 101717107974297) (lf 101717107974297)) (node (lf 1007709) (lf 15838961772) (lf 1007709) (lf 1007709)) (node (lf 3162371) (lf 6789194543922755797030) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 1153049061109858372) (lf 7158066364012550996100)) (node (lf 125356406513826) (lf 783705503087001616) (lf 125356406513826) (lf 125356406513826)) (node (lf 680003) (lf 8265060178308352278580) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 96766418878476) (lf 1925283) (lf 1925283))) (node (node (lf 900803498022609030) (lf 3408241) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318524510375) (lf 7084369463003828371480) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 738675560569667598) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485231) (lf 108861583835156) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 79724190736521) (lf 864780749122306076) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 9371909845535072895004) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008921229187940496) (lf 891803996086911014) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9372058511608756486326) (lf 15838576672) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870385950048390) (lf 864790095440904244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516123) (lf 139652204838996) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 8559928836122088685576) (lf 1728667) (lf 1728667)) (node (lf 3490059) (lf 135251071254566) (lf 3490059) (lf 3490059)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 129756331606096) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 9371756716550672252944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182341) (lf 8265105220901695832128) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 792711602964267022) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 3473791) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719405) (lf 10469343260) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301381) (lf 882790749048438804) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047094321) (lf 6494001593950499291158) (lf 7047094321) (lf 7047094321))) (node (node (lf 12013707411) (lf 13087703092) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 12885426220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509764628) (lf 1107982275759226928) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140753864818872) (lf 1153012775078117412) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 101715094462601) (lf 918844280247222307) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 900825483422728232) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 6789140484234552836104) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 1153030368069730352) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 17181884534) (lf 11208302727)) (node (lf 57727112224777) (lf 7526974227183351070744) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 747682759421771784) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 114358739402766) (lf 16577798375) (lf 16577798375))) (node (node (lf 918820095354028164) (lf 864780748316999696) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362477585) (lf 783712100156801052) (lf 4362477585) (lf 4362477585)) (node (lf 7449862215) (lf 1044920335768289302) (lf 7449862215) (lf 7449862215)) (node (lf 16443662549) (lf 792723697592205344) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339626131) (lf 14362632278) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 100067638165556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672326) (lf 140750642962500) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304358953199) (lf 107763145932836) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 85837127663781805736280076) (lf 5756068777307456864272) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523358271) (lf 1008906378532012076) (lf 8523358271) (lf 8523358271)) (node (lf 53332555735073) (lf 9002803816279254106120) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309861) (lf 107764488110136) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 114362363281476) (lf 1204357)) (node (lf 10625756967207516176400) (lf 9664036880) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 106115557171377) (lf 9371909855430677545006) (lf 106115557171377) (lf 106115557171377)) (node (lf 106994141370981130044981282) (lf 8781695088973470040072) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605869320014209028) (lf 3490145) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 90673421238059478307602444) (lf 864774695634173976) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035209) (lf 891797947766325260) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 8781388850795878055956) (lf 1941613) (lf 1941613))) (node (node (lf 44532435656719) (lf 963853888912908312) (lf 44532435656719) (lf 44532435656719)) (node (lf 64324987412517) (lf 7527136358968959959068) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223437) (lf 11007123492) (lf 6510223437) (lf 6510223437)) (node (lf 16577880247) (lf 1071957873766367264) (lf 16577880247) (lf 16577880247))) (node (node (lf 84023517546404981246148614) (lf 105557613084716) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 139650862661696) (lf 12416639129) (lf 12416639129)) (node (lf 778267) (lf 2097179) (lf 778267) (lf 778267)) (node (lf 3227907) (lf 9002803832771928522790) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 8781587036667273412678) (lf 4630585349)) (node (lf 1368103) (lf 918813493921382416) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 7896071254737473241142) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 107761535320076) (lf 7852597349) (lf 7852597349))) (node (node (lf 80396297311661228071944203) (lf 3211639) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 131403519221927) (lf 7527136356769936703512) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162629) (lf 882790748645785614) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407344877742) (lf 135249863294996) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059465) (lf 1008895937198424092) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759972) (lf 12080021544) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 1062940781927301158) (lf 16309199059) (lf 16309199059)) (node (lf 17249001705) (lf 2097184) (lf 17249001705) (lf 17249001705))) (node (node (lf 31337759301653) (lf 954870335466537012) (lf 31337759301653) (lf 31337759301653)) (node (lf 94905178124558540946620442) (lf 95660598984744) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 6789077433839769534472) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 7305739412282139934768) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 1153051260938453072) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 8265006115321614434320) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 9371954905720602493000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 6125057700878335901710) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017453136398098436) (lf 684626312694005776) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 35737416622097) (lf 105563585773596) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886822541) (lf 1044920335634071572) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657385142991847472) (lf 9076590800270807924758) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1220629) (lf 12885426211) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 14362001452) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 936849887965347896) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248985325) (lf 96768029491236) (lf 17248985325) (lf 17248985325))) (node (node (lf 101165338640520) (lf 963882476215304259) (lf 101165338640520) (lf 101165338640520)) (node (lf 4094074925) (lf 1008922871206674472) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1153011673687425032) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 1153035865627951152) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 10200875032) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 891797947497889800) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 135249460641806) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961448974183116652550) (lf 963849490866397200) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879694480) (lf 963856087935975452) (lf 11879694480) (lf 11879694480)) (node (lf 12322920481182422974478) (lf 140747555692566) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 2007221) (lf 1071946878649925664) (lf 2007221) (lf 2007221))) (node (node (lf 117108257235077) (lf 15033172035) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813353) (lf 116560312827956) (lf 31339772813353) (lf 31339772813353)) (node (lf 118211661586583) (lf 1062958374113345606) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061708313116862) (lf 8781541981979301953572) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 990878240020267148) (lf 6641512492847125954576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 963875879145439276) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600452128) (lf 8560117987306438590472) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227943) (lf 8560226100085774745656) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 127556503011396) (lf 1204359)) (node (lf 1368227) (lf 105562780467216) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 7379562419573154644020) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 738667307118886924) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432581) (lf 3195235) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189316623) (lf 1143997876691894296) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044945627757707400) (lf 1062934733606715404) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676941) (lf 8560036929110215540756) (lf 15906676941) (lf 15906676941))) (node (node (lf 44531361882121) (lf 13087506460) (lf 44531361882121) (lf 44531361882121)) (node (lf 93089501971846011145191444) (lf 9371810766343270563868) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556937) (lf 1071946881670430756) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781975) (lf 936857579513495584) (lf 16577781975) (lf 16577781975))) (node (node (lf 118207768879239) (lf 123156241842220) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526425) (lf 123158724870216) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 1108013062084804712) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 7305739406784581795878) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 134153707094086) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 864770297587662864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 7822338321638029361206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 114358605185036) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 9371810764144247308312) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 1044920335231418382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976913) (lf 828744798566613014) (lf 7449976913) (lf 7449976913))) (node (node (lf 114910844559501) (lf 548904) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002857885867424645268) (lf 13690830888) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 828759098861748272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248985273) (lf 140753461166112) (lf 17248985273) (lf 17248985273))) (node (node (lf 18143619751945) (lf 1144014371850010678) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548443) (lf 123151745122344) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 792708304429383688) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 8707691961886615994416) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3539277) (lf 135255500439656) (lf 2617319431)) (node (lf 31338833174537) (lf 9371900831738748370960) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 9371954913417183887446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 8781388847497343172622) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720901) (lf 9664225296) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055115281) (lf 117658213859356) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898132620) (lf 82471626735638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 108861718052886) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004497941) (lf 13423108168) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669463) (lf 100067235512366) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364884) (lf 891820488761327684) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753327849660) (lf 9076590807967389319204) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 1286299) (lf 1144026468625399884) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 1008901980485435436) (lf 12953559197) (lf 12953559197)) (node (lf 778327) (lf 91268592222216) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 134152230699056) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 100065759117336) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 1062934733338279944) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 6051207677487115059220) (lf 15503777959) (lf 15503777959))) (node (node (lf 79174434898054) (lf 734172511369134104) (lf 79174434898054) (lf 79174434898054)) (node (lf 1466419) (lf 7822203199355556839452) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 101165472088096) (lf 5436448841) (lf 5436448841)) (node (lf 16443547861) (lf 936839987327189024) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822122132367603810436) (lf 17047249022) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772715033) (lf 105565330604086) (lf 31339772715033) (lf 31339772715033)) (node (lf 999917328870719638) (lf 140750777180230) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249067201) (lf 129753378816036) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143888220177) (lf 7822104113566684741648) (lf 18143888220177) (lf 18143888220177)) (node (lf 17114325175) (lf 963882476215304236) (lf 17114325175) (lf 17114325175)) (node (lf 141302345474257) (lf 1153029265873731592) (lf 141302345474257) (lf 141302345474257)) (node (lf 3457321) (lf 129754720993336) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 135253084520516) (lf 1335435)) (node (lf 29140078370853) (lf 117657408552976) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 8265006135112823734324) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 140746883858444) (lf 1892547) (lf 1892547))) (node (node (lf 684626317392527492) (lf 3260777) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 34637770711055) (lf 7527082313574408159256) (lf 34637770711055) (lf 34637770711055)) (node (lf 630859) (lf 140747891376140) (lf 630859) (lf 630859)) (node (lf 1040495) (lf 8781478922788425629716) (lf 1040495) (lf 1040495))) (node (node (lf 44533509398537) (lf 878297595318222876) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568025198314593222676) (lf 8265060165114212745244) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159329734856) (lf 792724804284579878) (lf 123159329734856) (lf 123159329734856)) (node (lf 140204310421687) (lf 1062963868517138464) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963853893275631750) (lf 900815593925050414) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499739) (lf 123158993305676) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 76974940848136) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 8707745999584586399782) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 9003056051943247773766) (lf 11074084997)) (node (lf 819750800901554310) (lf 7084333429808762830864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840344261) (lf 7896125303430559924288) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 17181016076) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957888523) (lf 3359103) (lf 24740957888523) (lf 24740957888523)) (node (lf 1450033) (lf 8265105198911463276568) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 738675560972320788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449747505) (lf 6493992586751244533782) (lf 7449747505) (lf 7449747505))) (node (node (lf 936845489248256136) (lf 11678277678) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 65424767508503) (lf 17046683688) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544200348022960848916) (lf 11812429872) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153056760913526968) (lf 7305658340891777351716) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10330428900450345598996) (lf 963875879145463872) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466539) (lf 1008901980485435432) (lf 1466539) (lf 1466539)) (node (lf 1843421) (lf 1044909887320227848) (lf 1843421) (lf 1843421)) (node (lf 3457297) (lf 107763951239216) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617434119) (lf 3457359) (lf 135255768875116) (lf 2617434119)) (node (lf 26940786647049) (lf 6420169582758764707864) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035937878814244998) (lf 130852286586990) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 1153018271159943182) (lf 7986798663) (lf 7986798663))) (node (node (lf 702640716170477700) (lf 79169333854224) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288702993) (lf 819740897712603164) (lf 3288702993) (lf 3288702993)) (node (lf 7449747527) (lf 828747553654112278) (lf 7449747527) (lf 7449747527)) (node (lf 2007157) (lf 130851950936086) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 13690830915) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 116559910174766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1044942876092203076) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 8560118002699601379364) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143888187405) (lf 1144030866671910996) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548445) (lf 918833285130780716) (lf 1548445) (lf 1548445)) (node (lf 17114603743) (lf 6789194527430081380360) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 9003056039848619868208) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3473755) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 116558433779736) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 698140415009931276) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 82473304375316) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 13087473688) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 7822230220953321111580) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 1269792) (lf 6510223433) (lf 6510223433)) (node (lf 69826975260759) (lf 828759092217905184) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7822230220957885309060) (lf 100066497314856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953443865) (lf 117659958689846) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798001593970114710) (lf 1071971070926241872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105569) (lf 8707908128071660404772) (lf 2105569) (lf 2105569))) (node (node (lf 53328528777233) (lf 702640709660016656) (lf 53328528777233) (lf 53328528777233)) (node (lf 35737953509409) (lf 1144031961552699436) (lf 35737953509409) (lf 35737953509409)) (node (lf 1153045214564942032) (lf 114358336749576) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457325) (lf 8707908139066776682552) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p32129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16aa8d9c199039d46c634286ab235f1c2c31651ad88fe1a0a45ac829116946ae10b824488c71c6c23151a99072021a047c01d01cd0236342869880030234000808ea34f0d5412251a58d0a1aba8a3c279078920e68a38838a34707ac0be51a1842619841a28236a33f084c3318236a33b19ac886519b852e08d28ccc29101f9465e450867ca30f084c0d9833b04b206348c38236a32b22143f9457d853208d22bdc57b0b3e15f28c9c07521d146462968578a11f10a48475189868a46228c7c65f0aca115a3d1c8850f450d9e03280a486cb0d941dc8366806b084401a5189842646223f7c0ef0fde22c43db518d801e002c0ce518b8016067a8c4c65900be08da22dc42b08b5461e3f887c591461f128c2c06f08bd0cde389871503410cce19b83b30665460e2dd90cb8bba17ea457c0752195225e0b585c70aad1c163078705112e22ec45751818b2e45fe1fb876ca2fb3c340d2c1bb1d0506860d28017034145ee38a854ca2f308540228224a2ef3a0c78681af1d7145d60a28174a2e70ec43ba876e8fff22ac3ff4803906a200a2a5c6570cf908b6328822c86a3152c2d5434f86a20d3c1e2517187ea0d7a8b7c145033d45b630886130d59459642788bd10b54236152874921192c7e0638b1e8ff745943fd4221842200c41428220a2d705140bd516982e60cc28b3c0b101c5459645e88c2a2c71e143005161885216ec2de84508c07449c8b046018c06165c300482791960ebc41a8826868f0d1c4628819916e20628b0ca8303ee2b628afd15f22c2082453c51619506457e1028203171907ce0eb81f2a2bb457410181fd14b1457653c81f7159d456e0ed81d701c114be29786dca2b302c407b51578ece1aaa8aac3f10825454e00c862ca2a30abc357514f85fa0f128a6c2170ce218b28a5c6b30f39452604487e18fc2451e45d879e90cf22dc433514587ca100a21bc421086d210645c8840a287450c8a28efb04923bb28a2c26104aa3b928a1cee71e0a093c77951418b3a16a4269513f84220882050c065014139f60db81b1037a39f289ec4210c6211cc21b4035862218cc01a8222a2771bec3aa5139828a05da074c49f0b6212e2072c0e5001a03a2899d1330bd944de2e1843d09a51c962f087250ed944d62f79133880e44c64478891106144ae1f985df0efa1db433683d90b7e1d5c342841c897f177c89544bb8976161425f512f8b5e17a2896c5c50dda1d62895c77d22530fcc3b75127840a07fc52c51258b921d5a20ec7550eae1b540bfc6470c5905e60bc800f02fd106e10a803f0c9e0c9411540a9883a0ec420d40a78152002c05351238096112a3c6c01d002e03da3c5c0090f1a1e2a890c68b0951445e0399116a23f1c2c3b6859f0db944762f787632237420c443511991161f2e45b87caa22f10ac2b9867308c544561fc8770a227190c22451118c8a1a0a887c6330441443610b91109c97085c33b824281f7044c029910d01fe014407d8e4aa21b4434089805700a6443c77c511186a60912887c2ad1c95443608a81131e05442e1c787448a9b0fdc3b545498a9215342d551098cd60912883c2170cd6090a882c04b02f5206e87a881aa2070f2c83e481d9146207211fc217047d44062148215009a009a87fc52d0b5543f623f87e8a1f732ec2d550f9a1ea227287bc651009a113241ec885107943d645d87e0a1e7120c3f4c66921e11e4e3c987e88173076c05c42ab85560a9c1e2445d88561172878c42b08bd43be33b82b4a1d310ac87450ed803a069a845c5d50e921a7c279876310bf422c42f50eb8d0a1aaa874c67708bd439e33a8244848f085c12350e58a2e17ea42cc8591182221a871c16502de009a0f8c5c703e143862e18554a1bf19cc86ec42b08c5436e215867708c5430e0eb90c2a1b3085c33b8246a1af0f5c20c50d58b7a145c26950d390761ebe45887aea1a30f6420c50c183ae4302867c8c110b1205e2de84d28f371e6c40b50cd917620e2865c67704894326443886f918221ba863c7d111111e5e3cb885ea18b0a244448877917a1fea439c89110ed1e563ca8872a173075c85c50c38b9643061eb81f2a17f20f444287e6a17b204445b87d2a173173485c50bb83b603da85cc3df03e542de45f86cca16b187431186aaa167184430986aaa1631b3c45fc8bf11822292454c797115142be3a485db0d3e1d72856c39120fd42ae1b483bf057942a610c821b078941f63a4869f20f9429e03180a3001a03da852c82d0fa322f43e850a3905a203e45e880ea14310b421785aaa13f0be418d509d8a56150284dc52b0ad542661738406a12f2b4453d8b6b212b0f6c0b4840aa12707f450c509183e607bc1ed817aa11f193422747eb8fbe1ace45c87ea8d631ac430d86b281f303e400a80fa912b232c20188338f3620ca405c79b10151e263c488950c1d42368448762a11722ac4635089918e20264558808900b23044025087828a009a842c52d0aad420e46088bea1030ecc1b0507f87aa104a83ec3e70bb61d8c83dc40720f322fc460882a8faf0f941e681d50586101c061883103ce1e663cc87d68f77075406181e702461f4445e87baa0ef141483ac5d30bdd07c60eb816b03e1102e0eb81f08813102c1cd8408a0e707542d983cd04020792838c2d10d461b3a2f9c4a509a117c62f985810be141be1ba83e30811) (ReplayFast.packedGroup 6 0x12c9034891808e2242937c439086e16d42958879897a214c43c457d8cba15f2936c64524d70c8c11552698cba220231dc3130c75499e03987e8a4cb12ac931c63d086d495e3349256a4bb1974015810124b918ee31d8222a3f718f48fd468d894a1a32930c2fd06c5206e40d8380848b01d4122525f8cba015c085925d8542496e044914b0469496609b82f4a4af120c8c252558cd21a0a929c4b117994946018827f227d493e01b8311044521ee433887aa49b193c11547c38b2e15e23d9c61121e11ec630882288f5705c4842460783260532105c065038e02920a1c0ab04fe00c402d82110286077c06587ab0f621ecc3da87870fba1f9c077860704160b2489f400780b61ed43e1800701dd492e2cf85faa4930c4401a881b0705491e3228228a48b1ebc00452438082122c051524180ca071c04f523f80d2121c05148b580d222d291ec16907b6172c205523b80c6456226dc65904b608d226ac4d50b36136a45ec2b11179485690a8ec2831b050c0d7818ca4731b8c31652378716104a906c689241948d62f68821111148ce13c862ca463191c3a352258aa21142906c0b304f5482e3978600a1a719948d24e578c6a02ac0198283019a434c21b4e539ca648949068e57090e3daa72bce531cae482a917d0b50e4d48b62df87509ef31f448394e5780d23dcc7bc8e550d7648a472b51b980be46e27bcc0691ee6138c86e866f1ef148ae1f88416a45319bc86e52278b761552268c5bd09a147be01991eea44b13847b952238c7210e2910cb9503122de290fc297046948761d88368a437010490cc6430899485e1eb840aa42b15947bd508ba1163d7c79d82551e91484e2d085faa423019c460520da41a394a907c2dd20f94836902920b9ee613847b5520980ce028a903c551211d4816034845ca40701a445c52018cd61a0a8ffc4a7017147f668685aaa1570fd485551fb896210da8fcc63f0d0547de032819ea3eb017414b8659046947ce36386bf1f0142068408414a3e309f418687a6a3df12c489e51e98c9211328f2c3f506c1477e33286830ef242ca8e7d0b32389466e0688026a31f1e1405451878ef21802895c5c103dd443e27084df1cad42462cf8556a117422c7a882511e85422e12c826b1e71230615788bd8ce2090a45dc7350151118633b8460917319a423048b78b6617b2458c06321e122ae32c91869147075c84847bb87a61eea44cc50521151f5e0fe87d6912310a48f4488f80764792442c06323bd220e02991ce9103015c8cd484580c2211243fc423231d21f6108910e834b06f40d24835a25612fa074c4f901d107960ea81e48447084411141e783aa079a0f4c1d503d107860ea81e083c707540f14435884210d221dc421087508e6109823888af108c22b4235842608d23afc7490ebd1d963a487648ec31d243b0475d8e921d723b1c7490ec502be41a80ae8fb320d43ec47c1906a1f02411c89110451e3e448878e90d722444474855912221aa414c89110a91f3644887cc8f2320a43c847a590521e923e3c8850f8d1ece44287b290a722ac429484b9156212a3fbc8ab0fed1efe45587be909322dc4244811916e2042410c8bd10411e9e45e87a6909f22f44274825918220923eec8a30fb91f6e45887da8f5b22ec3d6478791721e1a307c8990c1d1656441859490f721f42ca487990fe1652412c8790b29208e4408594904321ec2ca43af904a0eba3d4c823075d1e9e41083ae815f1ea4057478f8f4e02ba004c78f00111e1e3c380088f231e4400451ed8cde116a8cfc061233d46162159184845b085411642218c6e08828b9c5df22e544862169120806b099401a51238852448a889c42922254436038910ca3d719ac888414d83b2053213dc21904f5090e10b82428483085c12044a9885a12a20f6c1d703d907be0eb81ee83eb075c0fa422b842a08aa113c215044d08a610a8228889710a4225445188521142230c42b08c10c1e10d83068a6f10bc29b4225842a0892226c429089911262148448869b01c41a651c98ce647228cec07123391c961fb8724a1b301d486c50f7885243da8f4c4cb0899479e1df83bb06c14796099809e8dab1b5439351e380ce085c1568242a3c3120487851df825a027a231c42b08c5477603491db8cde43c28dac6492369476603391a6a37309648dc511d8b3215d2873c5e122290d562ea911c869b085c1ae90e68557085c1aa86750481091610b824504860d3415551a7842e469a8ebc88910cb22f443251d5a14a10028e9c07521b5153e0a485aa86a3153c1a84439884210e211bc213046d46e61098659237147460808088915f085c457457d842615f2457c353115d473e32c919aa39b22242f451a78cea469a8abc68522ad470e0e491c28adb15c42b651cb8cd2119487851c9885601cc2b98460a38f19a422fc42b00d2117a8e2c6650d051ed645c87b4a38700f40524007800e063240fc8c1103e0eba8e0c2a90789466e1098253233546fe31f808c916b10ac334848708bd1fd610b88ae8e131c2445a87f4a2131c6c1b2455d842e44222acc5590b3215728dec71b0af51ede45887b701dd113e214844ea377184c35747c391721f0a8dcc33b046d46d621480472369063e0a1818ea32b187c3108026908b108c1a2918f233e465442251b7885618fc023847f236b133c226456d8ada)) (q (ReplayFast.packedGroup 6 0x1d543a485d50d421d8c46193250f4e02ec0ea934a906b20348498b8507b244942e487550d2e1a3c5a4895b12ae20d45cc8dad16b64b5413a86a525ae4acc3778b79172a2dac2ec870325764d340ea88c315a221dc86180bb265d36b65c283d925a60fc420b83d90eaa4acc59a8a1907b22d2496b86ef072e2dac1138a7b0342029c10f922100fa36b2406d093170a0f644ad895717224b6c461880d172e20d43c185bf17324b5c9598b79172a1764381934d25a64b8a9a6cb5b25aa1a943b24855851e4cc418f480da69a2e643a49351172616c496d880721262e141ec8b490f024b5c5bc83eb0b2629ec1cb80a9082e0afc1f88b5b04ea2cd411886a10545164e8498b8507b21e0496b8b79169207ec1028ad11432173420592b90eaa053c5ad86df0dde09d45b582f906e20c6c4068815103e21542c98540a69b4d445c98b49269a424c5c283d907e61ddc20b836b25ae0e5c1c98b7914f62dac59a82f903f608140ad821f15a2286418b85cd2572204c3ab8b5b0ffe1a3c9975351a1262e141ec935915a207c453d820514320f649ab935116b54d5e2e283d916920a449ab53598b8a2d248498b8507b207fc50c935326af4af49aacb5b0eee2e64349850f058e1a842ea92d5216d4d4e1ec93518f024ae296dcb49269a424c5c2884f25b61e0c5cb934f8b621a4c2879332a6930ba4856532f84ea0b1c14652db96921a4c43b87d116924d348498b8507b24cbc96d87550b7e17342e28b9715a22e4c0fd92af14f60e445b552db9692424c5c283d910ee4d34997880f0dbe4d2453d92db0b7e17345cb81fb15a14b6e5a4934d21262e141ec92db264a2e5a9a6c0bb01924d2e85c8ad0a64b1b7c407887721262e145a4932f06d64d2453d81fb15a2102c0a78327264a2daa96dc6df101e21dc3e883d90f061a4c96d8ad1019216e40f4932f269229ec0ab815916d644ec5c9534986d64a541c88b7916d62cd417c821f06314cbe0548417057e0fc4997828ca5b71a4c3c190b901764b6a992d32506360afc17c841907de2de296dc84f0dda2e4c2da860109ea4cca849cb4925b62864849820915a22e5c2e0930317320b6c9a184f526524d1e2e0868f0efe4d161ef8756a6871dfc300533f86364cc640887fca64b21dc4079330a5b74c945cb8201267e4b6a9a0c3df03e14cfe5a48b97166a2b440d485cd2172425c06d80d70612087c5c882250a1e4cf628f8f72a6771cc42bd533990d64cde28285e8a66b053c29f5333893e12f2992c5bf26494cbe13a8b5aa64b1dfc5a4860109ea146c5c882dd0d264ca45cc93218bbe17f296dc3fb25b629ec1038b97264a29ec2e083df265e42e406d840b16920f2c999877517320f9c99053339722053c05d8b490eaa1d5c34786df25661bbc3768b9516d62e4c29585b50a8221a443687ff0f364cc614683ab06354cbe1bd8b6b265b1dfc95f532b8c8e0232994c3e70d3e4c9e2ed90b6a64b0b745a453238bbe1dc2990c4031056420c97a531f847645c298ec3e70ec14c6e1bc9144a5eb176c97a523787de48da8c7c397231d21ce464886b09f217a22b5c8730ad54c660e6803b262f0194051531580e6073a989c51b0b7a17ea985c37926154c4684192f4a61f168426b530d8c92113a985c2e308054c2634f90b6a60f16fc3aa5305893e12da45fc8bf0d914c0e2ef87750bf94c063388240a5ff01b415c52fda1061d8a97dc5df0bf54be61268f8ca5ef1f6443652f58d3e1d8a979c64b04554bc61f985df082e1cb43b652ef8a5a15da976c5bf25654bae24f84f0a5d305c419852e78d4242da972c39701514b8e2908600a5c30fcc3bd8418a16f42dc3b1522f8cda48ba96fc3ef25bb0e3420952db95a22e140fc8a7aa5b30be411887a91013202415152bb8e921c0c17c92baa5af0fbc1c68416a5ab0fb45ad52d3970a4b461ec92b8a59f19cc22d52cd90be13b2965c6a50ec54b260ab81e4a58f1d8c42f84f0a58b14b42a952c18f0a4b02961c17308154b061c980a8a57f1bbc3aa52a781924a9a95ec6ed0ea94aee4138764a5730ba41f88418a56f170490b52b58e061d82959c5dd0bf94a9e21992af254e12ea958d2a709714abe1e785b501924ab60af81e8a55716ec2fe52a990162182953c8530fa921ce43988c888bf19cc22f47c98fa21f22952c5570aa64a8e02591e8a5433c540ef8ea2a0ff0fbc1c2907ea53f0124112529d8c8a089a94dc5c121814a662e081f2a52f01cc22e529587de0e2c20b52938c7a4942948c1c322dd4a3e3229203807e08a28a4c4872405206e31d8313103540a6320864320511f860dd924f0fc20002843c06b210d1e3e33182348947494408a914887fb051c18340af894602bc3c788610b2a0ebc27885e707fa083a946c02d022a452493d528b856203f207dc08b01f60002944c5df0ed94a1e03791daa50b050451752238a76488a45ec06d11790a7e19d8b30853b02ac07742378c6600b432c80530f3e1e7487a86b310fa088c44184db046e0be41e7829d053e207c3fc828ca507193c11351ad8c8646b293ac65124e949b6024926ca5031b5c18351a38086468a93fc651009a08a2195c0490c9e0cac115487190e2159a93ec047089549ee3199250a4f319440268450a4ef02d489051d18056014c8e85275809a113a8cbc7a3232d49ce23e8890a4e3190c2448890a40f) (ReplayFast.packedGroup 6 0x6ec39d8d50a7d31cd46c853e79ad611bc6bc53e599664a1c6b453e18e7634729e5c8390111325e9e58c9727c21cd468e53e1876e16743ac4c97927a0edc2d481d90b3a076c88080490c8a4a7426c93e1192e0c943ac4c978506348c6a58253192d4f8614183b707820dac13493e0a7970a0c49e83b70b5207642ce83c103b64f2c1b582691a1e4404024929d09b24f861988bb50e6a12d46b353d183b64a2a9e5cd7d0cca04540ec81db117a46ac6879101253a47ac1c48465195a352c72bc4b51cad4f260ef8d00a31b14ec18a8be09afb1ae46c44d6186a646326a1c1d9035206ec0d68d0919b20d4c0ce4d13a7a604ea0c7c055035a063a65cc1db2795325e25a8bb498ef03f487d4989896a2d2a49ed3dd19720f0c0ec83bd03b6350c9f0829b132224f415c82b5042e009c4c48c770d72326263bc4b52791262614d81d7123610a464b8d131ac2031425888e11afa04bc9e8825f18ed24f614d898903b603f40ec81db0532085c49e53c988521ae46b1429b85364f2464b53e19a8632e41e185a903b20ef42ce81db09b210a40138217056a4f4c14c898905364f8464b429b84fe0a0c689429985320a6c14b8d30853316a42d1859d0b4e32a414c90faa7a7076c07e4d4399720f0c2d481d9077a16740ed8d43190e351468393e5050a13642148027042e0ad468f8989054203f46554cb98b5207642ce81db1972350c64393dd1a0e0a149f293d309b14f96683828503b2076c4c884b3096a34f469c8429004e085c30c8d1f089a122c634824d12f14f8e6928297195d4f866428c7b19060a5c1408988a7bb07640ed93dc997332e40ec81db27b60a0414193dd1905496e0ed80fd21760a4407f925aa7bf452c04453dd8452085430b8026932307640ed89911326009a257d3dd096612bc64653dd992212d46ac493d927a009a9edc1d903b6364e49e8d92a7b34f5424693d7a7ae092412f8c66a7af34141298c64a7ab4f5413082551a094f5668882491a594f4e2148d939276009a697c12f217532e66c981d903b6325c6978cb9004e0854689827f049225e26b7c7350ed932e66c98d2f192e076c214842b1ac235bc019866300c24664689827f0c7a092489f8cb90fbd466630b822899731acc90f8235233232e29e5c12f01e9364e2d481d90b3a076c10b80270852185c26c93cb192e364c1148d12a79b016432b8631232e02226c9c4291ac2185c338827f132612c46be93cd1b264f4412f8683091e31da9e8c27f12f54f36130897aa79716742d4842909b24f34140899327a64f2c2ce85a908521364140899327a60edc9e88c9ea7a710a41db859d096a1b0c6af8d6727a31cd43ac53cd8c2e10a49e68283132612d41148d0aa79f1b0c6af53cd8452320a9e5c6c3192926260ec81db1312261c01353c98502320a89dc5c507ba44ea9d1c20927450c961928226a78f03240f353c58432085c15953c38b664b229e0d0b900864dfa9dfc5d50e9207542d98820a77b09dc15c46f98b624cca374c6e90df218b29ddc2d700fa04929dbc27501da4eda624c5d10baa31229dcc79710e94ede16283ed0d4a42329dac5b303fe4ea49d9d0c70bd94ec628385d3275f16cc0ff93ada7524eae86385ee8f831f04449428f8b4a16842bc428b851e0e7414553a987a6030c0f353a78baa2e3a9d2ca17274707fc56753a1924e07fc473539f8b8e1dfc376939aa73b1a1c254539b87be1d529a2c5cd26894dfe2e6937ea73305a4199539387960b0c9c953978b9a42521ddc6df0a810aee38985e10ed90ade15d83bb056d4d361ed934ca72b0b049c9c27505194e462958824a71f065c0e7538d85ba1a4c994538b85ba4e26349938789f64ca29c2c5df0ef20fe43b753838b8242529c0c0db21714dfe1ef840aa6fb0f7c85c84cd22494cc62df9330a6f719d41205379858248829bbc0a926eb0fc41775373872e4dc63c08416a6df4c0c30085bd0a414bc63be83d90b7e4bc43aa536d87b21e0c94a536b87e20f5c9b4c3970f0a105a9b3c39714314d961ec8756a6c71e142fe5361843e0c5a9afc5990af14d761ea8391082d4d6e16382750d260324146535984ea08c4151535787e61ddc20b535587e20ba4209535181760a1a9a6c16903d94d2e28790b6a553192c1144f63843e0dbc7b142a5854a4aa4278534987e24d22998c7830ead1b6636c8536a64b0b1c97346db8db60ff296dc3d5082d4b5640f87f905114b4e1c98416a45701c411f5221879e0be41b7821f062e4cc414750c39eb23f8c84bc64b044d424e38a876c9b5b0f5c96b4b938b764aca5b5c4bd0b1a17a2568c2d9043e0a241d5831894f70fac97a4a1987ae105a41ac8050549164e5a4859307a62b441e78b6b0b9a424c5c2909714f62e5c41a8a1917220e4c1ec80a908260fc49aa4a7b87b21e0c95f4a199692164c1e98ad1079e2dac2e69093170a0f6484b8835040a2e4450c82e926aa4afa2c9d093170a1e042c94957844e193c3258758906b424c5c281fb040a2b4450c880d81b6430a2c9c835172e20348498b8507b2449434a86970b921d544ad89570dda4b5c37186ef17262de43168b6b0b5e0be49108b990e920fac2c98dad14f62d6c1cb922aa4432dac96b8b4907e61c4420b876d072e178459a822714f6068410f92211d8536b65a48275106a2e5c4069093170a0f64892868f0b92))) (q (q (ReplayFast.packedGroup 6 0x12bc63954158c7e0f042d386850c5a1ce439986dc895f34fc25782531a5543f6044914b0af912be64984af239643f2a00c6bf1ab143f669f8c8b280612bc001863f0b52167487e84d3011a5002a04c6e30dba1cbc3aa5401805634ac02b80890f3a1acc2be8d88a17f42fc8fd51ad9a52349468284b104fe2fd287ed0fd095d220633491ac895f114c64580fb1a7e07640ed8c9518ea35ec696802b022a094c02b86bf1b2a22046af91011a2209fc512813d095e128c302925a9103015c1298115005612c423a80890f3e1e7486686b3086e18144408235281232da9ffc13b144d322e07d8c8b1b094f4e6b08ce6a52734c4693920189d632a2883d13120ed359e15a93d29a2700ac0178c8c991734fc639940118e2000c6398c8b220e18fc1e183bd1a26480415a4d1398e234fc68993d31acd441e28c9417220d28ce51982d1058e28da519d2931465441e69f93ff07860ef415c8d679ace441c14c4d6794660b645134c8b876e16746b387550e76322a949c2dd147d322e6b38c731a7e322ca0a94289917359ca0a8c8a9937488c6664c8b8006359c0ed81d90c7e1a643128627004e00a4a0d8c731a7e326c2328d0f2802322a64dc3b71ace000ca0d859d0eaa31cc3bf941f0276149a645c483191650ac3cf90f50c7635949498c9a9acf076c0ec80030c7e1a643128627004e00a4a0d8c7318e234fc1e183bd0e9e5094241942727a60ad4a098739285203dc23280ff2856359c68e542b811201646b54d67993e1e7c87a94051acd322ea148c8b1a9a352c68480590c7a128aa14c25f04d23422a13c13b0b46000c3a7859d0bfa148aa12c003284718fca10c6990c361a0aa0fd25718da50762c98cfea83718fc2ce85a709921224951893d0891506615c8242a82f146485d5415876e0f0494e93dd00920cc2a09c3b7078219ac94e93dd23561bbc024940d87120cc2638c0030d0a50346385411805a00ac641540f8d561dcc849540d8cca0edc2d183bd0b3a1aac3b987550e561db2a02c25f252531c607d8d8498db35742358d6a81f7000c07d93cd18e24fe423291db18da31be23b8d5c98db31bc2348c6c98e331cc0ed81d901f631c488093cd08ca34fc23c8471280632447b98d6904fe4a1c09e8a0e98e331c423b84791ab131c6638847318d94fb635e8d62a1df0f0c1de81db01fa43bc8c240fb81f64f3669f86bd1b11465e0298cb48cab1af46b840fb800634fc639940519264f34a0681db03b244046ae86310056085413686791ad610ac33791db004e455c9f680491b1a354466686550376465c07d540d8d0a192c10a85a3077a35ac215866f0c5a4374355871d0ed94f36a0281db03b244046ae8c731a7e324c08a826d00564f32a02d4051925502e64693f98c924fe2a02cc731a7e5014687540985224f4aa03c6c70d7a35faa02c26d251a1af402b80531b1234ac9e88cb4a807047c08a8c90a803047408a8c80a7ff042408a8c7a8283050485d53fd8eda1aaa93dc26124f54fee2208026a7db000c32582150d0a0f042d393ed092e19bc31691570e6e1b729fcc4c901194fde9fb86710cda34ca9fbcd9b0cea34c29fac05908ad4fce0ec81d7009205da9f8c68522994fbe1278d06a7db10a42158496a7d70d4c0d388af0ae94fa63249250a7cb186c34c53cf8c6218cc69c804d1a0d4a2e32a867ca4a31324226519589a61a628c6c1d903b646526b7c70b1ade1b7272bccab09d635126bec4eb195526264c48d3a992f0f0c1de81db0cca19ac15a80fc95d7123c3414a399a76137c69e49899a7a1384655493d8dda155a001c0031a7d12ce08d84b114710a6e0ed9287013203da0a1c1190356050a001cd87127a000c259859d008200f42d484d905360a0c4c484b5199a075c57581df19fd26260208d5c8967000c639433581560414066429b98c2010401f803d05361b0c64a83350e6a327a19acc7d190632341db859d0782169c64d83350ab64632001c0031925054602c81db01fa0ac464280c184a6198c92d40039afa24f40148003018212cc02c81510d8632dc9e98291056234b41298663046a496c3f6846b21ea357c110804d1a21054602c8423022a0a0c01480ab0d8626246af804d00963444667821104be08843ef87e30fce1e1c3d787a3019605440424989822a11ac72b44b3805212cc3618d6c89670a0c2d4859d03b619bc878846508fa1364259925101fa0ac44c48d5f1a4a09b464b52518d8632da259c1151cae4f3a060c003018212cc3618d7a818316a42ce84d7022a0a0c03b80c0992f015c32c925a895f119423c92871ad903060a08a38800704541418d7d127a00a41db85a903ae16741e08c97043a084431b825f24a21f7c3f387a327d24a2c26b800308460164251808508d611bc6ac8d8100960cd4665831515d22f7c06081510f0d000e2d4859d09ae097c31b92510fce1e8c3f187af0fbe084408a828300ee00a49f5846500060214257813d250e35aa257c02903ae28e44ff88df096612bc060804b0f0e054466540038006014c06684b327c94fae12f863724a21f9c3d187e30f5e045414184a323a2000c06684b3095e32cc6b4847f250d4a2e64b825f0c6e49443f387a31afa24f401481db21e64fac25191d100b2015c658928b1a4d4fae12f863724a21f9c3d18115005235ac02c846b010a35740258ccd1b22) (ReplayFast.packedGroup 6 0x7640ed84290082009a517c1511a7e237c08d83bd07860acc30484a3010e16a40ec81d70b4616742d381db09a612bc0138a2f27aa2b842438a3b9476349a570d3d50b52168c2ce85a70fd246b451dc24923f928be5178bba91bf0ef41e182b30c12128c0a880871a7e323c6428c7b19060924088829711bd26463b9875491bf10ac0ec81db0f5a25f401347ad8b52167402084d3144e02645dd84f7177918260a88a3b0c120ef41e18a3b056616a446f84a302a2021c69f859d15c22ed426987ad09622644638827f17ea0264259499198ee26425dac3bd07860acc57081d903b601048c680270c4e2ed4357829898ef09fc638c4e1194d2ed64cf93d912f92b860ec81db08ce1eb4020918d004e189c3578299130e09fc8874a3b91be128c0a880871a7e16a42ce8c93138e272451d84d313fe11b42338d5e93ff4f5408d81d713fe28bc2c9925319f128be04c89fd145e032451249ff83b2076c4ff4a3b83b2076c02089ff804e4f5449a49c98006021c31f8c97237e45042468682938f0f0c1de8d6692f71b1c64a48df800616a42ce84290c2e18948ca484784fe342a3d6c4e1195d18262708c7a894705440ed81d9220216a42ce84d3010e324c0ed81d9042a00fc013910109463572257c42b191e355c251c4b112c105466948c91010e34fc0ec81d70b3a169c0ed815104aa09241288d7b1ee6353c10a9101007e49b420d80271ab2332c6c0855b0a7624ac0ef8cfc82a3021c0ec81db19fa054410a803f086b24e401341519922021c69f81d903b63dcc13f81511b2505560ec81db12f225ec013415183ae00f4665814183be2b7207dc6ab0e761db2043c3c3077a076c64584af010e35a46388d7f01f60ad407e84eb196503ee69f8c8b01f612bc251866b18e20f0c1de824302820ae2060cd5700b2137c2708d63195e1a1433286af05620304692408789f6021a067c151191d021e6398c8b095e4f9c69f8c8b280603ec25784a303b2076c0438c8f019e094c12f8c851476320a0a8c4df1931033e69f81d903b6033c64191011a26137c64c84e102a231ea067c059000618fc01680890f3e43349318c8d09be32643428609190a1384331925b18f5021e64581551a7e021c12f81d903b625e45da897b17664fec8a040879a7e322c07d84af0946000c2d485a30b3a169c04391fd005618fc26f8d170d0a46fc8a086091391021e69f8c8b01f612bc25185a903b216740ed910109a6021c0ed81d9220231dc0ed81d92202094c4ff8d26810f322c0ed81d9220205540158d3f280603ec25784a300b2271c4218847219a1eb43d28335019e0224043825304d206a426f8ae1086a14e40ac93f311bd2b866b18ae1195d237e46f8cc1117a32824e3c5a9191616740ed81d92202134c0aa8d3f280603ec25784a30006271c13485a91916167426984af18ef124c5e64ae1917a34924e3c9c715c2168c1de84df09c231d434286650e761ccc9fe4c758b520f0c2d183bd0b3a169c0ed82b518ed2b860ed81d9147744044ff4a0789be358a4ffc49323d5271e02c802b176a094c69189ff0f3e021c503883b0f5e271a503c1a903b607648808d4b086e10d4302853927ea4fcc2af8cc5033e06b466f49ff8f5a271e19a8cad117a137c6aa4155805634fc645800301f612bc251863f0b5207642ce81db04fe271c3cf879d219a21040aa89ff2202134c8df81db03b244049ee8049140e137c6a68d5719920c949118d72940f358c46f8d5524460c946cc49ff8b52168c2ce85a723fa342402c89c9233a469c66c887f1a35272602c93d7140d05564e3879f1a7e09fc0158c8b000603ec25784a30c7e09a44e489ff09be055468b8685237e45043048a079a0a1384331925b194d182621483b70b3a0f042d394092299055626f8423219a00ac2d481d903ae16740ed910109a646fc6b184370c1218e46cc832b02aa33424ffd0cd04fe16a40ec81d70b3a076c686910109a6355c21084370c1218e46b9832b1992055657080bf02a9272669f82691916500c25785a903b216740ed80591a1a44042699284938f34fc13f8c8b280603ec25784a3138e016402b80551a4e343467193dd233a01246a68cc904d206ec00049c79a7e00ac645940301120b6469f48df9a2e35549368cd0894716a40ec81d70b3a076c64a8c751af635b4015940308de108c02c84fb094609fc68882152202134c24a8d5f1632271c4e480bf004e012466781550f3e0224043825304d206a40d68d2d27a6354a0aad0cd0f16055421a44a3992a31d46bd8d6d280613ec23785a903b216740ed84a31a224404269849517e9128e27d805908de00ac0ed825f09be02242518d950f3e18143d68335196e496c07e82b11a5912be64580fb1a7e507c6bd84af0d7e3652257cd3f191603eca0f8c75280635ec64a81db03b210ac2578217004e00a42d481d70b3a237c2698d5f096227fc6888049199e22f409e93c9140d27fe23a90bf2809237e001868501f6507c64a81db03b210ac2578217004e322c69f864922023444108827f0d32012c6678c752806325401481d7095611042229287027a32dc51d89ff11be014c055833502aa4912a0fc4af0006507c31f842b0d0a45341e085a70fea1c3ca15c6e30db9509e10b9414a84b357423a8d78a83f322c6bc8d3f0d7e3622a0dc59319f1505e3998578895f)) (q (ReplayFast.packedGroup 6 0xc8c95480cf110a03ec052888f013e4634667898911ee134c34c877183b2076c3b848f78b4616742d3848d15c212042bb85fb042e394c47b89fe931306042d185a705d210441218ca51a02450424085771ca646944c48bb517b134061db859d0d32191c3aa4ccf83b2076c3128627004d32961db859d0e721d5207dc0fb019e2214191806900ce4aa41e183bd0c1225ec65246098c1226245ec84e1199e349a5ecccb7049e32a2304c5a30b5216742d38f7318e247f207dc06900ce033c44292a9064616a42d1859d0b4e024c07d86091ee647f46788d1108da164a304c98913fe164c5ec8609049e11b46934cf79b0a093c69549ff99e6093c68049899a52093c6bd40fb8e763642067d2a9064633dc95483230302168c2d380a5013e033c09380fb14be121c2bb8d2b1ca6092469f40fba31a06041e181d90b460ef42d381db042e469c1218027057210ac312857f1ca6262413080fb13fd33de0c085a30b4e018c033806914be25ec399857f1ca633dc1248d29176a32a267bcd3d176a32aa52fd3d51a824fbc68f4a07940e32aa4d0c66d0d5d0c8e2588cf7026a04e4001809300ce01a44d0864b04560c8c52f49a1876e16744d08739198b1cec3aa49a193424f542c98d411a3e33142348cce94bf33dc09a81390006019c0978a5e99fb077c52c4a5f877a0f0c15981d71a56333469f8cb5192633fc14b81df0356297a67bc0a7013e123c0338d2b2552337e687824f1b09333e6b6824f1a193316685824f1abd33060e38d61248132fe09890ba89d30a4465f44e580b200bc044879f0f3a13a427290cd108249bc9fa4cbf8d6608d265cd1d1015627264e4879c994b0af41774c97826a323601d80a2991707640ed821700ea009a07ec2ad01f927263da80ee81fb076c03680fc91b7075c4e481d711b531f669e8d7f0afa34a263bcd4904a634d2631cd4504a634c2630cd4108e234ea5fac4b100d21eb25ecccb708da32c25e0cbb5145d249e0ec81db0b26026404e802711ef075c5e0892711ee081c4974bc192a207e447d4bbd80ea392a5ddc7ff105d2ed62718a4f89c235c251dd1a70af128be2d485a30b3a169c65990fb09be32c2503ccb704aa32a24ffccb70c1235ea4e4c9fb040228824d0ccf51a020954679498384d2348a4c0d157083925ee00c801b0cca505246fc66f234912b62568824866b12d419a41418d0a19c41de83c10c7e509c8a6870f06c504663898574810f021c0018119190e044c0818c6900c632aa08cc11d02320434630806318f5021e0018cf51902041408a8ca500c6318a001c003010e033c258814091b74e9452748b18b261eb66ae8d8508d235aa3b8c6170c32009a259cd1709d6329a258c6490082122c92841418ee212cc06780871a7e050410a821727aa25e425184b104fe34bc10b8c85077a4f1463d829712f912c60eb89190c42085464180c90186260c46d851921e226844c04141810e075c258803f007a1eb467f8141190632fc0ef8ac48283021c25887ad165600f469f814104fe31f20a0ccff0f5a34fc0eb8c9304fe05023d6c087096200fc3b88d3f04c2343a258c4b3010e34fc0ec81db004e185c49c84b1013e2364170897b12a912c63b88d3f03b6076401389390c2e10ac25980cf010e000c3d6825504c209ac8c680a511be164c258822b139211a469288b11a95272669388b11a9912c613084b1134311a4686497ba31a0edc1de90ad246e08ac8d593d491bf46346788cf319ee08ac458c38723551eb631286170a321a623b8cd850967033c0438d3f00060f0c2d183bd0c7e123c34186650cd6199c8c682b50ee200fc65c829909662f045d7869f193209fc68b44b387860ef415a82d917b21a7c68b82491a61046e3c08418819f000c08d80cf0ce212cc8d5460989c235b2259c6710d0a168c1de940e82a31af464c40cf82a234fc0678d7f0d7a35ea067cd3f010e046c0a886090b52167410b8ae109a6000c3d680cf0cee25ec45884b3013243c2458d4011ac5033e2d4859d09a6033a258cd5f04c2342a067c0cf116212c4259809917ea119c2398d6c9163281c6ab47ad83b2076c01386170c4a1a62304c8470f5a1822423c03f27b91f9e64a827f1a211eb64bd827f23e51826648827f1ee5128e4238c8c853719ac8fc4155813a1a0a0a8c3c3077a046c335808704860ae48d5821703b2076c0a880f702aa026404e802709460a6c4aa84af03f223fa257ccfd19f6137c68144a3876e0ef496e429b83ae245a0aac11b0cd647e40014151890e22c208dc11b138e046c30484a3010e34fc0a8829b107a055214dc481250d054608d8d3f010e054425186090f5a4f542d4859d09a612bc14d8c8119f2340423989fe853707640ed87e7107a0a6c49a8026907b16a42d1859d0b4e323c13f91fc8fcf075c9ed803d053633240a08c8e8f5b272408d415592762b8208dc3c3094605440438d3f00060ef415988df02360a6486993d50f5a09fc48e927b0fce20f40aa91ef27c505560208154923b32dc14b8d2c8f5b341414b8ca6823734fc46f83bd07860acc30484a3010e075c08d8621130e247413f80c91a1a26848f091408237054469f88df02360ef41e182b30c12128c04385a903b216740ed8ae109a628bc2578465004e1eb49ea8baf04fe342c2398d108f5b16a42d1859d0b4e1eb43f48a3a95c3) (q (ReplayFast.packedGroup 6 0x50631f86ef044d03f607e8d890cd62304157801b00e2050412040fd81fa4aa4005941281fb19ac07e841b0afe1ccc2fd807508c61fd22fdc5a90b4616742d387708aff0a6c07e85a90b4616742d3857f194e17ec653848309c63dca2bfc5a30cd60a6c07e841b0b4e098c2bf842b00ea1fd424190dd191615e40cc8d61195a138c6a7457f8836098c07e857f0e7635dc20d80fd04c615fc39d84eb19791dc62bf8263194e17ee27591fc8aff32b42758d4c8837026463944138e7631e2192c099076e0f04067833125390c8e6c38099064631cc6c2825b1a550c8e6c384130c960c8c19292a9009a012401480450132106c07e8c7319ca32d40298d851aba324c6668d8b18de04040d691a91935104e04c8c7308263612259c4cd01c9106e0ec85a30b4e01c41a693ea8827099c6874323813231cc6c2826f1aa1033e0678c6518ce092c63542ad9a3a093469a410f990206c463f40cf819e098c12b8d04819f348c1268d08813333fc04c8593019e0a6c10b806715c243a43d640fb83320732067cd2b021e092c20d4099821e2f6404c8d2b0496343a04cc10f19fe168c2ce80cf0856121464585fb007a026404d888503723332067c0fb2422019c232810f17b233fc067832309660ab420944b38b46167409c88468827168c2ce88db0826123c2fd42ad83b60ab407a44138826099465b8d6d09d63652209c5a90b4616742d38369896647f2067c3bd076e033c9b8432380ce085c0ec81d703b64574458809b004d043e0678d5081f733fc06783c3077a1dc40318067056603ec048810f1a6e32b4691810d052e2842087c77101f6024406783c1077a223c033835f00c6002c67f83b70826297c1918087021e04344ff8d3c8647285c1b98a1481f71dc4034806700c6033c4938369140e03ec19184eb1a6209646ca40fb9aa603ec69b43698ee201a40318927019e0da46568d4d09d635521b4c5a3111e1dc403485a711ee123c8fc86670afe33fc1b4859294bf32a41288caa924f1a1467f83bd019e0edc20981d722ba1dc403183c300ce0acc034888f0b4616742d386af13421ac4332857f124e164c049930311b5249e3b888f7096201a406783691aa635342348d4a86d31dc40348067111e33fc191836908aa06cc54048f7877a1dc403183c300ce0acc034800b019e4aa452f88f721a62f0247bcd291a9e094469e477199fe0ef406783b70826168c2ce800300761dc4052809f08ca04d4423c5fb19b6249a3b8c00300761dc48c6884719fe0ef406783b7082607640ed88f7004e085c5fa8a5e976b28bc5da84eb1afd23de0018cff077a033c1db8413085622c446c8135013a164c47b84550b3a336c865896a91ef033c66a8d4c9163075c652488f99fe07640ed8065000600ec423888f14be085c1a68ae1004e10ac66f88b111ee27fc2484cdf885601940ec85a30b4e15d40cf48b1813a22c2447c065000600ec0ec8cdf033e0674052871b111d337e032800300761dc48c68cff077a033c1db841317eb2fd43414cdb83ae33664aa8917040225c25fac1d90b4616740ed848f013a17ec5fa896d12e2009a66ac5a90b4616742d38d3b04ba211c8fe441b97b2343a1b4ccdb04962f6466c43239a4e094469d40fb84d6095469140cf8b46169c06781c7083603ec10b91a715c215e41b48cd508c20c8a66ac21703b2075c0ed809d0136463401391ab071633fc46c8ca592aa07f448b4bf583ae4e8c46d49ff899a456a1b4c66b071e46aa07dc0cf038e168c2d3836901f6505c8a448f78146164c02087ac86d3106c1b490bb0c13049c096800286d3106c06781c70786168c1de80fb0c12027404d918d199e0da4399873b072e1db417986ab05790da6667918d0b46169c2bb83c3077a0f0415986af06d118263048097231a47e2304c63f07860ef4051803b0006471415e839705e503ee20d884701f5106e06781c7012a018c033806911ee182420d85928c1327fc5ec8cf08837033c0e3809500c6019c03488f7001607242ce85a717ea1eb4304930d0836155a47bc5a30b4e15dc1de83c112f60da6399836911ee4a4c6b58a3b1b360d142b28b7e947713ac65a48f7994628ec67140cf819e23dc66a806300ce01a40328cdb19ba328c67182551949335647b80cf03b2000c01d80a5231a211c66a8ce5033e06741ab888e99ab297c8868cd919ba098467348f797b2343c47b80cf00c6019c03480651946336c671824f194b339c4bd8a3b89d633a247bc0cf194a23dc66a8cdf14760d4c67b4a3b8b46169c673824f1476336a66fc1d90b46169c0ce8ce7049e336c8d387f50afd33560ec819f19ce093c66d921119d2436c6718cdf047e0ab466a4cdf842e2b84670921119d2338c234859319be478c66a4cdf99c633a40ed918d047a026407a8cd589d6328a47bc1d90e6623dc0cf873b19d932965ec80cf03b23354032819f033a0d5c1a98cf111ee27fa5ecc03f255123de2d185a7111e26242ba488f8b46169c2438574882345744f440cf819e33fc005803b0006168c2ce888f11ee04e417a84110bf923de2d1859d0bf5223e005803b000600f402085a90b3a23dc05385930272134c4478bd9199606ac0eb8cfd19212f66541850b14f9262631f925491ef00f404c8885111f06ac666488583ae180c4f443238f5a507207dccdf1a55033e0c085a90b3a) (ReplayFast.packedGroup 6 0x12ac209857e892b075c0ed80e6823b361c0eb81db055635a2045c495283501566c386850132002c02180550956036404590cd08261b1c2bf408b89d207643cf88430112022c084811d035233ec32b84570abe42ec0cf8ca1035a328a274c1db00b2015c0298d2719620ac407a4055808a010c02380bb0132075c07280ff09d21e7c044800100b2015c02a81a91aae33246868d2719c618c43f08d611a9913a604c8d8721ea13a46638d0b0c66088c34c83150c8e3592274d0cd1ad618c4210809903a6016432b80890f3a210422b865d0e961d3462d82110f110c8e04c8d8703ae076c69d805906460c94044879f0f46433445084b301ce4f3c2a544b3895613342678d3d227a34e2192c1d703b613a2191c0ff03ae03946c384cd0a1234f20a8c0cf02a203fc1918d3b1a8a361c0eb84df096634f2191c0ff1b0e16a42d1859d0b4e042408f86bd21f635fc4ff800b217505460678151064a195405d80991b0e074c02c865701121e7c3ce90cd1082115c35e8c5f0ee20c8c32ec5d70c621b1c32e84368ee3317c2eb80bb03a6011c0228d631a2e18c493186c70cbb127c937457f899a133c6ac43259b0e00a401786bd0647075c0ed83251ac505460a880cf1a8a15fc19144e9805213a22bfc06d147208de09590ba82a3033c1e183bd056a054469d8d4509d608dc65544e9805e34e4192c4cf01cd08de51c812b01f105460a88057019e02ec04c81d30d7a317c192800b005201140448d17046e31d2192cd8703ae076ca0382ab899a039a0a8c57f1a3d033e00182ab00da13a406785fb1a3d033e04c8003055601b42748d87019e0c9432e877100560544643477180060144043809901121e7435984db0d46362232ec00300a2021c6a08c951a5a365401590fc89d3033c6c383250556361c342800300d601b40678051010e0264274865d191e349c671802b01121e7435984db23120a444d08d748cbb0264043800300a2033c155806d00d6361c34284e90ee219743369157193d1dc604c802b01121e74359884119ca361c342887f0ee2136c14889a11b191dc634d8d8727ee34cc8ab8d3489d335b464a8d2d19ce00ac33188450112365c3ce84e913411d9e3638d1e8cbb325463f8c85193a11c442244a389ca128c20e44e58b460ef41e085a70dba1d3c3b644138c6210da155c00308260aaa251c6850ece1ab2209cd8700164aa2155c0cf0006014404380991b0e0f0c1de9411064a02243cf90f508260aac14882b9094635046888c9504fe2caa251c0870006014404c941101121e743da84a3194e0a7464144a3810e000c028809901121e743da84a319560a7464344a38c66026432b8d8703a64a343638c5918f61394a058c90882735b469d883d10fa34321b4cc711ee50c9663083691ada11e423b8d691aae4fe432a42ab819e02641558323064a0da441e8b2a86d311c46c243258132021c06782ab0b52168c03b859d0b4e4ffc1b4808700060144a0880890f3e43d419186a3058e21f46ca43239cae34ea155c077019e04f4a08800300a2021c04c8d870d0a4fe41558c611a8234e404486310f3e433421b86af0956184404642ab80ee021c04c93ff010e01dc09d8324827b021c04c82aa819f021c001807701320f0c1de807500de0acc067813d0646289c192c2c71449033e0018075019e0ef403783c30566014400580991b0e237c23183251a5a341468f8c8508263492231c47d27d10c960018051064a35146ca8d171932358c209c47725190c96a08800300a2021c08787f30f46022420982a1175e0c9425184770fcd0c966a084771a71043e32e857d046a0a8465540cf877a000c03783c300ea0acc0398051010e02646c3832511be033c0878d451a72347c6558d41190e11dc92e410f8132118c0878cbb0d7a32da087c10f0f3a1acc2fd888324d236522fdcd2d0aff1af469840cf88fa033a231cd8708ca033c20dcc6f1b09104e65b8477195d0c96001808706460c946c284791af10c96037807500a202641928c95196e247465c43258132014403a807300de1b1c14bccb3192234a408780ab052e2722087c00123a2043a191c3bd000601bc1e18075056601cc04c8d871a3e32ac6a08c8719ba34f4015847924be47446a2879d0d0a19bc35991891a8e1ab43b38d48855704f450640cf899243da04ccd87019e026420d82ab0c960ab4001800b04510aae1558d4104ce341a155c26d04be344204cc63f05560854156800300360c9433391b1013231cc20983231a8a09a46aa432381320aac1568c730826000c19180750afe01b427584628aff34ec1348d4c88c732b41348caa88271ccc192c32501320aac1568c73000601c4039806b064625ec631841309d634ec1298d26882732ac1298ca8864b0c9404c8c730cd60c8c39d8c76864b0aac1568003001618fc115809918e60c9439d897b071231dc1e183bd00da0ae412043258c7e0aac1568003001608ac00d809918e608541e183bd0782169c1b1832300da090415c86850c5a1b9436e43238646260c68f432384a6095c69b42ad808a4aa2155c099055631a4632809904ba104c63542ab8556341c9f094288557098c12f8d370e7635220a0c3c3077a0aac97f91a681fb4f5c68f8d07049a31a2067cd870646106c07e81410132033c39d82ac828303f41db859d255201240a08cc50649))))) (q (q (q (ReplayFast.packedGroup 6 0x10ac645848324ae0acc46f8299133e009c02882ab0532021c044879d0d661ed402a810f190a0a7465440558b52168c2ce85a719320a7487d402d805a011602a8d6a805b02bc01480010132361c2158c8b236e030401690bb01fe015c6ae842b1916076c0ec8027042a04740eb802f01121e7c866925b0c0a011421b405780ae34aa016c42b0052322c016805700a632a2016c3bd085600a464583c3056634fc0ed81d90182009c10a8ccf015e00046c391b70cd20264357802c823b075c0ed80450239030605780011b0e46dc2158029191634fc04c83c3077a014403782b301820ab401640c18cd24692016c0c1005a1afc6ac8c7d005e4f7a016c1d703b6345c6b1802d01121e7c07390cd24c904766828d25005a4f2c93140af827a02640148d3f00aa000c04380af00a2006400d8d87000218fc647802b01121e74359818b00da349c2be811d1ae1062e20d8bc0827b000c03b806f027902be028801b1ad2322c039806f052d015602a802b1926361c000802900aa022c017845300ee075c0ed80e7099e02bc67c408b83ae076c06782ab1a2501560148d8703ae076c1e082ab01160f042298d3f0052026402a8bb51b0e0ab410b80bb03b2076c0369159004e03fc214818b00b20264044879d10821e7c86681d31afe31746ac8f730cb6498c31e8457093e139c937418b83b6076410b80270852114c03b84df1a0602be249859280ab02ec02c84230786074c1de82b5076e015407589c701f201ac07f80890f3e1e743d086b310821f6c1918c7d08ae137c26e8c5f1a6233a4109878f233e06c42b1829505260d040c580af0f1501562298a2f1782015469440c1823e0c92045c0010cca361c34283c100b2114c69f80290c7e02641e181d7077a076c0458495094603fc044879f0f3a433435986af05221e3c15882b3229a039ca0984ab099a03049318368818310a46c3863f0d0a199424a845301823562158cd870052128c03b812b056233cc2c981d703b6039c26784928947075c0ed80de892b006c8a9408b8cca1a14314862b01150f066c380010782106e11b80028783026469f83c1147636221e0c059010e02243ce86b3000601b46c4857d1a550ede32d86631a610c8e681857d19e508de00c801b0c7e047634286650c5a1aac2d183bd0782169c6b740cf89124fa2022c4ab01cd00a669f800b00020f0c1de80290cd6033ca0c800b000601dc0238045019e04748ac812b0926164c25742358402296208ec00b0006011c63640cf800200a433580131b0e18fc34280cf229900a601480450022004c6c380010c7e04740058d271a62271c9004029808a002c0018047000202646c3822f00ae31b411b89c7053200a43ce86b30afa08d43318d70805300a40448109196908de00880130c7e047634286650c5a033e34280110026022e1db859d0d562604272405580ae08bc08480890f3a1acc2be8a4f18f9011600580030002361c02a808b0cd2011c6ae8047284a015c01480991b0e033c3cf879d219a1acc2be8045086e362425591be808b011404c8d870c0a18f411a8d1705220472067c0cf0111047600880130c7e0edc2ce86850c5a128c35640558002002c8798055019f047c6bc40558002002c001804500aa34ac0238099023a033c6ae8d0f1aa218f43f042238c7a493a0a0c14113de0564500414182be056c4f340cf8b4e002c33480131b0e168c067411d8016000c0218ccc819f4674a1381410af2436a045c669090647e202ac00b239600066c380cf000211948da841a800336140678d8703ae076c0458001005200bc08e4001811601540678d870002125411182370856322c0238d5c8447033c02a80010856088c645804727da34e2111c0cf00aa022c00084950132361c11184b31afe1af469e42239a72349411180571a7232bc0848323011112ce3249272864734e414c8322892b361c2bf841383ae076c0a8c00b01cd00060458055019e02646c381d703b600040a8800b00a201bc1558d3d092a34a20a8c001011601540678d8702a208de11b8d2900ae104a11bc3c3077a237c11b82b2882719642094495996604249ef8882882702646c383c3077a237c92d82b282a3000404580cf013234fc111829902a2014c191810901110c8e3ce86b309b617ea111c0eb02a31af4111400181160154067800102a203fc03a90bb1956041c67a415182a201d4084832282a301d49e88150864b04246594151996a042469f4001819e01542158c8b008a010c33b8631011602646c381510002330c66586bd099a3344342928b19a6455c680400181320154067808b1b0e00043cf90cd0826488c9e68d872656362a191c32304461af4655432381d6088c35e82371a79000603a80890002014c0db919727a2088c35e8cf4844716a42d1859d0b4e43ec11b8d7e81171b1c04541518016227445090cd21ea1e8c21c8001199a350c0ad82228117022c067804709ea01dc67a849b0b25022e067808b02a2125402a842b191602641928322892b075c0ed84e886470c8c04443259b0e1e7c86686c709650c8e02b876682a31254067408b819e361c363832480ab033c03b8d8702a20c8c02a8029005e152c27a8495099e022a2a5cd8703ae076c08ec57f01cd01560eb81db00aa0474274c0ff01bd047636380550132361c08e805901121e7c86684950827) (ReplayFast.packedGroup 6 0x438232dc65b0ec5193e196864f045131fe381876498fb1a7c284932698f714b463cc5c3087a154a63bc5c3210931d617282df176d0ace15c82b318df19c48d54c6b8b9226461ee86ef132131a62e190fe8e4736fc6da824f1b650bde07f82f70e450c9e19383c085ef0e4c17b4c0b8dde1dcc1e04b1f81862c7a604c7d127511e3e29a85aa85ef03fc17b87238e461e3a4c4c3cb080d0bde3c082f68fb71f2c0df479f8dea171c3cf478f85e203fc3c747d787ee424a327c32d0c9e0cc2391c7db0e46302217bc2f70dde0f023d4c14f26fd1e7e0b990848c0b0cbc325887e85ef2b641ee86ef01fe07543cf86050e460bc45a883d3018609d44c48c6905ee1f5c3ac868f051a20043ff87992752161c63583e50f511f5e13a80c307a61c8c0ea80ff0b5a17243eb80e5191231aa391c2cf058a2fc2302c79f01fe30245eb83cd0fb6030c39182f11c3203942e487730c0a30444168c6e8f3f1e0460583dd0dde44ec3a987550d1e17243cf8b5098171e04391460597ae0f4c3e888770c091c8e5eb80c307ba1bbc89d87530eaa303434785ad0b920a743918c0a8f3f0f4c06182c504ea1e7c638c91d05190a4e1f68805052531be1f3840693130f4c3e787f903c226241434c6987a60cbc198821d029e31a2636c275050d31a663481e09313053c4c44c6b85ee0bf440f83e918611e7e1e9829d0f3d31a648e828698cf09947c64c659ba6370c1328dd8864f0c9c9bf4c63a14a1012091c0ed02451f263e481c098b716dc62d4c6185ce0b945e54bf597ea3d4497c8de497eb2fd412d82671e71317e2ed92c698bb16dc1e68c5b82b2079262cc195263d31466f48f93049a3d625facdc5049e3742442c2511ba91b96299870d0dca22125ecd08305612f0601d809e976b2ed413182571dc92ed66da824b1b652ebe7938f290d6a3c92570cffd1dc606d470548198cf228ba047c819011d297e1f98416949f4c049bd876a9477019c8d54a399faa3f4435a8fd28cfb119433e4a2f8d1e1b4238fc5c70e3d08fe9bd90d9047e01c42bd4a2787c60dd42024a07879a41f2199c14f066527fe1e68ad8939317642a54333817607820b8c6f502e20cca4e3c2e720f91c8e39187d4934346fc3a3499f8d5244524ccc7730e2a46043aa48f791ee02ba302c3dd17ae030c14e81e1181a053c37d875906661a3c30249978bb64b2a32dc65b119511660cb84590af5262610e8332907b086c41e48838d521a9c44149838b2e4c3a149c2930545018e03180a293034d440fa497b83a24c5c0e648978a5a225a498c6790d9d249e9c9891d8ffe1f5247bd0a5080d237e1ed916891b746ac15e48c19262024a45bc611237522c633888ab80e2090a450c6190c2e0efc1da827706620cbc0248163004d223e17a8f02910b0c0436e46f38d021bca441c9710c5921fe1978331009208a243ec997133218b2423c1bf0f9a20c2422c8332131210e38990e6907b0bfc01346f38de61d0a391c8530cb91be639186f884e70f14139828c8fcf42a491983c48fc30f8c5c047db859e0b6c5eb47a187ca1e823dac1f30816010c8b347ada14a10223d0c3e318091e7e59180af18a11e3e07c8e4701da2d8a3c5c04708a11e262e58f23099a07ca3b8c5231f9d1d9e26685228ec3172c0f984cd1e011d7e033823e8e9b148c2848fce8e970bd4785471f82e607d238cc6a90c591be638f862c8cbb13f4999465b9066101232bc833080d10d61ed84348cab05c42ac4633887a1562304c37f0811181610e828a8bf71c3c38c862c8b5312f42d3c829100116561ed840a8b1f13f42bfc0c7277515f61f6932486ab1d241aa405180a243ba122c6770489158e02f88aa86471bd4191454b87da4b2a274c3d926e5139e27c86f889cb07ec9e144dd8bb64eda26dc3d1259112ce01891fa80bb017490f44af87a60d22158c3eb056104761ee811c80af01a402b44a38072498a030c0610f1d125631f902888c30f649ab445780ca4a4221ac5c72585106e2df9302864309548fa41f187ae07c2043c321010d0156326805487870f6499843c18b9a4e6a1dec48d24350ede03a8460845b013411643698b620d2e28785ee869316e49e343438b7247549e343418baa1414984432583e64f04071432385fa05cca0642b18bb24ad2155c5df22fd0a762db93a8815f16e405742998baa17b214bc71506c50a562e888b683d714140f54293a1061d8c3af858f0686207a11bc373081107ae10385f083a717b40c5d11b0ec1051e1f386a105a242da09ec49f0b6a165208ec6ef0ea5043e38987408183172c0f940af818a079a049c711235d023e1a583a30691022e02181eb011e468a043c1472501015e2428c9680ab012c912405180de32fa022c00b21e100a621e849a8003000463980550052018c30440298132361c1e183bd00ae011403480670566014421887ad046e00a414c8b2c80a3361c02b804500d235ac65a8d5d096213846bc404588ca0144001918d008a46d48788d6b1aba119c6bc405780aa026402b805103b2076c49a843480af024c59a405580a2026450684a3010d00a6034802880a3002c01d8002808b04d44ff402d807218f489f40299a7635140318d7c8003361c014802d008a000463680cf27cd011601684651b0e2624000402d9a7e00a46c3800101320f0c0ec81d7077a076c016808b008a)) (q (ReplayFast.packedGroup 6 0xfc051410b9c8e042c7804d47818e030c5694d45807e018a632c5d10bd909be6a2826f1a8e093c1338c6484df3514137825918c9351e6e3825b1e7535166a28d470496098c6324d479f3609346f74d459ebe3d0c12b8dca9a7334e46a2824f04ce375a6a2cdc904b63d0269ccf751c0209347d14d2ba746285c10089fa97ab0b6c5954a3f84963b9a16bc2d71a5634e45d842d797aa2ee416b8a3e946728cc165c2cb059e0b8459642cb96b20b2c59940c181b603026a1cb3316b20b045a34d419c4e0a147a74d3d966608245064d3b96662d1c16b8a169a730b041628a2c9a6f17948af89e9040e285a69acd35165a0b0c5954d3585920b545a04d339f66378c0dd8e989a633b346f181ad1d3134be43585f09a5b17442b34d2b85960b0451b4d29802e002c0be4d27895e42944c447fba65e1fec2a54cc38b8a330a68bc3e717590d260648693069133c63499220990b0b046424ced87824cac9a24cdb8c8e1a6266ac3eb05b20f3c3a48d16999b0b643509358990b09d41514c61a4fe425c8bc84d48e9b1674666809884e7057c6598cb682ff321413982f722be05fc91e8c610e9a03fc13982f4990b05fc1ef827318c205fc64880ff05ea2dcc59e8b51043e3d62441c19504760d92139c17f04e60f5c1f992d304e605fc1eb83f3110632146488397057606846188b3d16e62d4410f8ec4992345e494f81ec8e7f18fc323873e986330c45c04c8584e605fc52fc3d714bd31f6035819e98eb01c41234c31990a2a0a5e1cc31178a2f0c1b68bca976b24bc0fe89c0963f38646db81011c8d230639991428daf2ed47864327860e0f120bfc17f064d0aa694190970ea105fe13983f302fe13a4301417f84e60fcc1ec841916a209cc07f8b3d05de220c17b83d91a460fcc66a821f19e242a4460876b0eda0aa435486a70b2e0f149b2875519da1b5c0bf48c184e60f641f982f7167a348c66a821f19e242a463a8e17163e030c89286950d2e230263ac27307b20fcc17b8d2319e242a407f8c9101ca449434a8cda910709cc1f983d908320e3413980ff05de0f641f98c750a9a1db48c082af0b464d943aa83612152191c36b888298eb1c54139432781fe0bd46308d1f1e1509ce5d68273268a1a3c63a83e7064e318463e41478d1e051a42ac3d110a931d61938b8c84e70c9c68f827290ab16dc9564327864e3294193839701fe0bbc05447fd83aa2b62193cc7504e61ff41b58d2707824d149bf90b9064e1b7c347814f01762d445b98b3d043e2152693c60304e51ff61ec841707de0fc45b1860317020f049a2937f21721b7c3478b51029e02ec3fe86ef16e51ff617c83cf265e1ff454188111a0934962e2855290ab0f3c42a4d1f971a07f456c4cbd912a0ac265dc36f046232ec9808f9c8f2309d43c8427384e62eb23a6c0ff0e9931fe1f58c7e9647203c18b474b82ae2c8a139c27318ea03fc1fd874a84e709cc66a488fa6ea105a139cc7505ee03fc447827317960bd45f8821f21861a3c9a2427398ea0bdc1eb8273268a348c3478dad1de2087c6438be684e70f5c63a8bb707824d146708d1f0d1e0fc46d6936704e5223e63a82f701fe2cf469282f517e2223c10f8cbc9a4b2d4459e82f7043e0f647788d23a506425c3a94bcf817642e2139c6df079e0f5c0eb8bc515122f3c17c837102b60c6c40987ff26fe42e404380bb04e5347e63a82f701fe0bbc1e0928316a22cf468ec21f1dcd10561f784149a370f6496f4d178d4209d496c4d1387b23382688c3c90635339e1738ce69a1f300c1b68c049a1b20ac685d0831945342685c93c1064a459c9de4d0782b642723d3c275079e1e9a682c3710635340e006801d02f534069bf93c102f50c3e43b87a7061e0a2267ec37b0f5a136a67dc2e7081132c61e88cb1196d33e61e881571966136a67bc2bf20f933d60a7831686330be418c465b87ce196a36ac7450daa1d1a378c5550aae1bc42264cf38c42189c3554ced8c5200941834ce9803a003c0704c7f8bb231fa47bc3cd11ed339e1e4907c9647056c5914ce5a14a32da671c37b18c6136a20ac38d082933862e292bc99bf1a7c3518c109963057c658434783120d1a181c30306c5337628484ec99b7332c0494cd585ee2dca665c5c91995334e2918e1a99a31bb43a04ccf8d1e1b7c3ac4ccd8d1e4d92665c6970dd61d42664c5c9224a1d5434a86972471331e1d98362998b1bb43a34cc38dda1d421a4d32f123a0d223edc3ef0ef61c5484047cd8fb61f4a3c8c3e90d42176495d434787d61c0c1a382b082bb1f3440a415382a605743c84cbf8c8a08aa153c2a723cd32f671491791eb132ee350900299731c6c0cc9109177a15ea65bc3d10b6e057c0f24cb587c61012659c7d310220c5a618ccb3182a0de46184cb386de0dcc60f4cb1a17a0c6a657c00f002e027a64ec2fd0dde3272656c3dd257d32ae1ee8327082d223e5f880c31629042e0858db685ef0bdc07f8c61111d0bde17b8ca987e2329e1ee839326e132961f884e899470f9c97a4ca187960a2238cc6a70e31327e1e5828c82ef002c0bb4c9d87ba18143ac4c9b9cce38dc0808dfe99330cc4024832e992b005400580e2992718143a94c918042004c06f4c8f87ba1bec2e287588c9f115478c432d8c9e00fc1964c8b85ea3bfa644c0690145321e1f58c7c990b06245d44c83887a) (q (ReplayFast.packedGroup 6 0x16e0d48e6901563c9476d805b01de1ee43ee820d041e077c1ff8ea903923fd20a1c0671cd2050c052803d05660ec40f641439c763c947e8934d012e08947ba825d1fea470c0e38ea902863b6a159c0671c7639a47928fd1007e00f47ba8ea903da09740a183b51fea3b6c1a982b297bf16fc5ef42818502097489f4c3989024812613c52b10f64272612d0c90bd5308e10285ea982f012493546038c0635945104bf99a6e457c51041178056045c0444bed9a56347c5104be9846a2a0c3f5cb8d03f22b6202ed2750a2e49e2016c663049201743f5802c97bf0f647c44bdd850238825e6c64d1ebd2f1e391826704b63b923e6c1590f9a316a576c1fd015d2bae35083548c770f742df932c8ae334f459e4383870640ea293c571259d0cd6232806106690e0e705846b20410cd63338682811701843338aea80c32ecc57680610e5e40ea030c72f0e663ff439786670e561ccc34086450c7e190c045852717664084233863b0fbe1acc3f187af0fca207419a838300c241921c1c1392091018639786450c7e42042938bb30116199c39587330d02190c81084670c761f7c35987e30f5e1f9440e83351efa00e405382f303520a4440d8061067228ec7d44335a0c241947fe8f7d08ce3f6c18980390502412419a80a70352206c1c1833905a228ec0308fa8866b04d40978e3f066a39c231dc72f0e561ccc322863f0c86149c8108bc7179a3ddc7fb905d007218ea5e6cf7d007200b41408fbd0c763f5a5e3cbb30a4e18fc3228bc7027204cc7b99047044238da5e3d08105e92ece321872f20421cbc705872f0e661a040458ffd0a4e1914395802f08d63df484b906510360ce48614b0d88aa37e257fc7330e5e3ff2576c681238d149e04590810c8618fc32286810e661cac3979345023a330c66587510b7e2c341718aed15fe149c5d9837918452ece5818c270192143421986931c66404492c8fc08a4f0b8c289906120923f6c7be9099050a496429381391b3d2bfe1718bb315fe3094064850d0d26390c82792591fc52ece1bc821f1ec92bb65d98aed17f22f8410083791e212ece5d990ef17bd2ece2199020961b2c345ed8bed17d610cc80e8fe706263d9a586cb0d183630f410f86931f052c3658686931832310410f851326792c3680c84331832087c7bb408ba10218fc32286810e561cbc5d98bc7268a0474661875319962c3460b8c3b17d230e40af821f01921a4c746808b1c452ece31f86810e5e2f746658bb321d22f325eec72f0e661a0431f8bdd21df0de47fe4c23843e3d725eec11d19962f7461190e98d264182873c7d121c3222483b50db8b7a4c0a861d03b23921fd4771833b1f5133966728400a17f177497750bd8b76154c646c59f0bf1045608a8c8c831717540c550bb8b86154a856c0670485429609c80a8a1333df41318ffc82ef005c0bb509788d606d481d91c91dc5424e6c9935c9f9f16ec7e750818e5618fc3978faca0534eac0f14fcf8aa6167c2fe4fad87b21d4a7cec5af0ba242747cad1d70bd53e363bf83c09f131e0c3aa4f5f8b7642121a3c2f9068d3d6616e8988870f0bf41c392e89ea31e049b24d978dde365a7a1c5050d3e41dc773c6cd11522232762c68f0681399e16e84029caf16cc4fd4e53a26217c2725c36d0805344e3c08d129c8f0fe43b54e29843e3dca70dc66908b51a3634a868c904f1d2413a88270a9538661e881e480a34a1c028499787da265a191c3db064513961e884e49ac70fa496c4ad1879e2b421a1c3d3068535866b08d629c2f245c0fd88fe9c272b6c0fd8a849bdf29bc0fd8ac49bd71c6c2ba4d958baa36542f64c0787ce0f941f18c069bcb37c42398e009bc329dc0fd8acc9bb306648de4dd58baa2cfa6e5c3b106c536fe39387429b6b2b341588ada9b672ddc1588b8e9aab35544a84171872a05c20a8c01502a104460b181109b5b25541008916910b22147ca82531bd5221613488849b4337847c482571f5936762ea85d11755366e3268450963f1754511478b80e245ba08ac0150016037a082cb1f020a368408a8e12823f133c3c5410b869a15d2084c10b0212368408f8e489adb34ec6b64d99879a44d26b6cdf11ada3802136c26d1c0209546eb45a58b4a166c2ab4d9787ba1d620c5c18b0bdd365697e88869b270ee41d8832e9b1b05a40e84d8b8baa0f9c89a4d898be2360689884089aff007400780e29afb17343ac4d7b87ce0d526bbc3d522a91c7e1ed871e91a707ec4694d7588ee403a6b9c19d0aed35c61e681e69a7734ec80b846b206135be69d8df11adb11a46fc4d3b88e211dc80245359a7614d41708d5c97ab3ecc6f182631e9d14d65ea8a0c822314d40884a538b6216bc5294d6b8b9a1ed26b4c6410c8a0cba136c25304da3e8a6b3c643089d2c6e2d985b10b5e2c6a6b2c5e50c0627a40fd89fa939b16c42d789cc8dd30f74374875883a717540e94d639e9e3e2c1268de29ac335846eb82491b91358612f82531e81357e50789fb095e286a303c0c5158d0bfe5a384af159d036606c802682230bfc3034109821604240888dba9abb283c16a8d3a9ab32ccc1008ac49aaf219429e4d558402244a6a9c7d1095d3546816904508e237fa6a7cb8704022b4a11ac23514f207ec5674235840e08d26a6c64908911e2e324878a9a9734d46a14105821204146ce4d4980d2) (ReplayFast.packedGroup 6 0x9841248f9a885b36041258c66850b387477782851e6902961cb80a507b21e04193c88f015108a61f68826814b1e0400d8291027204dc1148397217202940e84229872e004c30b82290dde424a148c78125c904a61f9876a824f0b645fa401b885610a4148801b024e027424941278036016627483970f024dda00dc2b912e207ac00d899b057225c400d89931202016412385051875016615c8971040a07ec470880d1235006e15c8971003636b44c9801b057225c44068e1680370ae44b8850513260c9c14880590856006c2148bc1092501664c983270522119425582470c2e10ac00984291e263c5c790805904523dca02cc0ff094600e441f87a509d6392409381291b763c0402c82d901110c9e216842909a60c9c26a4993852210a421584911bee10a42158493251e3dcc31286170d321e04009842900424d1482780e71b42264c71c457d8d2615f24ebc93313ae12bc4cd4df7857214144b84c5f87da1a940768c5e93270a144c94dc79e763d241298dc69b033e1c1278fb4935726ac6bd4d3d800e164a4b0c4f912c10d561f58354928f37dc4a38dfc929b1ddc86840db885a10a406d494788d23842193c6250c2e0c9a47fc3e5080d234e77385f086930f4c1a4461f8baa25da123c6250c3e091c35548c19f2a2552382c78125ad18a62e484d281b7172c06d441783fe23421b1c20511a5091e15c81eb12e106ee0dd8e7e83d70d8c123896b03d5103e2d981ec83d709ec47f894712aa24e41bd81eb05c636021b1c77306c509ee13d88fe86c7189430b8991023a0c9e2e4869884f7081c4aa42479c460fcc3bd824705d218dc3bd8e23048e0ba40548e2307e61dec4b5802500360aec0cf8363064e004c0ba824705d2105c30f836b235624e447f8917129a1c142d9894702ae0be467c8e7b049239e2123c77b07e634f43bd8e2312d60fcc15d80250036067c1b184170c4a187c357876b11fe1dbc2d18247064e185c0098629060e08ac0ba827b1272103c46080a8881f103c8bb427b8c4a008413d83c4864f1894012862900420c9a20bc625004a18a40108e17064f075c1eb92b9082e0e4c13d832686cb221c2f8436387e61c541c6836307660d92711c96b1b5a40721b2c77b0c4a187c38a917b071a10548a883649b5b23fc10288d892d7407408c8f9512d63f644aa4119800e40742c9842b0852027424985190ee604647118dac82330464312861f004a006c1cb80a905d2073c3578fd6a0530fcc274501d8ee63cba711c6250c2e1dcc7114fd987e63f624b5c75b0bca33643bd839712d607fc46c50158b6616bc4954fd98ef64d9a7ebd17b034d1f2662d81590f913f2e429888c9f8311542764f95841223627c4d1310809354e6a988889357081c10088f883db07ec7c440ef83da03ba490c9ab131612bc49047bb8b6607fc3dd4f898bd6431c2724cc787ee0e3438a8cc708293e0e0ab81be9ecf14543c4d34507be1e227b2c6ef1e8b1e041e04f118d32365a32ac6f50ca93b960608e229d1b087c16a8f489c8732dc97b854081b7036c2694e3389f64cca6b9c6991ea133f606d871e814b009400980a4988307e467e442f8856009400d842f188235ca0fac5cb01b607d2711c69926890e161ea83849c130f74198429785fa0fdc14b455b885210bc37d85c50ab537367aa8f4504a63732703c09d03a137ae0eb85cd2141368680a84b51c710e1617e8385066135be42784e69a7b0e4c96d4d3b895e431c2f84d2587da365252fcdc1049a3bf24f0c5051f2925ae48b8a5f12ed20ee15c89708fc720c443587df8a0a17ba3d7c5110bdd11ce2ea931c883f07ec0ac9028871707fc2f54339a23617a215cc77f0c4a187c20d86ab0572418a190c5651da10ae634f89768523001c4ad427f84c209247d1414385723f12065c5dd0aed029634e817c80b717042fe400780264664232861f0c2e10ac02d80070d0640c2003c42b00b63dac21490050072004c00d841f08ca02940d480a301fe187c239902d192e04e40978e351f8a3c64732827f24f602ac3ef87e30d661ebc19080cb1f42077c8d582431d4e0ce414881c3000e3b5a02dc0130036119420f80a30852016c41d896b02723f442348fbe80b7119430f86170d0624e420f801300361194051842912d604bc64b82bf01fe029430f89e11eea38ec792824904ba3e8c7fa91ab0486071c1c58291028636b402d4b0d84fe38f24f0c46904c23d9a4b5c96b201e11a4822496b88da119c80b441f88ca187c30b842b0852107c3418d3a919b475c29f4705831225aa34ec6ed1a49107e2158429083e35bc6d08e008cbf133485c441f88562c3420f865f085210ac3b983828cbf2784312861f1a79107e30f842b1c0e37e46f58625085e388c70485750bc21aac70286d30cbe18e420f869f119a1a743824e23885210ac6b783351c013496214842f1a4937ae2148df09b431cd41c141198bc204626cfc4cd01c534f6355869f1c093106215842f1bd530ee34f8f20910b17dc2d5483b88ca187c30b8682823310ac21781188fbb031495847b98fa6219c29f463787aa106221dc3e708090ffe3ec813c870f22146d042b99fb2159476642b38d0a1a2415c41018c224f92042c10101090a0637d8386844b1ebc41d843a83db09840f6420f8c6e0a02106cd59167907b607782651f6103be7f7825d1f95)))) (q (q (ReplayFast.packedGroup 6 0xe5c1eb83269bfb0f246f5c3e71a1a4c2a5e3c73b0e472f1c3918efb049a3bb26d0c21704364792679c77926dd33163108619042e08542168f491f0e1a0c126809d1bbd259e171893482eb16ec98140cf8efe16fc06783df268a18040f984cd0efe4d1431386190d31033e48980230022033c0ba89430b7e4c0c47d897302ae33cc34f8eac8e4f48547b540cf80321dfc2df92b30c4243749818943004618ac10a896712e624ec067838f126a25240d38727043e1c0c90a8f70819f1dfc4a18deb0c0200446d08cc30dda33140678fce9b43244c008802312c605f46d04deb86d6250c6fe8e171c221dfc2df83ef256637aa70bce1107b24da2708c95106f224d26fec77f05564bc44a4836d12a137de1b78379136137ae31080110032008c31581a70e4e0734668817c9b7706648844db991924bd26d7c77f25d936b6376908499c70f440fc8ce29b5312042ba4da182be3a826cac5170c0136260eb83df2151360651f8d8085d70bac781435f87620d7a6c0c217042a35ce7748ef504923bfa51fc217042a28fc779491992f2030c48c454d8df215323d5c4fb25d51bee37d87aa9a7b031c0628af29a1710b44bc40e1802a002c070468d8972164429f45038bae140c279c45509e509e613c868c99b71aa47234cd985864512664c77913ad324e2ee8c678efe17f2336c66d0ed930ee2e88992981f1c8438e862c9813177c3be83f30ed92f06347912c97674d1466d83c094bf1a3c7a849df8bbe16fc3b6866d0edd275e2e09320936b16dc4da49cd8a3a18024dac15f1c85045e23a8116935f177c35849ab867e0cec7c848f19d9e0cf476340b182fe23c2021c09b012a009a003c0b10086001a4cdc3dd0dde324a3d6c2db0f5a4ea2336c66d0eae1a1420e42ab8e2a0aaa042c06f08b9014e342866f0c5900ae029802b0109265638a910a932716bc2f645ff8b7a146c2ff411b87b2046a4c5d09125552616023811f08a219343ac46878d0e02d42544007800e421a374c0070dd120f6003883c92ef001c6644719800e1c623f3c0070fcd1be600386f88127001c0494971800e4fc22fdc0070bf525ae00390e2883b001c20e462d800e18b2013c007004d2586878861b0951256e2f087130ed1138e2718e6d09c240d2271c4df09c63992031c12f00c52556020844a92731324951493386da32d2495c45f0aed20e639a832e896719ac51d4117896620e408b492585722d42490c7370aad247e351869f181d246e283907483c705640f146678cce2ecc341442b88562d4248bc21f0515036600380d301b1244600380d7233523b64768eb71b7206b474048ed9cfa36a40d58dae8fbf003c8c5469d9a9e2e7a30fc69315e110ae5638201168d0ae656381fb14e1004e1bc82d50811001e15c8971000e25ac00940db85c21022009c00711da20ac15c89710856187c2d7869d202a37ac0098dd90bc5004e00980db130a26d417182368c3f23b444382b912e2187c00987de921b159478c49038dde4e62476c0db1a1625da214c3c92615046616d898880270ae40038971002610a408c8976885325c406d88ed000e004c9c0842b08520f9c4b08d3d013a125c33c92f50d3e231c45486cf05c624e2480cd0b110d230633c90708027004c46048f9a6722322476c0130572336246cd33526fd20ee433885083d70b9436640079076001c0f5488f8a2a0b9c6c44007800e36b20f5c0db111e07ac4bb488f911e001c46c48e585b62624470c83111a321ac3d743659a160d92447c3e70c2f175428a86170be10e6e2d9829922620e6a41fc8890f5f14542f8462587ce17541e685b30ab70b9c899442f9ef2222220bc3c906f6101213dc5d50a26009619c854a800f001c012883a848f177c3b44025804a036e0098954804b09ec4ad869d0ab607ac30f80db085e165c12388872106328c01242478ab61f7a06dc1eb0bca178c6f5841712ed00960f5869d13be244444487d101b6009462e893281b722243e888872106036c12389328c2f4c4444344178a0a1a7c4d54025804a105c680455b939a036c80a44d58d3e365213dc013057209ec4b844178c4a185c78840db8a32036a1cdc3cd08750d8e16983ed25cd07962e68f50814b17542a5401b8baa1eba009c01309aa245a009c2b912e2029426a8013082e0d8c2d9801b11121f44272839b11ca23841e981e518b6053c2ad88ec87370ae44b880a509aa004c20b85b3003622243e8888721060d8c9d481eb133613944c585b3048e265497a855b0736209e0a781e480370ae44b880a509aa004c1b1801b09ea17c232fc7772251105e48088f9276223421b1c363082e23e2009c4d5014a0ae44b88e17002507b61cd92f48027344c15c897103d60ae44b884d5202a006c27a80130ba6197c413892b0b921e040f68cad135d197e15c897109aa405400d84f5014a17ac44487d111f2197c2e48781195a240a413c2b912e2135480a801b09ea174c2f588890fa2221c84182471266152c53d891f124a0a161748d1a848f316c1cd83d325ea266a010c3d318b5004e15c89710ba6135431286170d324054052801b09ea17ac44487d113ae1e94009802101ce189430b8699048e08ac490865f12361a7c14247a58f02047232fc4e5196e243226ac6250c2e17346b985cd1ea2197c00d44d394be3bc2251cc09111110b6845842d04ba) (ReplayFast.packedGroup 6 0x85c49a82150f7610b447d821b1071241e1ee8935076204b400089a7042a263410f82170f7610b447d821b0e5e0d844d28f5c91cf39ec4d24011859a004447347bb872a0b3449a88d511f61cec3dd89a711f61cdc49f8935025a085c10a8bf5120e071c4a883150e620e3c79c8ebf1eae0d144d84951926a04b410b82151eaa3e3c1278fde927f23ec49a812d042e08540e4893e8f7723ec49a812d042e08543dd893f8e762fd23ddc1c926fe04b41fd88fb0f7624d212fc25f1bb924ee1298dce920f24d40968217042a3a24749824f1d352416128825d1b8523ee47d893511ab0b6446a4377926a24144d88377120d244e357914291f704b47ed487d8792362a36bc3ed21191abe4c389508c571704865459d87b60302096c2cd12a221f42ce862b057e189c3108e8112da04b435783f91b1224d447d837f081220c44358e6d122504b6315859d1276007c10b8219042a0fe415e812d126a134e36b84d2927718ac2ce8e8112da0afc49f85d30a0a24ec1e591350b6616bc489896312e70f7c4d1495d8b660f3415f9107080d21f6315859d003e188430c8773126a371c0aa8de68b3b3a043158d550ee61672315c9510c56244c1e68e8112e6355467b462b9d02257400f8973057e189c31086190c5621f49c0938913a125764b983e7003e0afc49d83410d264e044ae499b872a266a493c0c9124e12ba2cec3df0b39379e10b82151de23ccc1278efc927f0f9449f4ddf9f523df41268e0a95d70fb4575490586e60dfc4824dc7842e08546f384d2881b085c10a8dc7081a377a767c1b51b79042e3fa810a9cf31e041ec89769c9317243ac4769a6024dec3b4489587ce4bd4171889486b71dfc916435986b60d641e24dd3842a009c13b87b1048536ee6bf8d008c47188c34c4dad80ea476a6bec651182d347e24080a2866716842cf91370666320a19ac741066a1d1a688c3df1af93336320863f0ea1068e007800b034503be0778f72998f0f348994c818bc21c4c3b983f90ed9103615f840c858b141c1624c5d83f60a520f1c5b703c5303e3bd8cc6868f0dc41a349498b7625225dac38f1b752bb62e28dac94bf07e462e4a078b764b1214bc389052d0a061ee82808d0f0f34576405180de0142155c77905551316262868693c712148ee430f879e0c3a149c74905251e461e7879093bf0fa466649c1a746347a3edc38d0fb526de2f0911504f2303a44bc5e107b20fcc32f46dd860a1b72336c6ed112d197e3bb866d0cbd268e3b98ce08c671bb41ef816b225a18cc2ac91b51175195e1f9877b057513c62988554854b0f942c0858509e20a94430839d0cad25e60b8927f0ca924be7c485ec92331dd44ef48d5857e00044c682e312f11eee10b82151d021cec6aa9142881b085c10a83ef9b8e092412f8dd2859b1e041ec821904360b343dd83c4859b24d400f92d10c4e18841f986ad07de085c16689a3136e08c43518faa859b189c31083f30d5a085c10a893f0d420b347c28fab1fca092c20690028b3b007c31386191dc9007e46a80118b3a004474080ff1c92007a091c36d05f2344200fce8112da0b9c00f90b90176362409183cb1275048e1f08407105620bc84187bf024624fc65183f912e502c63e888891235007e489859d01620044740801f0b660f3448c90e703cd2466061893a8b3b00444a840df8b660f346c540b181fe3a04008801f016224bc4e0859d140e1dcc4f1401f976a03fc10493a080233a040088d8912da0fc41f983e10b9a25cc49f85d50d421454169801994be42da008ce8100223b9c4b64011803203fc008801f01be0f641f890a9190224643c0874c80333a044b68e8101fe189c3108ee71d9e0f841f986ad127e00644b9891309ea39e2767c7811d9d3b9e0ff89129d9f0f6485487bb8e9a24d21b1c5d506c5048e2838122858b0b1407687ba9d9716cc9d64ec7879616bc6c54eb78fa222241b44df787a202ba4d2cdf7134e0dcc4d24e818c76033a2cec2bf00021672575c51515d539e62d98aea9c93254407ac8d5041225b200cc019003e03d410b893f11aa25b428a8e491dee0a847904e6d8b6641da65cc38f1971379e10b82150daf1c8c39d86d69a174d7c2fc4c638d463c3a4dac52b136926ae35182a4933b441c204498791f6081c4b6497f879a318c62e497d9c163b8c0d68eb0929317742fc48f18baa1d8a46ec7750781078606181e0917717340f7459d8b3a0b9c16e88dc8b3b239c16f898c8047008c4c382dd1339008e16382d1131900062ce83930152008c00083b10b3a086c10a8393065e0fc410b8735085a342c163897c804700041f7859d0762086c10a8393065e008c45d821711e21ca405440238726085c00c8023042a06744a492e491e325fc4d588f11d9526ae1a289ab1f0d25fe7dd89ab1d9d22ee000859d07de25fc1d88217043608541c9832f117610b24a4c7351cf1167600083f1127e24ec4a183ef129224d410b8215058208c410f8f388003086410d83d9078a167452f80009a17085c10a8d0a9bb739b46e24dcd9b9a376c7c7824d1bcd39f67a082551ee939ee39783609cf310b449a4e6d84ae3ce2721cdc71bbf377c1268f869aab35544b64ddb84be09246ed41a5834a37b40dc8daa834b06940db8e9c9c47388c0d881b71cfd388e6d581ab1b6138760de81b11da1385e28e91629c23)) (q (ReplayFast.packedGroup 6 0x257c9c0888f11ad24de21a894491c30f9c470841692470f241bd85c7884e109449783a7075248d22a1c3d70a86102c2e389648a8717442108425124620344b2895f0b8e16c486080bb0973150c25c85e89247053c1fd85d112ca235c2e38435040a43044a280bb124624dc43885f0926f081444587cb038224da491c421084a16c428885ed09733f2c25c49078aa23c5243ac50711d521c64af8953101a145446b48638a0a17c2411c3df0b9a261445d804b00aa11443248d1089df0e2448344bb870a108421284bb12de245410285d1040e16bc46b8953101a257c27785430a8f2f3c25c4543870a13e44b744ef8842109c211884d10a221bc4338569035614fa25dc9150842109c2e683df08f617442d789e109dd11ee4b7838592da0e142a3882312ea12fc4d38c08870b208c4c68421084e1d244b685d908f607542db89b110c621c429f853d0e06053c0af86df12960e144a2447b922a21d42de854312da17644e785471046263425d8421084e485c406814f12b2235c4db853f11fa11ec43448758a86151c4118bdf0dbe0f0c347898d0842109c212853d10d2214c25b895e8a8725b42ec8547084610942a18863219e26922a1c96d0bb2151c21184250a8621d43cb89a48a8726342d6896d0bb2273c4118421084e108c2b3870307b22f7c36f8543029e485c96b8922939f1e14411454790461e142a349b79046263421084270846485c1eb814f252a14fc431886f0ace1c0c4a549a78d361bf44d349b1884e10943a485d91049269e2138423084a175c27693b90acd21c6213842310e1269634f84ec92db25b44b4498d9046261e6898964907712e441d853e9047208c4a949778b82319a4b6c82312a6212e2ee85bf26c5208e425896d2686208c27a851b11ba27524b6c8230bbe1de42ff895e91bb176c2118425127d212e46b84bb19e6217c4ba447b909611ea45fc45b08ba1844005844c90f7113450347b38896112400587b290e322fc438447b8842108c03f847a909321ec29f47bd80fe1084211812508f621243de429385261fe2411c823122a23749cf896491bb208c48a83df0b82102c0a781f3017612ec4ac850d0842109c21285b509722134428908310ce328c2a289750dbe2372411c5b903aa106c4ba83e70e92109c21285db104525ae1f38ce292cf0f341bd91d509b523de17388f6842f0fe410b44bb8976254628e93428d0f1a7c32d44efa66a102a25dc9510a2e13d446b895f0976217c4ba8687122a108421184250eea0f7c9a282170d1e0fe44a080ed0d4613bc42d884f096e16d4670896492c71b7c29e47b98b6e05643dc8a5e92a3235c8c389750976217e1f392f510be1f7225dc9530976385c46b493590ca14fa3eec5db0846109434f8cdc897712ec8b18952897713d428b87dd0b7e254c1e1868f12be25d43a485db0976075449a44bb922a176c2108423084a430405d869f0976459427647dd92a6145c4af84bf0d360fcc3be84f50842108c21287dd0b72031425c884d219e13b42eb82bb12d11f763be89d712291a1e21084250d0e16e43ee49438d1e3442496c9cf270224b249fcca30d3e4b32494c909137a4d044944935884e10942dc80c510f124662de90e492270cec7d04823904636e241ac9bb11d24e04494454789ea18020e0c07d06fa07022a1c5430b06151a1cec3dd0dde2662152c0ed07ca141c10485d3054a44d448d839d106a221a13fc27f1cf91f062f887c127752446488902708d64102488c47708e24032483c2fd1c11153e260854f220923ee575858518bd239e00d88d5a18e37da45fc425084e208244bc3df0b9a34223acc5bf0eb120e60b082148f7713246a647198796399a37cc5d5174d006e2d8801a8dd30f7c6b546af8d263d0a356c3cb1b150dde1f983d90b920dda105c3931a2605e20d1c1a30415197e1718fbc8c5b09dc05c46278c4e37b41268f5c8c4f092c12b8dc88c43164c7944049809232fa30cd38102024d122fdc77b025115363bc8246883b19e427d8ca30d3e22fa206ca2f1a2100060008e7886ef000432f42cd8002225a10dc001136d001e0008006843300042a640438002010a029c00100a5085e0008918842b000448840d9800203620aac0010dd104b6000897681fb000438c40f580021be2049c0010125033e00085fa80bf00044b5402780021072011c0010c59007e00080268023017c8d04001802223ec39d800080233a0449a8215042e04b41668011122500060088935059a00041bb88d501f9000610b80010046189c310821b06c20fd41fb86ac8003008c008812d042e086410d80cf056a0d8400f80fd00020dda067c12d042e24d410a842d11f61cd40088d93019e03d400f80fd059a1abc51f40fd825a3eca07ac12d042e24d410a842d11f61cd46c980cf004600446d083f1134a1abc6b94023825a085c49a8215085a1cbc47d401f825a0004011401181ea00441ee80fc8023007c0088967025a24d43dd8cc481fb03d41d8801107f604b410b8935042a1eec21688fb0436239a07ac12d126a1eec00889671b02004474080f511f600444b3812d042e24d410a87bb085a086c662873506f20cbc4a14011825a000441c8907002204b410b8935042a1eec21688fb0c4218644d3873502aa24d40968217042a03f42068dcd2152269418983f50046376a41cc907025a) (q (ReplayFast.packedGroup 6 0x37c1e5907d27622c9a06fcaef01be2ffa0a9ca1f119a2e2c4778153143e212441a8b4e91eb44b417a876091e72f0436648ef9716287c42488ef11e617244c88a8115ae16cc6208b7091e723bc479470b8e1603f2479ca1f119a039442f851519a523be50f88cd26fe42e49e088ef07be287c424877326fa04b42838f010e22336c17848ef9afe23ae1ef8c0b134605ea471c3cb0a2a16c4063869311d60da42c684bd10ae20cc40188e291d70f2c444889310ee20cc471c8e3074a3d62474c15b037d238e0638693051923762d985b1163923663b98f0a91af41f462b48cf8b620a52466c8cd157e080c62348cd8412081455948b3a7622d3a424c84905be2fba047c08f1189079e1e881e690eb01040e8487183fa2b5a26cc22d09b121a60768b6090bf217c06380c515dd217e5fb80c3163920d641a898890930b6c5a748359056420c40ccca3175505360a6801e82a70f9c5d54005800a054a004c00500111e1e00287868c1f001430747dd8b7a145c97d47c7a4fa448c89542a585ce1a8c15247bd85b61ab2392c6b1123e3cda306c07d05ca37a2305c50711f5171e1f18b7e8a7b0b6c28386ac896f0814540447b87e61dec969442781924e4a212c3e70dad001e9bf80072171108e1f9894c87530f9c168907b0a950e161e5920e867f0b441f2913486631a946bd42958a0a1a7c6bd421981f239320c6cd5306d1014e3c292d6800b001410c8968800b014c1d48953084a1ef423d85b30c1a0014213860b0846174414a85c7110e222443787d10ad234b4839833f070a063210cc7bd00a611ec2d9833120ee014c1d4895308f622243e8821920e50cc621289750ee61ef44b284b7128a0f7423d83310843174c4c943318752254c21289750e4a252c1f187bd096e251402983cd08f616cc21084271112224c3e88865106641cc29e8405029e1b7c1b5833107720aea1d4c7c707f61ef432b83a912d11f1e4ba842588f6014c2d987bd084e10949df90e08f7b1ef4029847b03f60804213842512a625d447e85d5277e230c2a58ca512811ef6029847b03f608044a9902911f90ea623d850512a61ef4029847b0b661f1c2f586fd110e17ec86783a88f8f014c23d85b3084e108c6128d2c8f7b174c23d4305860a50aa3b6c0930ed912de23d8053196e057c3e98867096d14be38b870d004508660a78aec81eb17143aa875107661a5c34a80f5043214bc07e47a987b21ddc3aa45a78b4e4cba36bcd0d0e31150e3768cc310321cf225dd0a3024512e63b9895b268a19bc1ef877312b604b43428bb286cb065c06e416b812a037685c80d581aa037400f4111842a42e2074c16902224d3410a81970122072a02ac2750dad014e074816b00aa243c23d8053122a0d9447782050baa12e44ec87a910910d96074891500a611ec02a8365125912e66898543137d0d961ef85d5084210942d8850f097617a43ee89d880ab05ac029847b122a01541b288fd130e17547b2894502b621221b2d0b901761754210842511fa081446b880d12be16c425c405582d6014c23d85d5122a0f7c3e3814f0f7a015441a83651092030443a88350f3e3434283885e86cb20d41b2485f87ce238c20b88ce906b08241039381119d12de21084270b5e14fa02ac3e7029e17543a48421084e109441a885f0b6217a44438889104a213c25b868f1a2201546ad485f9216081c42485f11396224c3cf8833082e26a241ac4f912bd1ef6029847b122a1ef44dd85b107be175421084250a1e12ec2f489bd0fbb22244278bc1096d1ef648a90b9095605ac48487c700a611ec41a8205131e02ec0a785d50842145416f88490f7a26f44dc890718f51f1e9bf891482d71f74029847b122a17549bf814f02d61f1c210842712ca16bc29f8865111217a428888708fbb014c23d89150fba4dfc2ea814f02d62594424c421084e16bc46689928fbb014c23d891504121f1e2ea87490842235c9bf93412702053c4b288231ab61f72343c3c90d0d1c1e36f8f4487531a6c1d44053922a03a402945478d360b3c152405380a61dcc4ba41f5829e07d2029c97512d20f049a283df19c2014c08f90b8897716c421084250a8e1084213885110ce2362029c6e30c8e1084211895b00a640121d4c423084a141427640e981d224521c2c7c711661c1a14bc84f239903a625d934101d106560c88195042903a614b838508f625949bf90b9029e02ec21084270a7e21a442980e912bd0e161c283a913b616d44e943a98b5e16c44e54297a70212ec1d482968fbb108421384250b5e21221d4c1f126fe053c1d485d107f612ac210842712ca16bc29f8865111221c42f443a9870a23cc3c0817e852f0e1414b88f313860ea442f89e487530e14479839f8ee605fa14bc4bb03520a5c47489290b5e0e7c4e285d10a2a17a444390cf0fb90e7e2d785d10842109c28a85e911121dcc432896307810a5e25d839f26820a5a1cfc20911ad0a5e2e88297084e10941d383a9246a16bc4b242978a8617442108427052e23d447587730b5e264c1e088890dbe355a14bc5d1084e108c21282e70a2a223c2f88887112621bc4198d2d0ad2101c0c0833f07420e7c1e488250b5e26cc4ee8297135912ee47e84bb1229171e21384250bda171c44383a1073e20922a1c50511b912ee23d84bb0a86254c4b2893706f6081c2e889230b62) (ReplayFast.packedGroup 6 0xe2e863838a94ab14440628a2f82b2107c0f1858d0b161f543e9885310ce12f4517854094830f649a292d726fe42e45ba8b8316a61a3c59f814f01764de2517c68f145d28fe25780c918e128f60bc8e84945f1b7c7d64a2b9a2621c2514cd131635181e0638606941328240a386570d62263c7944a278ba63ada504c1470cae1ac43518f2893ef0ee430249e196a612bc56d49cb9a7a282c0648a3c9377174c1b4498f8d3e2d924c2c4fb1395259e28389ba8c4f189c51148ab9156261247bc1fd11ed239e0ff88e68bd707e44b341a3838e068a0d2c1a5131d0d961e885ea8327064c1b2420b872e082a484c1b31d9d240e10389088e1f0e5448143058e1e0c1223dc3d508f5156e104855a931716ec4c547ad83fa1eb21cdc2010735206e132881a871716cc1c549d384ca492241ac5af1069273e1f28b5c92ff0f941f38b648c13141c4fa457d86ea273a0a3c505028d0d2e1b8909e86630b8c304414793ee051c4bf857d16ba233c5b2414792fe2784198834b0b6216cc2c0887115a61bb40a38d10869716c45d0433193c225fc2be833117420b442e9834b0d460cfc44683c9079a22a45ba8adb0d9a1bbc4a1497f93ee15f44bf8b5d14fa0b444a68b7b1ca641ba4bfc9f70afa274c539894d0ee62d5c15d83e306ea0ec44d18b5f12fe17c45648893181620cc4398b5493a727dc2be894d0ba616c42f78a09112620cc4e982d120de2cc2504c5ef112620cc44688a914ee21cc16886a3067e29d436683cd0d1e29642e68d9693ef27845ac49e58ee6256a4f0c57d170e174c2d885ef111a22a44e58b4693bb2b3c26d8b6893b7394c20349d98b6216bc55c49d58796289a4e9c2c90c1127461f282c31311273e1e68cb493971a8c47549bd82b2306a475c693137915f62be8207046a29cc1038a7d11d642e454280bb14e2265c13a82c3118621dc3498c9e938b0f2c66c49c3995a26fe6bf817a8afb23ac9d38b59170e2e3c2be8b4691d71dcc2f0895b046a173485c937f278249dc3c788ea937b0b1c36649bb89f2292a4dcd02f209611a480949b79b7642e22bcc7310af126ce65c823e93631a84692441f8b66107a4d6c1b51db126a62cc85970aed269e020803d0aa92696032806925dd09fe13f8f4f1f16093c7e8462781da2d9212bcfb31fa209647c542518c4e094413182571e81189e3138f988e2f1c5c03086828aeb499c2ba498fa2fa36f24c6c6150c3a1a0a4c3d16d238909463138dd68477375c1288dec833708ec0cd910891572ef433588ab2379261686c872f0cd631d42bd45eb85f2055c682421782b6085c2f5479b82b617ac18b879b11251bee2e286fa92eb03b45ac496f8922010424c496d906225a62828d2e92cb17944b1c5230a0a3c8a4afc52d0aea01cc8c8495987ce0f8c5c140b1816235c21b1c51506c52116422889282ab17240aa48ff859e23fa4a9c0fd043525362f087730fad252e5c48b69196e2b3a4a3c5b30b5e2c424a2c5b30b5e2b524a0c5790aea065c8ed4937988a308465b8b169267413435a904e925b281465b8a428f1f07643c749298082012c0e547ab828228244fb81571489188e3d5862314511eae1bc837314811a062e987aa88a3124c24c868108a1248e2838f1a922b1a2c05bc0b7095124461e4869f06f6196a487c83110d60da2183c3070c3a46aa485cdd923262ed23e1c5990f85136697984d892130f9c20b49078cfe1a0401145338a6615e247ec9610b5523ee488894691df110c85d423785c208da46bc379167d21ce1e489328f27065c3c948718b5e16c45cd48698e5a0f023b6c01f08b21cc43b648498a1644ba3c9c193003d183e2d8860e8eeb13e452a476d803e010c9c744b98e2612e42bd462386da28aa307c87301490a5e14b84e68b8f1e4c307425f84be3d1a200c40101be12dc1cb83d9064d12de3c080de810f021c1fe8d110c2a188a200c0df1eca344c68085cd1ea243046bf84cd0f02287c200860102fd100625b8f6685e7005c005817a842f44640e040df943e085c06f88711715037e06f8a1f10922e2c3bf8cc9268a18045d5868f09ea4ca214ec7d110a9033e6618cd10d2a033a10bcb8b042e287c17388691755085e1798b8b143e085c06f87750bbe0b9c31d8ccb0556235c2e38ad711de100414e8ce119860ec434a876c91df2dc41b68b7e853b20b43e88b4f053a2e8a459c517087a124a179ca1f042e0bcc06f4869a2062d3a179c77f0a121e2210bc0df1716287c10b82f30c76235c4e38baa85e7106c06f42179716287c17380df0efe0f7c9a2868f05e6085c4348c530a124ca2434cb8b01be1dfc1ef82f3042e4d143478a1f05ce4e1c5d542f3943e037c3bf886901f22e2c17382f31cbd217e0498e46906b0f2c899415381ca217c70f40df9752287c06f82091715037e41a8153143e145445982e701bd235e1e683c9160122ce41a8153143e2c4c6248ecb17dd054e50f8153106a2e2c28a8849116618cc5d58b4f1d8e2e8a459ca1f171621245a788e31739103633c8735081920d641a8a1f11662b5a41ac835119b0fe41ef81d718161dcc46683c1268a1b8c375810101fa1f9c8bd8087060e35fc45d48cd87be1dcc1e08ccb025a1b8c4664835943e20d45c548cd81fa1c447234835854a2d820a9c153188e287c42488cd05ee30a45fe83cf11ae054c1cf8a1e81bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b1413a850f0d26087c86285e8869f287c23d812918e1078e03e81e318160d3c2d8801917161744392434f93aa078e2d8807d03c60d3c20a85d10bda222443283df0ee633841e086df104910560f1834f00322e2a1a7c07d0bca0d3c3bb85230a0a41221a7c07d02530f5c1f981d70eee4d149bf90b925a2118430c91a5241a04a41e2834f0db5078e0f185b10032287c2e883a18bda22243e88d5e83c716c400c81e30f822e2a0f1c07d0032272c0f185b10ba217b444587cb111a22a444488650fa22774689841507422b2c56a818911d1105668983d9082a266417486df15ea341c57b49dd930a2b1a0f1c5b10ba217b444488650fa2221c25781e309b6344c5f049cb8ba6272a4eac47b00f9272e2d8836911121f4462f43a1959a136c5b341e383aa14ac62d81e302b20e823e0c5d10bda22243e889dc882b1dec20a457f84ee306a20bc97f082d01f62bf807d00321f024e1cb5313aa2e0a3e0c5b1040e2eac2e885ed112620cc1038331167d1e6e5a989d116c91dd61bf80da8aff1e6c03e456187920b5410f8ca1062f0eac18b407d80fa15845c744ef8036221c4449083219e2f3a256ca37095e281220fc6ef09dd01f603e80190ac2107c2008a230b6217442888c23111a1efc7b28d1316ea2cfc28882050b6215fc10b8bfa883f006425682050a22272c20f8af30f822b9220fc5110eea17449d7841f1a262fea3bac511040a12dc5ff8d13145d12b62d880191416287c0ea81fb18ba174444388890fa221943ba87811a26295c4e1852b02b2316c1d0c53f074212b22b0c07d17e6158263ac15b1f3931260c48a1497e7006463a84008ad71c0c2b5460f87b21c122b0c07d0a1e183c2ea85b10ac12f3e2d881468c1f006450f820502a7287c25b815280fb006403e860f198a31242d8850f0bd222244278bf30d262f3c2734cc580324d4c6ce85b10a1e17a4444887716ca2d4c85c869304ea0b1c05d828d079e3d945ba4bd997b2221a307c60f003217542d8850f0ac22e2a5dec3cf05b20df410f8cbf051202ec1d58bbc997f0b6448b460f997e17542d8850f0c1e17a44439083014a0ac49a98b568c1f0064307935316c132fe03e8cb587ae1c12642c505028d31d62e885b10a1e15862f488871112420c86781478e92127c34f90af25ea13b42b083a7104101f600c807d028e16c46ce85ed11121f444f0407d803236742d8807d046a1c9656785050bde22243e884af168d01f63a480191b3a16c439284f90bd2221c84190cf215e4bd434f849f00f91c9600c8c7126a61e043924c7183f62b5a62fcad709b62dc262bc7031dc128a69e0916b26fd20965b48d07171101f627683a70ac2209200cc07d14fa0064640807d174201f45148207070a2d2a580c37b1601311e1f38ba0988b0f8c5bd4c41a1ce1392614c5b3052928a6514807d170d2c061ba8c12945328a403e8b01141128a603e8a2914f930963c08cac945328a432b807d174128a6514801907e201f42ea8a2b143614546898ca717362db410b8b36945301f432b8ba100320ba41f88a290f02435a514ca2900320ba403e850520ee1a7c44483550fa22dec83f8a9097a30b6468e4a9195a6136c5b644a3894617c252ac21f051127d654889f5275e299a517c5b1095e1f543df857f14aa2f424e1c5b1141628bc52b49b78dbe0f3c1a548e986e223a2092c69305ba0492467c2dd1a4d1e6e2d882070529197616d88e280fb0064640807c824b0f2c69383a5147d01f603e812514f22a14287938d14e10bfe53c88cf1509049632b801907e201f454285d5160227a45388511275e049452c41e587be173485c93c126fe33844e1407d80fa320400c407d85fe006403e8d371aca0fc4092cd13194e26da03ec50f05fe01f45a98a23018e1f0459f407d85fe16c42ea85ef1112213c3cd807d0cba17542f7889310662d1c1988b2a80fb0bfc3cd85b10baa17bc444884f0cba0bfc3cd85b10baa17bc44687bf16560b9403e81250c0e3d0c34781e48f3716c42ea85ef112620cc44488770fa2357c50786930f36285c610c3e71eb11e6e6898f65143a284c50682d90f35197606386930cb9306e1fa914e981327ec0648a0e97eb20a440a42ff85fe2fd417f80191902224c41982070b620cc414a8b3e85ff16c417f8bfd8a1e174c2f44bf5840e26ea5e0cf5907ce2cfa5deccf511750bfe444884f05fe2c0485c8b4701764d3a3cdc3cf043e0df414483ab0f35289e07880f3003d0bfe580823505fe26ec2d8888911261f44419850f144e2b1c1e582dd20de362c566894d15b5289e52f9073095e053c5768b4c85ff289c17f4b6b87962b1a593ca7b16612c069a98018861f203c43b82d9061e2b420a3c1fb15b500660a386570031290653e81fb15a526ae28785d3093e26aa475c50f15de200499748a787d223aa00cc8a7148200645ae4a41914e2e82504ca1b040a29f2475c2311909006600c88a714f900660a388a7141207ec56985050d422d2c1f682c70b9a175400c48a791d62d944758a73028e2824475850f03f62b2485c80bb16821a4c4c784e7109a213c84188a714f61b345ab82bf1a3523ae30788eb028e1e047b28a4095df16c4435882916d5183e2ea860e91d728242f28aef150a1a8428780a5118e22a4475892495df07ec55fc5b115b6143c3aec5d500490ce62ea83390eb9) (ReplayFast.packedGroup 6 0x3d637680f481b3059402f80d923fd03061ef80c10b522e7a0dfc1a9186206fa0aac69702a916d613a89d1177632822d4cb510b520b7434985c48b530fec25580990b6a12ac353874f0b5116d625583fb01321a9c3a787730352302c1ef83c119da338436f895b034230c46778ceb16e62ea45d285d7093e16d40ad8c268e9f1dcc8bd8ced15b11a9e0fc81248b8b4e1c5d645a987f61fac3f085a8884f0e145d6431b87be3242149d2af02be32ca04ccb9f171a0c6c04c864682230f9c65e409987ce0a4c2e2811113fe3434201836b0a522d4459e8693085202643538b728223171485c937f272e02ec0a781111786109c5a88b3d19e22dca353c3dd0dde0bf460d887f18b22282344c74f0c09171617182dd176d109e5f3842717761c62213cbe7178a30543498cbe82234dfc0b081110122065485c42938d121f5c4ff84270b8a0a4c5df87fb18090a4e3538293176e1fee1b988948faf0f9c85c939701762d8c5a88b3d16e60f2c349842917764e520cac38f03290a4e16886a10525109e4ff83e716c62d4456c82d10d421a4c13a80c9084e1fec3fc85d9100a2ea4151822f17690a4e13a8293084d1a9e9c48be6884f1a4c2134195832a073a30fc3cd13b9171630f8a2b15e116a65a888cf15b1169e35082d11fc90c6e18d8b8c860b1dcc1824529967a0dcc5c043ad826e3dca18dc6470636169c0ee83ad08561a9a1d6c3cd0b72075427d849f0d26032425e88570fb207a40a78bad05ba1a4c27d849f097a215c4018c9f075a21346408ba90bae298443c8ba50a52171449e45a78636169c5788c0107f223a22d3c31b09f6127c16e86930b4e2ca42e690b9212a4d0405d8c2b18aa16d425e88571006245c5e945a787f21dcc1828ad903ae17349bf909507be0f045d9816111b50c6e27d849f0636304460083cb0d2616a459485b90192169c25e45a98d2642e49a080bb18aa4cbc2da85a886370c6c5a883cd0b7203243498e3310ae2d8c401932e86372d441e586930ee60c6c56c85cd21724dfc84a87d7078202ec0a78b7317021b7c9c9836d05f24cfa18dcafb0b9a42e49bf909526821f5c1e080bb029e300c6068c051a1e1b7c2da82f906362fd471948e983ae17349bf909507be05843b9830507822ecc46dd281228d1da617c842b04ea08341768769043e08c469092d49097058c0b6801e8faf18649a291a522f51cfe1988b508d4f04945a843058fae1c548bd838f0b3e165c35486a7060a008c375873f0ea11a2617182d1177d1a161e6836d19ca2e92323ca831412212c32340ed81da29ca323c3d90e0a2f7c37783c30c8e1e0c08086990d121a1454885a3064e348c537873911b60bbc120827e91b70fc48a39281002e1e3446d484b950623a44258a0891d32bcc5048a8311d2385c2c98a7d0f0a385c3ad89cb0786344c31d86b1020247e46a6845b0d3e14344dc88fb14e21d2452c8a8114fe290453a48fba53604d447d4af394122a0c9788a84952316fc6334a618bae4e42520c5d907fd28de34992a69413282453e4a2b85ba4e1a504ca8314f2282453882dd145528be16882c7151d28ae53c938914e1282620d8a8489ef175c24f84f71f810ffe0ea92af0a560ffa414c5b907a603249978801105238ca392c7770e492616454898490a7296c1bc8a608b2b16ec2ab4215876a09dc19241f390a6116a0b3c3db0b2a059c10a81f293bb32dc1bc91d4866316e4349833093ab2c8c41648e991d22a0a4e5c78325a125b609b8f2092d70db4531494385ba0b9c4f648e98efe3cba429c0850d0d20965328ab102be2a72343c66f23260ada2b5c56b018e031452e456b93ce03244f64331895e03243ea88531c65054e0a9817300fa00640d08773173a3b8c0c48b7a82a7054c1988c0b02e5054e198817300fa054c1038a0902522e1a0a9c07d02a62db45c3896d06f6102416e8b4a82a728ac0b983310252054c28285f1111221942e687a90dbe0f7c03e8b6d1a0e268c5cd442f9afe32540cf433180fa29040b9839d00fa2b4c03e80190b662e7463288890fa22a420b9c07d174201f400c85d511d20cc4217820703f630fc6168b0f068e15ac9bf8c190a5605cc61e442f80fa006421781d3185a30a45838687052a16bc41246878baa2c043438c1283a717541f587030ad6160c0e94825886a30da217cc3f070a2fda198c07d11d20cc41038b86866323a421783311049244634f86cc866301f45c38911064621c4632889310660cc459b491180fa2db446ec5d5122110be46e88e900fa250c20f814f12d62b4c632842f170d250e4a1896b8b662b4a4a1cad3170e25ac5b648dd91d201f400c8c3f11ba0a52474c07d0032183c5ce85d500fa250c4748a40928717544a185830ad62dea4a1cc6517b22dea487c515143523e647c854a91d32dec158834703121c0c4628b6d0f2a10d484d8b9a904b01f400c8b9c8ad70ac40c4856a8f830dec7c1440f8a0a103a392c3f3195604a236dc3d525ad139e0c48b76882b0b745a041e38ba6243a03ec07d03c6081c80e41e58dbe250c27341e38bca078c102851100fa03fc29187731e45054e00c840102a5078e0f181e5046a42e405d8019171617445a3834f8b621414349829683cb01f423d801900fa0d3c2e884150eee04a40f2441583f616c42f289fb124a2b2c1e783d90eee108c95c82bf1592)) (q (ReplayFast.packedGroup 6 0x34aa162c79f058a209c11a83950caa2ddc1f485e510f21a74377810f171e143c56785b30eb9043e3b9810e90f31bbc1ee8c6b1c921bd47628b8e8f3f1e7c5678879170e0d245a348798f3e2b3c2d98c6b10bf26c45c7479f904e0b1650b8b47058a34dc9cb8d2a858b1e7c1628ace8f3f1e7c5c485af15d6302c5c7482987a61a4c06488ea904f4e5c2ce80188deb0b441638b4686032d54175c2eb02e203d4413417182e20c045a08b651eca06fc2ea8ac9031a2d72180c47b02e30bac0b883dd13461bec1408b5916822d945b08b57180e0ac483c8f5882e305c418046558dde0f741ca82fd0e36326419792470e850c064148b5915922d040928b5d18d60a545b24171a72e0baa026c6f5072a237c180879f06460f6c0b88655009a268c64786330202491c6df482796b2080441348298b6616bc57b4827a72e2b22175c2eb16a91a5e1e988270d2d0bae1758a73102b06fc0a942eb94e60bac0a98c6b046a2d645648b6512fe10542d983cd0baa44ca175c1530bca2054175881319fa2d645b28b5f168225fc20a85d510690bae69b8a3305d520566358152902716745f4480985ba2b9a403c3df22591fee4448c3a8fd719ec36747e18a0a1a8c16388d28faf14143ae476b858e1daa3d2ca8f07da28bc3b547a184ea26aa19fc5af067d1dae2ea86a10d264d2a27fc4ff0bd11da62d782948e9f16cc87344af895e2a523a5c2011b311cfe10086868e3b17a44c2888c85870f2c1618c6c8d530f3410086a88def0f9416883408d5316cc35446e785e228cc78546a98ba6141419f46a78b660f342ad43a987960ea234bc6f518ed1a1e2d98cc68d0b16bc48d43ab875633e231bc3d71921053604b81c9029916a612d8e4e8607064418145299bf6383c2348df489e70ecc90e43ff801e002c0d343f79bca37fa1b8c04b08990d96701905304b63e921afc073033d09e6308845a84df0f341d4424180e2073a106d089114d059634390f082bb0ecc1af41338bae0ffa04cc15d013209e404c815d059a02640ae839701320574148815d08c202641ec81651a261e043828d2316a2337c358813318062efc7b18c048267337c3a482bf04ea2cf409987fd041a0f4c5b98d63170104ce9c0937f2172208c1e08619107204dc09986eb048209bc3419315092505960ae84611759026604c815d01eb0e4c1ec8364813305749a9815d0132203407a892502ba02644068b730ffa05942e483d912ae344c0bc83f70cae2eb43588cdf09e60dc459e44f395122a6c66a8aac87ef06846188a83167a1d2c10f8e76861f0c3c403409982ba4d4c04c43718e96087c7474099813205741ec8b5116e62d8c5cf8bad079e0b1c13a8693167a087c14487f9100a277c3828b80841b2bec5718b031652335458541658c1e057204cc15d01ea02643928925041a2d8c5cf8693105103660e681cf02ca05bc048801f04ee036218fc38f23650aee1e9935a81eb026407a82bb17e20f6418f839106cb1bbc3d289f7194d0c7e04c82bb17e20f6407a8be30f021c14274839725a22f9c1f986b1176e2f5c1b78c62857703d404c82bb272e2e3456c934916c60d240df8b9e859b1e0465383b913350aee07a8099171a2dcc1ec8781072e4b446918461167a1ac45b1821f0d463bba13cc2e90521086e29682790bc2086c4a9871d0dce1a5a07acb5102ba4d4c0ae8b6301ea1e047b28cad15b217241a48b9e81eb03d45d68b630d420b1c541815d16e6344c5d2815b0d620aec4068a3c85772e7c1fb84fb15b242e44b68f08837f172461240f581ea31ac0ae83f30eee03d44c887a50c6e165c08082e9234a44a20aec099171903d65a884f3013203d45b985c9171a203416687a90dbe2a0c56c8b8102ae0dc41b2815d037d03d65b984f30b9202641e782bb171a1ddc9b287a90d1e1b7c5418b3d02ae0b641be821f063e204c40a87ff0f320a240108275174a03d45b144f385760fde39f8b9e85770264106cb8d02522b62060c809118d02665a8820d013203042d483f70575109e1c48c9c87ef04b45cf420d8132030410682bb87f61fac213420d81820b7404c83fb0fd60bb446c409985760b7406089ff175a345c04c92f5119620cc29484028133030434282bb1a2e2eb41fd809925ea232c41982dd13fe100c1068b7306d6172464e420d87f60de410643618a0213ca15dc3fb013204b41fd80990b92264406089ff05ba2d8c1b0894d170217841f287fd0d0a0fec04c85c916e61dcc15d83b10eae1a3c3b4436187f602642e4899106c22d8c5c08b7306da0f94060868507f61c6441588050d46229c106436187f602642e4899116e62d8c1f280c10d0a0fec1b0842904190eee3478ca086c32dcc1fb8ba916c609d41f280c115b22a0c1fd809905ba20ac416880510ca1a8c151822f0e2a0e3c0498361174a0ecc2db852b02be0eec4cc4685884e0fec04c812d07f602642e4899107f6026416e80c115b21a9c3d0809316e61a145c040938ee6332c4d186ed19860ecc1d8911f0d2a024c011876b0cca1cf2353ca8301822b641fd80990b920b741fb8b6316e60f9413a87730e2a45ec1c780cf0d362e9465b87cf100a0a8c117836107661d5c8698744819f0e3c66580ce8d2f31ec4a042798dee23ba096c3f90ee6332c2e2812d07661a5c07e827900451a5e3b986e3223d171630d86a910bd) (ReplayFast.packedGroup 6 0x1ac2f2821d102501ae1c9806b269a035c068816907b60e540df8d8c80d701ac1ce816c80d7013410e816d061203f401285d105d61794215806b0b26144c38e8c6b1a9d01ae0b68c6b072602741ca81cf061203f4012855f03a2058c0d3806b043a039c176813a82db013410e8151061203f417580250ba223e207ec2fd009a03f42c98341072a1bbc3b9833481fb0d0410e804d072602741ca816d01fa07440e78163034e3564038807304a249fc923849687bb2ddc1008acc86830bf4026821d12f2135423d85e50856356416c83410b26144c33d912f111a0f7437788a90da21a3c3498e491a9d0d06026821d072617942158d59072a02740e881cf068202e428c884b00e201cc128927f09250d066ac82d902a2353c3498341270e0fac5bb415182a22e3a26acad504022e22257c59308f612bc464886b09fd12be6d982011b6911ee2ea93a702a3080456d40e787fe054487680e6877f148c5c54393a72e0e4a1dccb870412286a1d4c209141d0e4e10e8d2b009905b60b6809b03a10b365c782091445023e04782b0843b0c24166807d07aa0874161c39326a908761668687009905c650a820514ed055651193b515b5043e56381ff141d03d64148abe809b03d42d6899101ea16bc2d985ad0612055401285d102e2074c612810f065a05a445d870f009a02ec10e82c317110cb656783a915b5043e563804d169903d607a81d3072a0cb207ac30901ea043c0aa80250ba205c42f688931066274442f410f861205540b883b908f62d1c1f280250ba2302c37a810e87732d4c1848155136205c2196c6ef07ba1dcc63589910e961d1c2cb91bf0ede0ee46c98c99248d0b0e4e88bbb058505560e9897903a64e5c0aa41bf812220f4196415582aa06fc2be8b52837f05544a281d305fa13545a24155928a05543258acf05ba12bc2be8ada82ab25140df81d305fa15f44ac8125056a05546ce82dd021d0ad62bf8ba082ab074c37282fd0afa2564377839507ba05547248695004614bc3a186650cd60efc30283b912ba0ad20dfc945037d192e65281d2837f074c17e864b16ee06fc20f8b7a8c9715f4325869701fe030c9da80e5274e1e0471f469783a6107c5c393491435192e0df8b8f09ab0fac26a457f85ba12ba20fc50f1a750bf61ca83dd05fa107a2bec3f903a61dcc1ca86ef132204b43a5859713421dba257c5d507ce043a203c959080d12b62ea83e70d4d03f6372871301fa210a253c5d507ce156a07ec6f301f9109e3038d47169510863fa91ab0cd6126217ec2fd18b2212c0ed857e871346ac15b42ff895a292a13bcadb14464ea45a941f594fa29640c68a7083a70c240fa8ca903a609dc605815305fd0cbe3778d1107ba0bf41c4832f0c96108217fc2ff14f909de18481f51952074c0a9827688430e2417e86ef07ba21fa13bca7d14f229640928a7083a731ac0df81d314f229c41c28a8483a7172421381bf18d6074c21a84a704ee2d4c3b48b4c84ef09dc418886b070a10845d344a796ee2e3c5c483eb0b5e13520e9c5c9084e06fc63584a70afa12bc32a8c5d03a519565a78385175512be4438893210620cc257457d8f3e2e2a257c9c304ee2d3c1588b44894f172421381bf18d6218c4498833094e2d145a3857d158d129e449883311121f4413b8acf0df616cc34b427792b23d62069c0190caa12bc53540b984ee03c425380d3017119d63fa8a3b0cea15ea3b5ca3b056d0556308861302a91aae2f986aa8ebb1e3463e4753964e2cfa3a5c77302391cfe2379030877f0efc1da8d6910fd182628786088d1328e434486b90d7a414a344d05b0d864152162d01f0aca3b4a11cc7ef047101f6012830103ea0b1403e847b150a272446188771eca29640df8a7d057629c2343cf651ac90b1603e85e51a6e204c11a8c0b058a0f9453e8a850ed629c203ec815040e179469b881300fa2e1a137ca7705622a120fac301004a07d4137847b1a2629fc61d88872106272454245b587a628fa076c0ed13d106ee0dd8db084df054c0df81f5804a0c0439f81f50dde0f742e886f504de054c2da85c91c920bf41c48689195909be52c8a8504de29e22dac5d10f3e0f9434381d395b6074c56642c5955e1e9455b41f58b9a1cfc3778d970d1e0f7401283010dea10d40fa82fd07120cbc10e86f70b6a2d341628b528def2e241628b8e83eb0c0437a86f702e61d7417881f50e951bde2e886f68e971bd42e887530f3e1d2c1ba884720dd1e7e5bb81d3171d1d7618086f50ba21bdc2af81a106021bd42e88ecd0ea70624273874b968a0ea45c1473f87ba0c046058c6b0dde1dcc0a987530d1e29f453c8a71124e296237dcb8900422b3a37bca7914e229fc1f28834804b03d4012420d87da0834478469d867a2cc232ac1531575148e1008ad68693174c087d1330e7e2daa012c0250602043c5c58b9d0a464e5c56b820106922d3a291c1531501043e012810f06010b162d789b0821f2e2c16883e507ba1bbc6358e491d8a2eaa012c301058a195401240e98bde0da448740258a0a00641ca82d107ca1bbc37d810f10e2174c074874b004a2b6a074c019072a1bbc08786b10bca03a417885230a0a1a8c7e646558d3a19542ce82010bca204c1ca8d59136632e4566837304623e6234ec3dd0dde31ac724868f0dee1f845a942c5858a0c0232acd37247a))) (q (q (ReplayFast.packedGroup 6 0x13fc0268acb01b203ac0a8821b15920f943d0421b8546086c1c942a3906221ac5fe421b87c6086a0a8c50f158e4e340a8421d843a107c0268acb056a1bca10ec21d15b60a8c15ac09312890a8e10e8adb0bca10ac026812d0d2d087602682fd07ce328c1ce88ca8223144416140d981b234ac10e82a312ce174c56785b30bde22243e882ff275204446fb8bea8547087406c8d2b056a34ac058c5b30162174c1d040b1884e02c2088c04d0221087606c821d04de2b3c10ec21d01b234ac22285b3009a12bc5a18a0f123622243e88cb705462d32257d3b10d5204b4508444593f60a940968ac8843b036410e8acf04df2d1c9d88a16843b0364695821d088a16cc0ea804d0a0a0ce42e985ef1112224c3e8883304ee41cc6b8826f05451116695841f95b60d061c28ac6843b34ac10e85b3009a141419c85d3068217ba10ecd2b009a25143798338809f02e438a832f012e1114027821c85d7017c576413f9a9e1a4c0648e331a9e03243498857100632fc6ac40d9827e2b3c17580d9083e11ee23d8b590b6626c40498b8e88f704b405c85b3274e17b44439083171e29ec06b8b770dfa0cbc376821c81b304fc5a382eb01b22d6423d8acf1052024c6a7447b959e16cc3eb815081b304fc56785b3168e03646a78693019235bc30240d9825a04fc56785b3168e11ec06c8d4f0d26143c064829681b311ec0a8813f159e16cc026864b0b26036428983bf0bd2221c8418a7b12162dda06cc47b05d6164c25785130bd2221c867886f0a2611ec0a8869f08aa13b42c88569071e060406c4125824a1aa45ae44358d522d0213dc27b20ed0f761ee9077052a224c5a9883310e60c145a243dd824a0d2421a8c4686930b7417dd10713110ad627f82fa84370c141ee413f827e086c15a8415009a1c741e4834916962d0428783e513b50d2627f82fb024a273c1a442b5843604fc15a84ff8b6616c456942b5809a1c7415a8b4b0a1e17c444488930fa220cc4398b4509fe0c144f044ff87ce10a459542b585f6013438e8125056a049416e83c90ba644cc21ac30518890bee026871d0e26148a13dc8931066024c3cd421b85d604fc282804d0be2224c41982fb0be2086c151889310660b7400986ad04f5086e026821b16850bee2d98acb158e15fc6108ada85470a540498b5284f7024c59f421b8afa13fa09fc13f1a9e013417e85e508561a4c2d882dd0b5a222444988771066356410f8429074a328209fc2eb027e16142c085870b0616242f3821b0bca10ac02682fd0d4e080456483cb08ca09ec1df809302a208a417c890b07b909ee351827507ca0b7422a84ed10b6217443090cf0f4e1e54419880b114a0bec2b489c50546158c838421b827e179c2c08585009a0bf42f2842b05d609ec1df821b02a20f9c97a869f118e232c3cb883309da1c64229836d1bb20f7213dc04d027e179c1ea85930b0216141758455012624fc0a8413f886a09ec2c9809d0a320bb409f427b840210d456482eb04f6024c0a84435809a0bac21a85930c9714141ea4435886a0efc2d689010436054221ac5130ba21a1c2f442eb8d2a0bac026894721ce252a175c695128e1794215804d05fa192c6a786fb0eb60f3c28282eb08691bee37d815085774abc48e82ba8df71a542f2842b009a0bf437d8b590dea2b3c4148d4f09ab0bf456784d502be251c3b985050b5a3f6c8248eb10d46223409c85191a52418c4548e0b0b26476c367847120751bee4a3864b025a353a377c3791d191a5637789450d2a013438e86fb009a1c744a286f28e3b2d0c5b6812515951c4e569857f13751bbe34a86ef0e1f251437986fb8b3a41da379cac720ee0e142bf8ada8ddf013456583390d5214ba20ac6f508291b9635483008d2b1a546a784d5128a2ff42f2842b009a0bf4444884f101e21dc2878693260a35641bc8ad10a761582353c3d50b251a564a285e50856080402686950d2f2b242d683e505fa221c4468893210622a441980a50e3205441b683dd0ee6265428288c08d2b25142d68687920204b40a8441f959e2d1c20f8b868c972b3c26a864b255d0d06444889310660d02325c7d10c0b22242d643d58a320f522d6c5d3266d167644488930fa220cc65b8b4d00262ce22bfcac7112620cc43989d1159a0c14564457d912620cc4e8852f825a0c02291cac70afe2b6a27fc04d168615fc5ba4435809a0f5617e85e5085631847148d58873b20cc1c9c4291ab10d063e881d5196e079c70c8b4d04de2e9a19ccb43070a2dd219acacf196e2e22175c519009a179421582fd1ab20b6417542fd85fa2da2197c38f11060fd4181801e85fb080456542eb8ba6164c6ac82eb06f222540a842eb928e17a444688a9171e1a7c3f5404fa506013a161c8d50bdd09be1e7874907ce1ab48f8843a843b05bc222855883cb080443941bf83aa1e4207ec3c901f905b616f891082d313e42f48889101e213c0f2812282c70b744ce4111a7622f6a07ec36d0221039e444933681af141434f833880d70b44404404d809a01ac2d985af0b62035c07380fd086a167453f8205143903f602680d70bca2fa4184807d07aa0b0c6b240e782a6299c21a8ab881af01ac2d690950b5e16cc4bc8ad480d7013410e806b1a6e01ac06b801902a6087402685e5150229f45f4850f0ba217a44439083065e302c13740d7809a) (ReplayFast.packedGroup 6 0x2ce1bc88e31419021e027801b000e01b4049804d024606641ef85cd03ae0c949bf90b90166021c1e283e103c63d62091c01b012601b408c804f04124dfc85c814f0176048c25c82cd07ce04961e58535141a087c1bc8403105a21dc4078317050d048e85c80bb0412066450a83e306da1a4c287871915de20c208cc04d1426041e104865c81e70de459c406d809e4dfc85c88390122006c06893410126001c026806c81b3175406c40dd8b62142c21980dd111217a42c6858b1075037642788650d1901b69e08793217202ec9bf814f10460f7c2e685b1079612e40e7836b071e2564079806d080a20b4418880f10d6037408c850b020e1be42f7411996f22cd417c936081bb0a645ba406d871e25641b583cb00da164c0838b3916fa0b549108ccf01b9041e28585e50866147c80740f3a6fe05849e084590eda21a2036c3cb16ea2dbc59785d505aa100c4158831210621ac239884900d9024e027801b000e024c1dc8a1b020e03cc3368870820f32044f2854716b903ce50d853d1741024e003804d16da013c00d937f2172053c41c8091032e024a06ec4bb01b9024e1e581cf06d60e3c59b8b7b05aa087c17c89d501b9006e027801b12e6024a078c5cd0ee60f7c3aa86eb0dc6075c18283f90b8a1f9c043937e8127001c438801b009e01340498b71173a17341ef937f0ee642e43aa814f268a02ec36f84f9093e1a3c25e885110ae2044401812327262dfc1828b608127024c00d40e786f2158206ec3e31c95024e0498007009e42e405d80d78ee64d1434785d110e213e414b40938ba2001c438804f173614ac9bf8773029e0f0436f854110ca039a00dc093009e001c07f80df01ba0b6c10480d707ce0464415882f1062420c454886b056211cc00d86fd16f60e3c1ef86ed19c21d0c28a840c81bb024c0038d9d01ae21c416d820907960f9c89940d785b608244718ba08127024c9a0804e8127024c6ce80d70796001c5298a2307ce14d489940d78126037c50e80070772294c6ce804f035201349bf90b9029e02ec28780b10bd1024e0279341000e024c02740b185ba224c419888d115222244328877110e420c1e5852b0a8214fc36f8d110d1e0a34368828b074a00e438c831310360ac45ba409390e2024c6ce9336812721c46ce88871112420c867809317362e9c6428ba28127224c419888d115222244328877110e420c2f285e326fe42e406880bb02c2053c9e085cd10e20f2c0eb82dd0a0a206429585410dbe344434784c527261b3414686d1051616ac4c783a50db20cbc38c82650ea5001e05880f1000e024c09682cb025a1dcc17880f912ea397a003c093168e03c404980070162013c9d382df0a2a2e3c3198b890b5e17bc575888716b2420c06b80df25ea0f841f58b77071e1c6c0cd830301b9035e9d38633171216bc2f78889110e420c1ef8b8f0e92172c0eb855f0a5636cc1c783f501e60e9c410849d071e2e242d78b8f0bca178c06b8f430b561bf434783031c921b8c29b40f387ea062c37e830311060372078c0930162285a049c04f0c66024c00380b1009e03c40798107112620cc0268b43079223fc4668b40820f1a145a640f381e2024c0268b43169a2d4c1e485af094d03c604980b1141d03661f3892e8127013c00380b1012603641e582db0c6641f41528ba7025a2d7a06cc0b10a0a001c026804f01260b6c1e585af1b16172c06c80f1032612e446b816281e30f7c2d783cb0ba6037c2f791351112224c1d28877106610240788f9d029e0c444c040f18dbe0c4c1dd8d1081b30ce4152852e812714141e585d305ba41f45118093025a287419f8a10800f02c400383a9168d03561b7831880db1bf422c8592800f013c06c804d063602c450b851516d2179485c937f02c203541ef82df09560bd42b8821f1ee614943b384cb08ca05ac7248f531e9637143488107005e394421b800700de01b441b8f4d024e3ce4420872b0cc61c9c9fa40d9809e02c4104804d0636284c2f2850501b23dcc10f857081b30824058804f21720f7c026831b142617949be87671c92179417a857106f21cdc74640b1a702013a02ac6a3131d013e02785d300aa02c42d9804d168e09bc282818d0bde2e1c44487d108f6252a02ac0b1009a0bf42f2842b0b6604fc02a804f009a04b45ac86f501b103ae0a2817c81b304b45ac809309aa34aa02ac0b10bca10ac2d9804f01b203ac5c7869f00aa353c06486930d024594719405581b203ac02785e50856174c5c7869f00aa03c45ac40558dea0152078c04f0162141469585b301b203ac02680f101e60f5434f85d30a0a164c0928b7712160efc1b088590b5904961f58a7b1132232422a886b077e44bc1758b8881632b3c027c04f02a2049410080b0824b013c06c80f9009e04940a88201141e18940968b52824b054410085b30692054410085b307ce439c0278151040216cc2578276809f013c0a88201009a1c740f2843502a2013c02682010e3a04940f2c2010b660f72027c15101b2013c20a8435009e1b940f2875b04021c3c10085b304f5079610085b312fe0bea052cb75014a0c02027c2010b66013407880f304362d0c14a907716a62224449859d0fa220cc02f8d7103ca02ec0278b44843704b42e9804d04020ce42d987e30402004c5e04151843a13fc0268acb0de608745698ac705ba)) (q (ReplayFast.packedGroup 6 0xa2e035800715090a260358b1f1422288c2a5820b92d22322103c2df02c3344c1ef82f10ec21bb4724412d8dbe1e043aa41078792156a035c107009a001c0358161040e29d2083c04d04160a24105812d02c201ac06a8007151627bc0838a9e82c301ac0b08b68851304b4009420b80d60c04105800700fa0b441f28b430a0a1b941e585d3159644d44b985af16dd082e0358161041603c45b4406b841606a414481610bca2fa4105806b0e9e1392035c20b01aa04b4144816105161dcc03582ed1e150a2e0b08289159d082e14481610bca082c0038be884170a24149800700260a2c096820a852705843b98965025a1b9a145c16104f50a260588161000e34dc0b08773119a1b9a143c37b021d09ee0038a7884e7001c69b42198fa21fea10bc10f13f5082e52c86a914e5006600380188403001c54793b514c906564968a4c82c306540b082e9084506560ca8161000e23346b2419b800e29c20cac5e50eee258c096816187b21ddc0ca8301042e001c009872500fa4494347819b02c22b2a0cdc7e1168506563bb83d903360c2410b87251a4606547be419b8b6609cc68981dd06121ddc1ec83f304021184274860f14e629fc537820b1bc2293c0af82310336348c74342019a26195c0ee877707b20864003801306ee00042e491250b9e1c443d4868f0bf61b7c34d8201136a29fa10cc7772052086213bc5b304e707ec620426f901a004a10cc0ed043108d60e989ee83ff07fc1c58cb6845317442ea8ac0843b0c1c1e2421ba75232dc5fd421787b20bbc9704209941e087c506420184022be42078a9884032b5c3078b3b169e0b0413a83d1043e0a243fc8801100a1e6445384e5155506fe1e7821f037d05860fd816083eb0ecc6e540eb87fe03aa0f2c52b09ee10cc49a885a83c738d40ef8ea6837f0be41b7829283370584538821f14dd0656563821f1589063641289bd0317055c0ad8b1082e7481422e806f80de04ea0b4c59109d9058e9c080dc81634e04009c007003203540588013150217440b18a850e4a07d20b1c00701aa29f40588019150217441b48889110e433c841850f179d004e00380b103a6006406a8a7d150229e453a85d106d2224c4198a71002629ba058c0d5000e02c40b482e9009a05840b98a7d14e2058c5374173800e0354058816905d2058453e8a5914e629c415d816b9a2629fa0b4c0b101aa001c06b804d14fa29c45378a7502c7143c10f90b906360eb206bc007046902c6058800701aa058c07a801914fa2a042e8850f0bd2221c44484232106433c0a38a848163001c06a816301ea00642f28a7d15022fa453c8a7f0ba2143c2f490b926fe02ec0a7804d14e2035c05841639a26001c06a85e514fa2fa453c8163271629c20b1c9731509058603e8a7482a70f24164931a811f1c0c04741519c463a0a09fc3d104e504a66f78b3c824f07e43e0412584121ef2091c2030ee904663048646821f082444740f593b2191a078c1a903a501f6184807c804b0c2401240dd835205ca06ac1a902a5031e263854e816716bc10b405794224ed4564401b843e0b647a74007800e344c00d8b4d0166015c00d804d168616bc0038ac70166283c0878515196e1f444448c3b0bde2d3c2ea865716a502ce00d8007009a2d0c1cb83d90f021c14230935516562d145a98cbb168102960638cbe81270c4c1888f9c810f07fc2514057800e1e04708404f809e35041418bdc809f3ddc5868fd28037006c02c80068037006c0038657000e013402b83cf000e0f6402683970f024d546918d8f1efa3ff410f830b165a2cfc6ea822880370134003801b009e04a46ce90b901760d3a02bc3d9072e1c149aa8056809f001c1ec801b009a013c003839708c2001c1ec801b009a0e5c3829355010e024c56a882916bd024e349850f01ea2b249538b5a809f2b2c414839726aa0c0200dc01b012601340038129063642e46ce83d7072e0a443c09355026e14140274093809a001c4068b6c810f0e5c703809d1a52073c0a281a68037001c1ec804d0f02348c1cb846107b24d543828781128a141400d405796ea0c045978b670d42083200dcd9d0bd2221c4449083101e029400d8ad3173a2e845bd81bf16b9006e2e487550dbe006a027c3cf1ee6360c7f9821f06162cfc1148b2c80371ac43a9821f00da3e145c186a116ad001e00d8b470036013c00380930166015c04385b1142e2e3c16f86ae81671794466877305e228cc4b3877080af02cc049804f217202ec9bf814f2682013418d808700362da45c480dd0b26285c28890b901764dfc0a782df0d26015c5bb92211665015e1c7831f1bb2121c02b8b3305ea03ba059c09301be013c0438093003601342e890b901764dfc0a793410b622da450b8b890a2214ac2f4888910ee21942a086df1a221a3c65f8b328127013c9bf90b91072024405d8007010e16c400d804d16d20f3c0ca8b770d2638cc42688572106200c53d932f171e03c45ac40878036001c5c3406d879e087c06a401b8ba6006c0038b4b00da283c28883a9009a2d0c1e485b1009e17bc449883311fe2d0404380f116a5021e29a887c80db013c00d8007169616c40268b4326fe42e40a780bb107202442e9819502d22d1200dc12300da14d4027801b01260464059808709724dfc85c814f017604941c78c8a824b14d44ac88e30249) (q (ReplayFast.packedGroup 6 0xd0456740b3804a004c142806d000e02944a280f1159d01f60368007014a01f453480b31a262992059c007014a0e1452e407d80da004c00380a5004a16bc078828514c901b606985b318820a2a009c0131a26001c03685d5014a01f42d985ed11121f4427280b3095a0802059c5b30baa17b444487d11c32079c2728893106621ac1e881d50e9227b44f983e707362624186827d075d01f6036800700fa029404983e701660dec10b40b3814a239452e407d814a395c0788a0480db01b400382770b6601ac4fc8125152d01b60098d1300d602940038a6d01d2282a009c0a500fa175407a800701aa004c1e4806d0876036441888d11cad01b61bd896a802701f42ea80f501aa029400985af1cae2c241f5861680270294009807d01ea001c0bc85d501aa17242f68887210601b4059810714f62c22083c3d9002601f42ea85ed11161f2c444880f110e420c05280f501aa17240ad810703821e043aa8adf136e2b72083ca7b140502ce05280b280db17542f68889101e02945318a6514ba0f643c0875514b61b7c03640f580fa1754052800701aa03d408340d5800e02942d985ed11121f442728e19196e03543d54107814a041c3078946820f01f430785d50bda22243e880a5066903d607885af1cae238453440f18792029406c837b10a5037642287ae81ab4ed454940b383163a0a049c0a5159d01f603e80a500ae01ac00380b301261f4444485ed163e2a145a9837b0f59034e05280b380d62b6a03ec0a500ae439c00380a500d624dc0498a0b00fa20fa049c007014a015c03584e5043627e203ec0a500d6282c5928a6d022214542c580b315c9004e0528b1b002601f41e480d906f2029458d80d5000e041c4f5407d8026029458d85d50bda22243e8807d01aa029400380d280fb029458d80130baa17b4443908301aa0ac403e800714c627c44738aa880fb029458d80130baa17b444487d101aa01f41ec800702321e041c68d2301ca27d42b581e71c4a38b40498a6880fb029458d85d50bda22243e88887219e420c0ca812d0a2a01f40a38b0e8027029406a800700250296052810f00d6029406e80f501e20ce206ec0dd03a6037407a80a501e2344c52140dd81ba03d405280f100d60ce206ec16303d602942ea80f101ea2dbc4c980a501e203d4283806b01ba172c44688a916d23d44347816d168507ae07a80a501e2284a0b1c0f5014a03c40b0c06b16e903d607a80a5021f01ac0b140f5814a043c07a8d0d1205043e05280f506f601ac0878a2281eb07c428a85f1110e223484188a903fe07c428a816101ea01ac05280dd0b963d4434787530d3e07aa0ffc60f02c107c60f88d1302c107c60b0826f01ea175403580a501ba172c50e8a0f13263d44444868f10ee203c5de8a0c83a70f7c03580a501ba42e489684cd124505860b080a501e20c6c07f82f5168e2f4459941618162285a07ac0f502c2141c03580a501ba1e043c4416180d62e3a07ac06b014a03749c08154814b14140e98007014a058407f81f112860fec07a41d38a0a001c052816101fe250c14581d303fe2a2c7638aa083ff001c052816101fe250c145887d0b5e0e1454941f1800e0584052828b03a60a542d88ce7153d0296052827b0f023d9c0b040f587be23d2052c28b0baa001c0e9816101fe006408c8401014a13bc54f40a5800e058407f81190b9a0a2c2ea827b1a263d4407a868f0bde222443b8a7d0336029453741618162001c4f4415580d6288a083c5d507ce041a096cc3d11ce2c42092c515010d04461ec806b01ba172408880570fa221942728b25025a1502088c15b02ae2c92074c287162d01f610c8cb6802701f40358013003229b455e89f90452044203ec06b0b6616c4590402580d6001c03e830116ca29cc2ea8025159216cc074402580d601f45b285d5004a001c539830104de2d641e4837b0cb601ac02a407d80fa082c4cb40e9a766139203ec06b0ba604945d3800700fa2b6c2d98d1301d101f603585d3024a2e9c012800700fa2dd4542826f07be2e3c02a841705a2141441788a911e50496012800700fa01ac5ba8a850b5e264c44488930fa220cc26d841715b609bc5c740e980fa01ac5428b75171e25fc671405780d616cc2d78b24804b05542ea80e9004a170c144812502c2015c5a041618baa01ac57583630b661a3c5638f510659049601280e9051214540928207168105560358b5302c201ac2e9815482c301ac5b2812585120b4c01280e90a2a0582012c2890a2a001c01285d50c160c045af8b4114e616bc4c98057024a056c4448b59101e2d041e78a730f02183c1e081ff16ad00960f88007004a0a2428a806b174e2dd45a98a850b5e0f3c043815b0be22b6c4448893101e20cc20b8b8f0f02183c1e08b8303ff1b7c1a541f1809a0a240f88515000e182c1808a7316be2d041a385af024a2d5c3078b5883e3174428a806b16ca2e9c5ba85af052e07fc37b8adb000e2a143838c7481d303a403580191b3a035414481f117422a141498369112620cc035828117062cfc11b8d13171d07c614c80d5060229cc5ae85b111ce0a5c56481f116b10a66575836309fe1a3c403429381aa01ac5ba8ba1150a16c41b4829711122e3c3e881f11bee2b6a074c06b0032367443880e9110e420c06a82930a96001c539429780d625fc083429381aa) (ReplayFast.packedGroup 6 0xa4e8ce820b0932068c1a9807118de48ac9c2808684f70fe4991420b86a6071c0d041a3a33a0d4c23281a304ed064e04f80a700d212420b1c20b0c4103061f680c10ec905860b18193079a05820b1c3c907a2058a10ec21d05790536048814c84ef354413b827b1bf103766b680dc84bf16fc003424984be3144124893a84c309841498f5304d63dfa149c26504ba3f72130cfb71ffe09847b0418d852621ea0c5c18d03162bf2149ca0700963d7a10cc21912661adc35d9068851744742fe42899d863d740da8dc884bf097c7c9428785b22952140c2811b4e39641268e5485030a046d2824f1b450a0613385a884fb1a2c26b427b88da380213bc4790e7d09ce56981f9170d09be7fc81b31dbd09062cc924a846f3e847d385651d9108d67fd83211fd105f644a8a8482a3388c0a88dbd035a3ae200bc7e924ce005c00581cf03960e540be42298c9a1d6210dc5bf0c76324c06c4219a0da41ac3609050842f166c909420d8f86432a0ffc45b259e19bc2a641718b8200640ff405387ae014a0b4c16905c60b640b841198e060462105c529041611c42359024841740f423b900882f718ec9cf817a841328ec12091aa840f080402682e900410816035802084031e0403541ffa566287a0ddc1bb1da107ee87586aa82d70f0c010416982d20b740b5414d838e053204cc48d0082113a003c007013107c6003864683db001c3fe41eb800e0bda0f3c007150507960038c3283c3001c5d241d3800e31320e0c0071701066e0038ab4832b001c5514193800e307a0bfc007158505c60038bf082db001c544416b800e2eda0b4c0071795058e0038b1482c3001c5814155800e313a0a9c3d303c1051e7fa824f1f3104b65118adb03fa2e3a094c0e1192d04962e0909500b504662eb8765118a231c3ca879702d2159a088c721133d043e2ee891881eb1de407a810787f24a2207ac70b2709036600380570131035e0038ad880af106c06b85bf0efe18042fe84f50a3614742cf80d901e203d402b81070b262dd45d08a37174d041e1988c530c9e312a02bc6010a3a146c9c58b9100ae2e7207acadb01ea4e2c58e40f5a716015c58c40d7969e035c5a985bf0efe180428d85fd0b3e147406c8b43169a2d2c5a4815f0b6e1a7c0f240f1a52e11749028d29039503a61c180dd8b263cba06cc6ed254a330a06bcadb15960f246f58ac481ab243479640d3863e12146ec405b80b6006420085cd1926004a02dc0190802016c2ee89768167328c5d3405b8032100402d89e509721dcc0c98cec80b7001c18d8d17004a2eb40038b510dae0dac02d40b18d262e1a052c4cb24f9024e1fb8093208a11d480b409388f235d2043c007172d00669cb801880af115481d401980ae00649b58057010e18049be8093010e006485c934519da1ba464a810105ea0e22049c057010e18049be808700320fd467682f5112d021e3bf8057800e2dcc02b8ca5003101f60038b3c80db001c5a8406b800e05fa02dc00716a20bd43778b3c80af001c02b801307ce4bd4465883308522cf202bc007003223345d640198032015c9c18b5500b601ac02b9383003213745a1406b80ae33249c1801916e9016e02b93830032284a02cc0071759015e00c9397004b001c5b9401980320fec012804d19922844173877f00b626bc17880551fc901360038b62804b0064012805707f6013202bc019004a0fec02b82cf0efe3324178805b135e03e431380551cb9015e6648a22809b1dfc178805b135e169a012c007003200942ec854b119620cc0a98b3c804b001c5d6839f1441006602c80188043001c51040198032004c3bf82f1142e2d6435082d300b626bc07c89751cb9006602c801308362e3a009cb8d000f0064003802103ba009400985e526a62fa2012c019000e004c0fd81dd00d617945f48a73150a183c35080571bc1008600981dd1ac9006600980190042001c893402180420064003804d00264dfc0a790b9017617341028a7503360b7c3078f5114ee1a3c9108a6e8043006400980ff04e500660108019004a27ec9a980210c1e001c00985e515921a8456680578572083409440258042006406b8012803300940588057143e0064026831b14261e049be82090a0a3dca02bc007016201343078013142627a41a38170804b004c0588272804300840098205051500860aa8007002601ac0588e12802701340098057004a008403682e900fa16cc282869f06aa346c5b3406d802601f40b085b3052a2da202bc01302c100860108d1300ae004c03685d5010e4ed42568bda810f16cc0098295148501b62d9806b148e145403640578042344c052806b00262c1457e83e7140203741e58ae8804301f404385b300ae17542f688890fa2221c841801300424ed40498be0804328d40108a44812707b462d4087800e01f402b85d5002608d49da8a8a80fb004c0528aca80af01ac0098a470a2a029402b8b0500db021c5f24013802616cc03685d50bda22243e88cb709ca001c0b580130b6601b42ea85ed11121f4470c814f196e13944498833110e420c03e800701260ac44398ab115da2aca049c5d50b6617b44498833000e2a9c6108a8c802701b4009802526a6034a03ec025002601b42ea807d0b6617b444487d109ca224c4198285000e29e4610819a80fb02cc689807d00da237404940d3814a))))) (q (q (q (ReplayFast.packedGroup 6 0x25402b807700b600140e481e301b202f407e85bb0242490c3008241124103f605d80fd1b5e037a07ec0d103fa03f41ca8b6881fb127c2dc81d510aa1f3c530841b0e9204b206cc057038e001404580d90902025492182410196037c02d807703c604a41c78395230e03f40964129818a13f471b40d980ae00140e480d901a204862dd816081b3036405ec39500ae285c1e6805b000a106c096838f141a02f407e80de81b301dc02b81e3039207f4062839516d2057c70a40bd942e0dac18288950259022e02b80770392022c03480a3008200ec05e81e301b2034414c816481b3015c04580690146010400281c90b7605344d340bd80ae022c03480a3000a02f42dd89a70a5a481205ec05b00ae01dc0458ad500d2028c01d804113f6068c569408b80ae01dc02d8005038e072406c8129024225540b881bf03822b5456982990116036c05e80de8383078c06882990382031471741c19d46057c1ca8a12837f06fc0e081e3053203460688a1c83c7286c0fe8b8683833a940ef8e30837f405c56a829915a5036e2ee80da82e301dc090805b00ae036409481c912aa05c44fd8ad315aa068e14c8e2f0206429c731417183c60c840b2d2a11c5d048600281c90b7604840b0c555029b15642cf87370bf9048600285bb00ae01dc02d81c7039201040c083bd21ee482405680df0b3e17f41c7839526061cc439382d3025a03f411b824f166607f456240fd9426283450a8a1705c603f208ac041015a112a06cd343000902b62dd86f080af016c0028395015a015c04e8077071e097c1758155022a036460e8b13179230fc6178c43037e2fba08ac739199a50841ad40d9800a02b406c838f05d618040978139013a016c1ca8057038e04541a08b32822b48141698fd123b248bc15b8d4a81b3106c00240ad860a027400281c701b2045404e8091027204bc0b280ac822b00142ee81c701b715dc2cc933b256503662ee82411256083206bc59b034502b602a82ed0d62352c7ea407780b600140e38077013a4c4c2ee9205015a0e5406c40ad8a36180498985dd16662e2c39d873106820b4a03bc005015a035c03b80051b5e429c06f9205057238d40818e6481af00142de805b06d6285c4fd8a0d079a2254981812c81a307f45c440bd858a401203bc00500ee02b63bf8d9480ef045402dc005038e0724092912b007601dc00c805b02e2037c0878c89267501de0e485c108160ecc895813501a209040a6405b800a0724895803b024a071c00c8c9502e2037c051933b090a18aa002c38f000a01360038020800b0e5c07f8013009a00140e0404d8042013402d400580420fec4e081ed03d6058406b802103d6009403e836b0042036c41787f70f7e20ac1f182e1038e072403b82f90c3e01ac39d87370e623cb41198345000a335c05e881f015a0482119c1c906d601dc1388f2b062a3a0a002c213068a08cc73a8ebd1d760014369862f115a1b82044c4650111021e232843880f701ec04343418cf6021a19fc477010d0206040808686731404043433588ea021a03cc079010d0cc62388086865f11bc043432d88da021a192c46b010d0c8623480868637119c04342fb88f2021a169c2fb20610b0e16182d2856b1dec15a429383f20a4a0b5c68f02d50a1e1e7828685ab0b54794418b8316209218cc1371b3d07fe18281fe80b70fec02d42b18cd20ac2092c0ff02490c5e07f805a8133190c04c41118bc20442189c5c1225600f4451430d8c860dc2185c7df22e90c1e68980de860b36bc003806c859f0b3c7f64303a32214b42ba43018c760b0217fc4b726ca037a17ec70d0a650bee76d856520ad035606a8eb885ef077c4f341bd9bf206f47f4428b8bba0a2a03fc07f010d0bc62818086809b03fc02641bba2c2432a03ac67700ea177486e419da2ba067450b41af83a206940f8414b91da06bc0dd41498292052c16c41d382ee074a175c77f000d0b6e003825f18cd0b660e581d285ab3b7c0d88e0485a740047f786bf1f690b466f181b51d990b3e4d68dfe8127024c24d8086859b4d0c00342cb8a1a021a161c2cb05863ec2165c6c70d7a3fc20d7c1af036a36aa164c2c91e0e3c7c3638f3085930b2436086c31e010b2678286c51e390b0e35d8fb8845347a4114844c8583001c02642bba1ee49d42608c688573115404342b5850a45ec3ed88b1181d0ac62419110831706a40c540838106021a13bc49904ee021a152c0732451081e6b6808680db0a5c010404d809a00840f58bf91eca180a026c02103d64e5c5f6806d072201342308206853310cc043420789ba0162026c2071aee0132043c2990b263cbc3c2808685332e1414c8b990836021a151c343074a16d214ccb490b260e1214bc77300d50a563bf839707862f7c9b681010dd61a0c36a429383120dd43e6422f8b323232105c5dd1a15042e2248d4d021507962138c091435074e0a881f0834716842fe41558efe1bb4661898b1f9e24e4300410b8dd60d6a047c08f02aa46741a98071115e108413b80870bba0904085419d83f227ea0c0c44d179a112a0aac08f06a6055408585dd000e33020aac35300e2071c0a5819c811f474c8ce8353045e06041b581a304161264149829503a607940478154852b0a4c8ce820b0932068c1a980710b2618043988c6f1e5a2e5479482950d3e30d214ac7031731) (ReplayFast.packedGroup 6 0x5640c48e7e816702f456780eb15960dec2128ac681130ce4994402f860207742af80eb035202f4003813102f205640178089171e0aac0d084e71cfd022605e8b69168e001c3bf81dd01d603643a48089026603f41394089817a03ac5b480d9168e07740ac80bb0d1e16dc4a587d50ffe2ccc143821f06fa0eaa017c13101b207740758159000e0f340fc8a5f05261f44416802f16862d9c61082ab16e900be003877f0b6e03ac52f87d310ce427436f93070f961f5445487ff0a561ee41e681f901761a3c2df82bf01fe0dec2f581270f920e941d183e7030a061c017813f042202cc595828d017e045c3c3879d01120cfc365869b22e62cfa059c5b701d60afc2f583e706f6297c3e988110faa1ffc0fc83cd000e02cc073851d25f62d4a05dc5b703ba03ac05e80070b7e1dfc1ad87570dbe0f1c84e886d0fb2297c62d81e9168e02ec06482730a36260c2ff41398efe330a098c00712a20554003411582ea001a075c0eb000e146c9a140eb800e07c407581e1059a147409c8131063e079c08a41eb840e47a40854115817a0bb4003841b022a0edc0788206822b0fd40f58207089a045411441eba59e47b494b90aa83cf002c22e820700960e3c0d741e1859a001c05e851d027204c433382ed07ea0aac1c791cf054e0af411e829b0d0619041ad40eb81d604de1668137217103ae0038daf01d5076e8a5802a818b17740628b930a5a07142bc410ba0a640cc1988e0281d7078400380eb01e3055408540eb800e07c407581e103b604e407885bf0efe081c39c8ccd0d0604043a840f1872a055407841db800e180400281db0e76024c13b8279089907864a8800683b70ffc494873b0125072670181c1a0320cfc82940b181622d1a0cdce0320320c948194195866a4062075c0071b5e03ac0f84115876a42cc15e40eb800e1dfc1808601139a04e409b8155039e06bc85c80ea80bf255402f8114831707e41bf80b282b7184c22184a882b303640ac815b159505fe82c82fb209105f68109049066a382a0b6ceab03723fda0b1cfc31f8e0c946f44153829e054a08dc4c106a103e654281e721b607c207acde3064a3efa076cfd101533efc1908fc480030c0453a8a6f03ce1dfc18081f10b920aa400080a917be0f6405e874d01da145c0538327071a1ce43968daf034234e412283411eea0b4c10f8a9481db4d0c0f340a9815207c40f3800105ea4e043bf851b060217241548a8f043e3dcc07686ed217a10f419c40ed831605e474840a983ce07c43bf8ccb00020bb407a8379079205f2035c78105e900061808001000e00840ca816d00d60a5c3c0817f1bfa066a000c1f106021dfc665822701520dac537800103920e6415580ed154a109454540ed87920dac00d8895152d00063bf86010efe07c40548bdf0e721cb41e18a6f19960c0411385170a361324053877f03e24bc468d80010b92046c6d785fd07e206844d780ed01f20a0433b81630382247a054ca6f0efe02a40f8877f19960c0411381c903e21dfc6658301044e0b8c7a782e30cbe09941258fe11f2619ac6ca868283932a1c547801b1539071e39980d4838339bc72285651cc906fe39d82768347001498c41939c5e0c8471a414d8032100205ac0b5029905c63bc810682cb016c025887482c30b9c1728b3282af0ae46fc414d898612a2094ccaf23ed04962ee8c68824700441a2870882330fec10181fd03e2049456340fd8a36180205ec123000e385c9788daf05d21ac41808bdf25060f0c347860f057e04a405e83e90d46053407e8339023103f65a780fd1675046615c8118829b0fa45a98b3f04ea087c453836f1a2a346418740bd965e2dd45b880bd168504a694186a316ce2d145bf8b3105720d0410f8f6f1c363e02091c00725e2048c003878507ae053494c412382460ba456482e9000e04a48b1851b16b904a60038e170f0a12ac16580c90252053609b86008253001c70b878502aa0c046d7860f052a05e40f881a11c7204e40a8412385d22d02062c5dd0b7617f42968f5f0aaa193439b8729035e36a4062412192be43c2079c1930125034693f84d1055a205a05ec275046202f2062c44d240e269c0d740c18b82006495984008167020c3e44053969a036450e8b3900a62e2417081e1016629fc0928ad501a203045d380c501e602043ee8b9b0d260a8a079c0531712036417a80b314fe28740f0812515aa03440608ba71672031407982e11b6d03ce06c8053143a07840928ad501a22ce45c482e1000a3bfa059cb3901b228740298b89024620ac84181e101e61de405940f380a62e2406c8a1d040606a417a8b3903c2183409180a7105620bc84187bf0166163c3ee8b9a80a70784029868f0785014e0f08b3901b228749788ba705ca014c6438b7c80a70c045b781e10f0a4db41c6805314fe05e456a815706fa3a8206cc0f3171203643078b7c81b303cc5c4935301b21ac402a8b5f03c21e0c2df8ba7169a0c045b78b39055203f666a821f1a2903ce5a680d9174e109418080f316dd036620d81e0818b07841b982ab16f903061c28b4c817b175c35287030181022e359889b0cf900161cb800480af1f0c959400580ae3cbc3bf800480ef2b3c0628b868087076c0ec804280b73c9478c83211e29015e02d805700ee2b14002841b025a2b3c1b5889507920e5456540778116)) (q (ReplayFast.packedGroup 6 0x28c0cc80051fd23a9c3188a3b0ca618449018f6b04ca078c01a4031802a0a1c16d80a3091e121400281cd01320cac069803101163fa2018c28705b600c405140d381a6401c31c903e81a718c4317900a81173e84818865904b23b5c04591b881330a1c16d80a3090a123c04c9031090a001401880d31fd20994598814f92263b5a04cc4851ed500c60698674802b0a1c16d8015052e2694921401580820054328805d0375005604c828705b60acc020800500623db47ad82c512160054051879300ce3b0479f8259053d00c6018828705b60acc0028fe88063026414382db056601040d49031029e3a9c0e180cb1dae09042459243014a423c0338e35206e00c47d0414f850e0b6c0208005029e25ec162c48b027d0ace02080691a3d086e397857a802b003400a80a283d328c41c28a24815b0a1405680bf001a23f20d3c4fb0a12286a018c0310676206a0a4c33d070104fe12282c481e31cec12f409d800e0bd204bc3ff034e112c0a480ac8123017c07881b480c709c412f405f859a0b6c124800500be018c32080610e81018e003809d05b6092413c809700be004ca118fdb000a429403186830cd64d1400382b70436350a02fc00505b609248528097013a018c13c8091050e1174140800700be040425890eb01da0d540f490ad2406001c216813e83d309e4080800703d20fd4159869886ab0014918405f800a0b6c1248097013a09e4048828708ba001c02f80ed089a19343a3405f800a0b6c12490a5026a025c04e806304f20244143845d0b42167c1a9805f0c5a352a1a9c1310d86416209fcd35027d0d3e7fc86b91fed09ae7e28fc906363efa09bc25d04d63dd2009c13700250d2e905801286932214009402f805e004a1a3d22d0025017e02f80128037006c00940bb8176004a07ec0fd002503160628012827304e400940f181e2004a060c0c10025036e06d8012868742fc009405780ae004a068c0d10025046608c80128197032c00940ad815a004a193d22700250496092801282e305c4009407580ea004a087c10f00250c4e1898012863f165400940d781ae004a145c28b002508be117801283030604009418d831a004a0aac1550025082e105801283ff07fc009417582ea004a10dc21b002506ee0dd8012848309040094217842e004a18acdaf00250c3e2a680128607246400942f99292004a175c9d700250ba64c5801285c326bc00942dd9b2a004a16bd2b700250b4e5ef801280bb017400942cb9f9e004a163cf8d00250b16865801285834e7c00942bda532004a15ad29b00250aae959801285532e4c00942a7a556004a151d2e300250a6e20d8012852f460c0094295a2c6004a149c4bf00250a3686a8012850f177400942858b76004a140c5df002509f63be801284f7147400942798a36004a13ac517002509c63bf801284c71de4009425f8c02004a12ac5fd0025094e2fc8012849f17dc00942498bea004a123c5c1002509162df8012848716f4009423d9f7e0cfc6f1423b84f6004a11bc0130ce216f44b8827d004508ce00985dd12921cbc18142318d3e03e20fdc0130b7a19940fd42298f0a004a113c611089d087e79381b71c05081e0fe8a0c836b125c1034187836a061a108c8b3002501be33790f1000e01a4037420d800e1a22102c00703db092439d816382c63d3c0f68e4282c70fbc1348904820f08040b18e0b2042094c08342018e760e1c05e823b04d2094c1928f9683db092c1318dd083cb0ae476b406d9bc60cbc7e24049845a0124049405989be13847dc88bd1cb5013600592188027004c02640258fea1c8a009c20100260b0417383fb01fe07b401283c900da41f402c41e3a1f219f20c3c1871b61077602a82d4836b387478681b51d7105ee3c080ff040a1e0407f80c126fe4f0485c860126fa35fc0bd414183c62b4a05fc0bf18e500866898053060200840a0918f26ea13a20a0c1dd0a7205e40a080e51c2a07740f241f9a0b2386c81d41ed804227041608021062e2fe20f4c007025e1daa0f3cfc706423f0a0f0c2b92075061e4848dec830b0ae47e241699f7e22fc7e2416784de3ca20adcca30d3e42c20acc61d08b504fe5d882c7177104ce260804b06a2359a070c2e305ad01f60708ce9033d00b603e8007026a123c3329111027e278c7e98133025e00b2099c4b3026605a209fc07d091e04de3328683239e477c030802e805b3f4c027802c8267123c0038285056a261a03ec9e300fa04c433880670a3a28ec1218285000e05a47e9407d8262147482980071fa63e9412a807c80131edc0044131a032414c190903282471ae4831402da0323ddc8198e6b005a3e92083cfa1064a375a07acdbd1e2a0c9478c40eb8cc2048a064d00f1bfe0c9481640bd81ea3f12044c56d259d00be1238107116d006e003802f169e4b040178b711676001c31b801a805f2e2c9a1851d0a3600bc05e8bf705ba4d1c04440bda73e4d0c28e851b0f8e00bc85c877f0c3204d49a2845b0d1e1074103402f99922eaa003c0c9005e02f45c5800708360324017813701d602f432a8127971607e456b411786e20d4408ac61102b6005487840e78cce0c0a058c2730d262b1c0fc80b0819336bc00340bf9af20bec6c240bb8b82059a059c07322de0692017c02f060204dc2af80eb0352001c0598adb055604540d08acd02f2) (q (ReplayFast.packedGroup 6 0x16ac2608115089a0034005896080df1ecc8c98fa5014a38f4143855f1b0e090c26085ab0ada15bc82f8edd068a00443f887f30f8a1e8c0c7802b1d5639ac0258227230901b633c81c080cb3c941968f1a80b70f3432d405180da3f22023d0491c160cbc81d40338006097a016c00300c5009e36980ea802f4674399873b0415002600481830471002610980088007009c142801704f6001c001802d08a605cc22f8015050e14b48c889a706cd00b60018279005a0ef400384b10d1200b413d8279000601042268135004d00b61388007005a02c413c827b2846001c13d802d0066000c09780470642079c35e902a808f064c8354033a082410c35e8fc6805b00cc013800304f200b4080817521d500ce001812f0066011c13d801280671a3c0138539002e001c07f80a91c823f84739902701560a0c25a80330c6a089406640478d1e0362001c01704f6001c09d8003008e09c40744047804e005c13c827b000e04ac0b980510c3602dc023400380b6001c00186430c921a22001c05b000e009c13c827b06e211340068003273a035c2d287350d11000e00b800704f609e4226800b00060dc40138047035e0b64032838f012d019613c827b06e2009c00b8007089a002c001800f008e067c16c405b802e001c09d802704f209ec037891500260524000805b00ca0dc4226800b0006011c3ef815080cb09e448a8027050a111c85988b7144e0a040ec80b480b701bc13d80130369009e13d805b002609e4013827b2846016a02fc1b91d59009e02d809101b2016c13d8279004e112400b8065029e017c000873b029e0d3c05d8f270d723ca205dc1b901ba1ae40b380bb1d5903760d9816d1dba02ee01e8145062644e2032c05b04f609e40138449000e02f439d805f1f66000402f80071e0606cc0dc8ecd1d32019401e916b017644e206cc00701633f6c09190608123005c00388b524ae04ea02dc05b01b2001c037868880b7036413d8279004e112400b800702620244076805b00020d4c34480dd217202c206ec27d26a61ac206cc279020204ac13d8279004e112406c8271024e0374835412784f609e40138449000e02a4138810101b204ac0f386bd02b5036613c808c815309ec10680a9005a0722054c6c304f6001c03780a8804f001c01390b304e20364093861104f605c483590690f7604ac06ec0dd208204bc0c9c4eb1ce505c60038027216609c406c81270c2209ec0b886bd1fc61eec09581e682e3001c01390b304e20364093861104f641b43dd812b02b740ac1909042824f049c35a86c31fc9049e83586b91fc10366138863f0c820d1a017c2e302b5009e309861105020364131802f0ede0ec4122802681b301bc0c988b704f209ec131830502e20bac9a98061036a017c02d800101b2049c13982992009064e140801704f209ec003911312aa448c225800d0016448400191db03260d240178149066e0b620c9c27b04f2112c0078615060a14da09ac175216501be00b827b00dd02d629880b4808f0a1c142852d0169005e13d8135008e005c14382490326386c0744193802e09240c940178242093c1428247008e04d413c827b033203a43f49267002e074a0ccc24f0327011c09a827b02d3382c82c833f2041059605e814f83361ae4069412b84f60c5422d412184e2095205ac34904a9011e938827b04f249f4003814f1122184c05a8611008e04d409081eb0d8604d413d827924e2053c93e88910c2602d40a48001025638046c28e6920623c940db8ea906a213ac14090b320a9053e4488613016a184493e90f1117e0a1c154852d08260d22090cfd10862378c14283311a7e05a47e282870ada04820a4c27904f60242093c2b9024d051e7e88de306623f12050c7df014100d601a8fe8827f08f47e840c9958a081c59940bf9b7a3c9419f8f14815b3c946de83311e310136056804d0fd102b606488bf0a5a0a1c14280bf0b5604542268371001602b2064d113089225542258611008a09da01bc0c9006e37c418d8df88227067420840cb800e032c17a40d3a06a406c1928e048197329400382ee8133090c224408b8d3e04b2043c11305ed00de064832f066a401201acff506423f9a018c243050e08a412a40158062005409f4031800a0a1c0328069012a019c065890b0b320954018821b206100c67f48fa1029e09645984015800a0a1c16d8031013600ec01f803d1216005474e8f5d117600d47f487f50cf23c34715814703be27f408190a71cc100d67fa88b51fd100560028031007a073401d88bb0136242c01f828705b606a400a87f50ae622d4043808b006a00dc7d1824b15be0cf482b40379e4a077c71d40358622099401a87e5103a00dc04c8ef902923cb204cc265040e274a045c08b04ca3abc34e8e9481173acc74b833d04962cc2043c8bb1c423a2c7a0808703be3baa043cf751ef6096419e8ade802b00fc7b5803d1d4e3c6404d803b12160054259808b010e077c71a408b84963e82043c03d007622ec5624015800a00f401d88bb013600fc00a81652062064c7538f6b03be00de1328ac480630a1c16d80a3090a123c0189031002a40140d4800503863fa414382db014618c4753803701163e8432c82590132088c7b5867d113a227c866881d010e14ec81b924d06120e0419e903b0e5240e204cc63103c5022e0e1828705b6) (ReplayFast.packedGroup 6 0x4c00180510062015c030c68323f2190c0b240578cd6041c335805d1ac10146021809d000600c40168043012a0142021c0610032000404180030452382a020c2430555000e00c8063000609d40534035805a029a00cc031003200d413a80410922026c4834041a4fe006201fc21b004500d600c802d006200d46a2803f036a47ac0658106806b006401a803f845a25e493a4035803200c401a8041007e06d48f580cb056d00fe016803e808300c400c802d002606d401fc03f000a015c4bd4035805a02c417680e1008602f200cc019019600d402140198032018a01ac02d0162025200cc035005a02c401882750082019c00c80df1216065c2ae827501d201ac1004019806a09d43338031008200b400c801301a60c3c058808b01e9019e13a80130082034c333830f005a02c40d4857b012e03d2020c2750c861a0c335825104ea190c341866b0e76377a01ac031006a010413b84cb0369010601a802d016200c40028057034609d424884cf017e0afc07786c504c100d601880b7000a00d4058809d085900d601a803104ea124421f80b7000a08dc065804301de0b0c12e91f2806b00c405b8005016202940338099008200d409b80bf813a010a052c031016e015c00280a5006a02fc13282591e7e0c8479e40bf9eea092c7d140b7816209dc13a809d005a02c405ac147012b05846ae4031806202d404a80b7013a0c0c03a827e816f018401840b5806209d414a8031012a027405a8075060502d645a827501e2058a051c1130e45026e12184a50be60ab43144095806209d410b80d08063028c018845d08b6002c3d84031806200b40518d49013602548c982f504da04fa00ac015014d028e04d91930146481469c40a380d6026c8c9827e8137464c70d88b50cd21a0c322806b03d902564408095232649fc69c4099805a028a04ac02d056500de2498036811f34c40478d328087001405a802d016202fc0218095013602dc0628f031fa202640a680d70322032412b826506ba3d3c6e9874306b20ca492640d7805a02640a680b51e06001405880d704ae032206bc0991e0602dc05f8095005a02c40d4834d0ebe31bc11d80971fa90266062800500ae00b405880fb01ae4e5c18b809881af001402b80fb016a3c0c05f8095005a02c40648257047e0824637811101163f52062c0051f6502fe18a9205005a02c40c280de816b00b405880b5062a037a05ac0b50abe45240c240b5891e3f2405a848d067102d601681a7017e00b41818281016902fe27a88b504d5015e0e180b6809331fc6518b76804b035c05b80b1039e072c02480bf068235f401280df1e4a1ccc44080d4804b02dc0e7838f00ae009406d4049816e073c02480d901ba043c06240dd816e073c1c780b101be038c39d80dd04bd038e39187f51dd6035479282670e62370206cc175016e072c0b781cf072a49b460b92f321662eba024c0b7039e0e3c1ca81cb0092015c06d87f5253e1c8a024c0b7039e0e3c1ca81cb0162037c0a68d29009209d406c80dd01c61c8c19592790e7a437c0da40e3a34e1fd406a40dd8906071a06cc73101aa43748e98611182e134a024c25f009210845e340bf816e073c1ca81cb017e03d439d873900ae22e406082cb1a51035e80e80b7039e0336058836b071e2ccc4ac8a0d19f620ac84192f5167d02de1388032816b123c10b809b247e12340fd828d2476138a019c29b0066030405880b504be13d413a8f2f0192050409680b727160b8c1f3932919461a3c465811d106610a408c8a34816f097c05a803304ea3cbc05880c10192050450b80c105ca039406080b105ea02da05ac033016202d490280bb83c2037a05bc6071c4d02d600a82ab08a626a2058c0cb0521006e00d8400809b024c02682768157055c06f40a984860952035c243000e01ac15540a5805a0744020897a80cb019478c40998c462924516836f1485025e045814d0461024607188ba8113282c3818a02810f0abc8b8407f9666080c5374079850e039a030c22905b9008e1438252801b07dc56b40098012042c0068009033500369388e03000600248198e3d00463aac00680610e7622ec10f8f2703a2021a030c643008b0a9c04c8254801b002481980030b2e0032011c0031b0e0c340118243001b0a1c006402382660c32006c2b905fd0026006800908620722006c3151c3500260049053004601e400640238012408c33492671daa386c2af804523263e7c00682431b0e008c2b6905f0d06191424a8f690da609340754023850e0bf4252828f00c2008a006c0451b0e003403d8195202101ee0018520801b22fc14380a50302003400590f112c2184422485490319015e0e787330e76015a022c0091be63834321866900f2011422640798c86361c70d87e90016113c09284c1046500260048e0280df149c0368673259e0294878800b030101b612184c101110026036806f00fe01e403d82fb208e00241438d8723263e9404b8091014b045c8914097850e157c17d90470106361c12184c10b5615b42b7905f1dba03ac0d686d31d56481c82e4009876e3e9432c9297117e02148f68edd099639ac82d8e3d054202ac0044091843e3aaa037c2fb0cf2411c03783b706ca0edc7d29297259e22fc0428edd20be132c735801103b638f2037c2fb208e361c14382bb1eee099c03782850a5a)))) (q (q (ReplayFast.packedGroup 6 0x54013802d0056002400a8013050e037c018825f01aa1cc43979177092225bc01682770b2e027c65781771146047c04e82c8806300b40048015050e037c12f80d50e5e0192015c02d0012005414380df005600b42cf80d51e36097c394872f034e31e40324009802a009c004402f805a0a1c2cf8327034a122c05040098012005412f802f0e6a007413b402f805a0a1c2cf831f08ae3c6c0d38c79005e36f2004c009050e1f7c00991390056097c00e81bf034900ae00a8026803b0a1c0034009850e001c00a801d00620a1c0d087df006a00242288277005a0a1c3ae81a10502167c12f834b0e6a1b7404e8003021200aa004c24904ea00246cd873d06ae1d1a01ac015003a00c40138492806700b4143842e806300b414387df014203d46b380ac803b0054013802d050e007405080151b7a3c6c017c32f1e310076143859f005e115c641801c805f00b410881a7002a3c6c013c2491e5d00560168113002a0c041608a28802b005403182490026007e77181b11c150056016811326fe00f4031801504ea00b4089937f060242e416089be803b00b414387df08ae47dc00e8090802b00b4002828701be005415c8fe8802b00b40028013050e037c0d980150142079200ac02d050e037c15c81bc80270a1c0f8827105ba004c008c005050e149c70d8744801700b406080b10352022c0968049055600da004c4892225001e0168128800b00b400380090016001413b400b802202c4004800700160052008c02d00160024003801f00220024003800b005a08a40da807b0486132415581e105fd007e0168009000e002c0da801f04520ad426582a2803f0024003800b036a01ec00f82870492004a00ac1b500f6132c04e81b524fe00b40da84c9028e058402780571449004608980ac801700b4002c005014d00260188015000e00d4004800b002202740f9401185da352c09f400b801200c40038035045205a2004c031002a0024114838d004d00260ff802d06d6001c00a8011006200d40178009076e4a5c22d852108ba4b3c30884cb0016113c38f839909e60af2017c3b7005e0564001402fa1ee34e2004c02d006a4a5c22d91ed0a421174308800b089e0024017824905aa05440458cff023500c60168015002202c40a681ff08b6148430e800301920332008c015000e00c4016809308b6004422e80850c3a18440058003089e0ce45068c9b236a04e2018d205002b09c400a402f805a03e44f58a8714b6176c34f807f00b500560168453002a0a1c00380a9002100ae01681e91459004601685210099001e01687330e76004400280071c362204017802a800f00b4399873b0022263439c828b000e00c401680c10162097c06a852100060322018c02d0e661cec00880b101820a2c4c68005071e1ce40e2825f05d2148400180c907fe359c07a402b845e0a1c2ba820a802300b439c8011000e1cec33c82b903f1004601a873b002201ec39d8040804f068400440238012121412f4009805a002401980a700130024008c04702fa00440bf8e0a8023386c14382f904a6090c88940099dc6008c0b480271b22382c82c8331207600c4833807b098213242659193001238fc7d4825b00221fb43f990f50f4608840158f7d1ce2017409280848063382c198903b1b2201ba013c02302d23b8c4be9207009605a40168d911c16419482c8331010640ec23180090d6a418c6d6852123da3ea4036855f004e419a011c02d0062114c074803b12fa2b84903804b1ace0d0c00380230e66419a01dc03108a603a4016803b006e008c33390668077190c1438044806f037c000c0b1000100c681d8e1b1dc619a401886410d0500c62af80310e2e419a018d0650da6464c7d480eb0562377a017c52101d2090c1558e1a80471594771400f801e00ec189401f83ae132c15e88bb07b6046c06340178d36044c14980170d3e006651181f715b5005e34f8a84802700b405d400785a6037a001c0030062004c13a8043000e09dc01b809d24fe07b2003c0310086004c001827504ee00dc0038017013a058493f8bd4802f03fc13a8733002e467406f809d02c2050a003c013000600c413a8037088209dc0178907094a014400c80070e7603f200cc27504860a1c011803f0f1e22ac03880b9003d001e02880030062004c13a8037005e49fc00c8001000e084402c81a504ee2bfc3c58ae1046a1cd400d817902ee364c930842080b301843c5805905a10186047826904ba372202cc25d051101460018031002609d401b8277005e49fc102402f8086357402880030062004c13a8277006e00bc0308faf1f62016493f816280c3010c00c8a1706fe0002028c043013900be39d8fda8027010c0018019006200b402880610cf2019c040806b09ea00bc04a802d0026199c187869f14a2282c1e6818b14ae01e405540958032010c01680610cf2019c001808100263812017c9f3005e03e2040c08313e603e419c802e80d700b40098667061e3814023873b046237b41bf869f14a1019e04082e50006010c04e8de280c300c4001806080af00b402b4051800600c40288061805a010c02bc09d01690146028802d0086000c00c80310486199c009805700f20c1c04e80610cd6019c0708143017a06843ef84cb09820c8c26c8d6080cf0adc3ae80950285015e021809d00ad0186009806080af) (ReplayFast.packedGroup 5 0x315c5664013801208a4000800f03720e347fe400b80120a1c140800b0c1e48ba005c02d0016003c004800103ee09241408019001a3ad4381860f15990036016800f050e00240008a1f00360032007c009004e0a52005c295001300b41438009029a0a0400589fb159e2b6c1f38ca3119620cc5b589c706022b2c21480c8801700b400582811446285c65188cb10660f9c1808a1308522832005c02d0502003c5c7869f050e00240a680df06022da40098015003a014c0058854803b09c412f8281171e1a7c2cb859f0dda04e45a3855305be4fe404e8fe4802b09c4081801500ed002e016828701be14ac00982710502003c5c7869f0e92002428481d50b9e165c3e787d50fb2420c454813d001642bc5c3838f0dfa00543a2810d1261004e016800f06022da41e8827105022e3c34f8749001214244a781d5050e037c2e780130f9e1f543e99083115220444338db30ec642bc1c783a30dfa1c0437f8cd10e821d1402986df0cf214ac2db815f14c232c418e85450d9e1b2425080390c7a171c1074013805a0c040078287001205342cb859f12961bb45a381530aad003e17381fd079a41f4140800f06022dd2007c28103fa003c41688d719f5003e00783cd03fa002414087d1015e32dc5d0805304e2033a007c02d079a07f4173828701be0a044ac840711ee20ac416882f21061f444548ca317062e84284830116ea32dc1b68053001e004c00282b904e2150c88b8fea802b0c045b482dd05e205545a3885b00a6030c14e4013805a0094004400f84ea0cca004c2870b2e167c004800f002a00a4002801300e60d7c152916f21ba13c42ab8c830c22186c23e87370d320862009c009001e00a400e801300c6092400f8f2e803b0a1c2cb859f187200742a98737004500a60168015001e002414385970b3e00a49028c39090a269c0794029802a003c0048013050e02cc016828700561d1c3a18249259e00a40d382ce8057052c2a8809304922b8200ac00f0012004c14385970b3e19a445a8e1b08fe43742a980730e72061a007c301005a00240098287002a003c0898179005605448bb9205090a1cdc12f402b805a003c0898015001201d414387df0eba01cc94b90dd0cfe09c412f82dd090a01f492682f501460414506400f802a004c2cb802b03de003c0d28151000a1cdc16e8032801f00b40048069001e027a015c02d001201d4009828705020bcc681916f2452117407b8271268a4f0485c825f0632121415b81dc802b0b1c016800900ea004c143811302f200543ef875d00e6445c94b90dd000e184433f822b0e7a1c8c12482f50212283200ac28702a2481424280628013)) (q (ReplayFast.packedGroup 3 0x3a7a001c02d0026002c14090b505c20a1c00480b10452004496b838d1a361b6c1578a0d02ba000c1858007035d0046016800904520a1c000800b001a02c40d08c49002a0b7400881e4802b00b41438281245e0024009800b21660034010816b011a022482f401380120b841f88281216a168c16b83d7045232d4969841907fa4702005c00902f60b8400480b1050e0a04009800b0452005491792d70db60e3468d83b30616021a00ac00904520a1c000800f03ee0034058801503422b340c48ee2802b002411480b1050e4b5c36d838d061607d2009c02d050e0024000800f03560a0400c81f7001a02c400981a1245e) (q (ReplayFast.packedGroup 2 0x240588017000205ec0044001805a002400782950452000c05882810b46165c003800100aa005c1f882b507ae2864969800504ea1ed46bf8215192a0872000c02d001a0a1c0048001000e312405881a100063b7a003c02d0012003c14a822900060a1c00080b1071a32d436d801704de0c2c02f802f0f56) (ReplayFast.packedGroup 0 0x412281208003002400082290006418a000c02d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32129 : (runProg 6 (evenMask 217) (s32129,get4 s32129 0) p32129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h39 h44 h56 h64 h79 h80 h84 h86 h103 h108 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32129 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3533,Z7719,(R u1 Z3 1)⟩,⟨Z793,Z4755,Z793,Z793⟩,⟨Z1627,(R Z5502 u86 86),Z1627,Z1627⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6863 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z160,Z3739,Z160,Z160⟩,⟨Z1108,(R (R Z4931 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1848,(R Z6042 u80 80),Z1848,Z1848⟩,⟨(R u124 Z2668 124),(R Z7191 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z354,(R Z4064 u86 86),Z354,Z354⟩,⟨(R u93 Z1287 93),Z5121,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6326 u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z3016,(R Z7426 u80 80),Z3016,Z3016⟩⟩,⟨⟨Z512,(R Z4274 u84 84),Z512,Z512⟩,⟨(R Z1437 u60 60),(R (R Z5253 u15 15) u79 79),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2297 45),Z6618,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 (R u124 Z3303 124) 126),Z7553,(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R (R (R Z7753 u44 44) u64 64) u108 108),(R u65 Z30 65)⟩,⟨Z906,(R (R Z4779 u15 15) u79 79),Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5607,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z189,Z3799,Z189,Z189⟩,⟨Z1167,Z4984,Z1167,Z1167⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6102,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2796 56),(R Z7247 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z374,Z4140,Z374,Z374⟩,⟨Z1343,Z5164,Z1343,Z1343⟩,⟨(R (R Z2079 u103 103) u120 120),Z6403,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3042,(R Z7464 u80 80),Z3042,Z3042⟩⟩,⟨⟨(R Z561 u79 79),Z4386,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1472 29),(R (R Z5284 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2319 109),(R Z6733 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3353,(R (R Z7598 u44 44) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R Z7786 u64 64),(R u65 Z65 65)⟩,⟨(R Z984 u84 84),Z4826,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1751,Z5720,Z1751,Z1751⟩,⟨(R u113 Z2550 113),(R Z7026 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z256,Z3881,Z256,Z256⟩,⟨Z1202,Z5046,Z1202,Z1202⟩,⟨Z1951,Z6182,Z1951,Z1951⟩,⟨(R u56 Z2852 56),Z7311,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4199 u15 15) u79 79),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1374,(R (R (R Z5208 u15 15) u79 79) u86 86),Z1374,Z1374⟩,⟨(R Z2159 u44 44),Z6470,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7494 u44 44) u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z591 u44 44),Z4534,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1494 93),(R Z5339 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3399,Z7647,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u1 Z104 1)⟩,⟨Z1002,Z4908,Z1002,Z1002⟩,⟨Z1815,Z5954,Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R (R Z7121 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z295,(R Z3992 u86 86),Z295,Z295⟩,⟨Z1218,(R Z5079 u84 84),Z1218,Z1218⟩,⟨(R u39 Z1984 39),Z6254,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7381 u44 44) u108 108),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z486,(R (R Z4220 u15 15) u79 79),Z486,Z486⟩,⟨Z1408,(R (R Z5229 u15 15) u79 79),Z1408,Z1408⟩,⟨Z2203,Z6550,Z2203,Z2203⟩,⟨(R Z3234 u64 64),Z7517,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z692,Z4692,Z692,Z692⟩,⟨Z1553,(R Z5436 u86 86),Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z6819,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3489,(R Z7677 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,Z7737,(R u1 Z18 1)⟩,⟨Z797,Z4761,Z797,Z797⟩,⟨(R Z1631 u64 64),Z5537,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2494 49),(R (R Z6867 u44 44) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z164,Z3759,Z164,Z164⟩,⟨Z1117,(R Z4947 u84 84),Z1117,Z1117⟩,⟨Z1856,Z6055,Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z7203,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z359,Z4079,Z359,Z359⟩,⟨Z1307,Z5131,Z1307,Z1307⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6358,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R Z3023 u60 60),(R Z7430 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z522,(R Z4316 u86 86),Z522,Z522⟩,⟨(R u124 Z1443 124),(R (R Z5261 u15 15) u79 79),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2301 45),(R (R Z6638 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3318,Z7568,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z7760,Z35⟩,⟨(R (R Z932 u84 84) u86 86),(R Z4786 u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5638,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6981 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3829,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1178,Z4993,Z1178,Z1178⟩,⟨(R Z1920 u103 103),Z6118,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2831,(R (R Z7272 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z382,Z4147,Z382,Z382⟩,⟨Z1351,Z5186,Z1351,Z1351⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨(R u124 Z3079 124),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z565,Z4435,Z565,Z565⟩,⟨(R u29 Z1476 29),(R (R Z5298 u15 15) u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z6753,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3370,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R (R (R Z7802 u44 44) u64 64) u108 108),(R u65 Z69 65)⟩,⟨Z990,Z4838,Z990,Z990⟩,⟨Z1759,Z5742,Z1759,Z1759⟩,⟨(R u113 Z2554 113),(R Z7074 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨Z1206,(R (R Z5059 u15 15) u79 79),Z1206,Z1206⟩,⟨Z1962,Z6198,Z1962,Z1962⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7325 u44 44) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4206 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1384,(R (R (R Z5212 u15 15) u79 79) u86 86),Z1384,Z1384⟩,⟨Z2170,(R Z6490 u64 64),Z2170,Z2170⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7501,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z605,Z4556,Z605,Z605⟩,⟨(R u29 Z1501 29),(R Z5367 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6799 u44 44) u108 108),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3433,(R (R Z7660 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R Z7836 u64 64),(R u65 Z118 65)⟩,⟨Z1006,Z4914,Z1006,Z1006⟩,⟨Z1821,Z5982,Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z299 u86 86),Z4007,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1235,(R Z5089 u86 86),Z1235,Z1235⟩,⟨(R u39 Z1995 39),Z6278,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u126 Z2979 126),(R Z7400 u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z497,(R (R Z4231 u15 15) u79 79),Z497,Z497⟩,⟨Z1412,(R (R Z5236 u15 15) u79 79),Z1412,Z1412⟩,⟨(R Z2211 u44 44),Z6570,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3258 u125 125),Z7526,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z696,(R (R Z4734 u15 15) u79 79),Z696,Z696⟩,⟨(R u29 Z1564 29),(R Z5454 u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6828 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3496,(R (R Z7698 u44 44) u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7743,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4770 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1650,Z5580,Z1650,Z1650⟩,⟨(R u113 Z2506 113),(R Z6873 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z172,Z3763,Z172,Z172⟩,⟨Z1148,(R Z4957 u86 86),Z1148,Z1148⟩,⟨(R Z1865 u108 108),Z6070,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2747 56),(R Z7214 u64 64),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z363,Z4120,Z363,Z363⟩,⟨Z1321,Z5141,Z1321,Z1321⟩,⟨Z2045,Z6378,Z2045,Z2045⟩,⟨(R u124 Z3030 124),(R (R Z7443 u64 64) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z541,(R Z4334 u86 86),Z541,Z541⟩,⟨Z1451,(R (R Z5268 u15 15) u79 79),Z1451,Z1451⟩,⟨(R u45 Z2306 45),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3327,Z7576,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R (R Z7776 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z941,(R Z4798 u84 84),Z941,Z941⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6995,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,Z5005,Z1193,Z1193⟩,⟨Z1937,Z6134,Z1937,Z1937⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z389,Z4172,Z389,Z389⟩,⟨Z1356,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z6434,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3085 124),(R Z7474 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z570,Z4470,Z570,Z570⟩,⟨(R u93 Z1484 93),(R (R Z5316 u84 84) u86 86),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R (R Z6772 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3376,Z7635,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3674,(R Z7814 u64 64),Z88⟩,⟨Z994,Z4858,Z994,Z994⟩,⟨Z1763,Z5797,Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z7083,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z275,Z3976,Z275,Z275⟩,⟨(R u56 Z1210 56),(R (R Z5063 u15 15) u79 79),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1971,Z6218,Z1971,Z1971⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7346 u44 44) u108 108),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z460,(R (R Z4210 u15 15) u79 79),Z460,Z460⟩,⟨Z1393,(R (R (R Z5217 u15 15) u79 79) u86 86),Z1393,Z1393⟩,⟨Z2182,(R (R Z6506 u44 44) u108 108),Z2182,Z2182⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7506,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4602,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),(R Z5402 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z6806,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3452,(R (R Z7667 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1010,(R (R (R Z4922 u15 15) u79 79) u86 86),Z1010,Z1010⟩,⟨Z1828,Z5998,Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z329,Z4030,Z329,Z329⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z5097 u86 86),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u39 Z2001 39),(R Z6294 u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2986 124),(R (R Z7410 u64 64) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z501,(R (R Z4236 u15 15) u79 79),Z501,Z501⟩,⟨Z1416,(R (R Z5241 u15 15) u79 79),Z1416,Z1416⟩,⟨Z2232,Z6586,Z2232,Z2232⟩,⟨(R Z3263 u125 125),Z7537,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z720 u80 80),Z4739,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5459 u86 86),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z6841 u44 44) u108 108),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3503,Z7708,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7749 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4774 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1656 u80 80),Z5599,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2510 113),(R Z6934 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z180,Z3774,Z180,Z180⟩,⟨Z1155,Z4973,Z1155,Z1155⟩,⟨(R Z1869 u108 108),Z6086,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R Z7231 u44 44) u108 108),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z367,(R Z4126 u84 84),Z367,Z367⟩,⟨Z1329,Z5148,Z1329,Z1329⟩,⟨Z2069,Z6387,Z2069,Z2069⟩,⟨(R u124 Z3034 124),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z548,(R Z4352 u86 86),Z548,Z548⟩,⟨(R Z1460 u84 84),(R (R Z5276 u15 15) u79 79),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2314 109),Z6690,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,(R (R Z7581 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R (R Z7780 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z962,(R Z4804 u86 86),Z962,Z962⟩,⟨Z1736,Z5708,Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R Z7015 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨Z1198,Z5022,Z1198,Z1198⟩,⟨Z1946,Z6150,Z1946,Z1946⟩,⟨(R u56 Z2844 56),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z398,(R (R (R Z4192 u15 15) u79 79) u84 84),Z398,Z398⟩,⟨Z1360,(R (R (R Z5201 u15 15) u79 79) u84 84),Z1360,Z1360⟩,⟨Z2136,Z6454,Z2136,Z2136⟩,⟨(R u124 Z3093 124),Z7489,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z577,Z4515,Z577,Z577⟩,⟨(R u93 Z1489 93),(R Z5329 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R Z6782 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3386,Z7639,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u1 Z92 1)⟩,⟨Z998,(R (R Z4904 u15 15) u79 79),Z998,Z998⟩,⟨Z1800,Z5879,Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z7101,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z286,(R (R Z3984 u15 15) u79 79),Z286,Z286⟩,⟨(R u56 Z1214 56),(R (R Z5068 u15 15) u79 79),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1975,Z6238,Z1975,Z1975⟩,⟨(R u113 Z2933 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z472,(R (R Z4215 u15 15) u79 79),Z472,Z472⟩,⟨Z1400,(R (R Z5224 u15 15) u79 79),Z1400,Z1400⟩,⟨(R Z2186 u108 108),Z6538,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7511 u64 64),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4651,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5430 u86 86),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2394 45),Z6812,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3458,(R (R Z7671 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z150,Z3733,Z150,Z150⟩,⟨(R u93 Z1083 93),(R (R Z4926 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,(R Z6026 u64 64),Z1837,Z1837⟩,⟨Z2628,Z7175,Z2628,Z2628⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4052,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u29 Z1255 29),Z5109,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2032 39),(R Z6310 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u126 Z2990 126),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z508,(R (R Z4254 u84 84) u86 86),Z508,Z508⟩,⟨Z1424,(R (R Z5248 u15 15) u79 79),Z1424,Z1424⟩,⟨(R Z2238 u108 108),(R (R Z6602 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3296 124),(R (R Z7548 u44 44) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z789,Z4750,Z789,Z789⟩,⟨(R u93 Z1594 93),(R Z5489 u86 86),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2482 u108 108),(R (R Z6849 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3527,(R (R Z7714 u44 44) u108 108),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3534,(R Z7729 u64 64),(R u1 Z8 1)⟩,⟨Z794,Z4756,Z794,Z794⟩,⟨(R Z1628 u64 64),Z5516,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6864 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z161,Z3741,Z161,Z161⟩,⟨Z1111,(R (R Z4932 u15 15) u79 79),Z1111,Z1111⟩,⟨Z1850,Z6046,Z1850,Z1850⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R Z7195 u44 44) u80 80) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z355,Z4072,Z355,Z355⟩,⟨(R u93 Z1292 93),Z5122,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2037 39),(R Z6334 u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3018,(R (R (R Z7427 u44 44) u80 80) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z515,(R Z4278 u84 84),Z515,Z515⟩,⟨(R Z1439 u60 60),(R (R Z5257 u15 15) u79 79),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2298 45),(R Z6625 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 Z3306 126),(R Z7560 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7754,(R u65 Z31 65)⟩,⟨Z907,(R (R Z4783 u15 15) u79 79),Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5608,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z6954,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3823,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1170,Z4986,Z1170,Z1170⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6106,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7250 u44 44) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z377,Z4143,Z377,Z377⟩,⟨Z1347,Z5173,Z1347,Z1347⟩,⟨(R (R Z2080 u103 103) u120 120),Z6406,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3043,(R (R Z7467 u64 64) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z562,Z4418,Z562,Z562⟩,⟨(R u29 Z1473 29),(R (R Z5292 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z6734,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,(R (R Z7612 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R Z7793 u64 64),(R u65 Z66 65)⟩,⟨(R Z985 u84 84),Z4827,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1755,Z5732,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z7030 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z261,Z3882,Z261,Z261⟩,⟨Z1203,Z5050,Z1203,Z1203⟩,⟨Z1954,Z6186,Z1954,Z1954⟩,⟨(R u56 Z2853 56),(R (R Z7313 u44 44) u108 108),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4202 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,(R (R (R Z5209 u15 15) u79 79) u86 86),Z1375,Z1375⟩,⟨(R Z2160 u44 44),Z6474,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7495,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z593,Z4535,Z593,Z593⟩,⟨(R u93 Z1496 93),(R Z5347 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z6793,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3422,(R Z7651 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u65 Z115 65)⟩,⟨Z1003,Z4909,Z1003,Z1003⟩,⟨(R Z1817 u103 103),(R Z5970 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z7130 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3999,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u56 Z1219 56),(R Z5083 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u39 Z1987 39),Z6258,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z488,(R (R Z4226 u15 15) u79 79),Z488,Z488⟩,⟨Z1409,(R (R Z5230 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2204,Z6554,Z2204,Z2204⟩,⟨(R Z3235 u64 64),Z7518,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z693,Z4706,Z693,Z693⟩,⟨(R u29 Z1554 29),(R Z5438 u86 86),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6822 u44 44) u108 108),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3491,(R Z7681 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,Z7738,(R u65 Z19 65)⟩,⟨(R Z798 u15 15),Z4767,(R Z798 u15 15),(R Z798 u15 15)⟩,⟨(R Z1632 u64 64),Z5554,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2497 49),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z165,Z3760,Z165,Z165⟩,⟨Z1118,(R Z4953 u86 86),Z1118,Z1118⟩,⟨Z1857,Z6058,Z1857,Z1857⟩,⟨(R u113 Z2719 113),(R (R Z7208 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,Z4087,Z360,Z360⟩,⟨Z1309,Z5133,Z1309,Z1309⟩,⟨Z2041,Z6362,Z2041,Z2041⟩,⟨(R u124 Z3026 124),(R (R Z7433 u64 64) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z528,(R Z4320 u86 86),Z528,Z528⟩,⟨Z1445,(R (R Z5262 u15 15) u79 79),Z1445,Z1445⟩,⟨(R u45 Z2302 45),(R (R Z6642 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3319,(R (R Z7571 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7765 u64 64),(R u1 Z36 1)⟩,⟨(R Z933 u84 84),(R Z4787 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5646,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6985 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1179,Z4996,Z1179,Z1179⟩,⟨Z1924,Z6122,Z1924,Z1924⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7273 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z383,Z4164,Z383,Z383⟩,⟨Z1353,(R (R (R (R Z5193 u15 15) u79 79) u84 84) u86 86),Z1353,Z1353⟩,⟨(R u45 Z2084 45),(R (R Z6422 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3080 124),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z566,Z4436,Z566,Z566⟩,⟨(R u29 Z1477 29),(R (R Z5302 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6757 u44 44) u108 108),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3372,(R Z7629 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,Z7804,(R u65 Z70 65)⟩,⟨Z991,Z4850,Z991,Z991⟩,⟨Z1760,Z5760,Z1760,Z1760⟩,⟨(R u113 Z2555 113),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z268,Z3886,Z268,Z268⟩,⟨Z1207,(R (R Z5060 u15 15) u79 79),Z1207,Z1207⟩,⟨Z1963,Z6202,Z1963,Z1963⟩,⟨(R u56 Z2863 56),Z7332,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4207 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1385,(R (R (R Z5213 u15 15) u79 79) u86 86),Z1385,Z1385⟩,⟨Z2171,Z6494,Z2171,Z2171⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7502,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4595,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),(R Z5368 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z6800,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3434,Z7661,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,(R Z7839 u64 64),(R u65 Z125 65)⟩,⟨Z1007,Z4915,Z1007,Z1007⟩,⟨Z1822,Z5986,Z1822,Z1822⟩,⟨(R u113 Z2605 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z4023,Z300,Z300⟩,⟨(R (R Z1248 u84 84) u86 86),(R Z5093 u86 86),(R (R Z1248 u84 84) u86 86),(R (R Z1248 u84 84) u86 86)⟩,⟨(R u39 Z1996 39),(R Z6289 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z498,(R (R Z4232 u15 15) u79 79),Z498,Z498⟩,⟨Z1413,(R (R Z5237 u15 15) u79 79),Z1413,Z1413⟩,⟨(R Z2212 u44 44),(R (R Z6574 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3259 u125 125),(R (R Z7532 u44 44) u108 108),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z714,(R Z4735 u84 84),Z714,Z714⟩,⟨(R u29 Z1566 29),(R Z5455 u86 86),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2457 u44 44),Z6829,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3498,(R Z7704 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,Z7744,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4771 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1653 u80 80),Z5589,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2507 113),(R Z6886 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z174,Z3764,Z174,Z174⟩,⟨Z1149,(R Z4959 u86 86),Z1149,Z1149⟩,⟨(R Z1866 u108 108),(R (R Z6074 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2750 56),Z7215,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z364,(R (R Z4122 u15 15) u79 79),Z364,Z364⟩,⟨Z1322,Z5142,Z1322,Z1322⟩,⟨(R u56 Z2047 56),Z6382,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3031 124),(R Z7445 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z542,(R Z4336 u86 86),Z542,Z542⟩,⟨(R u124 Z1452 124),(R (R Z5270 u15 15) u79 79),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2308 45),Z6654,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3328,(R Z7577 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R (R Z7777 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z944,(R Z4799 u86 86),Z944,Z944⟩,⟨Z1723,Z5667,Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6996,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3856,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1195,Z5006,Z1195,Z1195⟩,⟨Z1940,Z6138,Z1940,Z1940⟩,⟨(R (R Z2838 u103 103) u120 120),Z7281,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z391,Z4188,Z391,Z391⟩,⟨Z1357,(R (R (R Z5197 u15 15) u79 79) u84 84),Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6442,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3087 124),(R (R Z7478 u64 64) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z571,Z4487,Z571,Z571⟩,⟨(R u93 Z1485 93),(R (R Z5317 u84 84) u86 86),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R Z6779 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3378,(R (R Z7636 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R (R Z7818 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z995,Z4869,Z995,Z995⟩,⟨Z1765,Z5806,Z1765,Z1765⟩,⟨Z2575,(R (R Z7088 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z277,Z3980,Z277,Z277⟩,⟨(R u56 Z1211 56),(R (R Z5064 u15 15) u79 79),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1972,Z6226,Z1972,Z1972⟩,⟨(R u49 Z2895 49),(R (R Z7355 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z465,(R (R Z4211 u15 15) u79 79),Z465,Z465⟩,⟨Z1394,(R (R (R Z5221 u15 15) u79 79) u86 86),Z1394,Z1394⟩,⟨(R Z2183 u108 108),Z6510,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7507,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z618,Z4603,Z618,Z618⟩,⟨(R u29 Z1508 29),(R Z5411 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6807,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3454,(R (R Z7668 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1042,(R (R Z4923 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1830,(R (R Z6002 u44 44) u108 108),Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R Z7162 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z332,Z4031,Z332,Z332⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5101 u86 86),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u39 Z2002 39),(R Z6298 u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2987 124),(R Z7411 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z504,(R (R Z4250 u15 15) u79 79),Z504,Z504⟩,⟨Z1418,(R (R Z5242 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2235,Z6590,Z2235,Z2235⟩,⟨(R u126 (R u124 Z3291 124) 126),(R (R Z7539 u44 44) u108 108),(R u126 (R u124 Z3291 124) 126),(R u126 (R u124 Z3291 124) 126)⟩⟩,⟨⟨(R Z721 u80 80),Z4740,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1583 93),(R Z5463 u86 86),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6843,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3505,(R Z7711 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,(R (R Z7750 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4775 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1657 u80 80),Z5601,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2511 113),(R Z6938 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z182,Z3793,Z182,Z182⟩,⟨Z1158,Z4974,Z1158,Z1158⟩,⟨(R Z1870 u108 108),Z6090,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2787,Z7232,Z2787,Z2787⟩⟩,⟨⟨Z369,(R Z4132 u86 86),Z369,Z369⟩,⟨Z1330,Z5158,Z1330,Z1330⟩,⟨Z2071,Z6394,Z2071,Z2071⟩,⟨(R u124 Z3035 124),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z558,(R Z4368 u86 86),Z558,Z558⟩,⟨(R u29 Z1468 29),(R (R Z5278 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z6694,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,Z7582,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R (R (R Z7781 u44 44) u64 64) u108 108),(R u65 Z62 65)⟩,⟨Z979,(R Z4806 u86 86),Z979,Z979⟩,⟨Z1737,Z5710,Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R (R Z7016 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1199,Z5023,Z1199,Z1199⟩,⟨Z1947,Z6154,Z1947,Z1947⟩,⟨(R u56 Z2846 56),(R Z7301 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R Z4194 u15 15) u79 79) u86 86),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1368,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1368,Z1368⟩,⟨Z2156,Z6458,Z2156,Z2156⟩,⟨(R u124 Z3096 124),Z7490,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z579,Z4519,Z579,Z579⟩,⟨(R u93 Z1490 93),(R Z5330 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),(R Z6785 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3393,Z7641,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3682,(R (R Z7823 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z999,(R Z4905 u84 84),Z999,Z999⟩,⟨(R Z1812 u103 103),Z5899,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),Z7107,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z288,(R Z3986 u84 84),Z288,Z288⟩,⟨Z1215,(R (R Z5072 u15 15) u79 79),Z1215,Z1215⟩,⟨Z1976,Z6242,Z1976,Z1976⟩,⟨(R u113 Z2934 113),(R (R Z7377 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z475,(R (R Z4216 u15 15) u79 79),Z475,Z475⟩,⟨Z1403,(R (R Z5225 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2187,(R (R Z6541 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3211,Z7513,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4655,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5432 u86 86),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6815,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3471,(R (R (R Z7672 u44 44) u64 64) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z156,Z3735,Z156,Z156⟩,⟨(R Z1091 u86 86),(R (R Z4927 u15 15) u79 79),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R Z1840 u44 44),Z6030,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u56 Z2647 56),Z7176,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4054 u15 15) u79 79),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u29 Z1260 29),Z5110,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6314 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u126 Z2991 126),(R Z7417 u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z509,(R (R Z4256 u84 84) u86 86),Z509,Z509⟩,⟨Z1425,(R (R Z5249 u15 15) u79 79),Z1425,Z1425⟩,⟨(R Z2239 u108 108),Z6606,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3297 124),(R (R Z7550 u44 44) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z790,(R (R Z4751 u15 15) u79 79),Z790,Z790⟩,⟨Z1606,(R Z5493 u86 86),Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u108 108),Z6852,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3528,(R (R Z7716 u44 44) u108 108),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3536,(R (R Z7734 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z795,Z4757,Z795,Z795⟩,⟨(R Z1629 u64 64),Z5527,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z6865 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z162,Z3756,Z162,Z162⟩,⟨Z1114,(R (R Z4936 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1851,Z6050,Z1851,Z1851⟩,⟨(R u113 Z2708 113),(R Z7198 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,Z4074,Z356,Z356⟩,⟨(R u93 Z1293 93),Z5126,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6350,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z3020 u60 60),(R Z7428 u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z516,(R Z4288 u84 84),Z516,Z516⟩,⟨Z1440,(R (R Z5258 u15 15) u79 79),Z1440,Z1440⟩,⟨(R u45 Z2299 45),(R (R Z6630 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3309 124),(R Z7563 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z7755,(R u65 Z32 65)⟩,⟨(R (R Z930 u84 84) u86 86),(R (R Z4784 u84 84) u86 86),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5618,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6958 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3826,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1172,Z4990,Z1172,Z1172⟩,⟨(R u109 Z1905 109),(R Z6110 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u39 Z2807 39),Z7251,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z379,Z4144,Z379,Z379⟩,⟨Z1348,Z5177,Z1348,Z1348⟩,⟨(R (R Z2081 u103 103) u120 120),Z6410,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3044,(R (R (R Z7468 u44 44) u80 80) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R Z563 u79 79),Z4422,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1474 29),(R (R Z5293 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6735,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,(R (R Z7613 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R (R Z7797 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R Z986 u84 84),Z4831,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1756,Z5737,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R (R Z7061 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z262,Z3883,Z262,Z262⟩,⟨Z1204,(R (R (R Z5057 u15 15) u79 79) u84 84),Z1204,Z1204⟩,⟨Z1960,Z6190,Z1960,Z1960⟩,⟨(R u56 Z2856 56),(R Z7319 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4203 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,(R (R (R Z5210 u15 15) u79 79) u86 86),Z1380,Z1380⟩,⟨Z2161,Z6478,Z2161,Z2161⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7498,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z594,Z4551,Z594,Z594⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5358 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6794,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3427,(R (R Z7653 u44 44) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u65 Z116 65)⟩,⟨Z1004,Z4910,Z1004,Z1004⟩,⟨Z1818,Z5974,Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z297 u86 86),Z4000,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u56 Z1220 56),(R Z5087 u84 84),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u39 Z1990 39),(R (R Z6266 u44 44) u108 108),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z2976 124),(R Z7398 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z489,(R (R Z4227 u15 15) u79 79),Z489,Z489⟩,⟨Z1410,(R (R Z5234 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2209,Z6558,Z2209,Z2209⟩,⟨Z3237,(R Z7521 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z694,Z4707,Z694,Z694⟩,⟨(R u29 Z1555 29),(R Z5442 u86 86),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6823,Z2435,Z2435⟩,⟨Z3493,(R Z7684 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7740 u64 64),(R u65 Z20 65)⟩,⟨(R Z799 u15 15),(R (R (R Z4768 u15 15) u79 79) u84 84),(R Z799 u15 15),(R Z799 u15 15)⟩,⟨Z1637,Z5567,Z1637,Z1637⟩,⟨(R u49 Z2502 49),Z6869,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z166,Z3761,Z166,Z166⟩,⟨Z1119,(R Z4954 u86 86),Z1119,Z1119⟩,⟨Z1860,Z6062,Z1860,Z1860⟩,⟨(R Z2731 u125 125),Z7210,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z361,Z4096,Z361,Z361⟩,⟨Z1310,Z5138,Z1310,Z1310⟩,⟨(R u56 Z2042 56),Z6366,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3028 124),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z533 u15 15),(R Z4326 u86 86),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u124 Z1446 124),(R (R Z5263 u15 15) u79 79),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2303 45),(R (R Z6646 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3320,Z7572,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R (R Z7769 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R Z934 u86 86),(R Z4788 u84 84),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5654,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6991 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3849,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1180,Z4997,Z1180,Z1180⟩,⟨Z1931,Z6126,Z1931,Z1931⟩,⟨(R Z2835 u120 120),(R (R Z7274 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z385,Z4167,Z385,Z385⟩,⟨Z1354,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z6426,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3082 124),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z567,Z4443,Z567,Z567⟩,⟨(R u29 Z1481 29),(R (R Z5306 u15 15) u79 79),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2329,Z6765,Z2329,Z2329⟩,⟨Z3373,Z7633,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R Z7807 u64 64),(R u65 Z71 65)⟩,⟨Z992,Z4852,Z992,Z992⟩,⟨Z1761,Z5774,Z1761,Z1761⟩,⟨(R u113 Z2556 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,Z3970,Z270,Z270⟩,⟨(R u56 Z1208 56),(R (R Z5061 u15 15) u79 79),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1966,(R (R Z6206 u44 44) u108 108),Z1966,Z1966⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7336 u44 44) u108 108),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4208 u15 15) u79 79),Z455,Z455⟩,⟨Z1388,(R (R (R Z5215 u15 15) u79 79) u86 86),Z1388,Z1388⟩,⟨Z2179,Z6498,Z2179,Z2179⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7503,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4596,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),(R Z5373 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6803,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3437,Z7663,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R Z7845 u64 64),(R u65 Z126 65)⟩,⟨Z1008,Z4920,Z1008,Z1008⟩,⟨Z1824,Z5990,Z1824,Z1824⟩,⟨(R u113 Z2612 113),(R (R Z7154 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4024,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),(R Z5095 u86 86),(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨(R u39 Z1998 39),(R Z6290 u64 64),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7405 u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z499,(R (R Z4234 u15 15) u79 79),Z499,Z499⟩,⟨Z1414,(R (R Z5238 u15 15) u79 79),Z1414,Z1414⟩,⟨Z2229,Z6578,Z2229,Z2229⟩,⟨(R Z3260 u125 125),Z7533,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4736 u86 86),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1568 29),(R Z5457 u86 86),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z6832 u44 44) u108 108),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3500,(R (R Z7705 u44 44) u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,(R Z7747 u64 64),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4772 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1654,Z5593,Z1654,Z1654⟩,⟨(R u113 Z2508 113),(R (R Z6910 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z176,Z3765,Z176,Z176⟩,⟨Z1153,(R Z4960 u86 86),Z1153,Z1153⟩,⟨Z1867,Z6078,Z1867,Z1867⟩,⟨(R u126 Z2768 126),(R (R Z7220 u44 44) u108 108),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z365,(R (R Z4123 u15 15) u79 79),Z365,Z365⟩,⟨Z1327,Z5143,Z1327,Z1327⟩,⟨(R u56 Z2050 56),Z6385,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3032 124),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z546,(R Z4344 u86 86),Z546,Z546⟩,⟨(R u124 Z1455 124),(R (R Z5271 u15 15) u79 79),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2312 45),Z6658,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3333,Z7578,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R (R Z7778 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z959,(R Z4800 u86 86),Z959,Z959⟩,⟨Z1734,Z5671,Z1734,Z1734⟩,⟨(R u49 Z2528 49),(R (R Z7002 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3857,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1196,Z5007,Z1196,Z1196⟩,⟨Z1943,(R (R Z6142 u44 44) u108 108),Z1943,Z1943⟩,⟨(R u56 Z2841 56),(R Z7292 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z392,(R (R (R Z4190 u15 15) u79 79) u84 84),Z392,Z392⟩,⟨Z1358,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1358,Z1358⟩,⟨(R u109 Z2122 109),(R Z6446 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3089 124),(R Z7479 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z573,Z4488,Z573,Z573⟩,⟨(R u93 Z1486 93),(R (R Z5318 u84 84) u86 86),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R Z6780 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3382,Z7637,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3677,(R (R Z7819 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z996,Z4875,Z996,Z996⟩,⟨(R u39 Z1770 39),Z5846,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2577 49),Z7089,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z282,(R (R Z3982 u15 15) u79 79),Z282,Z282⟩,⟨Z1212,(R (R Z5066 u15 15) u79 79),Z1212,Z1212⟩,⟨Z1973,(R Z6234 u80 80),Z1973,Z1973⟩,⟨(R u113 Z2921 113),Z7357,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z466,(R (R Z4212 u15 15) u79 79),Z466,Z466⟩,⟨Z1395,(R (R Z5222 u15 15) u79 79),Z1395,Z1395⟩,⟨(R Z2184 u108 108),Z6518,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u126 (R Z3207 u125 125) 126),Z7509,(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4619,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),(R Z5420 u86 86),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),Z6808,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3455,(R (R Z7669 u44 44) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R (R Z4924 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z6006,Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R Z7173 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z347 u79 79),Z4047,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R (R (R Z1253 u84 84) u86 86) u120 120),Z5102,(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R (R Z1253 u84 84) u86 86) u120 120)⟩,⟨Z2030,(R Z6302 u80 80),Z2030,Z2030⟩,⟨(R u124 Z2988 124),(R Z7412 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z506,(R (R Z4251 u15 15) u79 79),Z506,Z506⟩,⟨Z1419,(R (R Z5246 u15 15) u79 79),Z1419,Z1419⟩,⟨(R Z2236 u108 108),Z6594,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3293 126),(R (R Z7546 u44 44) u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z722,Z4742,Z722,Z722⟩,⟨(R u93 Z1590 93),(R Z5464 u86 86),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2469,Z6844,Z2469,Z2469⟩,⟨Z3506,(R (R Z7712 u44 44) u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R (R Z7751 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z883,(R (R Z4777 u15 15) u79 79),Z883,Z883⟩,⟨(R Z1658 u80 80),Z5602,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2512 113),(R Z6942 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z185,Z3794,Z185,Z185⟩,⟨Z1160,Z4980,Z1160,Z1160⟩,⟨Z1871,Z6094,Z1871,Z1871⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7241 u44 44) u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z370,Z4134,Z370,Z370⟩,⟨Z1332,Z5159,Z1332,Z1332⟩,⟨Z2074,(R Z6398 u64 64),Z2074,Z2074⟩,⟨Z3037,(R Z7462 u80 80),Z3037,Z3037⟩⟩,⟨⟨(R Z559 u79 79),Z4378,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1470 29),(R (R Z5279 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),(R Z6716 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3351,(R Z7587 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z7783,(R u65 Z63 65)⟩,⟨Z980,(R Z4812 u86 86),Z980,Z980⟩,⟨Z1749,Z5718,Z1749,Z1749⟩,⟨(R u49 Z2532 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z249,Z3875,Z249,Z249⟩,⟨Z1200,Z5028,Z1200,Z1200⟩,⟨Z1948,(R Z6166 u64 64),Z1948,Z1948⟩,⟨(R u56 Z2847 56),(R Z7304 u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z402,(R (R (R Z4196 u15 15) u79 79) u86 86),Z402,Z402⟩,⟨Z1369,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1369,Z1369⟩,⟨(R Z2157 u44 44),Z6462,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7491,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z582,Z4527,Z582,Z582⟩,⟨(R u93 Z1491 93),(R Z5331 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3394,(R Z7642 u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3683,(R (R Z7824 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1000,(R Z4906 u86 86),Z1000,Z1000⟩,⟨(R Z1813 u103 103),Z5923,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),Z7114,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z291,(R Z3990 u86 86),Z291,Z291⟩,⟨(R u56 Z1216 56),(R (R Z5073 u84 84) u86 86),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z1982 39),Z6246,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R Z2942 u125 125),(R (R Z7378 u44 44) u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z476,(R (R Z4218 u15 15) u79 79),Z476,Z476⟩,⟨Z1406,(R (R Z5226 u15 15) u79 79),Z1406,Z1406⟩,⟨(R Z2188 u108 108),(R (R Z6542 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3232 u64 64),(R (R Z7515 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z671,Z4671,Z671,Z671⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5433 u86 86),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2409 109),(R Z6817 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3472,Z7673,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z158,Z3737,Z158,Z158⟩,⟨Z1098,(R (R Z4928 u15 15) u79 79),Z1098,Z1098⟩,⟨Z1845,Z6034,Z1845,Z1845⟩,⟨(R Z2652 u60 60),Z7177,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4055 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1281 93),Z5116,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2034 39),(R Z6318 u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2999,(R (R Z7422 u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z510,(R Z4258 u84 84),Z510,Z510⟩,⟨Z1427,(R (R Z5251 u15 15) u79 79),Z1427,Z1427⟩,⟨(R Z2240 u108 108),Z6610,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3300,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3300,Z3300⟩⟩,⟨⟨Z791,(R Z4752 u84 84),Z791,Z791⟩,⟨Z1620,(R Z5494 u86 86),Z1620,Z1620⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6855 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3530,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3538,Z7735,(R u1 Z12 1)⟩,⟨Z796,Z4759,Z796,Z796⟩,⟨(R Z1630 u64 64),Z5531,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2493 49),(R (R Z6866 u44 44) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z163,Z3758,Z163,Z163⟩,⟨Z1116,(R Z4941 u84 84),Z1116,Z1116⟩,⟨Z1854,Z6054,Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z7202,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z358,Z4078,Z358,Z358⟩,⟨Z1304,Z5129,Z1304,Z1304⟩,⟨(R u39 Z2039 39),Z6354,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z3021 u60 60),(R Z7429 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z521,(R Z4314 u86 86),Z521,Z521⟩,⟨Z1442,(R (R Z5259 u15 15) u79 79),Z1442,Z1442⟩,⟨(R u45 Z2300 45),(R (R Z6634 u44 44) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3317,Z7567,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R Z7758 u64 64),(R u65 Z34 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z4785 u84 84),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5620,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z6975 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3827,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1175,Z4991,Z1175,Z1175⟩,⟨(R u109 Z1906 109),Z6114,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2828,(R (R Z7258 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z380,Z4146,Z380,Z380⟩,⟨Z1349,Z5182,Z1349,Z1349⟩,⟨(R Z2082 u120 120),Z6414,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3051,(R (R (R Z7469 u44 44) u80 80) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R Z564 u79 79),Z4426,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1475 29),(R (R Z5297 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),Z6742,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3368,(R (R Z7616 u44 44) u108 108),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R (R Z7798 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z988,Z4837,Z988,Z988⟩,⟨Z1758,Z5738,Z1758,Z1758⟩,⟨(R u113 Z2553 113),(R Z7070 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z3884,Z263,Z263⟩,⟨(R u56 Z1205 56),(R (R (R Z5058 u15 15) u79 79) u86 86),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1961,Z6194,Z1961,Z1961⟩,⟨(R u56 Z2859 56),Z7320,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4204 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R (R (R Z5211 u15 15) u79 79) u86 86),Z1383,Z1383⟩,⟨(R Z2162 u44 44),Z6486,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7500 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z599,Z4553,Z599,Z599⟩,⟨Z1500,(R Z5363 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z6795,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3428,(R Z7659 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u65 Z117 65)⟩,⟨Z1005,Z4912,Z1005,Z1005⟩,⟨Z1819,Z5978,Z1819,Z1819⟩,⟨(R u113 Z2603 113),(R (R Z7145 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4006,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u56 Z1221 56),(R Z5088 u86 86),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u39 Z1994 39),Z6270,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u126 Z2978 126),(R Z7399 u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z491,(R (R Z4230 u15 15) u79 79),Z491,Z491⟩,⟨Z1411,(R (R Z5235 u15 15) u79 79),Z1411,Z1411⟩,⟨(R Z2210 u44 44),(R Z6566 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3242,(R (R Z7524 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z695,Z4733,Z695,Z695⟩,⟨(R u29 Z1557 29),(R Z5449 u86 86),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2450,Z6826,Z2450,Z2450⟩,⟨Z3495,(R (R Z7690 u44 44) u108 108),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R (R Z7741 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R Z802 u15 15),(R (R (R Z4769 u15 15) u79 79) u86 86),(R Z802 u15 15),(R Z802 u15 15)⟩,⟨Z1643,Z5576,Z1643,Z1643⟩,⟨(R u49 Z2505 49),Z6870,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z167,Z3762,Z167,Z167⟩,⟨Z1121,(R Z4955 u86 86),Z1121,Z1121⟩,⟨Z1863,Z6066,Z1863,Z1863⟩,⟨Z2734,Z7211,Z2734,Z2734⟩⟩,⟨⟨Z362,Z4099,Z362,Z362⟩,⟨Z1316,Z5139,Z1316,Z1316⟩,⟨(R u56 Z2044 56),(R (R Z6374 u44 44) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3029 124),(R Z7440 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z536,(R Z4327 u86 86),Z536,Z536⟩,⟨(R u124 Z1449 124),(R (R Z5267 u15 15) u79 79),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2305 45),(R (R (R Z6649 u44 44) u64 64) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3321,Z7575,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,Z7772,(R u1 Z39 1)⟩,⟨Z936,(R Z4790 u84 84),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5657,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z218,Z3852,Z218,Z218⟩,⟨Z1181,Z5003,Z1181,Z1181⟩,⟨Z1936,Z6130,Z1936,Z1936⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7276 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z386,Z4170,Z386,Z386⟩,⟨Z1355,(R (R (R Z5195 u15 15) u79 79) u84 84),Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z6430,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3083 124),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z568,Z4444,Z568,Z568⟩,⟨(R u29 Z1483 29),(R (R Z5313 u84 84) u86 86),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z6768,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3375,Z7634,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3672,(R Z7811 u64 64),Z87⟩,⟨Z993,Z4854,Z993,Z993⟩,⟨Z1762,Z5782,Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z7082,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z273,Z3975,Z273,Z273⟩,⟨Z1209,(R (R Z5062 u15 15) u79 79),Z1209,Z1209⟩,⟨Z1969,Z6210,Z1969,Z1969⟩,⟨(R (R u56 Z2865 56) u64 64),Z7341,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4209 u15 15) u79 79),Z459,Z459⟩,⟨Z1390,(R (R (R Z5216 u15 15) u79 79) u86 86),Z1390,Z1390⟩,⟨Z2180,Z6502,Z2180,Z2180⟩,⟨(R u126 Z3195 126),(R (R Z7505 u44 44) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4599,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),(R Z5398 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,(R Z6805 u64 64),Z2382,Z2382⟩,⟨Z3451,(R Z7666 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1009,(R (R (R Z4921 u15 15) u79 79) u84 84),Z1009,Z1009⟩,⟨Z1825,Z5994,Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R (R Z7156 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z321 u15 15),Z4027,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R (R (R Z1250 u84 84) u86 86) u120 120),(R Z5096 u86 86),(R (R (R Z1250 u84 84) u86 86) u120 120),(R (R (R Z1250 u84 84) u86 86) u120 120)⟩,⟨(R u39 Z2000 39),(R Z6291 u64 64),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7407 u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z500,(R (R Z4235 u15 15) u79 79),Z500,Z500⟩,⟨Z1415,(R (R Z5240 u15 15) u79 79),Z1415,Z1415⟩,⟨Z2230,Z6582,Z2230,Z2230⟩,⟨(R Z3261 u125 125),Z7535,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z719 u80 80),Z4738,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5458 u86 86),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2459 u64 64),Z6833,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3501,Z7706,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R (R Z7748 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4773 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),Z5598,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2509 113),(R Z6932 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z178,Z3767,Z178,Z178⟩,⟨Z1154,(R Z4965 u86 86),Z1154,Z1154⟩,⟨(R Z1868 u108 108),Z6082,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2777 126),Z7221,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z366,(R (R Z4124 u15 15) u79 79),Z366,Z366⟩,⟨Z1328,Z5147,Z1328,Z1328⟩,⟨Z2067,Z6386,Z2067,Z2067⟩,⟨(R u124 Z3033 124),(R Z7453 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z547,(R Z4350 u86 86),Z547,Z547⟩,⟨(R u124 Z1458 124),(R (R Z5272 u15 15) u79 79),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2313 109),Z6666,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,Z7579,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R (R Z7779 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z960,(R Z4802 u86 86),Z960,Z960⟩,⟨Z1735,Z5673,Z1735,Z1735⟩,⟨(R u49 Z2529 49),(R (R Z7009 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1197,Z5011,Z1197,Z1197⟩,⟨Z1945,Z6146,Z1945,Z1945⟩,⟨(R u56 Z2843 56),(R Z7296 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z395,(R (R (R Z4191 u15 15) u79 79) u84 84),Z395,Z395⟩,⟨Z1359,(R (R (R Z5199 u15 15) u79 79) u84 84),Z1359,Z1359⟩,⟨Z2133,Z6450,Z2133,Z2133⟩,⟨(R u124 Z3091 124),(R (R Z7485 u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z576,Z4510,Z576,Z576⟩,⟨(R u93 Z1487 93),(R (R Z5322 u84 84) u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),(R Z6781 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3385,Z7638,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3679,(R (R Z7821 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z997,Z4888,Z997,Z997⟩,⟨Z1789,Z5856,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z7091,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z284,(R (R Z3983 u15 15) u79 79),Z284,Z284⟩,⟨Z1213,(R (R Z5067 u15 15) u79 79),Z1213,Z1213⟩,⟨Z1974,(R Z6235 u80 80),Z1974,Z1974⟩,⟨(R u113 Z2928 113),(R (R Z7363 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z471,(R (R Z4214 u15 15) u79 79),Z471,Z471⟩,⟨Z1396,(R (R Z5223 u15 15) u79 79),Z1396,Z1396⟩,⟨(R Z2185 u108 108),Z6534,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R Z3208 u125 125) 126),Z7510,(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4620,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5426 u86 86),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6811 u44 44) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3456,(R (R Z7670 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3722,Z141,Z141⟩,⟨(R u93 Z1082 93),(R (R Z4925 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z6010,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z7174,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4050,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1254,Z5108,Z1254,Z1254⟩,⟨(R u39 Z2031 39),(R Z6306 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u126 Z2989 126),(R Z7415 u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z507,(R (R Z4252 u15 15) u79 79),Z507,Z507⟩,⟨Z1421,(R (R Z5247 u15 15) u79 79),Z1421,Z1421⟩,⟨(R Z2237 u108 108),(R Z6598 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3294 126),(R (R Z7547 u44 44) u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z788,Z4744,Z788,Z788⟩,⟨(R u93 Z1592 93),(R Z5475 u86 86),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2475,(R Z6847 u64 64),Z2475,Z2475⟩,⟨Z3512,(R (R Z7713 u44 44) u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R (R Z7752 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z894,(R (R Z4778 u15 15) u79 79),Z894,Z894⟩,⟨Z1659,Z5603,Z1659,Z1659⟩,⟨(R u113 Z2513 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3797,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1165,Z4982,Z1165,Z1165⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6098 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7244,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z372,Z4136,Z372,Z372⟩,⟨Z1333,Z5160,Z1333,Z1333⟩,⟨(R (R Z2077 u103 103) u120 120),Z6402,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3038,(R Z7463 u80 80),Z3038,Z3038⟩⟩,⟨⟨(R Z560 u79 79),Z4382,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1471 29),(R (R Z5280 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),(R (R Z6724 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,Z7592,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z7784,(R u65 Z64 65)⟩,⟨(R Z983 u84 84),Z4815,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1750,Z5719,Z1750,Z1750⟩,⟨(R u113 Z2549 113),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z255,Z3880,Z255,Z255⟩,⟨Z1201,Z5042,Z1201,Z1201⟩,⟨Z1950,Z6178,Z1950,Z1950⟩,⟨(R u56 Z2850 56),Z7308,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4198 u15 15) u79 79),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1370,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1370,Z1370⟩,⟨(R Z2158 u44 44),(R (R Z6466 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3100 124),Z7492,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z588 u44 44),Z4531,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1493 93),(R Z5335 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6787 u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3395,(R (R Z7645 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R (R Z7825 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z1001,Z4907,Z1001,Z1001⟩,⟨(R Z1814 u103 103),Z5939,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),(R Z7117 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z294 u86 86),(R Z3991 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u56 Z1217 56),(R Z5076 u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u39 Z1983 39),Z6250,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2946,(R (R Z7379 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z478,(R (R Z4219 u15 15) u79 79),Z478,Z478⟩,⟨Z1407,(R (R Z5228 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2189,Z6546,Z2189,Z2189⟩,⟨(R Z3233 u64 64),Z7516,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z682,Z4672,Z682,Z682⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5434 u86 86),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2411 109),Z6818,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3488,Z7675,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3738,Z159,Z159⟩,⟨Z1107,(R (R Z4930 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1847,Z6038,Z1847,Z1847⟩,⟨(R u124 Z2662 124),(R (R Z7181 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z353,(R (R Z4056 u15 15) u79 79),Z353,Z353⟩,⟨(R u93 Z1286 93),Z5120,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2035 39),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3011,(R Z7423 u80 80),Z3011,Z3011⟩⟩,⟨⟨Z511,(R Z4266 u84 84),Z511,Z511⟩,⟨Z1430,(R (R Z5252 u15 15) u79 79),Z1430,Z1430⟩,⟨Z2241,Z6614,Z2241,Z2241⟩,⟨(R u126 (R u124 Z3302 124) 126),Z7552,(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨Z792,(R Z4753 u86 86),Z792,Z792⟩,⟨Z1623,(R Z5498 u86 86),Z1623,Z1623⟩,⟨(R Z2485 u80 80),(R (R Z6856 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3531,Z7718,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32129 ok32129)
