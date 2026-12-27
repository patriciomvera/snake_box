import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s17618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659421818926) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 130851414065166) (lf 31338833174537) (lf 31338833174537)) (lf 7449665551) (lf 2056315)) (node (node (lf 109960357789828) (lf 1130494775062216712) (lf 109960357789828) (lf 109960357789828)) (lf 12148170899) (lf 1827027) (lf 3260709)) (node (node (lf 99516071190661) (lf 1130538756333289492) (lf 99516071190661) (lf 99516071190661)) (lf 35737953443865) (lf 16443613413) (lf 3162479)) (node (node (lf 237595) (lf 1130522266074546232) (lf 237595) (lf 237595)) (lf 17114325167) (lf 1958125) (lf 123155905839134))) (node (node (node (lf 7158066364012550996100) (lf 900825490804703286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 118757322850326) (lf 11745452171) (lf 11745452171)) (lf 134704470204565) (lf 2105473)) (node (node (lf 112711552835723) (lf 1130481581190922252) (lf 112711552835723) (lf 112711552835723)) (lf 103916265447573) (lf 14832803997) (lf 3506479)) (node (node (lf 87421443301523) (lf 11007123492) (lf 87421443301523) (lf 87421443301523)) (lf 516139) (lf 15638257863) (lf 3506559)) (node (node (lf 1302559) (lf 1130522267014070342) (lf 1302559) (lf 1302559)) (lf 1728707) (lf 13724904574675183108148) (lf 15033679902))) (node (node (node (lf 11074117765) (lf 1671368) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 135253218738246) (lf 11611185293) (lf 11611185293)) (lf 9076798002144061571270) (lf 3285391)) (node (node (lf 96217938911371) (lf 10403037198) (lf 96217938911371) (lf 96217938911371)) (lf 30239992635415) (lf 140752589668572) (lf 3408193)) (node (node (lf 7896026205551489900690) (lf 16846323828) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 2056363) (lf 15638257865) (lf 1835075)) (node (node (lf 417827) (lf 1108013062084804712) (lf 417827) (lf 417827)) (lf 1035937878814244998) (lf 17114783975) (lf 139651399532584))) (node (node (node (lf 9597689991) (lf 137997836312584) (lf 9597689991) (lf 9597689991)) (lf 11745419407) (lf 15101272277) (lf 3162391)) (node (node (lf 14161207443) (lf 1098963530759962638) (lf 14161207443) (lf 14161207443)) (lf 7010591510958326464662) (lf 8929278100447367282850) (lf 3424599)) (node (node (lf 10330573028832560988180) (lf 1130538757407031332) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 4362592287) (lf 15906676909) (lf 1008923974476415000)) (node (node (lf 1368103) (lf 127552476479496) (lf 1368103) (lf 1368103)) (lf 1044953874296242312) (lf 16577798329) (lf 123158993928236)))) (node (node (node (node (lf 1138821) (lf 100067638165556) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 6789140487533087719438) (lf 57728185999397) (lf 57728185999397)) (lf 14295916691) (lf 2056427)) (node (node (lf 1006739467) (lf 1130511267736879112) (lf 1006739467) (lf 1006739467)) (lf 8929043885775664726162) (lf 1728715) (lf 3211559)) (node (node (lf 117108525670533) (lf 1130504671606538262) (lf 117108525670533) (lf 117108525670533)) (lf 106115288719513) (lf 16443547813) (lf 3277173)) (node (node (lf 1269907) (lf 1071957876786708536) (lf 1269907) (lf 1269907)) (lf 11806492703664705601592) (lf 2105581) (lf 1008905283181117470))) (node (node (node (lf 4630585349) (lf 1144024268729729078) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 101166076067876) (lf 59926403964965) (lf 59926403964965)) (lf 9002984002601856041108) (lf 17249067201)) (node (node (lf 112711552966797) (lf 1130494775330652172) (lf 112711552966797) (lf 112711552966797)) (lf 134702859460757) (lf 6376054815) (lf 3408183)) (node (node (lf 100615985504407) (lf 12349300792) (lf 100615985504407) (lf 100615985504407)) (lf 1548467) (lf 16040911015) (lf 123158389833758)) (node (node (lf 10551960982613777399822) (lf 1071965573368102982) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 11953940565910645915652) (lf 16443547861) (lf 123156845396008))) (node (node (node (lf 13221798021) (lf 17047289982) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 135255903092846) (lf 130303739076749) (lf 130303739076749)) (lf 9076798002144061472918) (lf 3449251)) (node (node (lf 95667109314694) (lf 747682759824424974) (lf 95667109314694) (lf 95667109314694)) (lf 93696104730989123407855654) (lf 876645) (lf 3178821)) (node (node (lf 1253401) (lf 16846340214) (lf 1253401) (lf 1253401)) (lf 4362575917) (lf 7449960491) (lf 1008893188150378520)) (node (node (lf 1466531) (lf 1130537662861443182) (lf 1466531) (lf 1466531)) (lf 128106595147973) (lf 16577781943) (lf 139651667968040))) (node (node (node (lf 10134610055) (lf 1130480481410842632) (lf 10134610055) (lf 10134610055)) (lf 131403384971407) (lf 14564368537) (lf 3391773)) (node (node (lf 46731190542357) (lf 16845537300) (lf 46731190542357) (lf 46731190542357)) (lf 9076653869361651826838) (lf 7047258181) (lf 3342681)) (node (node (lf 101715094462601) (lf 1130511269750145062) (lf 101715094462601) (lf 101715094462601)) (lf 8523341879) (lf 69826438324271) (lf 123155771621404)) (node (node (lf 88859811084653856798556166) (lf 90169349013516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 112713566560397) (lf 16443580633) (lf 1144037462198173740)))) (node (node (node (node (lf 1138823) (lf 123158725558324) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378440712) (lf 8560117990604973473806) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1744981) (lf 115457138711704186634616894)) (node (node (lf 13624270987) (lf 1130531058946473992) (lf 13624270987) (lf 13624270987)) (lf 64325255864357) (lf 1663131) (lf 3375405)) (node (node (lf 7822230220957885309060) (lf 972862741730230294) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12953526453) (lf 7047274567) (lf 3449251)) (node (node (lf 10478164998020038606868) (lf 1130512371275055172) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1441222253865304120) (lf 7852679219) (lf 1008911880250982430))) (node (node (node (lf 2483200005) (lf 1144037462869262390) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856059428) (lf 127554489745446) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 48934106488855) (lf 2105569)) (node (node (lf 918828892453707914) (lf 972862741059141644) (lf 918828892453707914) (lf 918828892453707914)) (lf 9002857885867424759956) (lf 15101321431) (lf 3211577)) (node (node (lf 118209782161559) (lf 13288824902) (lf 118209782161559) (lf 118209782161559)) (lf 1564851) (lf 1908841) (lf 1638563)) (node (node (lf 855771350710796430) (lf 1130538759688732742) (lf 855771350710796430) (lf 855771350710796430)) (lf 8412670172896167502018) (lf 1103514964915290292) (lf 123157382332456))) (node (node (node (lf 2617319431) (lf 14362968150) (lf 2617319431) (lf 2617319431)) (lf 61027123585063) (lf 189121973354520) (lf 3293449)) (node (node (lf 1006739465) (lf 882790748645785614) (lf 1006739465) (lf 1006739465)) (lf 101717107957927) (lf 1892581) (lf 3293509)) (node (node (lf 31337759301641) (lf 1130504672546062372) (lf 31337759301641) (lf 31337759301641)) (lf 4094009373) (lf 9224444023324234301610) (lf 900818891721572376)) (node (node (lf 88255274414891845003001860) (lf 81372987424776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 128106595147913) (lf 140204310192311) (lf 139653010145320))) (node (node (node (lf 13355901063) (lf 1130484879457419272) (lf 13355901063) (lf 13355901063)) (lf 1581231) (lf 778333) (lf 3359007)) (node (node (lf 83418980840614172431630340) (lf 1130511268542185492) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 31339772813353) (lf 7315693605) (lf 3195235)) (node (node (lf 119309428007049) (lf 1130531060959739942) (lf 119309428007049) (lf 119309428007049)) (lf 12953575607) (lf 17114718443) (lf 13423050780)) (node (node (lf 819750800901554310) (lf 135249326424076) (lf 819750800901554310) (lf 819750800901554310)) (lf 990904631520952460) (lf 17248755897) (lf 7896026214343152943150)))) (node (node (node (node (lf 1204363) (lf 13691682868) (lf 1204363) (lf 1204363)) (node (lf 7181033515) (lf 118757188632596) (lf 7181033515) (lf 7181033515)) (lf 64327135043605) (lf 9445881521099734106302)) (node (node (lf 3020005381) (lf 1098963530357309448) (lf 3020005381) (lf 3020005381)) (lf 101716973740197) (lf 15101305045) (lf 3506477)) (node (node (lf 47832447000599) (lf 1071941933532561430) (lf 47832447000599) (lf 47832447000599)) (lf 516157) (lf 7986798631) (lf 3359103)) (node (node (lf 990878240020267148) (lf 1130534361507938372) (lf 990878240020267148) (lf 990878240020267148)) (lf 581699) (lf 16577880243) (lf 7896161313535881281566))) (node (node (node (lf 10000343173) (lf 15033958464) (lf 10000343173) (lf 10000343173)) (node (lf 11611234469) (lf 130854232637496) (lf 11611234469) (lf 11611234469)) (lf 135804250415303) (lf 3162371)) (node (node (lf 3154370575) (lf 1098963530625744908) (lf 3154370575) (lf 3154370575)) (lf 31339772796967) (lf 14967038111) (lf 3473723)) (node (node (lf 118208171532423) (lf 16846225512) (lf 118208171532423) (lf 118208171532423)) (lf 1466539) (lf 1621353597059760168) (lf 963886874261880867)) (node (node (lf 8191210140077751713934) (lf 1130533264412213352) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1630279) (lf 13798700558169410289718) (lf 13691846696))) (node (node (node (lf 4764852231) (lf 15034122324) (lf 4764852231) (lf 4764852231)) (lf 11142328850567594852366) (lf 15101272279) (lf 3457297)) (node (node (lf 149534520999944) (lf 972862741193359374) (lf 149534520999944) (lf 149534520999944)) (lf 101717107859607) (lf 1990887) (lf 3260743)) (node (node (lf 48929945329673) (lf 1130522264732368932) (lf 48929945329673) (lf 48929945329673)) (lf 12685058205) (lf 200118431989804) (lf 13423018008)) (node (node (lf 1026919682631049378) (lf 90169080578056) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 128107668906121) (lf 16577896633) (lf 1008906383632285740))) (node (node (node (lf 9740061028098481635332) (lf 16845438984) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 3691421747) (lf 1810643) (lf 3490079)) (node (node (lf 117108525670547) (lf 1130534358286712852) (lf 117108525670547) (lf 117108525670547)) (lf 31339772715033) (lf 15906709733) (lf 3309929)) (node (node (lf 7969822186296669536392) (lf 1130537658029604902) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819292335) (lf 17114718383) (lf 15033663516)) (node (node (lf 8486322024707295297670) (lf 91268994875406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1062970472097415308) (lf 1153056760913395896) (lf 112163609231406))))) (node (node (node (node (node (lf 548871) (lf 15033810990) (lf 548871) (lf 548871)) (node (lf 57728185999399) (lf 135249460641806) (lf 57728185999399) (lf 57728185999399)) (lf 5839167571) (lf 1040507)) (node (node (lf 900803497552822404) (lf 828747552714588168) (lf 900803497552822404) (lf 900803497552822404)) (lf 16308936883) (lf 1827019) (lf 3309861)) (node (node (lf 117108257235077) (lf 10403102742) (lf 117108257235077) (lf 117108257235077)) (lf 11511025036863824265240) (lf 15906676933) (lf 3285391)) (node (node (lf 253979) (lf 1044936279022436408) (lf 253979) (lf 253979)) (lf 17114325151) (lf 1958121) (lf 1008900885134540830))) (node (node (node (lf 1089541) (lf 1008911881861595190) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 135249997512726) (lf 15772016811) (lf 15772016811)) (lf 9003002018649834406084) (lf 25770860670)) (node (node (lf 95118293049477) (lf 698139315498287116) (lf 95118293049477) (lf 95118293049477)) (lf 101716973625493) (lf 14832738461) (lf 3391797)) (node (node (lf 100615582834835) (lf 16845668388) (lf 100615582834835) (lf 100615582834835)) (lf 417835) (lf 15638257831) (lf 3211649)) (node (node (lf 34636696838159) (lf 1044943975603830854) (lf 34636696838159) (lf 34636696838159)) (lf 1459221260487139394) (lf 1675403389523623988) (lf 1144037461258649630))) (node (node (node (lf 13221601413) (lf 14228717652) (lf 13221601413) (lf 13221601413)) (node (lf 15906218149) (lf 135254426697816) (lf 15906218149) (lf 15906218149)) (lf 8191327264458147414166) (lf 3318163)) (node (node (lf 96217938911367) (lf 16845488142) (lf 96217938911367) (lf 96217938911367)) (lf 65425170161703) (lf 140752589668568) (lf 3440961)) (node (node (lf 7896026202252887867526) (lf 16509747227) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 2056347) (lf 1908965) (lf 1835203)) (node (node (lf 1351843) (lf 1130538761970434152) (lf 1351843) (lf 1351843)) (lf 8486466154191170060422) (lf 17114783959) (lf 117661435084840))) (node (node (node (lf 10134560903) (lf 138004682096667) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 123709622493337) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 1107970730014720014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076653869361651925158) (lf 1876069) (lf 3490135)) (node (node (lf 10330573028832560971784) (lf 828753601303609382) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 8523358271) (lf 15906480301) (lf 117657945423896)) (node (node (lf 30239724216359) (lf 135249057988616) (lf 30239724216359) (lf 30239724216359)) (lf 15772262603) (lf 16577667257) (lf 1008922876306948140)))) (node (node (node (node (lf 1204357) (lf 1008911881727377460) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 9076536752677232869390) (lf 57727112224777) (lf 57727112224777)) (lf 16309215443) (lf 2089087)) (node (node (lf 9597722763) (lf 1130512367248523272) (lf 9597722763) (lf 9597722763)) (lf 1482805) (lf 2056403) (lf 3309863)) (node (node (lf 117110136348821) (lf 882790749182656534) (lf 117110136348821) (lf 117110136348821)) (lf 12953526455) (lf 15369543845) (lf 3309941)) (node (node (lf 1269899) (lf 1130534360702631992) (lf 1269899) (lf 1269899)) (lf 11806492703664705601592) (lf 2105577) (lf 98966650126366))) (node (node (node (lf 1409392645) (lf 123158994010166) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723173) (lf 127554355527716) (lf 59927477723173) (lf 59927477723173)) (lf 9003002018649834291348) (lf 17249067233)) (node (node (lf 774704907278172292) (lf 1130504670935449612) (lf 774704907278172292) (lf 774704907278172292)) (lf 134702322458773) (lf 1040479) (lf 3424567)) (node (node (lf 118208171548823) (lf 16845832248) (lf 118208171548823) (lf 118208171548823)) (lf 1548459) (lf 16577781959) (lf 13423108136)) (node (node (lf 86441664369572064459407374) (lf 1130534361642156102) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 117111747322053) (lf 16443547829) (lf 109962840096808))) (node (node (node (lf 1105927) (lf 123159531061332) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 135256305746036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1777753) (lf 3514795)) (node (node (lf 95668115988618) (lf 1130494775464869902) (lf 95668115988618) (lf 95668115988618)) (lf 93696104730989123407855638) (lf 942181) (lf 3195205)) (node (node (lf 13745439023113) (lf 17181925504) (lf 13745439023113) (lf 13745439023113)) (lf 4362575901) (lf 16040960235) (lf 123155503185944)) (node (node (lf 1351717) (lf 76974940848136) (lf 1351717) (lf 1351717)) (lf 110514274869385) (lf 16577650871) (lf 123159530078248))) (node (node (node (lf 11208351879) (lf 698136016694919176) (lf 11208351879) (lf 11208351879)) (lf 131403384938639) (lf 15101272265) (lf 3440925)) (node (node (lf 29138736029701) (lf 1130493676355878932) (lf 29138736029701) (lf 29138736029701)) (lf 9076653868811560468630) (lf 7047258149) (lf 3318163)) (node (node (lf 119307280507017) (lf 891803996086911014) (lf 119307280507017) (lf 119307280507017)) (lf 4228243487) (lf 69826438291503) (lf 1008900885000323100)) (node (node (lf 88859811120682653817520134) (lf 91268860657676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 121509793800333) (lf 16443580601) (lf 900818893197967406)))) (node (node (node (node (lf 1204359) (lf 13423247412) (lf 1204359) (lf 1204359)) (node (lf 10920940896786378424328) (lf 9445561706144642564110) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 64327403610181) (lf 115457138711704186097745982)) (node (node (lf 7453250302387237781643) (lf 1130533257969762312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 64325255864341) (lf 9224371956932425629850) (lf 3391789)) (node (node (lf 1237015) (lf 1044920335768289302) (lf 1237015) (lf 1237015)) (lf 12416622745) (lf 7047274535) (lf 3187075)) (node (node (lf 10478164998020038606860) (lf 1130522266879852612) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 17248559289) (lf 7986896947) (lf 112163609100318))) (node (node (node (lf 4630683653) (lf 13423345728) (lf 4630683653) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 135251071254566) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 65426915254295) (lf 2105537)) (node (node (lf 918828892453707908) (lf 1130531059214909452) (lf 918828892453707908) (lf 918828892453707908)) (lf 9002839869819446395028) (lf 17114603743) (lf 3359035)) (node (node (lf 100615985488019) (lf 16845946950) (lf 100615985488019) (lf 100615985488019)) (lf 1564843) (lf 197919140266084) (lf 1638467)) (node (node (lf 999886538786652302) (lf 1130531064315183192) (lf 999886538786652302) (lf 999886538786652302)) (lf 8412634141899923931268) (lf 2023543) (lf 109963377033256))) (node (node (node (lf 4764803079) (lf 1835212) (lf 4764803079) (lf 4764803079)) (lf 61026049777679) (lf 123709622509781) (lf 3326217)) (node (node (lf 122893) (lf 1130511268139532302) (lf 122893) (lf 122893)) (lf 135802102669491) (lf 1925349) (lf 3342661)) (node (node (lf 48929945346057) (lf 882795697320525860) (lf 48929945346057) (lf 48929945346057)) (lf 12953559221) (lf 1941613) (lf 1008905282778464280)) (node (node (lf 88255274414894044026257412) (lf 82472499068936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 128107668906181) (lf 9372058511608756486326) (lf 1008901985585709100))) (node (node (node (lf 13356032135) (lf 698140414741495816) (lf 13356032135) (lf 13356032135)) (lf 1581229) (lf 1007709) (lf 3408159)) (node (node (lf 86321931657363) (lf 1130512368053829652) (lf 86321931657363) (lf 86321931657363)) (lf 31339772813337) (lf 7852564549) (lf 3178857)) (node (node (lf 828746454143238280) (lf 1130533259983028262) (lf 828746454143238280) (lf 828746454143238280)) (lf 12953575599) (lf 16040943791) (lf 123158993797148)) (node (node (lf 1035927981531652258) (lf 81373390077966) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1062962225558880396) (lf 15638143161) (lf 1008906383766503470)))) (node (node (node (node (lf 1335435) (lf 1008922876843819060) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 135249863294996) (lf 11745468587) (lf 11745468587)) (lf 134704738771141) (lf 9445881521099733975230)) (node (node (lf 3020136461) (lf 1130537656016338952) (lf 3020136461) (lf 3020136461)) (lf 101716973740181) (lf 15101305037) (lf 3359023)) (node (node (lf 30238650327059) (lf 1098963531296833558) (lf 30238650327059) (lf 30238650327059)) (lf 499763) (lf 6912794663) (lf 3383707)) (node (node (lf 990895282651873428) (lf 1107993270875504708) (lf 990895282651873428) (lf 990895282651873428)) (lf 1614019) (lf 9224480056519836713138) (lf 1008922875367424030))) (node (node (node (lf 11074084997) (lf 1144037463540351040) (lf 11074084997) (lf 11074084997)) (node (lf 11611234445) (lf 135252279214136) (lf 11611234445) (lf 11611234445)) (lf 119311441649815) (lf 3187075)) (node (node (lf 253967) (lf 1107970729880502284) (lf 253967) (lf 253967)) (lf 31339772698647) (lf 17114587295) (lf 3506491)) (node (node (lf 118209782210711) (lf 15838961772) (lf 118209782210711) (lf 118209782210711)) (lf 1466523) (lf 197919140266024) (lf 1144031961552699427)) (node (node (lf 303139) (lf 1071984265065775208) (lf 303139) (lf 303139)) (lf 12027736550504384708614) (lf 17114783987) (lf 117661166649384))) (node (node (node (lf 2617434119) (lf 15034138710) (lf 2617434119) (lf 2617434119)) (lf 11142328850567594819598) (lf 14564384969) (lf 3490065)) (node (node (lf 1543675923) (lf 1044920335231418382) (lf 1543675923) (lf 1543675923)) (lf 135802102669479) (lf 1892547) (lf 3293511)) (node (node (lf 48932092846101) (lf 1044925283906158628) (lf 48932092846101) (lf 48932092846101)) (lf 12684992669) (lf 200118431940652) (lf 1144024266716463128)) (node (node (lf 1026915284114751620) (lf 91268592222216) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1044953874296258756) (lf 17249001689) (lf 105564659515436))) (node (node (node (lf 110511187370117) (lf 738675560167014408) (lf 110511187370117) (lf 110511187370117)) (lf 3557187603) (lf 1810635) (lf 3178789)) (node (node (lf 86321931657349) (lf 1098963531162615828) (lf 86321931657349) (lf 86321931657349)) (lf 35737953542185) (lf 16443580645) (lf 3342697)) (node (node (lf 972878684850667656) (lf 1130538757541249062) (lf 972878684850667656) (lf 972878684850667656)) (lf 12819292319) (lf 140203773485231) (lf 1144037461124431900)) (node (node (lf 31338833174565) (lf 101164599672846) (lf 31338833174565) (lf 31338833174565)) (lf 909383) (lf 1108019664322756792) (lf 123158725509166))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144037462332391470) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 140747018862606) (lf 57727112241161) (lf 57727112241161)) (lf 14430150867) (lf 2089211)) (node (node (lf 109961364447366) (lf 1130504670667014152) (lf 109961364447366) (lf 109961364447366)) (lf 12282388627) (lf 2056415) (lf 3326245)) (node (node (lf 117110136316053) (lf 16845553686) (lf 117110136316053) (lf 117110136316053)) (lf 101717107974297) (lf 15906676901) (lf 3482023)) (node (node (lf 1286299) (lf 1130531062167699512) (lf 1286299) (lf 1286299)) (lf 1581121) (lf 2105583) (lf 900815593589293086))) (node (node (node (lf 1409359877) (lf 123158725574710) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 6789149499130388987926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8117540287063797563540) (lf 2105599)) (node (node (lf 112710479093893) (lf 1130484879725854732) (lf 112710479093893) (lf 112710479093893)) (lf 134702591025317) (lf 1826911) (lf 3424565)) (node (node (lf 118207768879251) (lf 11141341222) (lf 118207768879251) (lf 118207768879251)) (lf 94905178124558540946620442) (lf 16577847527) (lf 963856087935901724)) (node (node (lf 10551816850382935736334) (lf 1130531063107223622) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1459212463387459588) (lf 16443662549) (lf 109962705862696))) (node (node (node (lf 11074183301) (lf 14362935382) (lf 11074183301) (lf 11074183301)) (node (lf 12684992653) (lf 135255500439656) (lf 12684992653) (lf 12684992653)) (lf 9076798002144061571222) (lf 3326211)) (node (node (lf 783713206178758790) (lf 738675560569667598) (lf 783713206178758790) (lf 783713206178758790)) (lf 65424633159703) (lf 140752589652184) (lf 3473729)) (node (node (lf 7896026205551489900678) (lf 16510050422) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9224227824150015983770) (lf 1908937) (lf 1008892088638734360)) (node (node (lf 1368227) (lf 1130534364192292972) (lf 1368227) (lf 1368227)) (lf 1035945575395639430) (lf 17114783927) (lf 15034056744))) (node (node (node (lf 11208302727) (lf 138005219033115) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 14564368585) (lf 3424537)) (node (node (lf 1220629) (lf 698140415546802196) (lf 1220629) (lf 1220629)) (lf 9076653869361651925142) (lf 7315726437) (lf 3211609)) (node (node (lf 84122774184073) (lf 828753599156125734) (lf 84122774184073) (lf 84122774184073)) (lf 4228309039) (lf 1067481769849749676) (lf 15033630744)) (node (node (lf 30239724199943) (lf 9445561702846107680776) (lf 30239724199943) (lf 30239724199943)) (lf 13758980235) (lf 17248985305) (lf 117659287601196)))) (node (node (node (node (lf 1335429) (lf 105565196386356) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 6789149494732342476814) (lf 57728185999369) (lf 57728185999369)) (lf 14430134419) (lf 70927023792239)) (node (node (lf 11476770955) (lf 972862740790706184) (lf 11476770955) (lf 11476770955)) (lf 29140480991253) (lf 1728667) (lf 3326247)) (node (node (lf 7822230220957885309074) (lf 1130511268676403222) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12416639129) (lf 7449944167) (lf 3252619)) (node (node (lf 1286173) (lf 1130537659237564472) (lf 1286173) (lf 1286173)) (lf 1441222253865320508) (lf 140753462198504) (lf 900819991635869726))) (node (node (node (lf 2483134469) (lf 9371909859828724056118) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 135250937036836) (lf 59926403915789) (lf 59926403915789)) (lf 1761367) (lf 17249067201)) (node (node (lf 918820095354028164) (lf 882790748511567884) (lf 918820095354028164) (lf 918820095354028164)) (lf 6936804533563976614036) (lf 778271) (lf 3473719)) (node (node (lf 100615582834823) (lf 13154607172) (lf 100615582834823) (lf 100615582834823)) (lf 1548443) (lf 16577781927) (lf 963864884028997667)) (node (node (lf 105014031999119) (lf 1130537660177088582) (lf 105014031999119) (lf 105014031999119)) (lf 125908377247941) (lf 16443416757) (lf 123156979630120))) (node (node (node (lf 1006706695) (lf 14228750420) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 9445561719338782097446) (lf 1433647) (lf 1433647)) (lf 48934106603545) (lf 3178761)) (node (node (lf 95668115988614) (lf 828747553117241358) (lf 95668115988614) (lf 95668115988614)) (lf 93696104703966975552176150) (lf 942187) (lf 3227973)) (node (node (lf 31337759301653) (lf 1130494776941264932) (lf 31337759301653) (lf 31337759301653)) (lf 4094074925) (lf 16040943819) (lf 1008900884731887640)) (node (node (lf 29140078370853) (lf 78074452492296) (lf 29140078370853) (lf 29140078370853)) (lf 128107668906183) (lf 140204310421687) (lf 123159664312360))) (node (node (node (lf 13355835527) (lf 1130481580922486792) (lf 13355835527) (lf 13355835527)) (lf 8781505959233624260750) (lf 15101272217) (lf 3473693)) (node (node (lf 46732801155093) (lf 1130504671472320532) (lf 46732801155093) (lf 46732801155093)) (lf 1515577) (lf 7852630117) (lf 3514795)) (node (node (lf 101715094446217) (lf 1130522264866586662) (lf 101715094446217) (lf 101715094446217)) (lf 8523341871) (lf 8523735087) (lf 1008905283046899740)) (node (node (lf 100617059360903) (lf 101164465455116) (lf 100617059360903) (lf 100617059360903)) (lf 130305886822541) (lf 16443449529) (lf 1008905284254859310)))) (node (node (node (node (lf 1335431) (lf 1144024268595511348) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 82473304375316) (lf 1400875) (lf 1400875)) (lf 48933972254741) (lf 115457101795695841518534718)) (node (node (lf 1155085) (lf 1071941932593037320) (lf 1155085) (lf 1155085)) (lf 64324987297813) (lf 1810525) (lf 3440941)) (node (node (lf 30238650343447) (lf 1130531059885998102) (lf 30238650343447) (lf 30238650343447)) (lf 12953526425) (lf 7449927719) (lf 3219847)) (node (node (lf 103914386137229) (lf 1130531062973005892) (lf 103914386137229) (lf 103914386137229)) (lf 1153027620231151800) (lf 16577896691) (lf 13423067166))) (node (node (node (lf 4630814725) (lf 13691781184) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059404) (lf 108863999754296) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 65426780905495) (lf 17248821441)) (node (node (lf 1171471) (lf 1130533258238197772) (lf 1171471) (lf 1171471)) (lf 9002857885867424645268) (lf 15101321375) (lf 3391803)) (node (node (lf 118208171532435) (lf 14496784472) (lf 118208171532435) (lf 118208171532435)) (lf 1564827) (lf 1621353597059760168) (lf 1638595)) (node (node (lf 999903581552459926) (lf 1130537661385048152) (lf 999903581552459926) (lf 999903581552459926)) (lf 8412670170696942895236) (lf 69826975260727) (lf 123157516566568))) (node (node (node (lf 1543626759) (lf 139653010784382) (lf 1543626759) (lf 1543626759)) (lf 11142112669538808283150) (lf 14564384981) (lf 3375377)) (node (node (lf 122889) (lf 891797947900542990) (lf 122889) (lf 122889)) (lf 105015777091751) (lf 1990885) (lf 3162439)) (node (node (lf 48932092846103) (lf 891802896575283236) (lf 48932092846103) (lf 48932092846103)) (lf 12953559197) (lf 200118431989860) (lf 1008906382290108440)) (node (node (lf 125906229502117) (lf 6051207670890045292552) (lf 125906229502117) (lf 125906229502117)) (lf 119310502109321) (lf 17249001717) (lf 1008905284120641580))) (node (node (node (lf 1122313) (lf 1130485978969063432) (lf 1122313) (lf 1122313)) (lf 12886327468) (lf 1007711) (lf 3440927)) (node (node (lf 117108257235091) (lf 1130522263658627092) (lf 117108257235091) (lf 117108257235091)) (lf 35737953558569) (lf 7852564517) (lf 3211625)) (node (node (lf 972861642219094152) (lf 1071947981182058534) (lf 972861642219094152) (lf 972861642219094152)) (lf 12953575583) (lf 17114718439) (lf 1008922875233206300)) (node (node (lf 1035923583015338118) (lf 82472901722126) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1062970472097464460) (lf 1153056760913527000) (lf 1008911881324724270)))) (node (node (node (node (lf 1597579) (lf 15033860148) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 101165136543766) (lf 11611234443) (lf 11611234443)) (lf 119311307415701) (lf 9445881521099197104318)) (node (node (lf 95118293049483) (lf 1107970729612066824) (lf 95118293049483) (lf 95118293049483)) (lf 134702322573461) (lf 15101304989) (lf 3408175)) (node (node (lf 47832447049751) (lf 1130537656955863062) (lf 47832447049751) (lf 47832447049751)) (lf 499755) (lf 16040927463) (lf 3441023)) (node (node (lf 990895282651873420) (lf 1130538759554515012) (lf 990895282651873420) (lf 990895282651873420)) (lf 1630403) (lf 1675403390463279156) (lf 1008923974879068190))) (node (node (node (lf 13221568645) (lf 139650862661696) (lf 13221568645) (lf 13221568645)) (node (lf 15906218155) (lf 135253084520516) (lf 15906218155) (lf 15906218155)) (lf 135804250415255) (lf 3195139)) (node (node (lf 385039) (lf 698139315632504846) (lf 385039) (lf 385039)) (lf 65424767508519) (lf 1153045214564942040) (lf 3350935)) (node (node (lf 6715326495144419672198) (lf 15973179502) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 2056371) (lf 197919140249640) (lf 1835043)) (node (node (lf 319523) (lf 1130534363923857512) (lf 319523) (lf 319523)) (lf 118210990497927) (lf 16577880279) (lf 15034023976))) (node (node (node (lf 4764917767) (lf 139652339056726) (lf 4764917767) (lf 4764917767)) (lf 11745452199) (lf 119311441666201) (lf 3178773)) (node (node (lf 10134659219) (lf 1130531059349127182) (lf 10134659219) (lf 10134659219)) (lf 135802102669463) (lf 1892515) (lf 3342663)) (node (node (lf 48932092846089) (lf 1130534359360454692) (lf 48932092846089) (lf 48932092846089)) (lf 4362592311) (lf 15906726093) (lf 13691453464)) (node (node (lf 1026919682161262724) (lf 101164197019656) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1044945627757707400) (lf 17249001657) (lf 123158725492780))) (node (node (node (lf 83572078723204) (lf 1130493675550572552) (lf 83572078723204) (lf 83572078723204)) (lf 7717969971) (lf 2056413) (lf 3195173)) (node (node (lf 99516339658901) (lf 1130537656821645332) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542169) (lf 15638241477) (lf 3195245)) (node (node (lf 972878684850651272) (lf 1130511270958104632) (lf 972878684850651272) (lf 972878684850651272)) (lf 17114325175) (lf 140203773452463) (lf 109961766305822)) (node (node (lf 22542605918217) (lf 127552879132686) (lf 22542605918217) (lf 22542605918217)) (lf 581647) (lf 1153056760108089528) (lf 13423198254))))) (node (node (node (node (node (lf 1106053) (lf 1008906384169156660) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 6125057700878335901710) (lf 31338833158153) (lf 31338833158153)) (lf 16309199059) (lf 2056435)) (node (node (lf 109961364447364) (lf 882790748243132424) (lf 109961364447364) (lf 109961364447364)) (lf 16308953267) (lf 1826971) (lf 3162407)) (node (node (lf 99516339626117) (lf 1130493676490096662) (lf 99516339626117) (lf 99516339626117)) (lf 12416639157) (lf 16443547845) (lf 3195253)) (node (node (lf 1302683) (lf 1130533261190987832) (lf 1302683) (lf 1302683)) (lf 1441187619047702584) (lf 1941737) (lf 1008901984646184990))) (node (node (node (lf 2483101701) (lf 13423263798) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 91270471270436) (lf 1417261) (lf 1417261)) (lf 9003002018649834406036) (lf 17249067233)) (node (node (lf 112711552835717) (lf 10403020812) (lf 112711552835717) (lf 112711552835717)) (lf 103915996881045) (lf 8523604055) (lf 3359031)) (node (node (lf 87421443301511) (lf 16845684774) (lf 87421443301511) (lf 87421443301511)) (lf 1564861) (lf 16040911047) (lf 963857187447529502)) (node (node (lf 10551960982613777399830) (lf 1130533262130511942) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1459221259480481796) (lf 16443662517) (lf 112161729118248))) (node (node (node (lf 13221666949) (lf 1835208) (lf 13221666949) (lf 13221666949)) (node (lf 15906218125) (lf 135255768875116) (lf 15906218125) (lf 15906218125)) (lf 9076770979996205891734) (lf 3350935)) (node (node (lf 86871016292486) (lf 1130493675953225742) (lf 86871016292486) (lf 86871016292486)) (lf 93694038668630720082395158) (lf 843877) (lf 3506497)) (node (node (lf 7896026205551422750854) (lf 16509788278) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362575925) (lf 7449976939) (lf 900806797093486616)) (node (node (lf 1400995) (lf 1130537662727225452) (lf 1400995) (lf 1400995)) (lf 119310502125765) (lf 16577781975) (lf 1671208))) (node (node (node (lf 13355786375) (lf 698134917183275016) (lf 13355786375) (lf 13355786375)) (lf 131403384971431) (lf 119311307448473) (lf 3375389)) (node (node (lf 29139004497941) (lf 10403086356) (lf 29139004497941) (lf 29139004497941)) (lf 9076626847213796245654) (lf 7852597349) (lf 3277145)) (node (node (lf 101715094462613) (lf 1130504672680280102) (lf 101715094462613) (lf 101715094462613)) (lf 4228309023) (lf 1957999) (lf 1144037460855996440)) (node (node (lf 88859811120685952419553314) (lf 78074720927756) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 1053954476615417994) (lf 17248985273) (lf 15033794604)))) (node (node (node (node (lf 1597573) (lf 963880283500363828) (lf 1597573) (lf 1597573)) (node (lf 10920724715757726105608) (lf 8560036925811680657422) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8929188018558074372242) (lf 69826975227967)) (node (node (lf 11476787339) (lf 1044920334828765192) (lf 11476787339) (lf 11476787339)) (lf 31339638464533) (lf 2056395) (lf 3457321)) (node (node (lf 7822230218758660702340) (lf 891797948437413910) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106115288703129) (lf 7986815079) (lf 3277175)) (node (node (lf 10478020865789331144716) (lf 1130538758749208632) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1441222253865320504) (lf 7986913395) (lf 1008906382692761630))) (node (node (node (lf 4630618117) (lf 15033876534) (lf 4630618117) (lf 4630618117)) (node (lf 11068316684945203691532) (lf 101166210285606) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 65426915254343) (lf 141304358772929)) (node (node (lf 918828891447050372) (lf 1130512367516958732) (lf 918828891447050372) (lf 918828891447050372)) (lf 9002857885867424759972) (lf 8523603999) (lf 3178809)) (node (node (lf 118207768879239) (lf 16845930564) (lf 118207768879239) (lf 118207768879239)) (lf 2056381) (lf 15503777959) (lf 123158187761728)) (node (node (lf 122606218043535) (lf 1107994370387132486) (lf 122606218043535) (lf 122606218043535)) (lf 117111747289221) (lf 134705544077493) (lf 109963242799144))) (node (node (node (lf 1543577607) (lf 123159665279062) (lf 1543577607) (lf 1543577607)) (lf 61026049810471) (lf 1549287205854937112) (lf 3211529)) (node (node (lf 783713206178758790) (lf 1130504671069667342) (lf 783713206178758790) (lf 783713206178758790)) (lf 93696104730989123407757334) (lf 106994141370981130044981282) (lf 3260741)) (node (node (lf 48929945346069) (lf 828752501791981604) (lf 48929945346069) (lf 48929945346069)) (lf 4094074909) (lf 16040943787) (lf 1008901984243531800)) (node (node (lf 88255274378863047984037892) (lf 6124958618387998687240) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 119310502125705) (lf 140204310323383) (lf 1835048))) (node (node (node (lf 11208417415) (lf 698139315229851656) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 14564270233) (lf 3490077)) (node (node (lf 46732801187861) (lf 882790749048438804) (lf 46732801187861) (lf 46732801187861)) (lf 35737953558581) (lf 7315693637) (lf 3162467)) (node (node (lf 119307280490633) (lf 1044926383417786406) (lf 119307280490633) (lf 119307280490633)) (lf 8523341855) (lf 13503584176538450182190) (lf 1008911880116764700)) (node (node (lf 127005875364007) (lf 127552744914956) (lf 127005875364007) (lf 127005875364007)) (lf 1062970472097464516) (lf 17248886969) (lf 98967723868206)))) (node (node (node (node (lf 1597575) (lf 123158993993780) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 101165002326036) (lf 3154485291) (lf 3154485291)) (lf 64327403610133) (lf 9445881521099734106334)) (node (node (lf 3020005387) (lf 1130534357481406472) (lf 3020005387) (lf 3020005387)) (lf 93089501971846011145191444) (lf 6241820701) (lf 3457325)) (node (node (lf 47830836387863) (lf 1130533258909286422) (lf 47830836387863) (lf 47830836387863)) (lf 864792845495992472) (lf 7986798663) (lf 3416479)) (node (node (lf 846763051944411276) (lf 1130533261996294212) (lf 846763051944411276) (lf 846763051944411276)) (lf 565315) (lf 16577880275) (lf 123158993813534))) (node (node (node (lf 9463472261) (lf 117660629778496) (lf 9463472261) (lf 9463472261)) (node (lf 11068532865973856010252) (lf 127555697705016) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 103367511432038939215151126) (lf 17248821441)) (node (node (lf 122891) (lf 1130534357749841932) (lf 122891) (lf 122891)) (lf 1499191) (lf 17114587351) (lf 3440955)) (node (node (lf 100615985488007) (lf 15570526312) (lf 100615985488007) (lf 100615985488007)) (lf 2056383) (lf 1621353597059760168) (lf 15034056899)) (node (node (lf 999903581552459918) (lf 1130538760896692312) (lf 999903581552459918) (lf 999903581552459918)) (lf 8412670172895966150788) (lf 69826975031351) (lf 123158187737128))) (node (node (node (lf 2617368583) (lf 117661971955796) (lf 2617368583) (lf 2617368583)) (lf 11142328842320922066958) (lf 119311441764505) (lf 3408145)) (node (node (lf 106505) (lf 1130512367651176462) (lf 106505) (lf 106505)) (lf 135802505339063) (lf 1925351) (lf 3211591)) (node (node (lf 31337759285257) (lf 1130512369127571492) (lf 31337759285257) (lf 31337759285257)) (lf 12685058221) (lf 1639370194860933164) (lf 1008911879848329240)) (node (node (lf 810742502000967812) (lf 6124994647185017716744) (lf 810742502000967812) (lf 810742502000967812)) (lf 128106595131529) (lf 16577896681) (lf 98967589650476))) (node (node (node (lf 2751668233) (lf 10402988040) (lf 2751668233) (lf 2751668233)) (lf 1466419) (lf 1827037) (lf 3473695)) (node (node (lf 99516339626131) (lf 1044920335634071572) (lf 99516339626131) (lf 99516339626131)) (lf 35737953558553) (lf 6778560549) (lf 3228009)) (node (node (lf 972878684850667668) (lf 1130534359494672422) (lf 972878684850667668) (lf 972878684850667668)) (lf 17114341567) (lf 16040911023) (lf 117658213859356)) (node (node (lf 1035927981061849222) (lf 90169483231246) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8707854107422429315212) (lf 1153056760913526968) (lf 105564793733166)))) (node (node (node (node (lf 1335443) (lf 139650057355316) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 108861718052886) (lf 15772000427) (lf 15772000427)) (lf 134704738771093) (lf 9408965512754617893054)) (node (node (lf 112710479093899) (lf 1130538755527983112) (lf 112710479093899) (lf 112710479093899)) (lf 103916265447589) (lf 14832804045) (lf 3457327)) (node (node (lf 84023517546404981246148614) (lf 1107970730551590934) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 516147) (lf 16577798375) (lf 3473791)) (node (node (lf 8117414155484147122316) (lf 972886381565771846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1663171) (lf 1675403390463148084) (lf 117658348077086))) (node (node (node (lf 10000375941) (lf 116561924390996) (lf 10000375941) (lf 10000375941)) (node (lf 12684992677) (lf 118760544075846) (lf 12684992677) (lf 12684992677)) (lf 135804116066455) (lf 3219847)) (node (node (lf 3154370575) (lf 698140415144149006) (lf 3154370575) (lf 3154370575)) (lf 65424767508503) (lf 1153045214564942040) (lf 3375425)) (node (node (lf 7895918115861830975622) (lf 16846274670) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1400987) (lf 1908967) (lf 1835171)) (node (node (lf 352291) (lf 1130537662458789992) (lf 352291) (lf 352291)) (lf 963880284776317062) (lf 16577880247) (lf 1638440))) (node (node (node (lf 4765048839) (lf 17047486590) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 14564384921) (lf 3277077)) (node (node (lf 12013723795) (lf 1130533258372415502) (lf 12013723795) (lf 12013723795)) (lf 135801968320663) (lf 1990891) (lf 3359063)) (node (node (lf 10330428896601853558792) (lf 1130537657895387172) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4362592303) (lf 15906676941) (lf 1008922874964770840)) (node (node (lf 8412526040113556504708) (lf 118756383326216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1044953874296258696) (lf 16577798361) (lf 13423181868))) (node (node (node (lf 900803497552822404) (lf 747682759421771784) (lf 900803497552822404) (lf 900803497552822404)) (lf 12282405043) (lf 1810587) (lf 3227941)) (node (node (lf 117108525703317) (lf 1107970730417373204) (lf 117108525703317) (lf 117108525703317)) (lf 31339638497305) (lf 15638241445) (lf 3244397)) (node (node (lf 1269787) (lf 1130512370469748792) (lf 1269787) (lf 1269787)) (lf 12819226783) (lf 1144045712696983726) (lf 112160789561374)) (node (node (lf 57727112241189) (lf 129751902421006) (lf 57727112241189) (lf 57727112241189)) (lf 909327) (lf 1153055660596461752) (lf 1008922876441165870))))))
set_option maxRecDepth 524288 in
private def p17618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a41c34aeb87322baa583c513160d0ea61cb83a8967f06f40f542a1837a144c1504b3d849a2b9a0fcc06f038a0b7c0fc46ed838a1bb259dc02502b201e2575c43107751bb616c86ec8e2b01b41e242db8a5a0b6a29ac5350ca51bf657586528d5f1b2c03c407f82da01fa1e6c071079910fe1ce8071087e0f0a1e0c521073a019c1e045a18e2a1bf228cc4f30832168215ec201057a1abc28c4b2789fa2c9a59cc62b166f12cc2604b27883a2c9a359c71b0d660c9259ac0db029e105401980f0966705bc03fc03900fd2cc61ce852107a20f02597c1c50dd92cb62e582e6963b0594041442b807201f2214c42908f210aa374c6430b41198e06d8415023e113c33186bd0dd10ed61cd83b4960b12840cc46618e261982150c2bb03d50a6e150829b068914660de851885af151c2ab42d385a60b5c58f43cd8a420e741e68b048a47098429144db89b613740104add849a0322378cb1d0db516ee2dd84e0899f1c5437884ce953b07140fb46438c861b4228cc51915b90b6e16d81f682cf059c54e4b2787362c9a569c22306891b2e56986ca965700a45644b27808e2c9a594c1bd0a3607aa593c3d30769145e1cc8517085e0eea592c17101092c8e1c184bb03692c8629a868c856b0aec14986af05692c6600380170a0e106c1da4ad18a260aec15a8ad116312c7e122823b06892c76375868a96371b6c58bcb170a650fb624183ee848f091c1f680ae9633139429c4b178dd61be258acac70de50656122819515e52b261cb84f308260ea2224c39d07962b22223c44709021122548c07315212c4e20284449623165428384e0961f10541d446fb8a0e106c56546ef87361bba29ac6bd0df614d2586c517086a0eea585caf700a61be4584c0790ca31bac3284ac182d62b02174c52b00ce0f0a173c2e706620ba255ec1bb15790ad60de82b4960f06f415e820303d62b4429d4b0588760f0a15ac51300b607aa159c2b506520aca376c0730dd92c0e09584b908892c0607f84a1084d2bfe40687d7868e0d243eb4145806e01f400880ae828305140098140954717145514a3795fe2c045158207146d2c06105820d14512bfe4f089dd0412276257ec1c30082075a57dc46b09892be62358aec94c7006404f8a628d2f1c1434b4af78a2214e257ac21704b12bce04580aa95e30de41704aef81ba04fa576c6310985297612c860314b92bae35e86fa845b16142ff41cf837600b411681ce95d303740874ae781160322572c08b01892b8e04580ae81c3061c070849283f314b40fc44c58c6a130e262847709852b86165871d0d571c44355419d830a0672056c08b01591c1e38a870695bf071c10e802095bb0af40f54adb802a138256cc39900be0eea384c7030e112b5e0b5863e95ab071429484e08cfb19f4569c7150c9d2b4606686f2959f1b54389864c959b263414788fc95970e6c1ea8ac9807a0ed22cbc4e10c0e165c24943a7872e0e9a563c7130da92b1615e87b2958706ec0e74ac180c601fa55fc39709d20e9a55ec28f09d600c40e84abb89d214e2357c3030d0e1c4c35740b389760e0c30e40b1816200240594a5f86f6297a55cc49f07560fc255bc605096e174430d4ab583060d9c08a81a69567060c1b580bf035106d60c381b4956312cc302862f086f0ddc30e4111886e192433a410d821a002c0884087838600ec28482a503b902160438007010918fe0318084818f006400984b9018d18f6002863f0c790f9e2a683e6955f18142dd861b0902166a332c7110cc92ab61c0861e955713ac0e74aa9838a07d2553c1c50a5e07d2552c30d0bf92a8e1be86188a47071429181f4954316b42fd4a9f808e043a358ca970d611b9e38986f28c831904373844e953b03740a1461f8c0a187a0f8c1c503e11c2e54d85388e031c4c38046438c861c2a54dca970de92a66285804907652a5e38a867c8d0b10b42274647808a0aac087425f8c8e1a12049c18b0125097612f825d06892a5638186e6877f0e741df4a93873a0f02548c39d0a5e0f02547c52d03ed2a360e281f89517037409e46c7893a1b1a084c10901f20082544c0f5020600820cdc4a103352a1e24f8424878b0e741e24a7f830a29fa542c1c50a5e07e253ec18514f92a0e078870d8d9e197e381865e8dff1c3437f4a818e2a1b2a376c52f03ed1b8e37f870d0d991b7e38d86de8d271c5c34946e18dda1b8a324c6490dc129fe2518a7d86aa067253dc6d10dd61a0a372c6cb0e2a1b92054c4a301511866302861894f31b2c38a86f494ef061c0c580c694eb07344094a73814a0672538c1c703920d12530c35d14c119a6360865b8e2e19a2325c64b0cb529be1a487de81c303840da46a38e2e1a8a536c39f0742124a535c403086d29a61ce852700e20f0210dc27f0435299e1a587708437086c1ab834494cb0d6407e838e94c706740cc8359021d298613c82ca94bf061c09481b48ddf141c1da40cd8e261a1a065c0cb0022033231dc63b0dde133a52ec71f0c25296e12c871f8e3e1a7e382869e8d371c6c34d4a5981ba00820dbc187036d295e202842694ab1afc338c71b0ce1294e39086798dda19e238cc71b0e31294638c871b0d7d02a60c280a90d8f0d6c0ce466f86be0d2c0c0838d01361b1c0c983918c9619ba0cdc18501fe066a1c7c18503350c661c88319071d293e2a8833f0925) (ReplayFast.packedGroup 6 0x6ae257836f0b6e06aa187c353061e0e52609c06b03e1304609882e4981f12cc25f4c0d81fa065a605c50503b530261a983948357047430a8a5303552cde3178b36980f1acc3488230980b2ffc12c4c0386220e52600c5c50c352ffe33c86a097fb078c12a4bfb8c662f7a59cc49b1671114e24c845297f30d541ca4bf78966189c25f46958d4a1a525fac6250af22a8a578c46d098507b60f68af097e7120c1fa4bf1820a109a5f7c6ab0ce92fb628383b297d714a40f94be98812038a5f3c0fd05612f960f182c897c7041415846ad8d3e1ab25f0c4b514bd2f7e1b8830b0729184e2b6861297bb042c1c74bdb8962116425f4bd9893a2d72308c5b70c212f5e31a8bd688a712c42294bd788c2126425f445388a612fa370c6e10e412f5602281d697a713fc0ec4bd1893a29f25e7c1d903ae13440038aa8979b12740ce43bf80e20efa184c37106120e525e5c6590ced2b3e028851b00f22b3c1dd4ac982ca2bba53dc4ff0076076a340c0350d0229ec5644a5980d229625e4c51b03d1107e20f8646978f144c0288add167e09e41b286390d3a0962357c6af15912d7e20c8b5e84d701ac1354bc58a2614e25e1c6b30d2208d21f5c04307d60eca5e0c02517212efe02081da975f142c5d74bab808a2eaa5a7c4f7169d2ef625c81b6971f142c0248b8e97772aa410d8a9c9773011428482ab03b92ede273802502ae2c2a1dbc50b00920eda2a7c54f038d2ed6014807896cb19445b24bb388760f1c38d4bb1854a07725d7c049076903c607881d0975b098457346ef808e1bba5d5c4ff17530a8c0ee468185221a02358c4f7074d1a0627a81d0881f0f8c20743038d620c0a078c68101e11ece28a81e885cf0b9c15d87b283ef08fc0fb84d103ba076c14c823904ba0d1416a81f0847f08fc14f81d6974f08e41a24ba580c2022c5304ba380660a3c0e84ba187b200ec5604b9f806207425cec05b05762cfa5cbc035172e07425bdcb7b0de911462288080973711dc2224b9989fe076a5cbca970dea2bda5cac03509ee2e441478b938da6097c0e84b91882a0ea2561c4f7158629ec1d44b8f953a2aa40ee821b03b52e3628581dc9717142c0ed4b898482076a5c3c14f170b1ae421886418c821b625c1c06302d201f25c0c03b03ad2dfe30e84eb0e152df6032807c96f72a5c0e84b7980ce2cc2340c65f0d012dde01e83d701012dd607e835909460e3a5b9c5370dea2a041d34b6389d614e25a7c035075207442088b4e95bb144c10281e887f301441028b3a87e70fcc23d83f887cf033453083e700322d8a530c51b00be033456e81e884d709ac5304b71804204cc0624a7994f22d82575c4e916d51ae602e8aea8b73163c56485b90d721b3a5b7c52d15511b9611184e088a311bc03e43a588a21b941d24a0b8bae282a5b6c4e50a652dae3688b608543016c1504b6986e60e52263ca810dea131a5b3c383097606da5b2c6f9098d2d8e15b814296c300bc55f4b5f89e60ea23c6c119022e1e325aec355071d2d6e1ba81b096b30a140714b578946066229ec06514e514ee18682e6898f14f4263853a965312d40d94b1180ca0202377c4210ddd2c361f28092960b25544ab849294f329e455d4ad1896a06da555c49d033129ce1318a618a522aa2527c4e915ed1c6e29783c28e2f14841e14663829e198a15ec05105791c4e1018ad08e231824527470f80d60202382c03700f91c0e030807c8dd70e6c588439987322c320ddc1bb155506460c08190834b060c0d241a9830606a236dc4a314e5074e0dd81d283a306ec0e841938302064a0c7c181031d0e8e1cb83a2874b0e5c1d246bd85de29820d5c1830355069e0c181a687770e641dd41e9837a07a20f3c1bd03cd185630186148c23180c30846138c06184a322c6bd0c89194e35e86528d771bac36d468f8e0a1a3a32cc7050cb11a9638886a48c731c5c31c46a78e361a9a35cc7030e1d00163898004864b1aec19246b78d6e0c9235ac6b9064918e635a8324800b18e400246458c8a001255ec18516090f9e02f8b28839f13c40e7439f873e0f9a363c4ad156518761048abc886f181421b459b830a1b1a071c18901c50896303859a838f071c11246178c0a185a30dc6050c351546302861c83e707140f94197830a065a0ccc1850331067e0c2819e83bf070c0ef41dd838607720ecc1c303b1076e0e181da876f0e6c1db440f8c1215421e1c39d07850a260e4828887430e8420741d78386075a0d9c187036506e60c381b88363061c0d843b387360eca1d8c39b07612a3e0378a8e887f14ac21f452380d6148a55bc37d156d02ce30280b2950b01cc5424a9987362a625aac33906660b8a5a9c121004118fe0b4863e83d7144c0de8b2103d507d603281c504c207d25a8c5cb0bf52a4e1e78a92961f00cc58746e78a4e2a4a174c3cf073a10e417446878a221a1c3738af684370de410d4b4f8516043a346c6bd0d190a8610182a08dab11e42204687837a0e6434386d503d60eec15b842d02852d360b7803916890b461688344962f031413a8ae5011e162412546d1962e1b425a5c143003203225a4c4e70a652d1e0198abb14f22c3a15ac20305692d160328082968700240644a8f838a0b7c54741f7838a07dc0fa82d104b9298e2518a6285b7071416d4b0f872e13a458746fd80a214e437e8b3a9683)) (q (ReplayFast.packedGroup 6 0x2e5a3f8c00914c519762d6865c8f3314345b644f589ce311a0dfc4f5037d17461be85d08e771014614473989562972396c35917cd1c9e01a8ac2848f010c12342b5829a0ad2308c3690c2113e623484f88e4b01ac5d646b1806a1ac238dc05f17911c360198b5e8de3018c56446e989422f721ccc0711765065601f819480bb01741cc46db86ea2b42342c1850db51a0e0248b8a8cc701cc38d466186ea30d2231c4b508c612fa32fc38f033a022c084465d84fe042c6254611894e1842322c4b306fa186a321c49b097919061a483868c3f125c61644378c5a10da2f0c5c505c916ee2bc85b98c4a02ca088c111034d163e2548117034d152e25a86370981146625d83830c3513e623b84810b5a2fc226dc3810af218621e0c5c10b750c961c184bb0166186c2ba85ba85730c8c1ae82b9070d0c7e1ae8217070e0c9415cc2b904a90b3e01484e9161614442748af700521bd43798a81158e0ea42268c48859b0b3c18f82cc8677009c2758b0a866b014456e432d95022a5c5a742db87ae0f02124c06301ba05940a141d98d721bc45ce41bf852a07420d1c3ab07c1062659081e882ff0aec0f5411f89ee00d45af82951725005e00b8ada8237046c0ab8b090d05046e27b8ba2819f19ec330811e811313a45e2407b80820922002c93b0b0e001202ac045181501360248c0a800b24ec196807b0312061c19d87f1039614146058243008a3104003802303b20a2c002804d110e223c446886f113213a45c884150d9e197c54a8709166a1464439858f113a0b7409e814702921a12026c937040a2492002c93b0fe2141412181d905160cec620832d1816012402284290046001c02081cb00f6121c19a848d09b6033c16d8a730c3e11140028089009a236445e88e111a2015459540899226242c4728911123e246c2748bc1082a163c374404d809a0344458404d809a10cc4e0899b11fe13a45e080558e1a2cd2026c17f030a061c02681bf03821cb439287270e760d440d18603180d013602680d1117501360268429030e015447b88fb11de228c2878b2b082616e41cb80890da61e6408d864480ab034445c88ad1656163c2f04005890e12342228023110e2234437886710e621ac44e8397166a105406d808900aa10cc32e87390009136e0c48487091a061c0378a8f05b21bb42208146867701ec19d84f909b6190227cc88309f2223a19dc07b1816152c0038a73019e198a196c07b065a0cec321882d0a0a302c121804503b20ac42f4854b019e21ea2a5c54b111e21fc101888290f720b460580070c8601ec53985870cc7198c43d8989041a26ea43dc3ff11b60834466482d8c8601ec416888309f2161c447482d8c8620b42c38640905b01ec2c384da8c8701ec41685f30c8520b66058041114d1fc603d86428cc721ac1ff88948c87198c43b45e18c8614622a5c54b0bc1198e490820b126d19064c1820b129d136e10684da8bc3260c10289628a970834100896e89f30824106887a89b7223c103895a8887059403e42498a0a09240ed407b8b0e01ec4948937041213e203dc487091a152c0a4816d02e205a422185e1038a0b6c462844500f61c6c4818931126a239c496894500ba190203dc1c5118a05a40b8816d0312062c03d84db00422a741ce82b7120624c4473805d125a24d421886628bc3161c2f044438a9605a40b8806100ca019c22185e1934613e646489208887121c2468443067e0cd419d84f90bc209b417588bf12ea20b446a89af1352267c12982c508661fc2416c335090e187c49e840111b2238c21882c50fe215b441648bf917e243c2008918919300ec605454b8a9600dc453454b80fa1c0c03380651816161c2a588c907fa25544b548c991b607fc464454b890e124423f848d0a962c124d1c92503fe24da4aac9a303fe2552605c24318151b2e3658b3a976314245d840f189ea0a54078467d8cfa187262fc2650195317623283de819f09840674c5b97620774151842698ab13941028536819f062c0c3806b019d229e62a8c5b10ee035c4534c5b80c229da62cc6c718af29541c54c558b0223041ff893c954f01cc5534c538d820e1a628c2db088913e600a80170a3a13e2627c15308622b3a626c5cb05c923160c4818b073600f4010454b87fa231227cc4f9067612342a584e10bd61784112497592ea25ac20088c88c8310543204c4b860e0ac20efc04503bd312602983ba988f143c29c415d80a6081c0ae4953840205760ae807889b706240c584da910f221c024803d10f5221e443803b12a531161b0838a8c8310bc3208516988714bc0398b8e98830a940ec455f8aba157c2704c3f8972172c09d8444987b1aac361454d8c1215342494139826a04e401041df8556077a52ec217017a297261dc37b097204ec0da4c3986f604a40d84c37897204ac0d94c35897204ac0da4a5d86da15b452e4c3386f604dc0d84c31833e1bbc1f94c2f814a067a11bc48909061112119c237063a08ca614c457185130b61a8809b0325077e28481de98570e04613c5c3096e186a55ec0ff157930361ac8c0c8c5718ac608c579184d17462e88c10985303fc2124c2787021542612c49d14c9308e2b68258984318c425f4a5b8ada296c30a4bbf855a16ac5df4c1f8c660e5260ec52d03e5306e0798c19881a038a60bc3150c6a0e5260ac31517f1) (ReplayFast.packedGroup 6 0xfde2a2884684cf099c2ff42c18fce0c4c1604381825a02ec417877906c60e043bc834b020a196c36085cd14010e0641787e706261f3c17a86410d82196c160c61f10b216b42348934856704b413a421f8c3e21620bcc09b030205e411781cb055a0acc13b85ad0d662164333861e82f3060434886990d660e4413b861f056216b442c412d84de0d5c189877906961d0c39f80bb06c6200c096827f03aa087c3d088e10ce619c433c865b0d7e1c84082838d05620ab442986210b5a158c42c8497032602540bc817d04cf11bc4234179895e0fcc5d78acb0a8a17f42c685b30ace1852096c77901760d8c096882f0696284a096c82f0ef20d2c05d8363127a20bc096877901760d2c360865b10a60c4c2b181790326125c42c85ad08ce211a0bcc6c50d1e1afc34d882f10060d8c04a87cf13fe0bd40bc82670396083c068825b0c1a19fa133c35710fe0ab20bcc82f0f9e0bd44ff817908ea03444f24179905e1f3c4ff82f511762932096c80306261de41a580bb06c618841c686bf0d821b1433887190cb61a3c4708611020a1e8442d897510a604ac22f856302f201d409685ad0baa21645818447046e125c23c844914c60fda096c2b303961f3c4ff82f5041d02ee160831314ba217c1c084f904fe099c2e2877905ca0d2c09681290f420d8445680bb0ce6101c10d8a77118113e64c4882f06ba0b0442f8779069617442038673115a10a62dd87a0880f1f9c04d87430e7e0c4c32d8693153a187c616885310b212542d684f908d210a421382b30a16101c0e58233045e154c10a857b078215f22e8c26f05830c4c160827f10be200c1be85d10b8a0d7c42d82e505c604a40f087a10172228c33b86710d3e1afc12a825b063a159c1c6862115450b06160862310bd19be04a819f0946214a311c80311c61e8405c882f11ca1f3c17a88be85832394189885f105e1de440188d90cde188440187e7042e1de404d834b10be0a2c439862305ea1c8c54b82c10cce1a440c78235045e13c45cf42c190061f9c10b869b05821e840598567111919be3f3821701360d2c189838d0cde1b0424b865b0d26216454e822f0b5a267a46cc82f11ca1de41a588d91427041432d86c112792366312831312ea1de41a587430e7e0c9446c86710d7e24f61c385cd85ea1f3a192c0b30ae20c92082c0e5020a064424b885884cf09fc0c2835914ba0de41a2821b01fa0c14156872d0a12217c3a185cd05c6099c49e498996ea214a45fc80313fe22fc35f8387063a262412a44759426304c52642c18ce202e4160847503512ab632d861e953b03940828191031e125c04d87e294c702540c94a5d8c0a217a439c94f0166159c4394a01870e19041a5876a90e71f9c44688730c81236646a88d8911b200c44687e693ff1f3c0f18802938312ac30942118a620842471c3830976238a4ddc06100d205d21dec12f077a111a4d7c6bf0ce222b24d4c3611159268e32d835d05ea314a4cfc1cb056515e62bc80b290f711dc5f9421f830e0dec09482e510f6182410f834483ab0d5c0ea85ab055d0b060c186710d360b0435948e1895e2382093c12716a5266e030808093131a8433c86c69307078c506497583aa16ac159496f8c4a2a8a016c28b005a28024b5c64b0d31258e0908be88cff1a9c34d81e305ea19fa46cc0cb13f60bd446c495b88ae1014580492581862492083c107185d24f613f818506b203f439682ad0a1217340ed8aad008224f2451c0b906d6228a4aac6970cd9254e2b1858c929f032c46a89fa91c71584606467f97ca0c8c12a455781660e0c25d894f0aad15860db808b1199155e2ba857106ae0e0c25d8187036e2334471808b06ae15840ea824a847b01bc55441d38976297a016c8c1044e0d5c58f834513ce08f411c89ff13ee151c278802d03a619fc37f8556929f06dc04788cc8dc71b8c2ab493d88ee067a49dca55071924de1d583f2926b0acc3418428926329540d4492d86be0d843c348bf8ce21b1a446c21711191b9628c85c5117d0cfe19c832b067e1b92492c0c1004103860da80e1028524861418224923f00940ab820d1615246e15782b1123301140ed49138506169c55749118b5617da487c6c706d63012160c25505820692485c095033d173e1f183e5038d17361c086050b9e1734372490393f227dc0ff89fc91ef0e3c47b819c8dcb29c4372834491ff0d841ae878e91f701045cc48e586be239247bc03f015d23be0ce838f007e2b8a473c5450b1923961ae87f291c7181425d8383036e2334538801d011e1384141834491c302e40d448db823a069246cc7ad0d8e1e0246ac0bd01761e1a468cc57156923360da81b700d20322462c35705322e9a45fc4bb070614640da81b70b8601a45a548bd8032050a45dc06503e122e6069825891630eac1f748ad817612b40d444678756119c21448a785320d12085c10b033d15f6556857d09c1197e250865e914712a40d4489d817204540d2457b8af6103a44cc6710d7e0e1a44ac37b0689223e0208b88911b02f412c46e986b21ba2443c11d0952069a164c20f03960acc15780e504ee058c164844b0b6617ea441c301063107be270887b03de0b8a43fc339049521ee2df85c909c121ce34d86be8aef0d641c745738ae615dc270486f894630c20ecc51b03b121ae2898c5490cf01444a9482d89ee))) (q (q (ReplayFast.packedGroup 6 0x3c01687e7011a0acc41787cf0eca0d4410b836500ee0844616818f08e603940bc421185f20d94333866d0cd61a9c34786650422092a11ac0e5133d040641c810106ee18b4187410186a6003c016863306120e5419882af1236135426884ff1222099c2e9400f8ef20404007873f0e8616ac3128324801f003c13b8101005a070415d809b046a1d0c3b2883905ee20bc2d585a704fe25bc2e2837d059908d64f689fb15ca001c57941c1816a2d9c46a4101801e00b43f388030202217c04d835103020a2c0e085ad043d07061b68603042e199c336865b07221a6c35986590d2e1b0412c82550382036411a822f0ad615a402881fd09e2009c0e8867b019a2cfc13e831f0e5e18ea13bc005107102861b680bd1845003e050818706a60dd413b860514e212ec401800f0c5a10dc2b885750ef214642ca802d0fce026c3a18765017a1f3c27080770b5e036442c8aad0cad09de40180a1005a09dc3b5877b057a188439c42bd86ea302213bc803001e0d4c0c082bb042e0d4404d81010eca217c3e7860306da01dc06c86590cae19b435a8693031e09dc2e6822e820302f440140a186a60404401800f03160aec05087cf0ef2026c3b287a100ee02e406c42bb805a1f9a0d4c36b0ce21a6c0d48259094a1322155c955045d007622f85fc801f0d4c00e82ab06a6003c13f8371055a0aec15e8165072a162c51b87ce857b09fc17085d105c90aee007837105560d4c40188bf0f9e0e544fb89fb0b1608244fe418b86d60db43d1410186ee156a046c7e701361de2007c0cb001e00b446a8803105e02340f88c1d13f60afc2a8408d93ce27e40f188d8801f0d4c007801d86ea307a007c02d05560d4c15d800f04fe0ab40808af30156062c046834511aa230a007c2bb06a6156c007401b8b5613841e085750c31003e1a982ab11aa00b405880950292200c41783650142036400d8009001e001c0068101018a07c4156833905060af200dc095005a200c4178365014203640588af30156004400d801d011a07c42d382bd80ea0a2c2d582bd004e22e44608a11141a082c28984eb16f614e245cc5870a7e160c20784e0857b01d41458a09140e230415e8a0a8143195433880a110bd0aee01682ab02920d4c1988371055a040457980ab002207c415d88d510060dc4417828b13f627344fc88c1057a175c50142bb86e200b4155835306620ab408080ab002207c4579816511aa27dc4fd89f913ea0aec0fd87b4855700b41a9850903b60aac0058007007622e460f48e3891611f421248d98f52026c3b448c18f9e078c507820d139d22fe05c87a091730dc41ba888d82fa05cc22f8146880719a41c54111880612a40884873892e21ca37bc6ff0ded21fe24b834b10e703a40c845cd839617323cec37507291c8e20585bd0b4e24822bbc47d0aed1a8622f844685c309fc170467f817a280a325c1b500d206da311c07d0e0a00e40cb461395ce06c22e8c52d00d62aa215fc2bf1405173607282ac8afb0184573457b8e921e7417c81191449156e31483948ab315641038201144d15664ed81fb13b1155e32586a0842b117c10a455386da15b425581b30e3e18522a8c06b00de27d227cc27f0b8a0b8a264c5670aa112460318142891b0ddc1ca448797d6307430c402d805a09cc41c402d870a00b223fc5c50a3100b601684758152214a233c44d14d5112633b80b90d3e09520d9c56d0365101e08a82ca8217128408542cd85c615c456a42c9871a1afc38c89c0858312bc55a424b83c60b2210acc1d150a07c4037844683ab01dc3de41b3817a096a082c27f03aa086c3038104805b09bc10a83070059028647087a0805b0854176802d06c600141ab87650e7e1d0c3bc8803105e0d2c1c386bf0d8a19c435386590d1e0fdc42985630f9e0acc03b820f03960b3442d84b905820ccc12580950142029c06c813903650b3608c85b7059908ce0728232836702d40d942c18d4e1a6c0db81b5016a044c154c25506460b1a10ac02d000a0d5c154827f0582200c3b2877906960d8c3e7830100ee24ac494838713ba1afc04286710d36151447087a110a60dec4a98b1f068a159c4f6821511710b06154802d06c618843bc880306960e3435f86710e3223843d08c3b10b6129c30942a9800a1d9441782f70f9e0acc03b8a2f11762772016c26f10be00b418382a90c42155c496802d05da200c41787a1017222fa016c2a910be09bc31080050aae18141ab82c104fe0df406588d5005a23042b88575068a17140ea8913002e2eec5aa42c1929e0b043aa82f50e950aa613782a887ef1d9440187a1113a20ba1c0c3010f9d0b0617b882e856727fc41742a990be189415486250aad0aa606588d514090a9e3c188e10fa5099e22f85fe846702540c742239682063a096c55b09921562002c9890009041613f821b06f218240f740bb863a0e1a002c38105661de4096834b01760d8c11981050cb61b041c6862106f209fc18987430e7e1f3c13382a90b56169c2b981ef0c12088c1a2848d08fe121c24880050aa61c42133c7cf0626099c15383f70bfe05bc51b42678626246c2a1826684670acc1c0812d0ef20d2c05d8363058219b432d86970d820e34500862106f209fc18987430e7e1f3c20385ab0b4e15cc0f783f70ef21f9c04d858d0aa6157411980b1041227ba203c31304ce) (ReplayFast.packedGroup 6 0x20c219cc52109c10c7e35286b6851b0a34117416182c219aa187c69d014109a6312847e80ab09a402a42f986d216dc570861085c318b42bc425b86de22b212bc25b0642095a166c5cb02622cb455386a0857f07b42448ab8853b1af461e838683230d3c24b80ef03210a0632d86c1046b0d741c5423186ce221a10fc51f0ba5072e0248b8c8317047425482cb17de069a09bc137100e0bec411413785e20bd440541078016004c03e40f78b521382055c5a30996167a046c349046100b60088007015d003e01b8b10800b003c0c585bb020e217c41c8005046a02ac0c5830701ee02ac183882f005a1f9c1a482ed06c60e1c36286590d82196c35f8719095602343bc8281185a087c0c78615092a16b407285b70396216a055c00f031602ac13f8137020e20e40028765005a1f3c11a830113ba1c1403e89ed007202341ac866e8157041c41c80050eca00b40c5882f05ee08d407b89dd011a02ac4f6418b820e20e43d08361005a1f9c1a4818b05da0af20c5c00f03162fd414e42bd935e0e1a14ec00f03160de413f8107107200143b287a106c200b43f3829d0d7e0e04320429d90be12bc41c83610ce2163c0d3829d10b5062e0838839000a1d943d08361005a1f9c1a4882f05ee062a14ec1131899062e1c3829d0d7d04e617c8a1c820f09c400740f7907200b43f38349105e1d9417b835d070e1b0c33286c50cb21afc38c87430e7e0d6400785bb10be214c251810701ee088415e885b0272062a15ec4ab023216dc0af861501ca19bc140c3ff01b10886110809f161906e61ae838681ef0d6405a892501b203dc485418b8e861cfc007885306fe12e40dc80c30182041c0c5802101ee30620f6c3ab150d04de09b81ec83170a0419e81c9020e062c49242bb97de0b1a155c5b70c290aa613f85ab0b4e07ba153c60915a50a76338827c826704dc099802084fb0d9c456427793c2276c0ff89d884cf022c5798255800e032202ac08f0a9d003e0078054846b042c3b240ab8e0a00dc00880aa801f0c44007410789460d6408341e186920e320cfc67502c319940b0400f833e1894007419f801e188401688030fce1ce442f418b830a29b4251873682f30df46004055805a09d200dc37b05c5005e13f8894801f00b413a800f06b2123402a800f002e006c1ac879d02f2062c0cf41d58956296a0cfc00f06b21e7401683950f021e1c198837112361e3c26881e305f207cc517418b801e0d641ca819f001e0d643ce818b00aa085c00b801b06e209f20d4c09514fd067e00783590f3a005c00d805502f22014257800f06b21eb403b839506620dc415887f301ca045455a82f90cea19940af4179846a1d3a080c7210c290156007801700360d643ce802d0fa61e0c05c874d02f218141bb81010d8e025433b8675057e1a7c355805482f300b4007801700361d343e983590f3a1e0c1b580b90fd20a9c33b86750d3e1aac0bc805586d61ea413387d904fe0abc02a82b082f300b400783590f3a005c00d874d005a1f4c3c1836b0fd20a9c33a86ab0cee1a7c05c800f06b209dc3d4809504ce1f6413f82af0d060fcc3f0401b8e5a0cc41874017801e0d643ce802d100605e400d801706ee160446a84370c3211dc24182bb0f42085c0c283590c0a29c40d486550eca067c04a88530b82157437583f0833f0364085c0770f9d005e00783590f3a1e8400783590f3a200c00d82bb005a05e43b282ab012a042c05c8217031614040ea827f06e21b1c33b86750d3e192412a81e105c60b842d985950226172c2e4829d094615740cf801715dd0a7642a884b109e12bc23341d5842e062c13e401b805a003c1ac879d030a006c04a81d50c0a0ddc154829d0f2d0aa600d800f06b21e74401802d02f202540ea860506ee0afc10b88d505510a76251819f053a0af41fa42a9921e159c1548618857f23541ac8185005a1e0c3a687a906d61b1c33b86750d3e1aac3f0826709461f641fa827f057b173c1a241d5801e0d643ce87a100360aec4018217001e075404a80b906b21e740c582bd04fe0dc436386770d3e095412c81e10ace0aa417142bd81720af433b86750d3e1aac12c8567057e239c43742bf8f8a099c41542bd91c2227441842a98bae1632133c11503c60be415441d5805a05e41ac879d04cd006e016800f02f2200c1ac879d057a169c016800f02f2200c1ac879d030a18141bb8c2714e223543b28101042e07543948781003615c44b7848702821e3c0f1857a83ab0dac36381a90cee19540ea41018f061ea408086c6857b00b40c5826704ee085c15e87a30f0201dc46a80d90aae028215ec0b90d8e19dc32c81d58d3e036412c81d50ace239a155c18b0f42217c3e788e10172040213ec7a107ee0acc224427783161e0c3f487a901720a9c080c0770201099e016874d046b1d9c3a481c1842e02e42b6890e82f30d6407e8c0d061e0cc45df410197960362007c779001e00b43f3808d0202200c10b81790d3619c41c2800506be099c42f81c104b209542b381e10b721e841fb81a506fa08d2133c02d0fce085c0bc869b014104060808838846b044c170413d80d204f20bcc3510cce1a440c78235045d058e03b8162820304040bc424b842e08ba0e5c45514ad05e64018353001e05e413f82af0562072c07282bb06a2026c108c2170556063a0bcc3531006)) (q (ReplayFast.packedGroup 6 0x20e03d842309220ce403d80b100ba00a403a84910672020c1f08abf0da62a0432986f50f4613a4056816b178a25ca0b5c4e9015a124402e81c3084e14244e384f5148e178c21e83dd130d02b602e807b041a090c4c385e302d6291a041c4910672017403d87b9048626e41028a9112e50176041805d0672222c53d8227132213fc03d8243111e269c45784ef005e1b3437f82d70b0626aa041c05d126601ec04182e9015a090c44940ad815a0e743d189c509d2019c539822d12e50e761ce86090c0e070c4cb89990a0a149c27040ad80f602b4211c243132d02b628684e90a661bd45408b6100ce00ec1ce807b0386090c197847d116a02b41ff88de85d3020c03d80b1848626e2041c0b1099a24e4497803b066e0cf42118b2f09da019c1e782e901062b040b882e489db108c03381c3084e1424597852f078a2d44242848b0dda314214fc29f09d9108e49f84e5045a249a135c97908fa122c211826b12d908b60e186070c120e7429384e10a1201ec289851705da080c3dc83cf0459145e0e186070c120e7429384e10a12145c2aac6d1157d145e01985550da20e8c208859d082623f439b85168b3b260439b88f48aab0f3c2d244cd81620e7430486070386224444b888909ca149c270850911361dac434871f16da1bd43838555099a090457e828b0b391c7e38f88908ed713945b08a810dea14cc38fc51311021b8e0398a72816302c444888890a1a1b8c434829f16c11b8e03d86bd07fe21b2056c08b015a01f401080f3071d02c637180b0853f2a0414f46e389ca151c3cc85550de90a7e37a8b6c816300ec2a3899509de0a7c0ed888f044e02c4459429f80ce13442848a93137e265403d847d09160a7c4d9444380c6110a2bfc20500a2062228bc97d130226345878bb911d90a96303850917720a92248c05d12650f7638f8916854b17b4152429f884609ae209884c82d7143c29940b18dc600ba02ec7830b0601743c1876b00f60ee430486050fd205ac1fe80b10d7a22a4102820310d2124445540b186820cdc46588a1040609044678afd053e02c20b5c8b30082090457183fd11b901763c1826b0ed601ec1dc86090c0a0ff43d187e90f3a26e446e897109de00bc132805f0d922b1c32e842d0afe14944e1805d0a2e24544d9816b09220f74420416b92e20cdc19e898505c60804448816b05111e763ce826a8fd3098c3d4c5290afd1e8e03d82428f3b1444575478387f624fa135c78304d6160c4ca42438c12090a248c03b00c21c0c040817107b509ae3b58485066e0fec1fe899911a609ac4b48203040a25f4444803b0e06124462f478387f626623c0c51116e51dee37a856595022afa121c50504861592017c02f074d1dd61fd89c48ed701ec3e342a5854a238c2d84749924e080c495415582aa2e1239dc2b7085a0922029c053004a055c03c473780760a8c0b6872f820e043a396c5b5099d01160228ba887e305bc04243ef927e1004461407b891e11f41f8807b07dd1ca654c866f891e11f4026866f07e90ce60e184ff067110e630386050a5610e238fc04f02a22ed238cc029157d109e3048607073a109a2aac5a10aa910f621e87118c0e181429682df0ba50ce63048607073a0ce235ec04104822b8a35bc9c9176e23e221dc973148e014458344398872174a1dfc43b077d113e0ad844e8d6b182430381c30736142c27044ed89da104c1d145a380ca168a352c355032d062628981888d2f09dc1058205144d0406257836d0d8e15b433c810082c303a40b088728d2b12d41ba81b483b307ec0ec468780c600e458e466f84821a0a336c24111f5197628d8ad88caf28a451781fd13b9195624d8bf68c73127c21146198cc6172c59743ed89360fb425e461588da131217cc27905f1175e13f830517c513e618384f88677082c19d415d804e05722e8c1850fe1173e1b388da8b9b0d543ce45c181ea258a24cc36d1381118e1ac865c837f12642314031806206fa2dcc205178d16be02f868687cf01a41f3457780d22dc214fc185054615dc14f45a98dde0ab20c9c3510325167e1b0858e884f14bc27040af891211ec21340198032002c0574017830e005a27dc4fb09fe0aba069c59f01a603544e545a580ce168e01d80808b3f279c06b89cc8b330d84498429f853e229a2cbc36517c9165600888bc81ef169407b458d86c60d843d1458186d6163a2bdc279095515ae4d7864089932bf45ea8196890f1a5414b434586ce132209ec4a10e75046e014811a818b031409e4137826e1ed43d882ef0f6d0b76243881c853b028c07d819682cf0d7414e40df8a320d543ce8383097606d416e864b16ce02cc0c2860501be0d1402a8b1f032e309c0b3425580120952248c16903690a260838490818b006400980c481bf037c2cc82888ab709e40c5c3670315140625180fb0a01095e38f82568aaf16b45f14551806e05ca155c3690555153e1b688e0891b039c246454d89722c4a28fc9ed15fa28a2280c0a5033113c62a68710899714ac2cb44c98cea1aac20344ab842e0d3431c440784f20bcc203429d85de0a721fbc5c307ed125e17982ca892b0da415585b702322b820d1c46503450aae25382aa891b03b43ba448785de20ba23fc45f0b9617f2224c10d01d2285a17cc11905f10a1614282e487ef115458943c18b6e1af21c0c35d06c6) (ReplayFast.packedGroup 6 0x40f386070c120714007807b0a0e1384377848b090a14b4220802f000609b44bf828f11e5000e001898e80f700040e784eb03ce00bc007807b0106015c2888af7008e1bcc37c8ac70ca21ae4495829102ba247444d806f163901ee026833d065e000415787ae805f003c0e78001009a0cbc19e8959130213ac104823513422bdc37a8a970c3a23d437782af03121eba007c1e7039e00040078993152201344ac80351302082427587811341003e0f381cf0002252c11a824f09d6003c4be89910412144457b86f50de61be454b8ac70ca2187435c815d11e224343438888801f13ac007897f0a2200bc10588850a66144437a86f315022b1c58786b911da1a1c484402f8a2213ac1678af7168e221437a86f311da094c563807a801f13ac1048681001e0a4c16789ad005e0b0e01a856485271214245888b11361754220889f04db10bc422400f801e24ca017c6f5188e17544d8400f84122e54275851115ee1bd43798a81158e1ae4136800f005d09b61298904805f00bc452425381ba059401c832c849f013449142359522079a10cca9b0c39079e0e780010e921efa0f2c2ef0469073e4a5858b127106264c08291136904ee49582911281020e4d6829112fd015e026805712a2257c14988ea80af2b34148829511d9000e0268961051e2402000c94b0a1e00042f383ee800300044a580830a1e015c001892700a20bb4026860102762f1437a86f30df22a5c0668651066a0d942ee896110ca009c0e881bb00f209e425586a90596054c2f889b68277143c041800100ae249c28487330312143c04189270a2606f454b813b099d0626041850f0002015c00186050b6a212209dc94b01061614287800100ae249c30288490a26013430085390de6033419a856904322574431802703a206ec06a834d0b71015e026820504162532001c0010a1e252c0418585009a000c4ae897709d601440f540038002143c4a5804d0276014402b80030bba258209dc083124d015e286804d00a22cfc06686f309ea000c2f3895e800713ac0f540018872094c287894b01061614176804d0c02220444b887d10c20e4c0de851309d607fc5b183fb0dea1bcc4458a81152e0334380805710da01b40e7809501160624001800100b607440dd8875069a10fc44f81e503ce093c136824d15ca04ec1e184dd0d6215dc021888884db180430288291042183c2b48389099e1afc2c986b283cb0d3400181bd03ca0b0c13c826d0e5a15ba136c5490a8e2f0a0c4c04d10fa07fc2898b630dea2a5c0e7806d09d62cf40c441cf809a21f443481cf0b12224a129c50f1296020c2c2804d0682121419b86050a5609b44938923036e07fc27c405784a6015c0c4452b809a0cbc242833700c218fc1c98905036a249c491805b162e13ac0ff824d0311143e28789388a4f019c04043ef809a13ac273895e8107252c2c2850f1522020c54885270a56150439283ee8ab301344ae820b112d15061fd889701ae22da295c04d091e121423e86050916222c58289ab04161f042b683ff0f56098446b452788b61496032870f04c22d0a28bc03d1621143e2f7894a89f31f043d584f90ef9142637a8bc48a0b0cdc19e85b305c62b1227cc49914a61b1a1c5c34705fa0e2a276c4b30c2d046e103811a899b28cc52482531405132e1a88872898f0dbc2c744918c660c2222dc3ef126510ee31884c088731d0c576846b0e6910ce2368aec884722642cf44198b3e295462243df86ee18a460a43dd8706309a1e2c11902c10ee61af8386876f085c05f890e863f0c7c14b43a9870630d21cec27f06fa17821cdc38311990d0e1ba8c028673156432b42e986fa13e216ac37517790b461bf8c34854b11dc1c7428987f62922135c2d505a101fe032807e8487013c0138151040e01e2116c4190e1a0a4c54141cb896a12fa0b5c4ef005d04b60968a1f08662902096c431085e288a058c3fd140502b601a83a880f71ae4484405d89ca14cc37b812c809b01740e5804d07aa1ca2026c05d00f61ad4292852b015a01343ba89a680f705ac058807b0a62090c02e416b82d602c6058805c80f7072c02e807b07ae02b402689b8839701740e580ad045a01344d3422d845a0174394866f078e05ac1db422d839602b402e850b073618242478343090a11f40e1804d134e224c4c38339084e132c21d89b8839702b402e86b507721ca4337804d076e1dd428e8c5c815b02b402e86b50e52072c1eb83390a3a222c1fd8896839708b402e81cb0cde0edc39486b500920cbc19e846502d60f7c2ab8aa10b92171c5be82891256241449c8713124d090e55081ca845b017433783b70e52072c285839b0c12123c1a1848508fa070c26583c7045902b602e86b50396142c1cd8609091e0d0c242847d038601d405687290cde15041db83df02d6132c550422d954205ae02e850b009211f42458c5a816319bc1db40ad80ba01ec1e383d300ea19bc62e83b6810726941fd89bc80f71ca402ec05d00ea124419c807b0a5e01cc54883c508b60f8203dc08309220ce402e807b01aa035c46e86bd1165020e041805d015a25a4289820500a221ac37980cd167e0adc248833900ba01d403d86050f721f241f08439133a16dc22d87c2815b020c02e807b0e322a0437a886b015a08344b382a516da143c4bd85e304d502b602e84c70e31)))) (q (q (q (ReplayFast.packedGroup 6 0xf9c52585eb02f9031e0b48a450376278c0fe802700a213f44a289490e56035c4f8804301160fac1da83b300420fa42048493018e1c5c5208a610c9a19ec03c842f14862c9c20d8a1b0062292a0ddc06116ed05a60b489f10376278c030804303fe144c27585370de62e942218a40837705a44f8808b048e291c0ff84eb016a250c4a3802710d615fc37a86f3049a2a5c06681bb03a208ac11485b907f629040368ae682d305a406b89e282d3018401e845b08fe0f543818a4303fe29041fd8a49087e28ec0b48585088e04b426187cc88ff00f4040443f83fe144c0ec8b7f087d116e01e806108870f2c040443f94360594511443d8be6290a129c5e91495047e08f8b95149617a4521405f8a36017c12986890dae2cfc39d865c87ff08344f142a98a7a292451d82a9079e0b5e1fd8a408553082451688c9148e14f452481f50d061e6411386f50b420b5a0faca43147a07d45208511053e28cc29e8a49055228ec1048a2d1192291c3cc86f50de62a045638b0f0d72286c1ce8a22855314f4524851107fe00e450d8b0f0d922b1c35c84011446280c13082a887ff2df45c1814902da288c5c2841514350a7e28881ff040628b451d803b1192021c5c18a471496288c20986b9170a1b5c0a78a81143605ac15189f104822e020fac1f51466144c0ff8203145a28ec4648087148e0a7c52541f58a7a14bc52481f507fe280a21cc511149e2d1c3798a1b158e10d61ce86b9144510c606b811b13e20a4450d442f82b2054c50d82911445109e2df828705c908ce2418481157208cc0f6441d80521aba206c00b000e050a203c575154505fe02d817e83cf0c1c0f34403893e22c2026c04d18850d0e1a9834285af139416b42f985e60be21c4c30d07110e7601c8442826b12e409a4333860e0e720c4c333031108d63138234801f13fc00740e18c96038215cc31b057104ee1bc813a82ff080c0bf41e786f2079a0b3c34702cd0fde02688c483670db40d94105860e04120eac36d03a90fbe35a8b8e83ef01340fb43dd8626155a1e2c367080d0d06186847e83130d040c441738c4a05ca112c28704490ce61bb8629184d0c6605c8318858b0b144fc42cd861a0b320e4c2770bde0ce20e2c6250a3106ae259862a827f18c432140bf8696100c43f401f8c1a096200dc56d017e06aa00ac1c5002a007c0e4813f0036050a1e1caf90e6109de34b8277146207f4515418b8b6e062a1ddc62707b90e6e22683c4833f12a408b819e872704b451f8a43086a28821c4c13116590c0e25b83f6851f0a3c30e815b06050cfe1b0856a8633166418c433d84f2125a19bc2ef0ab50cd617d8386860b148438a41a798ae069a158c27f060a0ac2197c36112762aca192c4bb073507be1bf81ee855b189c23682ac85bf159c55842d986aa12745e682d9071d05760db864b02b904d6206813508890b6634a82910db50b3e259862f06ee186a157c4b70c2d07be25a8ad103de06d20cfc361033e069a156c49d181d0aa616c88ba8527172c09886a08523022c01f81ee84db06dc193819c849f135c183827f09b2134409d42358b8a1912056c4f7082a02b210cca0301aa278a103c5c5154907e6294826304d607ca0f7c43914b103de21c80f6826710e409941278872049a0f3c4390551073e21c8924831310e419f417388720c92082c4390209057621c865e827710e40f74109887215ca041c439151101ee21c855e80b310e4084405788722b7a025c43909c1008621c8020808f144c02884eb040e009c0238b3f009601e41798b7b1789012e2758534808f144c2758207164100be25b85c30c2d003e01d81dc80071b2c5e040018002073c00787490006252c493892b0a0a176c4a4400f801e00040018337067a012c0008047001e252c0e7800315221794026833d065e0ab402b87eb0c0a205402c843d00de00bc539856d0ab10166026833d065e0ab40b989050ea221e40a588e8805f0134017897f12ae26b44d888f3043213d2017c3ef009a2bdc37a8a97005e21f4442861d10e100be2b6802f0d6e262a023c94b0002000c026832f067a2d3402385e5055d011e4a58001039e000c00780470bca2a44298804d146e24cc491892f027620b2023ca91066e0cf4023841d076a134402c8a9f0026037454685db05c9016602681491266248c19d88788097019456b804a805f182430287a8801f2a44131826108b5000e21c8003005e003c0f381c5039e14c4000894b0c12181c03d85fb0a5a2a3c30c84e10106140c288858500b224244c589870d722c543cc407b8872071430486070a0e109c56a807b010701344bf820912ad01ee026805912a2262c10588850a4a10044674059809a0824106895d10fa149420088c680972dbc17281f08007079c5488439005e003c0f381c5039e00040268609091e181c242847d0916000c582851100f6020c0ae852d09c21bac271805715ee011c3798ac70d7231241dd890710fa012c02c81f905be03740b288c7124a2a2a0aec48b091e0134242847d160a01ec22087ba8107079c01780030916123c026848508fa2c1403d8001039e003c298832f067a020c2d98441101e16a42fd408383ce000c0268001001e0714304832f067a258429686eb055e204a03dc04d085a10bc21889610e22241a001c001001e0134197833d00f61bbc15687af0872) (ReplayFast.packedGroup 6 0x2451e841500660e92006ca3b004e28cc00189e316f2290428d8a7b001e0d5c0048a3d12922ee4525841302aa288c12486f116aa005a001c5831492161c5238547001228f427780271466145400a800d1476014401481bd072e250c4a38003175628b40fe80471496104c595841d0e4e1b243698153019a18ec12f81e9167e16440e8825109561aa419e4047801a03c2001c027146600540048a3d0b0e291c2778a1b00a2000c0fe817c802b01a4006c027146601440048a3d005208040068a2d002a1a243458a810ca2219c03c8a430292055c0a88a1b1446037420f8a4b09e60e9a00ac027146608040288009147a00a402386c90da62b1c329886700f2290c0a48151002a288c1e68a410cba10b41f34015804e28cc10080510b060052023c143001228f401484ef074d00360048a3d001a193c54086b0802b28cc52484cd0f6500360138a3300a2002451e811b14360804176802900ea219c12180791486288c0a480dd079a290410c8431001a0054196842d0dae1972013c0270a46280c032804716622902023c401008b14f452440278a460862012c0b1148100260048027148900260248a41004a28b400486bb0df213ac28885328013011c4f1804507aa290c0248a410a2210d40044025801200945dc8a4a804b01140248a410a22011c4f183d51486009451186b90d761be45a44025808e278c0248a41128a018c0128a3307de14a41444025808e278c00480dd02ca013452584e700c6012452085af0406009451d404d8842191a024c04713c60b6c1e580451489011e02381bb1489011e0238a33009a29041fe8a0300d6013a023c075008e01245164047808e00940044047801228ec0238a2d0386035c4f8824103be292c273817f14460a440ca404f809e29cc524404f85ae013606a8a0304c22a9a022c0450f7d01260b48218808b00240248a3b004a28b410581ff13c601fc51940258a160112004c027148a002451d805d004a0126106820300a500960248a4100ba0134511804f001228ec0138a4514360094525891f056a014e4f185171465009602e80491482002451d8025004e291450d86fb0836278c5d780530cfa28b202ec0491482002451d8025004e291450d83d5048e278a026c04d009f00940138a4509d6139c516822b149501360048a3b004e291450d80491482009448f89e3007a2b02024c009147600940138a45143625141e38049145a01345d78a330836292c15a83bf1445012602480091476009c52283b3143501260048a3b004a009c5228a1b128a1444289850d148228cc52483c7009a0e64331853d04c628b4511842d13c62a1430e804f0296036c15b80ce8013009c52280090057144419d8a40801325144a48009146600ac51680490a1608fc02681f703b629040358239140600c60fc82288057002451980250062278c0138a45041600aa018c03d07aa05c45a2402b804a00ac2f68a4a8057286c0188a970dea009c5b18a448013009c5228a1b005628b40ff805d13c601440628009000e010c4f881ad149600c433d80cd03d2034412680c9140506b62f68024818b00ac5168027148a07fc2758a1b018a292c3858030818b009c52280250a0e106c1da83c7148205a4058405d80ba0092015c025004e29140158205018900ae024850b03b625140ee83f7111e27c45d88a4b004a009c5228a1b005603164f1805d87aa2c92015c4e700a200ac29c81eb0de61be415b80cd0ca207a403c80d1049a05240a58a03144606b40624025804e291450d8945148601744f1802514820a3c51d833b079228b40248bb1009a292c51984e7040a1bf21e4c027148a0094520833b148601744f18a1b09d6082c1e486fd14650f2602e802514822a9c13082188677144c2868a330dc62922147c0251482009c5228a4300ba278c50d820d067628b40238b7f051e28cc28682b71492098c542433b804e2914521805d13c608340128a41143625140268a3316ca0fe2012ca1b00ba278c0138a45004a28ec123c20d16ca014a012c027148a144450d8a4300ba278c0ac8025128a091c51680491762292c273841716162e1c1028a23146601bc0fb424782b20cea02eca4300ba28b41238a41004e291428884eb14360ecc51d8b1b004e2914288803d0d722e0c51143b384122dfa123c03d0796149a057ca911465017602e8a41079602ba02ec8c9148e142c01e81db044e009c522851100b902be464803d0a1607744478baf1532127c1fa85ad015d08ae20d8bae804f009c50181bb13c60b6c0634229880229220ddc027032b01d410c40c787fa2902013c0c700c201ac4f18a33004e05f60ca8a2c818f031c516817d13c60656336822882fb01241eb899a818f031c2918a3281e317ac51d4069887a28ea013c1bb13c607f401384fd000e01a40368a231482313c52183d3164e2c641da8a1b149610440a580db01e1050e2c38a46818f05a452281bb13c607f406383c91482050c216865d0dba1a3438d80d7049a2b9c4f8414382d229140dd89e303fa009c06383c914820f4c5218c4f144605f450d80dd00a225144a4822b0c9a035c03c89f1029210bc0ca8aef02860dec538422b82d229140dd89e303fa031c1e48a4114c2022c114c0d713e105f60b48a450376278c0fe80271486313c511805101ca2cec0ac864f0c9a2b3c54b842d0062)) (q (ReplayFast.packedGroup 6 0x46c1d6863882d30d1c0f2410f825e043a09ac09d02d1049622e83bc821f0494010408b824a03cc0bb4079813a024c23d807880db117c06a8c3702561a8409a8b0300da11e4010808b00f1004e2b682570931001e0098007021d05be01c872e82db0bf4073822282d71a4c1a3835f042e0a3425541698146008207cc40901f1005609080f30029009e42d8433004d059e2d981668207040c0bb415181b612040798b5881ab0d6c14e40cd88ee23ba013c85b019a035441b81690f3e05443108027108905460d5885d06c626bc0f0815082d3216c428849b096a05ac3108169097905ae42d8763019a214406a883702d606ac42e8363071a1b0432d84b50c62037c056885710fe1dda0b5c34b06921ddc05487e481ab09c4066c80110b603341af816b0f3e03540b6885d0a9e19dc338869f0d7e040405085b3063a21141c3846b0a8a0bb42fe416d90b62ce4428416b90a2216c25a80d50c8605a6235884481ab18c442d40cd900220dc066879f02d221740e080d482d320dc40080cd0f3e216c5588567076e035613987e4819b216c0668850817703540d285b30cee19c4276869f0d7e159c05d40d586c20bdc08a81a50cee19d4338869f0d561afc06a4069893a01a2064c0c90c7900fe1ad803e82cb0d6401f408987561194044415d86ca0cf2026c04d044102ee05d825882b709e42cb4157935e0e2a0aac2f711a1054613787e4829b0ddc3148c028287304c0f8806f16b504ee1aa84908107127459b403f893a2f341c7803f06f6020c0458ad082670d1455a4073893a01ca06fc461027d033624d854a80ab2d9c25d83830c0a061c3168273086e173406f857900aa0a6c06640f981f207b2096c63517bd049e2058030823f17dc2a182250061046e2e385bd0061005e1ba84b9002e0b52084c2fd067d041604f80a50041005e00b81b481ef170c0e240f18aea00ba070c0ff0336140455e8329013e17040288021064e11a44dd81b081b70dfc02681b081af0d545fd40d585720b2a068c2170155017e1aa837500bd033e0298248819303243a0402986ea00a45ae40cd870612ec2b086a481932be439940738c6201ca063c49d1841031601d8021075e1092034c35b0b3602741c780a300d102c659180e10b2a0e7a057c11902cd003e24d800e815b12d424e84c081570d945fe40898a8a0f82041c4b500ff014c0da407b800a204203cc35b033901d631384ec80e711b40e54017802e0a42034c01703dd019600b824e80bf005c0ae405d802e0b6202cc01701ed014e00b813280a3005c093404f802e079a026c017039d012e00b81728093005c0824047802e04ea022c017021100ee00b8082806b005c03d4033802e0162018c0170095008600b80208057100c24481ec805311dc0da402788d6130a012c4b108b204fa011c077139d005e1e1873e80231274007c4b5087500365f58c1d0c2d00263188bda8007000c0048011147a278c0148a450ef6000c004800f147a003455d8a44802b0a940da4011801a002451e8003148a13a4008853716e629e437a86f3004600cc01a89f11502033450d8a2d04820e8c0ef8b8114960e741518413144628ec52182a102de2df4519401180062914289850d008a28ca006c00d0012000c5228011146608140ff820313c628b451d81f5007605c41e78703004900460068009147a000c52284e9002a00440078a2d0416278c0fa806502e21c1400b4011801a00540048a3d000629142748945002229cc524850d03ee010400bcb6b13e100560018a4514760aa41ff4011800629144a289490022001c035806500e6280c4f18a41041a28ec11f8015047200c200ac23f03ae076c14c84d109a609740f981c704d500360048a3d00062914274800d13c600a42aa800f800600ac522400d802a003c520800d1486000c5228009087228f2006c003148a0034519800f1482168c516851100ca2ccc50d8b25076628ea00ac003148a005451682091476005c5928a42802f00345198003148a00545168209147601fc50d800f148214440048a3d161e1b2456386b90c7e288a00ac00d0b4628ca007c0af001b00345168003148a003c1018a3b001228f42d28b2514820a7c521400f801e291c00688c91459003e0068a2d001e1694520400f801228f40018a450a2613a429b86f5150205ac4f886f3019a1c6c5d2867e801b000c52281ff001e1bd4006400f8006291400482c31479003600480891479000e00189e3001e286c006816d010a000c4f1800f143600e4006816d0e06280c1e880c6801b003c50d800d145a000c4f180271466002451e8a3b03f6005c521801507a229040ec805f144500560068a2d004e28cc51d81fb001e286c00189e30d0e005200bc00d145a009c5198a3b03f6000c4f1800f143600e41ec8ac1002b0b9c511400f804e28cc0068a2d001228f40078a3b03f6047a007c00d145a002451e85f3148602b43678709082a17ac5258295015500360068a430be6000c4f1800d14862e84511800f1436036c0048a3d006628ec0a6822d04a5003e00189e3001a290c1ec83f0801b000c4f18b79148200ec0138a33001228f40068bab010e286c525870d0d922b1c32e8b8302590036225800313c62de452080271466002451e8a3b001a10b4223865d0db22a54007839d1435003e20a844e801b003450d8a3b02b6) (ReplayFast.packedGroup 6 0x1dc4eb407981ae009c023837506aa10343428b5b019a06d2039c34b0302026c0b5881c80db05240c6844880af0bdc08a8361017202ea026c49d14ca010a025c34b168221fa021c047004e117c025802d107100e60238027186e048c61a402d808e009c22f804b007218940238027007200b461582748073011c013802d034e00b4023802708be015c07f895b080a066c55e813d10a607b41948043013e0134062810f00ce00e42ec86a080af1e842c687d700da188402b854300e60b7415e407388be172c1868131059a0de42fc84270b6101b64d486710d7e07843f340578b1a18841a082dd0fce190435f867113521e82026c50102ea2d5c04f810e8043128c082802102a2067201cc4a101fe101455e8457007205c40458177025e0412016c273001309bc0238027001216cc2e185cb005a01cc401885f0566154a016c047004e117c016804b8962031a016c047004e00242e580d508be032c03c802d05da0132016c047004e043c065817b117604dc022804a8013011c013806d0196011c01380d508be01e408781730012011c013806d01aa01e408786a108be05cc11b835b071e00b4092806702f60bb40be804d808a20e2025c7f50f22208c3db80b91305011600c87a0805b03ec07980568033207441781d901e900560958015181a2dd400c802d0626012c08e80fd085a01144468177006e1142023c015184a001200ac433103a012c138804b008e20e4026882f03a21e8400a885283a30bbc0f4404d86c601340cac7a1026b07444d4412b84de012a023c04b1072217c214834709522fd44178337008e16cc31084da809704ac612804b0fde04ac1568c25009604d402e8355182e0dc440f878b0036202209ac12b00e604d40958c2500961e2c4068aff03e504d609580a9184a012c40c412b809604a6002881c82470c9c4774103842e04d2025c10300e6200c08180730206012c42f84750fce085c42984a3017a07542d985b7105e0dec094830d032a0b9409180e10255012e081804b10a5040e21988030866040a0f9c4a9065e188457841db86be2264451410382060d7c3d088a303a319c435f81bd82421f3a081c1bd020618544014103820606f430a83550f4202e40c182730fce18cc184882f03a207ca0dec103106a02a441c87db15e2188439c87f68373085c0ea410382060f7c30a885e820720e4156883c80a311a41868129020601420cac1290a75061e1ba84a306aa29fc5ae86850429024e312809282570ca4095415186562c32095c105033903e606d89d88067151404483ab08ca03e41ed8067020a2ae401982be824f073428f4121868e0cd200ec5c300390236017857101e212dc2a28543024e023208fc96f0ae2101c18685c506fa2fd410381db0a8606f208dc34705f60ee207ac3470371036e57e8bd5033103160878c1b0041030e178836b03fd0306240811e811b170c22f8195005d005e1aa801681030bec046404785de011a01dc12b030e127c20284b9023615741f184f0801706d40d884810186030401d80c502ea07b4005808080a3036c07a817680970054025404d94be04a4186815108ee03ec2a88198802b140400a8121009a014200ac37f01b606d40798015090207f20d3c2d104e9054652f812902a105a63088a5102d10626021887a828f1894608411d81fa0d640c2827f06f208741584047823a069a022cc0d16ea00640168146806b011413f830700ca011c01a8189081d013e03285ab0b4e013c0c48035008a103a10ec2a7009d070e26a84d10ba500c639186250b8603c40178571038600c42a185f4843315c40e1421595d2001c30940cf819e08362be8b5a81c301ac619401789462d7400b819c81230d7c164404b964604845b383a9097618140c384a301c20c94048849307421354025420b862611a42d683dd0bae17e42ff8283043d08263aa87670b6e1d82101c3610845080613c8365063d031624f80c48247048c14241ff84f2078c118811d057501fe1bd807e83fb0ca40714153943228540a989d083f7077c37082aa83bf129c0ef41f9900a20c40f187d082d7196c0c9818f08e605aa0fbcbff15e90586226816083eb1ab457a41e78696079a0f9c6730b9d07c624e8008816308d405841ef896a2f5a0f5c2f5070d07a613c818a83cf064417d8b408163189c05983bb093a02c203ac5c300e902c625d83830c0a02c20b3c11902ce1462049caa305d2024c19941e586a62f7a0efc1190b6e119a0eec6250b761b920aec11902b905e63128178811b0d1c0e6808d06460a5a0edc5fd05ca0b8c29f823c82ab0d840aa41d98d7e075e33889a883a30db4301857a839f18b455b40938a5208f202bc057012503c631280f0829b0d4c0a641cb80c21c12032c37900c9069e1b081a680b3189402c802e838f0bf41a3838680b303c42b8805883871c8c2d580308193032437a41bd850e00c20d2c2cd042900f62b88030807300f401c8424826b02f40ea4093804204d40494079843a01e202cc059034906ee2d585430bfd069622a85c30c4a17d42a281a4835b101422a8c3e834b115420284b70b860c0c31282af14d211020cac445088204bc373411b88aa153422a85c70235029e1d780a707e505fe1a3819105de0a020bec29315220e220b8c171027905ce23c8b9a82e32fb44ad403387ca00ca08dc40500b2))) (q (q (ReplayFast.packedGroup 6 0x1efc5ed800080932104054826f14ce02443fe400f801e0e144238049009a1dc403287950c62211c5f081bf104e05fc421400f870a211c024804d0ee20a2c1b1862100ca1e545f081bf001e209c17780ae80cb019413787fc80cb153c33886bf02361efa024c0490f2a0d8c4d486710d7e04843df404f84b61e52024c847096a0124310875905fa00fc3b8804b90820d8c42380df0096210a01fc847093a01a401f8bdb0ffa209c01380bd013d0126423875900921dc401f882702d207c4013404986c60bf442384b5017e00d642080df1085007e0eb86bf0eb20d8403d8827184a1dc41a5838d0c42019423681bb108200d4321804f09be16fc060400180021dc41a583010406009a000c30106de009c2c780010ce21afc0904001830a00041b7858f0ce21afc409801f104e062c18d806b0f7d007e1b7858f0ce21afc32087df0cee1a7c08b81850092118c3fe88430172076c2268111063a007a000c36f0b1e19c435f86790e4210643088349104e1f7c00084af11060c643fe821b0f5d02d60f28827028204e2059c11905ee0582057c34b070e1b0432d88190322213204cc3b1076a06243214097812e0c0417f880a812f1edc17e87b0810302043a2875301de1d7a040c48d019a1db203ec12906c20202037c655108100266128008808b01f4042806707b500ee312811e80330064405834b0ed900661a3834f0edd002e03787650f9e0114138882f00161e84002881d05e20062005c005103a16ec42f836904e220e4016834700d61de435f81e70d4e2164429803b10b60f04089800a808b01bc3b287cf10060acc0228315105e001440e82f1012e1e840a18a2e812f1f3c40182b3008a0c544178365000a207417882790306030c05c885b034a09cc4b287e709561a740684045905e0d94002881d05e209e441c802d068e1de40f3806b0176216435f84690d4e0b1c08980450b66153442d85b7038a217a045c0d70fc101be045806f105e20e43d08005103a025c42d80f7013220e413787e700b7016c3e7409990be20e4002881d068e20bc17b835d10060e1c35f869b056606ca04bc09710be18940b340978b6e02ba045c63300de1e844178005103a0bcc0098779069e039c0c0827301161f9c06382711006085c10081cd0f9d022e13987e7000a207417080b30a322d9c59188030ace16cc05a811306ca07d419e406f80de022c4178367022a001440e827905e6026442f84ad04fa04cc33a85b30d56136c04b409984e220bc08a8367000a207413c82f3058219d4355809785660b1a045c08b1072001417b8019803220e2045c8230342001440388ff010307640e3406f83421884319806f104623fc0028157100d01be3108839000a20741a3808a801711a41bf800a80b7214c113838504ea001440e81090f42073403b82fd068e03cc36086c50d861a4c35186590d1e1994109820f0102036411780b706420c8c03782970ef203ac02d408180ee001440e81cd05fa04243d080f30d8a1a3c10782130d86199436086a30d26025c04d80990ef2016e2898847039a0bf41a3873d00662164076829702be020413d805b01922db2079c005103a220c0e3862106c615e442f40e990722fd442f8363000a04d440e40dd84de20e400280430ef21f9c04d87e7103a0c343e782fb024d035e04d877281ab1b5425f40cf819e1fd41b6883a819f0d8c1af8804819b03a440d40c78c06217a062c7b70f6a1da43d887cb032219a407a40bb82b630f408d408f8ea60bec3a5408b895a055203cc15300f2052c0ac8a2080f3277c0a789d280df0d2c0b6406b86ba07aa02fc35502590156226805480bb18d41a1405585fa03b40cf402984ca28e2011c36b017207dc4514021869a085c0e68487045d004e009805d00aa217a009c01300ba005e13888028027093401082d5016a0dd425c81b500be005c61d866100ba0d540c28255119a15840478197033a2ba423e829b072a1884415801303c61f12010c37500ba009c02380d704e209cc0148595119a12ec010874f0ece0824081874c8043008c1ba8271004e011c06b80290b2a2334252811300ba0084310806b01761fca035c0210c42008c13980d7004e01742b687390fb20be40fd87d50dd2031a010c021017a0d541ba8027008e035c014859504e609c4466847711ee01741a1818700661fea010c35506ea0174013804701ae00a42ca827304e2233423b88f7035e2d7406e8079004201bc15989f88047009c02380d700521654139807904e20dd402e8355119a11dc25d81af14fa2d7447b8805019e037401080bd00de07e401187d080532d6c05a8b2304e609c406b8027008e017403580290e9e1d9c10481b90e9901ae1aa8b5b04e60dd40da847711de2c8c13880d7004e011c02e88310fe61f6439c86210686061c019882480532d6c1ba8271036a11dc53e8ae700d6083459180d7004e017408c80290c42022c062802702320dd40da84a504e601742db82f90c221c743248467018e1ba439c87d4818f1ce43f140c5804e04641ba81b5094a2c8c138805d100a02ee2db82f90c221fb438e86e90c92119c3ff4029804e04645ad837504e206d423b8a7d15ce01ac10680b5164600a413980d700ba1734176808b013e1eb403b83110f5a1f4c5ea87ed039a2752045c1f901161f4204fc5b70ada075419184948117) (ReplayFast.packedGroup 6 0xca4029807f00f212042f180e305d6038408240238012005400d8013062e0dec01085450346008c0d880d3014a2ba2011c0090022005400d8013062e0dec0108545094602a406d827504c209dc3e74021801200945ab802300c210aa00dc009094602a406d80130022005400e80970002151401987cf146e041c0b78b57020a09d4033801a803b004400a8764803728d41fe89fb07f600a200ac0130085002600980150036002424e803880370054009801a802b0054002801100161d74009809700420074016810b13b900b60e58c330e0900761bd80210eba00943e78077005e00740168816803b01dc43c8c3b004e0dec0c2809d05a6007402985f303620c141c9402d95fa00b44ec402f8f9e01dc051804113b2205c016c1cd0fcd00960e58037170606c2010c8530b3612d424e826d01b60084009827504c202b40e487c6804706dc0d8847703320e7406940218042018c1ce87051555008625a8b29036a01841938622801f003c01d846f0001003e5fa8093001e09a441c8093103a1de40498021125a006407388030f4200b442d802500aa067c33988590896000432d88530466008a016cab70c423162012c8030eca160442d40218eca2ce43ae401f80fa1e8200ec07710f221dc1208245047609ac13b401b800a010a00bc047004d003600d8007825209cc00387e7069a1f3c0e6801704e20074145801f04961a641c886910ce2002c0108779032611c455987a11872099c00640218276002a00fc095013629fc3bc401d8fce1f3c00b876500ee007400987a10172001440e81cd069a06a406c896b049500763b287790136007a006c9e9179e2f4c5c089eb13de08144e5400784e2008400980cb001a02f400e875d04e6009403b80070fc200b43cb4007800e2f42016c01d0eba09cc00680210026009403b80bd0d8e07041db86770ace196434f80d901a202545e8885512de20aa012c7a7004a1dfa010c021002a1f12012c7c503820edc16f87c880430074139800d0eba00543f0808b0ee6007e1a8812901ce0734108401d84e618543f08005102e1f140e6800d04e202f400e801306aa132406589f6803b003405e82730c2a1f840028817069a1f140e682170116092c34886710d3602ac050882b10aa074c0e787971146009a006c01b002d001e0a289cc8007000c03a84590c4e170c5ed801f02e601c457c86e68007016407b800d0b86000c0128021096e03c4312814702f2309c06588d5064e00b400e800715162a3416289f4803b00741c789f309461d7403e878901da1e6a016c78f00fa1d5200ec10d010227ca006c025004212dc19c85c308be00b4312814702f2023406588d5001a04dc00e85f513fa27e406282051206021c4e64025867220e2011c179001500860188021060e002a010c625184e0c9c198802f0e46170c01085f701e20862010c51d09f600f200fc4b101a9006e57d8000802b2be4000400f812e023c3ab40018002211c00a801b001e1dc402e81ef102606444214015803e204c00a801b001e1dc41a780e7031e09cc04d87de802b00543ac401f803e210c00d800f0ee200543ac84cb04e61f7a00fc01f03ca18d4423401f908e18d40a6884708a6209c3ca884906a621142db831102022da43fe401b8036199c3388847002a008c3a8805d0e8e008419c8235003e009a010c015108e017401040238036204c42386670ce200940118311108e01742168635002a1df40f2878d01690096013884708b21312011c231098e209c11a884880431d1c12d875a8037003c3b880210036210c00a875905160c2c03682ff0f7d008600d86670ce2211c11a81ef009e212200dc6670d4e19c44238015104e1d6401081ef00361e541608848804300543ac82f3001e1dc41a7884710860e6c42280251081006e0f782cf03560ce42d98027078a05743c240158c2a211a007c001001e128c5ae80e514fa025400a80a90fba01ec1aa863304e22f7c3fd87bd104e0bc413c8020802b0004009800f0946020c5ec805f0c6a02a44138bdb004e212400a85b70006070c26185e30bbe2fe41b98085123228dc3d587a50efa15b40114001800220ca007c001106609c43fc88470106212442380130f2618dc24e805f17b6209c00d80268003211c0008235104e003c3b8834b006a00fc3ae804908c2116401380b3107d0126423806f000100fe423846d00dd00d60008b39108d003e00787fd0002211c59c8001108e0ab411a88270c4e02c43ae80570f2900c622c8030803f08c4413400f801e00060008848801f06ac42340018f7e00043ef8a6f108e0e14007804d0ee2007c3ca84b517c200d44d18826803f003c0a480010fbe29bc1b189a9038219c43fe86bf0c82048403582ed003e204a007c0010fbe0d8c3ac83010c821afc338804f00021f7c1b1875906021904360865b0d7e1b7c03b8085108e12d401a8771093a003c53a80f8806b211c30f8034801f211c318849d0dd205944218bdb104e077c0134001908e0e14024862100021e543df800f0ee200243ac8301007d003e42380010f2a12d400787590602012a007c84700021e5425a846d027e2102000c00f0092204c1ab860b0c420d8c423826f0ffa153c33886bf0002299c1c3884105da158c3df830100d61d64413846d059a06ec1f6820b0131000602483850c42211c24e80090eb2)) (q (ReplayFast.packedGroup 3 0x6f4360865b031e039401588468013002400181ad002e1de4002885f0fce20e4401821700e60c3a004c0510007001c002881d1072000c3b288590016003c17e80ed00121de40c88c3b0cd6009c332844d00250026004800e8007002c0028859103a000c06e800500861de406787cf03ce20e2007c005001e1e8442c881d0ef2000c42f81910cce19c42a7800b01d2200a007c83900860052001c003001a20e2001c00b000600441c2800f004e011c00ac01f0ec900460ee800d000a010c007800a8013004400280088027058c3e74009803a000400480150036004c18b837b0042128c2a281a30ba2008c5ab838f014a) (q (ReplayFast.packedGroup 2 0x65440e4009801a0d841af835d001216ec5fa878e801b1634001838080131e1c3f9800384d2003441c800300121f9c02d87648007002442985630006029c000854508ca02241d580448013002413780090006003c04a88530ac624dc000400f819e00240018469000a06b400b80190ef2207441c88530ac6) (ReplayFast.packedGroup 1 0x28003000e0002001c4c30005001e2358002800b18c4001c0071072002c00480050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17618 : (runProg 6 (evenMask 217) (s17618,get4 s17618 0) p17618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h40 h62 h72 h80 h84 h88 h103 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u38 := (R u40 (R u39 (R u8 Z2034 8) 39) 40)
  have u36 := (R u40 (R u39 (R u8 Z2037 8) 39) 40)
  have u48 := (R u40 (R u39 (R u8 Z2039 8) 39) 40)
  have u56 := (R u40 (R u39 (R u8 Z2040 8) 39) 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s17618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5575 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z997,(R (R Z7078 u16 16) u80 80),Z997,Z997⟩,(R u39 Z1996 39),Z3105⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z5980,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R u93 Z1286 93),(R u109 Z2318 109),Z3493⟩,⟨⟨Z499,Z6228,Z499,Z499⟩,Z1430,(R u113 Z2553 113),Z3818⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6508,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1594 93),(R u120 (R u88 Z2870 88) 120),(R (R Z5203 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5653 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R (R Z7300 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2182,Z3264⟩,⟨⟨Z283,Z6032,Z283,Z283⟩,Z1345,(R u109 Z2362 109),Z3542⟩,⟨⟨Z539,(R (R Z6294 u16 16) u80 80),Z539,Z539⟩,(R u29 Z1474 29),(R u113 Z2604 113),Z3885⟩,⟨⟨Z724,Z6576,Z724,Z724⟩,(R u113 (R u65 Z1705 65) 113),(R Z2970 u60 60),(R (R (R Z5305 u48 48) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5759 u36 36) u38 38) u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1133 88),(R (R Z7459 u16 16) u80 80),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2236,Z3324⟩,⟨⟨Z340,(R (R Z6110 u16 16) u80 80),Z340,Z340⟩,Z1374,(R (R Z2485 u80 80) u104 104),Z3615⟩,⟨⟨Z561,(R (R Z6340 u16 16) u80 80),Z561,Z561⟩,(R u93 Z1497 93),(R u120 Z2660 120),(R (R (R Z4703 u48 48) u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6666,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1814 u103 103),(R u124 Z3030 124),(R (R Z5381 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5874,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u88 Z1180 88),(R u124 Z2280 124),Z3422⟩,⟨⟨(R u65 Z447 65),Z6158,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1407,(R u113 Z2521 113),Z3719⟩,⟨⟨(R Z588 u16 16),Z6396,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u29 Z1556 29),(R u120 Z2773 120),(R Z5042 u48 48)⟩,⟨⟨Z936,(R (R Z6787 u16 16) u80 80),Z936,Z936⟩,(R Z1870 u104 104),(R u124 Z3087 124),(R (R Z5476 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5596 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,Z7084,Z1004,Z1004⟩,(R u109 Z2116 109),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u1 Z195 1),Z5992,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1304,(R u109 Z2322 109),Z3500⟩,⟨⟨Z503,Z6252,Z503,Z503⟩,Z1445,(R u113 Z2557 113),Z3847⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6518,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R Z1628 u24 24),(R u120 (R u88 Z2881 88) 120),(R Z5242 u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5671 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1102,(R (R Z7400 u16 16) u80 80),Z1102,Z1102⟩,Z2186,(R u124 Z3297 124)⟩,⟨⟨Z293,Z6052,Z293,Z293⟩,Z1352,(R u45 Z2395 45),Z3574⟩,⟨⟨Z544,(R (R Z6306 u16 16) u80 80),Z544,Z544⟩,(R u93 Z1485 93),(R u113 Z2614 113),(R Z4236 u48 48)⟩,⟨⟨(R Z748 u16 16),Z6586,(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1736 u36 36),(R u124 Z2986 124),(R (R Z5322 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5788 u36 36) u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,(R (R Z7484 u16 16) u80 80),Z1140,Z1140⟩,Z2240,Z3333⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6118,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1382,(R u49 Z2491 49),Z3632⟩,⟨⟨Z565,(R (R Z6344 u16 16) u80 80),Z565,Z565⟩,(R u29 Z1502 29),(R u49 Z2694 49),(R Z4932 u48 48)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6692,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1847,(R u124 Z3034 124),(R (R Z5389 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5956,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1190,(R u124 Z2284 124),Z3452⟩,⟨⟨Z472,(R (R Z6176 u16 16) u80 80),Z472,Z472⟩,Z1411,(R u49 Z2525 49),Z3732⟩,⟨⟨Z599,Z6412,Z599,Z599⟩,(R u29 Z1566 29),Z2802,(R (R Z5083 u48 48) u84 84)⟩,⟨⟨Z959,(R (R Z6932 u16 16) u80 80),Z959,Z959⟩,Z1957,(R u124 Z3092 124),(R Z5502 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5612 u36 36) u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1014 u24 24),Z7122,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z2136,Z3234⟩,⟨⟨(R u65 Z233 65),Z6008,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1322,(R u109 Z2326 109),Z3527⟩,⟨⟨Z511,Z6266,Z511,Z511⟩,(R u124 Z1452 124),(R u49 Z2578 49),Z3861⟩,⟨⟨(R Z694 u16 16),Z6536,(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z1632 u16 16) u24 24),(R u49 Z2902 49),(R Z5263 u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5701 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1117 u24 24),(R (R Z7417 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2198,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R Z297 u72 72),Z6074,(R Z297 u72 72),(R Z297 u72 72)⟩,Z1356,(R u109 Z2409 109),Z3582⟩,⟨⟨Z548,(R (R Z6314 u16 16) u80 80),Z548,Z548⟩,(R u93 Z1489 93),Z2628,(R (R (R Z4582 u36 36) u62 62) u126 126)⟩,⟨⟨(R Z771 u80 80),Z6596,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1759,(R Z2997 u126 126),(R (R Z5347 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5805 u38 38) u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1166,(R (R (R Z2268 u36 36) u48 48) u60 60),Z3357⟩,⟨⟨(R u8 Z354 8),Z6130,(R u8 Z354 8),(R u8 Z354 8)⟩,Z1388,(R u113 Z2506 113),Z3639⟩,⟨⟨Z573,Z6360,Z573,Z573⟩,(R u29 Z1508 29),Z2731,(R Z4981 u36 36)⟩,⟨⟨Z907,(R (R Z6749 u16 16) u80 80),Z907,Z907⟩,Z1854,Z3044,(R (R Z5411 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5964,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 (R u88 Z1236 88) 120),(R u45 Z2297 45),Z3460⟩,⟨⟨Z483,Z6196,Z483,Z483⟩,Z1415,(R u49 Z2529 49),Z3767⟩,⟨⟨Z611,Z6428,Z611,Z611⟩,(R u93 Z1580 93),(R u120 Z2815 120),(R (R (R Z5155 u36 36) u62 62) u126 126)⟩,⟨⟨(R Z983 u84 84),(R (R Z6944 u16 16) u80 80),(R Z983 u84 84),(R Z983 u84 84)⟩,(R Z1972 u104 104),(R u124 Z3097 124),Z5526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5623 u38 38) u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1057 29),(R (R Z7195 u16 16) u80 80),(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z2156,Z3259⟩,⟨⟨(R u8 Z259 8),Z6018,(R u8 Z259 8),(R u8 Z259 8)⟩,Z1335,(R u109 Z2356 109),Z3533⟩,⟨⟨Z522,Z6278,Z522,Z522⟩,(R u29 Z1468 29),(R u49 Z2590 49),Z3880⟩,⟨⟨(R Z719 u80 80),Z6556,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2934 113),Z5292⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5745 u48 48) u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1122 88),(R (R Z7440 u16 16) u80 80),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2223,Z3317⟩,⟨⟨(R u8 Z308 8),Z6090,(R u8 Z308 8),(R u8 Z308 8)⟩,Z1362,(R u109 Z2421 109),Z3594⟩,⟨⟨Z556,(R (R Z6328 u16 16) u80 80),Z556,Z556⟩,(R u93 Z1493 93),(R (R Z2652 u36 36) u60 60),Z4649⟩,⟨⟨Z776,Z6656,Z776,Z776⟩,Z1765,(R Z3023 u60 60),(R (R (R Z5373 u36 36) u38 38) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5845 u48 48) u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1172 u24 24),(R u124 Z2274 124),Z3395⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z6142,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,Z1394,(R u113 Z2512 113),Z3647⟩,⟨⟨Z580,Z6376,Z580,Z580⟩,(R u93 Z1532 93),(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z5019 u36 36) u62 62) u126 126)⟩,⟨⟨(R Z931 u84 84),(R (R Z6779 u16 16) u80 80),(R Z931 u84 84),(R Z931 u84 84)⟩,Z1864,(R u124 Z3082 124),(R Z5449 u48 48)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5972 u16 16) u80 80),(R Z165 u36 36),(R Z165 u36 36)⟩,(R u29 Z1255 29),(R u109 Z2314 109),Z3465⟩,⟨⟨Z492,Z6220,Z492,Z492⟩,Z1421,(R u113 Z2549 113),Z3799⟩,⟨⟨Z615,Z6440,Z615,Z615⟩,(R u93 Z1590 93),(R u120 Z2822 120),(R (R (R Z5185 u48 48) u62 62) u126 126)⟩,⟨⟨Z988,(R (R Z7069 u16 16) u80 80),Z988,Z988⟩,(R Z1976 u104 104),(R u124 Z3101 124),(R (R Z5542 u36 36) u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5579 u48 48) u62 62) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z998,(R (R Z7080 u16 16) u80 80),Z998,Z998⟩,(R u45 Z2084 45),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z191 u84 84),Z5986,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u93 Z1287 93),(R u109 Z2319 109),Z3495⟩,⟨⟨Z500,(R (R Z6234 u16 16) u80 80),Z500,Z500⟩,(R Z1437 u60 60),(R u113 Z2554 113),Z3823⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6510,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u93 Z1595 93),(R u120 (R u88 Z2873 88) 120),(R Z5217 u48 48)⟩⟩,⟨⟨⟨Z35,(R Z5658 u48 48),Z35,Z35⟩,⟨(R u93 Z1083 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2183,(R (R (R (R Z3285 u48 48) u56 56) u60 60) u62 62)⟩,⟨⟨Z290,Z6034,Z290,Z290⟩,Z1347,(R u109 Z2364 109),Z3564⟩,⟨⟨Z541,(R (R Z6296 u16 16) u80 80),Z541,Z541⟩,(R u29 Z1477 29),(R u113 Z2605 113),Z3888⟩,⟨⟨Z741,Z6578,Z741,Z741⟩,(R (R Z1733 u36 36) u38 38),(R (R Z2972 u60 60) u62 62),(R Z5306 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5772 u36 36) u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1134 88),(R (R Z7472 u16 16) u80 80),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2237,Z3326⟩,⟨⟨Z343,(R (R Z6112 u16 16) u80 80),Z343,Z343⟩,Z1378,(R (R Z2486 u80 80) u104 104),Z3616⟩,⟨⟨Z562,(R (R Z6341 u16 16) u80 80),Z562,Z562⟩,(R u93 Z1498 93),(R u124 (R u120 Z2665 120) 124),(R (R (R Z4704 u48 48) u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6668,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1815,(R u124 Z3031 124),(R (R Z5384 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5938,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u88 Z1181 88),Z2281,Z3430⟩,⟨⟨Z455,Z6162,Z455,Z455⟩,Z1408,Z2522,Z3722⟩,⟨⟨(R Z591 u16 16),Z6406,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u29 Z1557 29),(R u120 Z2776 120),(R (R Z5045 u62 62) u126 126)⟩,⟨⟨Z941,(R (R Z6791 u16 16) u80 80),Z941,Z941⟩,(R u109 Z1905 109),(R u124 Z3088 124),(R Z5489 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5603 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,Z7093,Z1005,Z1005⟩,(R u109 Z2121 109),Z3211⟩,⟨⟨(R u65 Z221 65),Z5996,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1307,(R u109 Z2323 109),Z3505⟩,⟨⟨Z504,Z6254,Z504,Z504⟩,(R u124 Z1446 124),(R u113 Z2558 113),Z3848⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6520,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R Z1629 u16 16),(R u120 (R u88 Z2884 88) 120),(R (R Z5245 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5675 u38 38) u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1113,(R (R Z7405 u16 16) u80 80),Z1113,Z1113⟩,Z2188,(R u120 Z3298 120)⟩,⟨⟨(R Z294 u72 72),Z6060,(R Z294 u72 72),(R Z294 u72 72)⟩,Z1353,(R u45 (R u39 Z2396 39) 45),Z3575⟩,⟨⟨Z545,(R (R Z6308 u16 16) u80 80),Z545,Z545⟩,(R u93 Z1486 93),(R u113 Z2615 113),(R (R Z4274 u36 36) u84 84)⟩,⟨⟨Z750,Z6588,Z750,Z750⟩,Z1749,(R u124 Z2987 124),(R (R Z5330 u36 36) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5797 u38 38) u48 48),Z88,Z88⟩,⟨Z1146,(R (R Z7486 u16 16) u80 80),Z1146,Z1146⟩,Z2242,Z3337⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6120,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z1383,(R u49 Z2492 49),Z3633⟩,⟨⟨Z567,(R (R Z6348 u16 16) u80 80),Z567,Z567⟩,(R u29 Z1503 29),(R u113 Z2708 113),(R (R Z4947 u48 48) u84 84)⟩,⟨⟨Z883,(R (R Z6716 u16 16) u80 80),Z883,Z883⟩,Z1848,(R u124 Z3035 124),(R (R Z5398 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5958,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1193,(R u124 Z2285 124),Z3454⟩,⟨⟨Z473,Z6180,Z473,Z473⟩,Z1412,(R u49 Z2526 49),Z3756⟩,⟨⟨Z600,Z6414,Z600,Z600⟩,(R u29 Z1567 29),Z2805,(R Z5097 u48 48)⟩,⟨⟨Z960,(R (R Z6933 u16 16) u80 80),Z960,Z960⟩,Z1968,(R u124 Z3093 124),(R Z5511 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5615 u36 36) u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1015 u24 24),Z7127,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z2150,Z3235⟩,⟨⟨Z244,Z6012,Z244,Z244⟩,Z1323,(R u109 Z2328 109),Z3528⟩,⟨⟨Z512,Z6270,Z512,Z512⟩,(R u124 Z1455 124),(R u49 Z2579 49),Z3866⟩,⟨⟨(R Z695 u16 16),Z6544,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u88 Z1650 88),(R u49 Z2908 49),(R (R Z5268 u36 36) u38 38)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5715 u36 36) u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1118 u24 24),(R (R Z7421 u16 16) u80 80),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2199,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨(R Z299 u72 72),Z6080,(R Z299 u72 72),(R Z299 u72 72)⟩,Z1357,(R u109 Z2411 109),Z3589⟩,⟨⟨Z550,(R (R Z6316 u16 16) u80 80),Z550,Z550⟩,(R u93 Z1490 93),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z4583 u36 36) u62 62) u126 126)⟩,⟨⟨(R Z772 u80 80),Z6632,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1761,Z2999,(R (R Z5353 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5809 u38 38) u48 48) u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1167,Z2269,Z3359⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z6132,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,Z1390,(R u113 Z2507 113),Z3641⟩,⟨⟨Z574,Z6362,Z574,Z574⟩,(R u93 Z1527 93),Z2734,(R Z4986 u48 48)⟩,⟨⟨Z908,(R (R Z6764 u16 16) u80 80),Z908,Z908⟩,Z1858,Z3051,(R Z5426 u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5966,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 (R u88 Z1242 88) 120),(R u45 Z2300 45),Z3462⟩,⟨⟨Z486,Z6200,Z486,Z486⟩,Z1416,(R u49 Z2530 49),Z3793⟩,⟨⟨(R Z612 u80 80),Z6432,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u93 Z1581 93),(R u120 Z2817 120),(R (R Z5160 u38 38) u48 48)⟩,⟨⟨(R Z984 u84 84),(R (R Z7038 u16 16) u80 80),(R Z984 u84 84),(R Z984 u84 84)⟩,(R Z1973 u104 104),(R u124 Z3098 124),(R Z5527 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5633 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2176,Z3260⟩,⟨⟨(R u8 Z261 8),Z6020,(R u8 Z261 8),(R u8 Z261 8)⟩,Z1336,(R u109 Z2357 109),Z3536⟩,⟨⟨Z524,Z6282,Z524,Z524⟩,(R u29 Z1469 29),(R u49 Z2591 49),Z3881⟩,⟨⟨(R Z720 u80 80),Z6562,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u113 (R u65 Z1695 65) 113),Z2942,(R Z5293 u48 48)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5746 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1124 88),(R (R Z7442 u16 16) u80 80),(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z2224,Z3318⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z6094,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,Z1368,(R u109 Z2424 109),Z3595⟩,⟨⟨Z557,(R (R Z6330 u16 16) u80 80),Z557,Z557⟩,(R u93 Z1494 93),(R (R (R Z2653 u36 36) u56 56) u60 60),Z4689⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6658,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1789 u36 36),(R u124 Z3026 124),(R (R Z5376 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5855 u48 48) u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1173 u24 24),(R u124 Z2276 124),Z3397⟩,⟨⟨(R u1 Z408 1),Z6146,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1395,(R u113 Z2513 113),Z3649⟩,⟨⟨Z581,Z6378,Z581,Z581⟩,(R u93 Z1534 93),(R (R (R Z2760 u38 38) u56 56) u62 62),(R Z5020 u36 36)⟩,⟨⟨(R Z932 u84 84),(R (R Z6780 u16 16) u80 80),(R Z932 u84 84),(R Z932 u84 84)⟩,(R Z1865 u104 104),(R u124 Z3084 124),(R (R Z5462 u62 62) u126 126)⟩⟩,⟨⟨⟨Z182,Z5974,Z182,Z182⟩,(R u29 Z1260 29),(R u109 Z2315 109),Z3488⟩,⟨⟨Z496,Z6222,Z496,Z496⟩,Z1424,(R u113 Z2550 113),Z3800⟩,⟨⟨(R Z616 u80 80),Z6444,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u93 Z1591 93),Z2828,(R Z5186 u48 48)⟩,⟨⟨Z991,(R (R Z7071 u16 16) u80 80),Z991,Z991⟩,(R u40 (R u39 Z1983 39) 40),(R u124 Z3102 124),(R (R Z5546 u36 36) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5580 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R (R Z7081 u16 16) u80 80),Z999,Z999⟩,(R u109 Z2110 109),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z5988,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,(R u93 Z1292 93),(R u109 Z2320 109),Z3496⟩,⟨⟨Z501,(R (R Z6236 u16 16) u80 80),Z501,Z501⟩,Z1442,(R u113 Z2555 113),Z3830⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6512,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1606,(R u120 (R u88 Z2875 88) 120),(R Z5225 u36 36)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5667 u36 36) u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,Z7321,Z1091,Z1091⟩,Z2184,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z291,Z6036,Z291,Z291⟩,Z1348,Z2382,Z3566⟩,⟨⟨Z542,(R (R Z6298 u16 16) u80 80),Z542,Z542⟩,(R u29 Z1483 29),(R u113 Z2612 113),Z4165⟩,⟨⟨(R Z745 u16 16),Z6580,(R Z745 u16 16),(R Z745 u16 16)⟩,(R (R Z1734 u36 36) u38 38),(R u124 Z2975 124),(R (R Z5317 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5777 u36 36) u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1135 88),(R (R Z7477 u16 16) u80 80),(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z2238,Z3327⟩,⟨⟨(R Z347 u72 72),Z6114,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1380,(R (R Z2487 u80 80) u104 104),Z3617⟩,⟨⟨Z563,(R (R Z6342 u16 16) u80 80),Z563,Z563⟩,(R u93 Z1499 93),(R u124 (R u120 Z2671 120) 124),(R Z4916 u48 48)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6676,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1817 u103 103),(R u124 Z3032 124),(R (R (R Z5385 u38 38) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5946,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u88 Z1184 88),(R u124 Z2282 124),Z3434⟩,⟨⟨Z459,Z6170,Z459,Z459⟩,Z1409,(R u49 Z2523 49),Z3726⟩,⟨⟨Z593,Z6407,Z593,Z593⟩,(R u29 Z1564 29),(R Z2785 u126 126),(R (R (R Z5049 u48 48) u62 62) u126 126)⟩,⟨⟨Z953,Z6838,Z953,Z953⟩,(R u109 Z1906 109),(R u124 Z3090 124),(R (R Z5497 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5606 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1009,Z7096,Z1009,Z1009⟩,(R u109 Z2122 109),Z3216⟩,⟨⟨(R u65 Z226 65),Z6002,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1315,(R u109 Z2324 109),Z3506⟩,⟨⟨Z508,Z6256,Z508,Z508⟩,(R u124 Z1449 124),(R u49 Z2576 49),Z3854⟩,⟨⟨Z671,Z6524,Z671,Z671⟩,(R (R Z1630 u16 16) u24 24),(R u120 (R Z2887 u104 104) 120),(R Z5248 u36 36)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5697,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R (R Z7409 u16 16) u80 80),Z1114,Z1114⟩,Z2189,(R u120 Z3299 120)⟩,⟨⟨(R Z295 u72 72),Z6062,(R Z295 u72 72),(R Z295 u72 72)⟩,Z1354,(R u45 (R u39 Z2397 39) 45),Z3577⟩,⟨⟨Z546,(R (R Z6310 u16 16) u80 80),Z546,Z546⟩,(R u93 Z1487 93),(R u113 Z2616 113),Z4345⟩,⟨⟨Z767,Z6592,Z767,Z767⟩,Z1755,(R u124 Z2988 124),(R (R Z5335 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5800 u38 38) u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,Z7587,Z1148,Z1148⟩,Z2246,Z3351⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z6126,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,Z1384,(R u49 Z2499 49),Z3635⟩,⟨⟨Z568,Z6352,Z568,Z568⟩,(R u29 Z1505 29),(R u113 Z2719 113),(R Z4961 u48 48)⟩,⟨⟨Z894,(R (R Z6733 u16 16) u80 80),Z894,Z894⟩,Z1852,Z3038,(R (R Z5403 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5960,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1200,(R u124 Z2287 124),Z3455⟩,⟨⟨Z475,Z6192,Z475,Z475⟩,Z1413,(R u49 Z2527 49),Z3763⟩,⟨⟨Z605,Z6424,Z605,Z605⟩,(R u29 Z1568 29),(R u39 Z2807 39),(R Z5122 u48 48)⟩,⟨⟨Z979,(R (R Z6935 u16 16) u80 80),Z979,Z979⟩,Z1969,(R u124 Z3094 124),(R Z5516 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5616 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R Z7173 u16 16) u80 80),Z1042,Z1042⟩,Z2151,Z3237⟩,⟨⟨Z247,Z6014,Z247,Z247⟩,Z1327,Z2329,Z3530⟩,⟨⟨Z518,Z6272,Z518,Z518⟩,(R u124 Z1458 124),(R u49 Z2588 49),Z3868⟩,⟨⟨Z714,Z6548,Z714,Z714⟩,(R Z1655 u80 80),(R u113 Z2921 113),(R (R (R Z5275 u36 36) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5723 u38 38) u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1119 u24 24),(R (R Z7435 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2209,(R u124 Z3309 124)⟩,⟨⟨Z300,Z6084,Z300,Z300⟩,Z1359,(R u109 Z2412 109),Z3591⟩,⟨⟨Z551,(R (R Z6322 u16 16) u80 80),Z551,Z551⟩,(R u93 Z1491 93),(R (R Z2650 u56 56) u60 60),(R (R (R Z4584 u36 36) u62 62) u126 126)⟩,⟨⟨(R Z773 u80 80),Z6644,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1762,Z3012,(R (R Z5358 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5810 u38 38) u48 48),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1169 u24 24),(R u124 Z2271 124),Z3392⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z6134,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,Z1391,(R u113 Z2508 113),Z3642⟩,⟨⟨Z575,Z6366,Z575,Z575⟩,(R u93 Z1529 93),(R (R (R Z2755 u38 38) u56 56) u62 62),(R Z4997 u48 48)⟩,⟨⟨Z927,Z6765,Z927,Z927⟩,Z1859,(R u124 Z3079 124),(R Z5438 u48 48)⟩⟩,⟨⟨⟨Z141,Z5968,Z141,Z141⟩,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u45 Z2304 45),Z3463⟩,⟨⟨Z489,Z6208,Z489,Z489⟩,Z1418,(R u49 Z2531 49),Z3794⟩,⟨⟨(R Z613 u80 80),Z6434,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u93 Z1582 93),(R u120 Z2818 120),(R Z5173 u48 48)⟩,⟨⟨(R Z985 u84 84),(R (R Z7053 u16 16) u80 80),(R Z985 u84 84),(R Z985 u84 84)⟩,(R Z1974 u104 104),(R u124 Z3099 124),(R Z5537 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5645 u48 48) u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2177,Z3261⟩,⟨⟨Z281,Z6022,Z281,Z281⟩,Z1343,(R u109 Z2359 109),Z3538⟩,⟨⟨Z531,Z6284,Z531,Z531⟩,(R u29 Z1470 29),(R u113 Z2602 113),Z3883⟩,⟨⟨(R Z721 u80 80),Z6564,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2968 u60 60) u62 62),(R Z5298 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5752 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1125 88),(R (R Z7451 u16 16) u80 80),(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z2225,Z3319⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z6102,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,Z1369,(R Z2482 u104 104),Z3613⟩,⟨⟨Z559,(R (R Z6334 u16 16) u80 80),Z559,Z559⟩,(R u93 Z1495 93),(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z4701 u48 48) u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6660,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1800,(R u124 Z3028 124),(R (R (R Z5377 u36 36) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5862 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u88 Z1175 88),Z2277,Z3412⟩,⟨⟨(R u65 Z434 65),Z6148,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1396,(R u113 Z2514 113),Z3651⟩,⟨⟨Z585,Z6388,Z585,Z585⟩,(R u29 Z1554 29),(R u120 Z2763 120),(R (R (R Z5027 u38 38) u62 62) u126 126)⟩,⟨⟨(R Z933 u84 84),(R (R Z6782 u16 16) u80 80),(R Z933 u84 84),(R Z933 u84 84)⟩,(R Z1867 u104 104),(R u124 Z3085 124),(R (R Z5468 u36 36) u48 48)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5976,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,(R u29 Z1267 29),(R u109 Z2316 109),Z3489⟩,⟨⟨Z497,Z6224,Z497,Z497⟩,Z1425,(R u113 Z2551 113),Z3811⟩,⟨⟨(R Z617 u80 80),Z6496,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u93 Z1592 93),Z2831,(R (R Z5198 u36 36) u84 84)⟩,⟨⟨Z992,(R (R Z7076 u16 16) u80 80),Z992,Z992⟩,(R u40 (R u39 Z1984 39) 40),(R u124 Z3103 124),(R (R (R Z5549 u36 36) u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5593 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,Z7082,Z1003,Z1003⟩,(R u109 Z2115 109),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z5990,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,(R u93 Z1293 93),(R u109 Z2321 109),Z3498⟩,⟨⟨Z502,Z6240,Z502,Z502⟩,(R u124 Z1443 124),(R u113 Z2556 113),Z3843⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6516,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R Z1627 u16 16) u24 24),(R u120 (R u88 Z2879 88) 120),(R Z5230 u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5670 u36 36) u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R (R Z7398 u16 16) u80 80),Z1095,Z1095⟩,Z2185,(R u124 Z3296 124)⟩,⟨⟨Z292,(R (R Z6042 u16 16) u80 80),Z292,Z292⟩,Z1350,(R u45 Z2394 45),Z3572⟩,⟨⟨Z543,(R (R Z6300 u16 16) u80 80),Z543,Z543⟩,(R u93 Z1484 93),(R u113 Z2613 113),Z4229⟩,⟨⟨(R Z747 u16 16),Z6584,(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z1735 u36 36) u38 38),(R u124 Z2976 124),(R (R Z5318 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5781 u36 36) u48 48) u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1137 88),(R (R Z7481 u16 16) u80 80),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2239,Z3328⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6116,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1381,(R u49 Z2490 49),Z3618⟩,⟨⟨Z564,(R (R Z6343 u16 16) u80 80),Z564,Z564⟩,(R u29 Z1501 29),(R u49 Z2682 49),(R Z4927 u36 36)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6680,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1846,(R u124 Z3033 124),(R (R (R (R Z5388 u38 38) u62 62) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5954,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1187,Z2283,Z3451⟩,⟨⟨Z471,(R (R Z6174 u16 16) u80 80),Z471,Z471⟩,Z1410,(R u49 Z2524 49),Z3729⟩,⟨⟨Z594,Z6408,Z594,Z594⟩,(R u29 Z1565 29),Z2787,(R Z5050 u48 48)⟩,⟨⟨Z958,(R (R Z6886 u16 16) u80 80),Z958,Z958⟩,(R Z1920 u103 103),(R u124 Z3091 124),(R (R (R Z5501 u48 48) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5611 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1010 u24 24),Z7101,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z2133,Z3229⟩,⟨⟨(R u65 Z232 65),Z6006,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1321,(R u109 Z2325 109),Z3512⟩,⟨⟨Z509,Z6258,Z509,Z509⟩,Z1451,(R u49 Z2577 49),Z3855⟩,⟨⟨(R Z692 u16 16),Z6528,(R Z692 u16 16),(R Z692 u16 16)⟩,(R (R Z1631 u16 16) u24 24),(R u49 Z2895 49),(R Z5253 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5700 u48 48) u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1116 u24 24),(R (R Z7412 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2197,Z3300⟩,⟨⟨(R Z296 u72 72),Z6068,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1355,(R u45 Z2398 45),Z3581⟩,⟨⟨Z547,(R (R Z6312 u16 16) u80 80),Z547,Z547⟩,(R u93 Z1488 93),(R u113 Z2617 113),(R Z4535 u48 48)⟩,⟨⟨Z768,Z6594,Z768,Z768⟩,Z1756,Z2992,(R (R Z5342 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5802 u38 38) u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1161,(R (R Z2266 u36 36) u60 60),Z3352⟩,⟨⟨(R Z352 u103 103),Z6128,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1385,(R u49 Z2505 49),Z3637⟩,⟨⟨Z569,Z6358,Z569,Z569⟩,(R u29 Z1506 29),(R u113 Z2720 113),(R Z4974 u48 48)⟩,⟨⟨Z906,Z6735,Z906,Z906⟩,Z1853,Z3043,(R (R (R (R Z5410 u48 48) u62 62) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5962,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 (R u88 Z1231 88) 120),(R u124 Z2288 124),Z3456⟩,⟨⟨Z478,Z6194,Z478,Z478⟩,Z1414,(R u49 Z2528 49),Z3765⟩,⟨⟨Z606,Z6426,Z606,Z606⟩,(R u29 Z1569 29),(R Z2809 u56 56),(R Z5143 u48 48)⟩,⟨⟨Z980,(R (R Z6940 u16 16) u80 80),Z980,Z980⟩,(R Z1971 u104 104),(R u124 Z3096 124),(R (R Z5519 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5620 u38 38) u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2152,Z3258⟩,⟨⟨(R u8 Z250 8),Z6016,(R u8 Z250 8),(R u8 Z250 8)⟩,Z1328,(R u45 Z2336 45),Z3531⟩,⟨⟨Z519,Z6276,Z519,Z519⟩,(R Z1460 u84 84),(R u49 Z2589 49),Z3875⟩,⟨⟨(R Z718 u80 80),Z6552,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2933 113),(R (R Z5280 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5741 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1121 u24 24),(R (R Z7438 u16 16) u80 80),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2212,(R u120 Z3310 120)⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z6088,(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,Z1360,(R u109 Z2420 109),Z3593⟩,⟨⟨Z555,(R (R Z6326 u16 16) u80 80),Z555,Z555⟩,(R u93 Z1492 93),(R (R Z2651 u36 36) u56 56),(R (R Z4604 u38 38) u48 48)⟩,⟨⟨(R Z774 u80 80),Z6648,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1763,Z3018,(R (R Z5368 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5841 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1171 u24 24),Z2272,Z3393⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z6136,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,Z1393,(R u113 Z2511 113),Z3644⟩,⟨⟨Z579,Z6368,Z579,Z579⟩,(R u93 Z1531 93),(R (R Z2757 u38 38) u56 56),(R Z5007 u48 48)⟩,⟨⟨(R Z930 u84 84),Z6766,(R Z930 u84 84),(R Z930 u84 84)⟩,Z1860,(R u124 Z3080 124),(R (R Z5441 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5970 u16 16) u80 80),(R u8 Z158 8),(R u8 Z158 8)⟩,Z1254,(R u109 Z2313 109),Z3464⟩,⟨⟨Z491,Z6210,Z491,Z491⟩,Z1419,(R u49 Z2532 49),Z3795⟩,⟨⟨(R Z614 u80 80),Z6436,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u93 Z1583 93),(R u120 Z2820 120),(R (R Z5181 u62 62) u126 126)⟩,⟨⟨(R Z986 u84 84),(R (R Z7068 u16 16) u80 80),(R Z986 u84 84),(R Z986 u84 84)⟩,Z1975,(R u124 Z3100 124),(R (R Z5540 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5652 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2178,Z3263⟩,⟨⟨Z282,Z6024,Z282,Z282⟩,Z1344,(R u109 Z2360 109),Z3540⟩,⟨⟨Z536,Z6286,Z536,Z536⟩,(R u29 Z1473 29),(R u113 Z2603 113),Z3884⟩,⟨⟨Z722,Z6574,Z722,Z722⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z2969 u60 60) u62 62),(R (R Z5301 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5754 u36 36) u38 38),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1132 88),(R (R Z7454 u16 16) u80 80),(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2235,Z3320⟩,⟨⟨(R u39 Z320 39),Z6106,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1370,(R Z2484 u80 80),Z3614⟩,⟨⟨Z560,(R (R Z6336 u16 16) u80 80),Z560,Z560⟩,(R u93 Z1496 93),(R u124 (R u120 Z2659 120) 124),(R (R (R Z4702 u48 48) u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6664,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1813 u103 103),(R u124 Z3029 124),(R (R (R (R Z5380 u36 36) u62 62) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5868 u48 48) u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u88 Z1179 88),(R u124 Z2278 124),Z3417⟩,⟨⟨(R u65 Z446 65),Z6152,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1406,(R u113 Z2515 113),Z3716⟩,⟨⟨(R Z586 u16 16),Z6392,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u29 Z1555 29),(R u120 Z2772 120),(R Z5037 u48 48)⟩,⟨⟨Z934,(R (R Z6786 u16 16) u80 80),Z934,Z934⟩,(R Z1869 u104 104),(R u124 Z3086 124),(R (R (R Z5471 u36 36) u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5978,(R Z189 u72 72),(R Z189 u72 72)⟩,(R u93 Z1281 93),(R u109 Z2317 109),Z3491⟩,⟨⟨Z498,Z6226,Z498,Z498⟩,Z1427,(R u113 Z2552 113),Z3813⟩,⟨⟨Z618,Z6500,Z618,Z618⟩,(R u93 Z1593 93),(R Z2839 u103 103),(R (R Z5199 u38 38) u84 84)⟩,⟨⟨Z993,(R (R Z7077 u16 16) u80 80),Z993,Z993⟩,(R u40 (R u39 Z1987 39) 40),(R u124 Z3104 124),(R Z5567 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17618 ok17618)
