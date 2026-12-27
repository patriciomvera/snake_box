import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s33389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260777) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 972862740790706184) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 8707493781512778776584) (lf 14564270277) (lf 14564270277)) (node (lf 130307900154029) (lf 972868784883367974) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 100067235512366) (lf 13624254603) (lf 13624254603)) (node (lf 12953460909) (lf 738675560972320788) (lf 12953460909) (lf 12953460909)) (node (lf 16443449541) (lf 8559955859918876213260) (lf 16443449541) (lf 16443449541)) (node (lf 1085498367919587504) (lf 140751984590928) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 30238650327059) (lf 8855401011470265925660) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 1107975678689460260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 6125057704176870785044) (lf 15101305037) (lf 15101305037)) (lf 69826975227967)) (node (node (lf 1315079681447600132) (lf 8855355988668131672116) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8523341855) (lf 1130522266879852612) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 1107967979624726550) (lf 16443580645) (lf 16443580645)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3342711) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 698140415009931276) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772246155) (lf 1153003977105915912) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007367613317292) (lf 1062946276331094064) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112711552835717) (lf 109963377180726) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579237) (lf 1062934734143586324) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856315822102) (lf 882782498147827724) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1675403390463279156) (lf 9076843038133824847960) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1543675913) (lf 7379481350381815316524) (lf 1543675913) (lf 1543675913)) (node (lf 516147) (lf 1130533259983028262) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 7969786154746709934100) (lf 15101321431) (lf 15101321431)) (lf 141304224686273)) (node (node (lf 1324087980348203014) (lf 138550679928886) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1441187619047702576) (lf 138004279394384) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798631) (lf 8560036937906308562980) (lf 7986798631) (lf 7986798631)) (lf 3195187))) (node (node (node (lf 13221666949) (lf 86871887822876) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 1062934733606715404) (lf 25841409253391) (lf 25841409253391)) (node (lf 1958091) (lf 882780299124572168) (lf 1958091) (lf 1958091)) (node (lf 140203907735727) (lf 9076680890955053170744) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222795) (lf 138551887888456) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 85222218137622) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272279) (lf 6051207674188580175886) (lf 15101272279) (lf 15101272279)) (lf 140204310421687)) (node (node (lf 1302683) (lf 9371846803936382615596) (lf 1302683) (lf 1302683)) (node (lf 2056363) (lf 1130522265537675312) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 1153040261795479572) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)) (node (node (lf 15637733541) (lf 139651399532616) (lf 15637733541) (lf 15637733541)) (node (lf 11953940561512800755716) (lf 1130534362850115672) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1621357445551800392) (lf 8781478931584518651940) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3178821))) (node (node (node (lf 1171591) (lf 109961766567966) (lf 1171591) (lf 1171591)) (node (lf 1450033) (lf 882790748645785614) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078755400) (lf 9076770936559321677832) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695761) (lf 8560262135479863541828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946329107) (lf 2064508) (lf 1946329107) (lf 1946329107)) (node (lf 65425170161703) (lf 1130500274499485732) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827019) (lf 792711605111881742) (lf 1827019) (lf 1827019)) (lf 2089211)) (node (node (lf 10671546511) (lf 8855355985369596788782) (lf 10671546511) (lf 10671546511)) (node (lf 16980123837) (lf 138001057972280) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 9076545764274534137878) (lf 1925351) (lf 1925351)) (lf 3244303)) (node (node (lf 15637880969) (lf 698139315229851656) (lf 15637880969) (lf 15637880969)) (node (lf 1892567) (lf 1130537662727225452) (lf 1892567) (lf 1892567)) (node (lf 16040943787) (lf 8560262117887677497380) (lf 16040943787) (lf 16040943787)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3244397) (lf 155659) (lf 155659)) (node (lf 59926672416805) (lf 1062934733338279944) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564270217) (lf 5534689829625983565832) (lf 14564270217) (lf 14564270217)) (node (lf 139104396091597) (lf 8781623047872106397734) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1155085) (lf 117659421818926) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880044) (lf 792718756500865044) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832672917) (lf 6125057699778824273932) (lf 14832672917) (lf 14832672917)) (node (lf 1990771) (lf 1108013059601662032) (lf 1990771) (lf 1990771))) (node (node (lf 118208171532435) (lf 95668115193886) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 792724804284579878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072797) (lf 738671708118220820) (lf 2072797) (lf 2072797)) (lf 9445881521099734106334)) (node (node (lf 10773348927599370608644) (lf 9298239976024551850036) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 17114341567) (lf 1130533261996294212) (lf 17114341567) (lf 17114341567)) (node (lf 15906676933) (lf 1153040261929697302) (lf 15906676933) (lf 15906676933)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884133) (lf 1130494775330652172) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 9076536749378697986056) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324271) (lf 8707836077074692112432) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918828891447050372) (lf 1490998) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864341) (lf 1130537656821645332) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564384919) (lf 972854491232206860) (lf 14564384919) (lf 14564384919)) (node (lf 16980549861) (lf 9003074085033454960744) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972877321) (lf 7379508371979579588652) (lf 5972877321) (lf 5972877321)) (node (lf 1548467) (lf 1130537658029604902) (lf 1548467) (lf 1548467)) (node (lf 1827031) (lf 882786896194338836) (lf 1827031) (lf 1827031)) (lf 1157564759124345024)) (node (node (lf 10847144912193109417990) (lf 117660629778496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953575601) (lf 138004682096720) (lf 12953575601) (lf 12953575601)) (node (lf 15638257831) (lf 7231916400593078714404) (lf 15638257831) (lf 15638257831)) (lf 3424567))) (node (node (node (lf 1006706695) (lf 100066027552796) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169870) (lf 1098963530625744908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1826959) (lf 9076680864566774104072) (lf 1826959) (lf 1826959)) (node (lf 17114718439) (lf 1107986671322398776) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745353871) (lf 1671244) (lf 11745353871) (lf 11745353871)) (node (lf 6936804533563976614036) (lf 1062934734277804054) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866687688) (lf 6789140487533087719438) (lf 123159866687688) (lf 123159866687688)) (lf 140204310192311)) (node (node (lf 10478020865789331144716) (lf 131952938975276) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 1130533260654116912) (lf 4362575925) (lf 4362575925)) (node (lf 17248821469) (lf 9076861015148939018260) (lf 17248821469) (lf 17248821469)) (lf 3514795)) (node (node (lf 12416508041) (lf 131956428636256) (lf 12416508041) (lf 12416508041)) (node (lf 125907840344261) (lf 140754334449752) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257865) (lf 8560172045895129923620) (lf 15638257865) (lf 15638257865)) (lf 3293509))) (node (node (node (lf 1122313) (lf 138549069316126) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 972862741193359374) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 1153049057083326472) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 1153040265016705092) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10537312403) (lf 9297870667660967264284) (lf 10537312403) (lf 10537312403)) (node (lf 93696104703966975552176150) (lf 1130511269615927332) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056403) (lf 972855590743834638) (lf 2056403) (lf 2056403)) (lf 14020088513050675347516)) (node (node (lf 8191210140077751713934) (lf 138550143057966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 1130531062167699512) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 7969786155846221561878) (lf 1876069) (lf 1876069)) (lf 3375389)) (node (node (lf 1044936279761125512) (lf 738675560167014408) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646665) (lf 1130538762238869612) (lf 1646665) (lf 1646665)) (node (lf 68726792478765) (lf 8707908128071660404772) (lf 68726792478765) (lf 68726792478765)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 1098963530357309448) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906121) (lf 7969660047360073564168) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590573) (lf 828759093828583472) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887652997285959254020) (lf 139649654702126) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12282405043) (lf 882790749048438804) (lf 12282405043) (lf 12282405043)) (node (lf 990910679371776148) (lf 7969732107153134878732) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16443662547) (lf 1108015258624950352) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 112160789856286) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543159) (lf 1130511269750145062) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 8781388850795878055956) (lf 16980353181) (lf 16980353181)) (lf 9408965512754617893054)) (node (node (lf 12148056197) (lf 9298023804341949300790) (lf 12148056197) (lf 12148056197)) (node (lf 12819226783) (lf 1130537660042870852) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 9076870023447705403414) (lf 15369543845) (lf 15369543845)) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 1130504670935449612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629957) (lf 792708306576998408) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541573166) (lf 8781695110963702595632) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1171471) (lf 131954281152576) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 1130493676490096662) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967038103) (lf 8560262104693537964044) (lf 14967038103) (lf 14967038103)) (node (lf 1135041812513980596) (lf 9076870070726705397868) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5973155861) (lf 98967589650476) (lf 5973155861) (lf 5973155861)) (node (lf 1564851) (lf 140754334040102) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 9076680871163843870740) (lf 1826975) (lf 1826975)) (lf 1157563658807279808)) (node (node (lf 12282290311) (lf 9372081002112122585152) (lf 12282290311) (lf 12282290311)) (node (lf 12953526449) (lf 138005219033168) (lf 12953526449) (lf 12953526449)) (node (lf 2023655) (lf 8781442902787499622436) (lf 2023655) (lf 2023655)) (lf 3522875))) (node (node (node (lf 2617368583) (lf 1277980) (lf 2617368583) (lf 2617368583)) (node (lf 96218744414351) (lf 1130485979371716622) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418185) (lf 1062924286098538504) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 9076861034940148318264) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 1753174) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1130537656955863062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1007711) (lf 8560027918612425900046) (lf 1007711) (lf 1007711)) (lf 1144050111280234678)) (node (node (lf 14832345229) (lf 9372080991117006307372) (lf 14832345229) (lf 14832345229)) (node (lf 4094074925) (lf 1130537658700693552) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 7231862349700968775702) (lf 876645) (lf 876645)) (lf 3227913)) (node (node (lf 11879620745) (lf 137997836312584) (lf 11879620745) (lf 11879620745)) (node (lf 15369609413) (lf 1130534363923857512) (lf 15369609413) (lf 15369609413)) (node (lf 16175145161) (lf 1153029267752779812) (lf 16175145161) (lf 16175145161)) (lf 3178833))) (node (node (node (lf 13490004101) (lf 100067101294636) (lf 13490004101) (lf 13490004101)) (node (lf 1369155863667154990) (lf 1130533258372415502) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14564352197) (lf 1153052355618258952) (lf 14564352197) (lf 14564352197)) (node (lf 141303419363561) (lf 9076861041537218084932) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147990677) (lf 7527046286976412385308) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669479) (lf 1130522264732368932) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956932425629850) (lf 8781623034677966864398) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224719085)) (node (node (lf 15101075613) (lf 8264961099116549947444) (lf 15101075613) (lf 15101075613)) (node (lf 4362592303) (lf 1130534360702631992) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 1153022669743390742) (lf 7047258149) (lf 7047258149)) (lf 3522845)) (node (node (lf 7181017131) (lf 792718755695558664) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745221) (lf 1130537662861443182) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792429613) (lf 1153049058962374692) (lf 68726792429613) (lf 68726792429613)) (lf 3195235)))) (node (node (node (node (lf 80273610948740) (lf 3277173) (lf 80273610948740) (lf 80273610948740)) (node (lf 97318390292621) (lf 140747891343368) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 675614716265152520) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167084) (lf 8781532981377116962864) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112710479093899) (lf 131953475846196) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308953267) (lf 972862741596012564) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854576788) (lf 7969786150348663422988) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16309182643) (lf 140753863868496) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870386419851410) (lf 131951999451166) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953526455) (lf 1130522264866586662) (lf 12953526455) (lf 12953526455)) (node (lf 6510338079) (lf 747678907372978196) (lf 6510338079) (lf 6510338079)) (lf 141304358904033)) (node (node (lf 125906229502117) (lf 117659958689846) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356228145) (lf 140754334285892) (lf 35738356228145) (lf 35738356228145)) (node (lf 7986815079) (lf 6789149506826970382372) (lf 7986815079) (lf 7986815079)) (lf 3457327))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 137998105182220) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 7231952413996934955016) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735783) (lf 1153051258790969392) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1215997190170861578) (lf 112163608428616) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 134702322573461) (lf 1130500273559961622) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288983) (lf 6051198666989325418510) (lf 6510288983) (lf 6510288983)) (lf 69826975162455)) (node (node (lf 1269787) (lf 105564659515436) (lf 1269787) (lf 1269787)) (node (lf 1466539) (lf 1130511270421233712) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 1062930883168305172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3219847)) (node (node (lf 1035927981531652230) (lf 131954818023496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9445602264933595545776) (lf 1130531064315183192) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13282160193960349040712) (lf 828752496758816804) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473729))) (node (node (node (lf 11208302727) (lf 95668115193886) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715651750) (lf 792718756098211854) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513262256791060552) (lf 8560262102494514708488) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129856946225) (lf 1071964470836330564) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161207443) (lf 139653010145376) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 140754333909014) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 9076536752677232869390) (lf 1810635) (lf 1810635)) (lf 2056315)) (node (node (lf 10551816850382935736334) (lf 100067235512366) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107757) (lf 140754334122032) (lf 8389107757) (lf 8389107757)) (node (lf 1594336947366314084) (lf 8781388851895389683734) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3195149)) (node (node (lf 15637717129) (lf 698134917183275016) (lf 15637717129) (lf 15637717129)) (node (lf 1761481) (lf 140754334580840) (lf 1761481) (lf 1761481)) (node (lf 16040960235) (lf 1071946878650286116) (lf 16040960235) (lf 16040960235)) (lf 3359063))) (node (node (node (lf 5033271307) (lf 131952938975276) (lf 5033271307) (lf 5033271307)) (node (lf 132503030849709) (lf 1130537656418992142) (lf 132503030849709) (lf 132503030849709)) (node (lf 14161584277) (lf 6493920523659648335884) (lf 14161584277) (lf 14161584277)) (node (lf 132507057856689) (lf 1062968266563715152) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080563219) (lf 95667980976156) (lf 2080563219) (lf 2080563219)) (node (lf 105015642742935) (lf 1130533259848810532) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369933) (lf 6493929535256949604372) (lf 8389369933) (lf 8389369933)) (lf 9445872513900345000124)) (node (node (lf 123158188507292) (lf 9371765743541136310324) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309023) (lf 140754334187576) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 1153029266813255702) (lf 7852564549) (lf 7852564549)) (lf 3490079)) (node (node (lf 15772000427) (lf 882790748243132424) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 140754334679156) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057873101) (lf 7969786164642314584102) (lf 132507057873101) (lf 132507057873101)) (lf 3342691))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 26941055131685) (lf 1130522262853320712) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012101) (lf 9076428662987640897544) (lf 15638012101) (lf 15638012101)) (node (lf 139104396091621) (lf 1062940778772955174) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 105564793733166) (lf 11476787339) (lf 11476787339)) (node (lf 16174686381) (lf 1130493676355878932) (lf 16174686381) (lf 16174686381)) (node (lf 14564237461) (lf 6051207673089068548108) (lf 14564237461) (lf 14564237461)) (node (lf 1153054011731837104) (lf 1062977062656868432) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 47832447049751) (lf 138548935098396) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 1130538757407031332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386013) (lf 6493992585651732906004) (lf 16980386013) (lf 16980386013)) (lf 14093884496544902398014)) (node (node (lf 1315106070263595045) (lf 112162266251316) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 12953575607) (lf 1044942876092203076) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 140747555340310) (lf 15638241477) (lf 15638241477)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 738675560435449868) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 738665111048454152) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1071953475720052784) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 112162400469046) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412517) (lf 1130533258775068692) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384979) (lf 7969876222341210996748) (lf 14564384979) (lf 14564384979)) (node (lf 16980549875) (lf 1153049062452035672) (lf 16980549875) (lf 16980549875))) (node (node (lf 3825393685) (lf 7527055302971760164908) (lf 3825393685) (lf 3825393685)) (node (lf 516139) (lf 1071947981182058534) (lf 516139) (lf 516139)) (node (lf 1843423) (lf 7231952420594004721684) (lf 1843423) (lf 1843423)) (lf 141304224555201)) (node (node (lf 1324114369164197927) (lf 139650191573046) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1441187619047669808) (lf 129752774836304) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040927463) (lf 9002758795676143108132) (lf 16040927463) (lf 16040927463)) (lf 3277107))) (node (node (node (lf 13221798021) (lf 94568469331996) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810471) (lf 1130533258238197772) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663119) (lf 7969876220142187741192) (lf 1663119) (lf 1663119)) (node (lf 16175194287) (lf 1153029269094957112) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938911367) (lf 139651399532616) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915996881045) (lf 137998776270870) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384969) (lf 9076473702282449567758) (lf 14564384969) (lf 14564384969)) (lf 135805995245751)) (node (node (lf 1269907) (lf 8855355984270085161004) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 1044931880975925296) (lf 2056347) (lf 2056347)) (node (lf 15101321433) (lf 8707908119275567382548) (lf 15101321433) (lf 15101321433)) (lf 3416479)) (node (node (lf 12416589991) (lf 9372081006510169096264) (lf 12416589991) (lf 12416589991)) (node (lf 1459221259681832964) (lf 1130537661385048152) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1621357445551784008) (lf 9076626836764408348708) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3195205))) (node (node (node (lf 11208417415) (lf 112160789856286) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622125) (lf 1130511268139532302) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 1153040260990173192) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 8707836088069808390212) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 29139004465171) (lf 2080894) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 828752501791981604) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 7969786151448175050766) (lf 2056415) (lf 2056415)) (lf 2056435)) (node (node (lf 12819095703) (lf 112161863598126) (lf 12819095703) (lf 12819095703)) (node (lf 12685058221) (lf 972878684984377400) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 1153012774138593302) (lf 1990887) (lf 1990887)) (lf 3277079)) (node (node (lf 828759099600830600) (lf 1130484879457419272) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1761415) (lf 1108015258624950299) (lf 1761415) (lf 1761415)) (node (lf 9224444023324234301610) (lf 8707836070477622345764) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163)))) (node (node (node (node (lf 1161938600137375748) (lf 3309933) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59926672416781) (lf 1130533257969762312) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012041) (lf 6493920521460625080328) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091565) (lf 8707908129171172032550) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42333143932939) (lf 131953073193006) (lf 42333143932939) (lf 42333143932939)) (node (lf 1466419) (lf 1130500273425743892) (lf 1466419) (lf 1466419)) (node (lf 16443482261) (lf 6789140486433576091660) (lf 16443482261) (lf 16443482261)) (node (lf 7986913395) (lf 140753058463824) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 98966650126366) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 1130500274633703462) (lf 1515577) (lf 1515577)) (node (lf 1810589) (lf 7969732111551181389844) (lf 1810589) (lf 1810589)) (lf 9445881521099734106302)) (node (node (lf 12148121765) (lf 138550545711156) (lf 12148121765) (lf 12148121765)) (node (lf 12819292335) (lf 1071964473856475204) (lf 12819292335) (lf 12819292335)) (node (lf 15906676901) (lf 9076843001849941131286) (lf 15906676901) (lf 15906676901)) (lf 3227943))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 792718755963994124) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 7969741112153366380552) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291503) (lf 8781623053369664536624) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828892453707914) (lf 138550679928886) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987297813) (lf 140747891441684) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 1044912086343876620) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 9076861061328427384936) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5973155863) (lf 7527082324569524437036) (lf 5973155863) (lf 5973155863)) (node (lf 1548459) (lf 1107976778201088038) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 8560172037099036901396) (lf 17114587351) (lf 17114587351)) (lf 1157564759124213952)) (node (node (lf 12282355879) (lf 131954281152576) (lf 12282355879) (lf 12282355879)) (node (lf 17248559295) (lf 134150821412944) (lf 17248559295) (lf 17248559295)) (node (lf 16577847527) (lf 792723699739787300) (lf 16577847527) (lf 16577847527)) (lf 3359035))) (node (node (node (lf 1543577607) (lf 109961632350236) (lf 1543577607) (lf 1543577607)) (node (lf 97318524477583) (lf 1107970729880502284) (lf 97318524477583) (lf 97318524477583)) (node (lf 1958031) (lf 1153029265873731592) (lf 1958031) (lf 1958031)) (node (lf 140203773452463) (lf 140749837041720) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783713206178758790) (lf 138552156323916) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 1130533258909286422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 7231862345302922264590) (lf 778333) (lf 778333)) (lf 135805189939383)) (node (node (lf 10478164998020038606868) (lf 9372026947921477763116) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 1071953478740197424) (lf 4362575917) (lf 4362575917)) (node (lf 17248821465) (lf 6125057705276382412822) (lf 17248821465) (lf 17248821465)) (lf 3547567)) (node (node (lf 15637880999) (lf 138554572243056) (lf 15637880999) (lf 15637880999)) (node (lf 112713432342661) (lf 1062977065811017832) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789388489) (lf 8707745998485074772004) (lf 132506789388489) (lf 132506789388489)) (lf 3342661))) (node (node (node (lf 4899020807) (lf 139648580960286) (lf 4899020807) (lf 4899020807)) (node (lf 1369129474381430828) (lf 1044920335231418382) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309215443) (lf 9076861008551869251592) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 9003056050843736145988) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925139) (lf 6420241642551826022428) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407757334) (lf 90170356006948) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 1062927584633421838) (lf 1728667) (lf 1728667)) (lf 14020088513050675216444)) (node (node (lf 12953313437) (lf 139649654702126) (lf 12953313437) (lf 12953313437)) (node (lf 16980091053) (lf 1062950677531951160) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 9076590800270807924758) (lf 7315726437) (lf 7315726437)) (lf 3391773)) (node (node (lf 1044936280432230536) (lf 1130493675550572552) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 48933703852101) (lf 140753327317100) (lf 48933703852101) (lf 48933703852101)) (node (lf 68727060930637) (lf 8781695104366632828964) (lf 68727060930637) (lf 68727060930637)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 1130537656016338952) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874296242312) (lf 8781316786604770230280) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 130307497500845) (lf 8707691961886615994416) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9887797112474035109892) (lf 100067638165556) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12148170899) (lf 1130511268542185492) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854691476) (lf 8560027917512914272268) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443662515) (lf 140753326932048) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782145159) (lf 9371864810638310735902) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543157) (lf 91269867634726) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 9076536755975767752724) (lf 1826911) (lf 1826911)) (lf 141304359002353)) (node (node (lf 15369412773) (lf 109963377180726) (lf 15369412773) (lf 15369412773)) (node (lf 17114325167) (lf 1107993270875504708) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041038983332) (lf 1153052356557783062) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375405))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 882790748511567884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 7969786148149640167432) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584177088541540398) (lf 1153049059767681072) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 9961448981879698046982) (lf 1572928) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025331) (lf 747682760361295894) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577650839) (lf 8707836057283482812428) (lf 16577650839) (lf 16577650839)) (node (lf 2023543) (lf 9076897092324469669996) (lf 2023543) (lf 2023543))) (node (node (lf 5973155849) (lf 9297969755648862617644) (lf 5973155849) (lf 5973155849)) (node (lf 1564843) (lf 828759098861748272) (lf 1564843) (lf 1564843)) (node (lf 17114587295) (lf 1153029266679037972) (lf 17114587295) (lf 17114587295)) (lf 3162371)) (node (node (lf 15503646887) (lf 8855355999663247949896) (lf 15503646887) (lf 15503646887)) (node (lf 141300197695665) (lf 17181139024) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577781927) (lf 9076590807967389319204) (lf 16577781927) (lf 16577781927)) (lf 3350935))) (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971407) (lf 738675560569667598) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192781) (lf 1098953083654373384) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 972885277557784644) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 1107970730551590934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825608356753915930) (lf 8707601871202370748430) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1112522164304265398)) (node (node (lf 121506572181645) (lf 7379517380278345973806) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 1107982275759226928) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 738672807629848598) (lf 942181) (lf 942181)) (lf 3293449)) (node (node (lf 15637815461) (lf 96767426125872) (lf 15637815461) (lf 15637815461)) (node (lf 13758931077) (lf 1130537662458789992) (lf 13758931077) (lf 13758931077)) (node (lf 1080992019110461640) (lf 972867685371740196) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3244369))) (node (node (node (lf 109960357789828) (lf 105564659515436) (lf 109960357789828) (lf 109960357789828)) (node (lf 1369155863667154988) (lf 1071941932995690510) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16443449555) (lf 1153055654153191432) (lf 16443449555) (lf 16443449555)) (node (lf 132507192074417) (lf 1153051260133146692) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12147925125) (lf 8855211860285916020764) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669463) (lf 1044925283906158628) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 8707908115977032499214) (lf 6510321741) (lf 6510321741)) (lf 141304224653501)) (node (node (lf 12886196380) (lf 8855256909476329340980) (lf 12886196380) (lf 12886196380)) (node (lf 4362592287) (lf 1130537659237564472) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 882787995705966614) (lf 7852630117) (lf 7852630117)) (lf 3359007)) (node (node (lf 7181033515) (lf 1130500272620437512) (lf 7181033515) (lf 7181033515)) (node (lf 48933166948361) (lf 1108016360619688046) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792233005) (lf 9076861023945032040484) (lf 68726792233005) (lf 68726792233005)) (lf 3228003)))) (node (node (node (node (lf 1089541) (lf 3309941) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 140754333794312) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 7969669054559328321544) (lf 13758980235) (lf 13758980235)) (node (lf 8855504637150434525356) (lf 1153029268558086192) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835723) (lf 1474612) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308920467) (lf 1130522263658627092) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 828739302619283468) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 140753998102608) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870385950048390) (lf 9372026940224896368670) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526453) (lf 1044926383417786406) (lf 12953526453) (lf 12953526453)) (node (lf 8523604055) (lf 8560036929110215540756) (lf 8523604055) (lf 8523604055)) (lf 141304358904001)) (node (node (lf 1026919682631049348) (lf 9371909859828724056118) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11806208975238779568176) (lf 118757658394704) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274535) (lf 7231871364596804927524) (lf 7047274535) (lf 7047274535)) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 972862741059141644) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097464460) (lf 828737103596027912) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194343) (lf 9076870037741356564528) (lf 16175194343) (lf 16175194343))) (node (node (lf 1215997190170861574) (lf 117661166649416) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 103916265447573) (lf 1130504671606538262) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401673) (lf 7231790287708884205582) (lf 5973401673) (lf 5973401673)) (lf 69826975031351)) (node (node (lf 237595) (lf 7527172396562072010796) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 96767425773616) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348696) (lf 1107966880113098772) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227907)) (node (node (lf 11879637157) (lf 9298239987019668127816) (lf 11879637157) (lf 11879637157)) (node (lf 1613893) (lf 1062968269717995608) (lf 1613893) (lf 1613893)) (node (lf 1621357445551800420) (lf 7969822192339821985828) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3506497))) (node (node (node (lf 1122439) (lf 98966650126366) (lf 1122439) (lf 1122439)) (node (lf 8781442908838841073806) (lf 1130500273023090702) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1513271052884082760) (lf 8707836055084459556872) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856913489) (lf 1098986069003206724) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161436819) (lf 1966192) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508519) (lf 747687708499165220) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 1153011674090078222) (lf 2056413) (lf 2056413)) (lf 1024123)) (node (node (lf 10551960965571011592206) (lf 7527172397661583638574) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107741) (lf 882806692436803640) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 9002749780780306956310) (lf 1892581) (lf 1892581)) (lf 3244301)) (node (node (lf 12416589961) (lf 1130480481410842632) (lf 12416589961) (lf 12416589961)) (node (lf 1892553) (lf 1071986464089030764) (lf 1892553) (lf 1892553)) (node (lf 15906726091) (lf 1098968476817162276) (lf 15906726091) (lf 15906726091)) (lf 3424599))) (node (node (node (lf 2885804043) (lf 1409068) (lf 2885804043) (lf 2885804043)) (node (lf 12953460911) (lf 1107970730014720014) (lf 12953460911) (lf 12953460911)) (node (lf 16443400341) (lf 7231790286609372577804) (lf 16443400341) (lf 16443400341)) (node (lf 141303419347121) (lf 1071975465952673872) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3691241495) (lf 105563585773596) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322663) (lf 1071946881670430756) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241755165) (lf 6789077440436839301140) (lf 6241755165) (lf 6241755165)) (lf 9445872513899808129212)) (node (node (lf 15033958558) (lf 105565196386356) (lf 15033958558) (lf 15033958558)) (node (lf 8523341879) (lf 107762542051396) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 972859988790345750) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 11745452171) (lf 1130511267736879112) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 140754334695542) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873069) (lf 828753596270444582) (lf 132507057873069) (lf 132507057873069)) (lf 3178857))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 1044920334828765192) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490495625) (lf 7969633025762309292040) (lf 13490495625) (lf 13490495625)) (node (lf 132507057823949) (lf 1071947978161913894) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624270987) (lf 109962840309806) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607917) (lf 747682760227078164) (lf 132504104607917) (lf 132504104607917)) (node (lf 16443449493) (lf 9076473701182937939980) (lf 16443449493) (lf 16443449493)) (node (lf 1153054011731804336) (lf 1071984262045827152) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 84023517546408279781031942) (lf 139648446742556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 140748495478820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 6789140490831622602772) (lf 15101304989) (lf 15101304989)) (lf 14093884496544365527102)) (node (node (lf 1315106069726666756) (lf 9298077846437966217268) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12953575599) (lf 1130531062973005892) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 8560262110191096102934) (lf 15638241445) (lf 15638241445)) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 1130493675819008012) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162629) (lf 7969732104954111623176) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856929839) (lf 1107982273275887664) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 774704907278172292) (lf 123157516910646) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638464533) (lf 1071941933398343700) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967054551) (lf 8560172032700990390284) (lf 14967054551) (lf 14967054551)) (node (lf 139104664576181) (lf 9076861052532334362712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5972877333) (lf 8855220876281263800364) (lf 5972877333) (lf 5972877333)) (node (lf 94905178124558540946620442) (lf 1130534359494672422) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114603743) (lf 828743700665794580) (lf 17114603743) (lf 17114603743)) (lf 141303419248833)) (node (node (lf 1324114368627269638) (lf 9371846814931498893376) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1441187618913452080) (lf 138004547862608) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577798375) (lf 1153012775078117412) (lf 16577798375) (lf 16577798375)) (lf 3391797))) (node (node (node (lf 7231862348606289805445) (lf 95667980976156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34637770711055) (lf 1071941932861472780) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040681615) (lf 8560172030501967134728) (lf 16040681615) (lf 16040681615)) (node (lf 17114718443) (lf 972878680488017976) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480967) (lf 123158993305676) (lf 10671480967) (lf 10671480967)) (node (lf 134702859460757) (lf 1044920335768289302) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709622509769) (lf 6125057700878335901710) (lf 123709622509769) (lf 123709622509769)) (lf 140204310323415)) (node (node (lf 1269899) (lf 112161729380396) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 1130531061630828592) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821471) (lf 8781695095570539806740) (lf 17248821471) (lf 17248821471)) (lf 3449251)) (node (node (lf 11879637129) (lf 131955086458956) (lf 11879637129) (lf 11879637129)) (node (lf 1459221259950268420) (lf 1130538760896692312) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 132506789404873) (lf 882795692287361060) (lf 132506789404873) (lf 132506789404873)) (lf 3227973))) (node (node (node (lf 1237127) (lf 131951999451166) (lf 1237127) (lf 1237127)) (node (lf 62125695688749) (lf 85221681266702) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761491) (lf 8707908112678497615880) (lf 1761491) (lf 1761491)) (node (lf 62129722499121) (lf 9002983993249698086980) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3557007381) (lf 139654889193596) (lf 3557007381) (lf 3557007381)) (node (lf 93694038668630720082395158) (lf 1130504672546062372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826971) (lf 882783597659455502) (lf 1826971) (lf 1826971)) (lf 2056427)) (node (node (lf 14966579351) (lf 117659421818926) (lf 14966579351) (lf 14966579351)) (node (lf 12685058205) (lf 1130522266074546232) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 7231916392896497319958) (lf 1990891) (lf 1990891)) (lf 3424537)) (node (node (lf 1044936280432230564) (lf 698140414741495816) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1892487) (lf 1108015261108060268) (lf 1892487) (lf 1892487)) (node (lf 1941613) (lf 8781623046772594769956) (lf 1941613) (lf 1941613)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 1071941932593037320) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 6789068426640514777096) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057627309) (lf 9076861025044543668262) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42333143932933) (lf 1425454) (lf 42333143932933) (lf 42333143932933)) (node (lf 3691421747) (lf 828747553519894548) (lf 3691421747) (lf 3691421747)) (node (lf 16443285653) (lf 7231862344203410636812) (lf 16443285653) (lf 16443285653)) (node (lf 7986896947) (lf 1071986461069115472) (lf 7986896947) (lf 7986896947))) (node (node (lf 100615985488007) (lf 100066161770526) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 1130504672680280102) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353229) (lf 8560027921910960783380) (lf 16980353229) (lf 16980353229)) (lf 9445881521099733975230)) (node (node (lf 11611185285) (lf 7379562420672666271798) (lf 11611185285) (lf 11611185285)) (node (lf 12819292319) (lf 1130534361507938372) (lf 12819292319) (lf 12819292319)) (node (lf 16443547845) (lf 1153049058022850582) (lf 16443547845) (lf 16443547845)) (lf 3260711))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 1130500272888872972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 1153012773199069192) (lf 130305886871749) (lf 130305886871749)) (node (lf 110621361578709332567834670) (lf 1153040263674527792) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7527046286980775231620) (lf 139650191573046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93089501971846011145191444) (lf 140754333892628) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577650899) (lf 1062926485121794060) (lf 16577650899) (lf 16577650899)) (node (lf 16980549813) (lf 1153052362060709992) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825377289) (lf 8264952087519248678956) (lf 3825377289) (lf 3825377289)) (node (lf 1548443) (lf 1130538757541249062) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 8707745989688981749780) (lf 14967038111) (lf 14967038111)) (lf 9482770506746634698944)) (node (node (lf 11745419399) (lf 138551351017536) (lf 11745419399) (lf 11745419399)) (node (lf 12953559217) (lf 138005084799056) (lf 12953559217) (lf 12953559217)) (node (lf 1958119) (lf 7969786163542802956324) (lf 1958119) (lf 1958119)) (lf 3391803))) (node (node (node (lf 2617319431) (lf 123155772080156) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221927) (lf 140754333827084) (lf 131403519221927) (lf 131403519221927)) (node (lf 130856783528078) (lf 972852292208951304) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040911023) (lf 1153040264211398712) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 139651667968076) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 1071941933532561430) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761939) (lf 738668409583337486) (lf 761939) (lf 761939)) (lf 1144050111280365782)) (node (node (lf 10478164998020038606860) (lf 138550008840236) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 1130534360165761072) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 6493992586751244533782) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178761)) (node (node (lf 15637733513) (lf 9372081028500401651824) (lf 15637733513) (lf 15637733513)) (node (lf 15369576645) (lf 1130533264412213352) (lf 15369576645) (lf 15369576645)) (node (lf 16175145189) (lf 8781532974780047196196) (lf 16175145189) (lf 16175145189)) (lf 3539273))) (node (node (node (lf 1188989884648439812) (lf 95669054717996) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11216124835161333678124) (lf 1130531059349127182) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430134419) (lf 1153051256106614792) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 1153049061109858372) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99516339626117) (lf 6641602571436743295004) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091735) (lf 137999715794980) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056395) (lf 1071934784022380558) (lf 2056395) (lf 2056395)) (lf 14020088513050138345532)) (node (node (lf 15100797085) (lf 7084369478396991160372) (lf 15100797085) (lf 15100797085)) (node (lf 16980091037) (lf 1130533261190987832) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 828744800177422358) (lf 7852597349) (lf 7852597349)) (lf 3473693)) (node (node (lf 1044936280432214152) (lf 747682759421771784) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874309) (lf 140754334613612) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930605) (lf 9003056033251550101540) (lf 68727060930605) (lf 68727060930605)) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 1107970729612066824) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1486246156249423882) (lf 6493929528659879837704) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 139104127393965) (lf 882802289357127728) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9887797121270128132100) (lf 105565196386356) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 85222083919892) (lf 16308936883) (lf 16308936883)) (node (lf 1098997070428668052) (lf 6789194529629104635916) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577880275) (lf 1108016358136594512) (lf 16577880275) (lf 16577880275))) (node (node (lf 819742003734659206) (lf 117658348077086) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288719541) (lf 137999850012710) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 1153011674492731412) (lf 6510338135) (lf 6510338135)) (lf 141304359002337)) (node (node (lf 15369281669) (lf 9371846809433940754486) (lf 15369281669) (lf 15369281669)) (node (lf 17114325151) (lf 1130538759554515012) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 1153056754604359702) (lf 1892455) (lf 1892455)) (lf 3391789))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1130511268005314572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 8707655911099364409352) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 8781713125362212110384) (lf 16175194347) (lf 16175194347))) (node (node (lf 1215988393071165446) (lf 138551351017536) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 99517816152213) (lf 1130494776001740822) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 9076770938758344933388) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 69826975260759)) (node (node (lf 1261056277933637652) (lf 9371756731943835041836) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564827) (lf 1130504673351368752) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 972858889278717972) (lf 1843297) (lf 1843297)) (lf 3187075)) (node (node (lf 100617059360903) (lf 9298077857433082495048) (lf 100617059360903) (lf 100617059360903)) (node (lf 17248559289) (lf 17181925456) (lf 17248559289) (lf 17248559289)) (node (lf 1892519) (lf 1153018272636338212) (lf 1892519) (lf 1892519)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 139648446742556) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 747682759824424974) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 1107960283043332104) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 1044942872669454404) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 1835104) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1130538756467507222) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 8781388847497343172622) (lf 1827037) (lf 1827037)) (lf 1144050110474928310)) (node (node (lf 8117414155484147122316) (lf 7527091332868290822190) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 1130538758212337712) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 7969732112650693017622) (lf 876647) (lf 876647)) (lf 3326217)) (node (node (lf 12416491657) (lf 129752774959212) (lf 12416491657) (lf 12416491657)) (node (lf 15369543813) (lf 1130538761970434152) (lf 15369543813) (lf 15369543813)) (node (lf 7449976939) (lf 1044925280483409956) (lf 7449976939) (lf 7449976939)) (lf 3293521))) (node (node (node (lf 1138699) (lf 109962706092076) (lf 1138699) (lf 1138699)) (node (lf 11879702701) (lf 1130534357884059662) (lf 11879702701) (lf 11879702701)) (node (lf 14564352149) (lf 1153056753664835592) (lf 14564352149) (lf 14564352149)) (node (lf 141303419363505) (lf 1153052359644790852) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 810733704834072708) (lf 94568469331996) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 100617327796375) (lf 1130531060825522212) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 9076861011850404134926) (lf 8389402717) (lf 8389402717)) (lf 9445872513900345131228)) (node (node (lf 15033680028) (lf 100067638165556) (lf 15033680028) (lf 15033680028)) (node (lf 8523358271) (lf 1130538758749208632) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 8781532967083465801750) (lf 7315693637) (lf 7315693637)) (lf 3408159)) (node (node (lf 11745468587) (lf 828747552714588168) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 1130538762373087342) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016382146554406048989228) (lf 9076870031144286797860) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3260771)))) (node (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 698136016963354636) (lf 130303739125925) (lf 130303739125925)) (node (lf 1925323) (lf 8781325793804024987656) (lf 1925323) (lf 1925323)) (node (lf 9298240007368015970476) (lf 972874282441506864) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 95118293049477) (lf 138550545711156) (lf 95118293049477) (lf 95118293049477)) (node (lf 1089971177462849682) (lf 1044920335634071572) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426915254295) (lf 8707691942095406694412) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 8707908156658962727000) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419851398) (lf 138549069316126) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565532897460) (lf 1130531060959739942) (lf 105565532897460) (lf 105565532897460)) (node (lf 6376054815) (lf 7231916391796985692180) (lf 6376054815) (lf 6376054815)) (lf 141304358772929)) (node (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 138003205521488) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986864231) (lf 747687703466000420) (lf 7986864231) (lf 7986864231)) (lf 3211569))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060967) (lf 1044920335097200652) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 7969822176946659196936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 882806687403638840) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96217938911371) (lf 131954818023496) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 882790749182656534) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 666610815545278478) (lf 6510288969) (lf 6510288969)) (lf 13798700558169410289718)) (node (node (lf 253979) (lf 8855337969871575646252) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 138000521101360) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 140747421122580) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293443)) (node (node (lf 12416508069) (lf 9372026963314640552008) (lf 12416508069) (lf 12416508069)) (node (lf 1459221259950293061) (lf 1130533263338471512) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 13282160193960349040712) (lf 8560118002699601379364) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3522881))) (node (node (node (lf 10134610055) (lf 100066161770526) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715651726) (lf 828747553117241358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513271053890756684) (lf 8781623031379431981064) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856913457) (lf 1107993268392165444) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 138554572243056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 1130494776941264932) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810587) (lf 747675608838094862) (lf 1810587) (lf 1810587)) (lf 1040507)) (node (node (lf 10551960982613777399830) (lf 109962840309806) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559221) (lf 1130511270958104632) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 9076536757075279380502) (lf 1925349) (lf 1925349)) (lf 3162383)) (node (node (lf 15637881009) (lf 698136016694919176) (lf 15637881009) (lf 15637881009)) (node (lf 1646727) (lf 1130534364192292972) (lf 1646727) (lf 1646727)) (node (lf 15906726059) (lf 1107975676206120996) (lf 15906726059) (lf 15906726059)) (lf 3490135))) (node (node (node (lf 9597722763) (lf 138550008840236) (lf 9597722763) (lf 9597722763)) (node (lf 16174686383) (lf 1130538755930636302) (lf 16174686383) (lf 16174686383)) (node (lf 16443482329) (lf 666609716033650700) (lf 16443482329) (lf 16443482329)) (node (lf 141303419314353) (lf 1098997064119550032) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5838725143) (lf 7527172387765978988572) (lf 5838725143) (lf 5838725143)) (node (lf 135801968320663) (lf 1130534359360454692) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369885) (lf 675621313334919188) (lf 8389369885) (lf 8389369885)) (lf 9335178535360133824700)) (node (node (lf 15033958556) (lf 8855337974269622157364) (lf 15033958556) (lf 15033958556)) (node (lf 4228243487) (lf 138001863278660) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 1062931982679932950) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 15772016811) (lf 85221278613512) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 630578719991365640) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127639757) (lf 882796791798988838) (lf 139104127639757) (lf 139104127639757)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3195245) (lf 90119) (lf 90119)) (node (lf 26941055082509) (lf 1130531058946473992) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 1152999579059339272) (lf 15638143177) (lf 15638143177)) (node (lf 132507057823917) (lf 140748629082150) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7453250302387237781643) (lf 112161863598126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174817457) (lf 1130494775867523092) (lf 16174817457) (lf 16174817457)) (node (lf 16443482309) (lf 1153003977374351372) (lf 16443482309) (lf 16443482309)) (node (lf 1153054011597586608) (lf 1099005860212703312) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 100615985488019) (lf 94568603549726) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 140754334023716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810637) (lf 7231862348601457147924) (lf 1810637) (lf 1810637)) (lf 141304358953199)) (node (node (lf 1315106070263537668) (lf 131953475846196) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12953575583) (lf 1062957274601717828) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 9076770944255903072278) (lf 16443613413) (lf 16443613413)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 747682759690207244) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 8707601867903835865096) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574767) (lf 140749300170800) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918820095354028164) (lf 131953610063926) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864357) (lf 1130534358286712852) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577667287) (lf 1153029266142167052) (lf 16577667287) (lf 16577667287)) (node (lf 16443662517) (lf 8781713156148537688168) (lf 16443662517) (lf 16443662517))) (node (node (lf 3825393673) (lf 95669054717996) (lf 3825393673) (lf 3825393673)) (node (lf 1564861) (lf 1098969578946330662) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 7969822183543728963604) (lf 15101321375) (lf 15101321375)) (lf 1157564759124345056)) (node (node (lf 1324114369164140550) (lf 112163071557696) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12953575609) (lf 130852286480464) (lf 12953575609) (lf 12953575609)) (node (lf 1908967) (lf 6789194542823244169252) (lf 1908967) (lf 1908967)) (lf 3359031))) (node (node (node (lf 1105927) (lf 98966515908636) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 1130534357749841932) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958111) (lf 8707745983091911983112) (lf 1958111) (lf 1958111)) (node (lf 16040943791) (lf 1044936275599687736) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 131955086458956) (lf 11745222791) (lf 11745222791)) (node (lf 134702322458773) (lf 1130531059885998102) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272265) (lf 6493992582353198022670) (lf 15101272265) (lf 15101272265)) (lf 140204310323383)) (node (node (lf 1286173) (lf 123156845821996) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 1062946279485440048) (lf 1548349) (lf 1548349)) (node (lf 15101305049) (lf 1153049057888632852) (lf 15101305049) (lf 15101305049)) (lf 3482023)) (node (node (lf 15637815463) (lf 139651667968076) (lf 15637815463) (lf 15637815463)) (node (lf 13758963909) (lf 140751985139800) (lf 13758963909) (lf 13758963909)) (node (lf 16175145191) (lf 7969876235535350530084) (lf 16175145191) (lf 16175145191)) (lf 3260741))) (node (node (node (lf 1368199) (lf 1294366) (lf 1368199) (lf 1368199)) (node (lf 62126769446959) (lf 137998239399950) (lf 62126769446959) (lf 62126769446959)) (node (lf 1990867) (lf 9076842994153359736840) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 9076770969544670511172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626131) (lf 86871887822876) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 882795697320525860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 1153029266276384782) (lf 1728715) (lf 1728715)) (lf 14020088513050675347548)) (node (node (lf 12819095695) (lf 123156980039726) (lf 12819095695) (lf 12819095695)) (node (lf 16980091061) (lf 1044936279022436408) (lf 16980091061) (lf 16980091061)) (node (lf 133056612319460) (lf 792716003158392854) (lf 133056612319460) (lf 133056612319460)) (lf 3522841)) (node (node (lf 1044931881714614408) (lf 1130485978969063432) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 126458200129670) (lf 1108015258960576620) (lf 126458200129670) (lf 126458200129670)) (node (lf 68727060930667) (lf 9076770951952484466724) (lf 68727060930667) (lf 68727060930667)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 1138821) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 1130534357481406472) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595131529) (lf 666607517010395144) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590605) (lf 7231952435987167510576) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217805837) (lf 138550143057966) (lf 42334217805837) (lf 42334217805837)) (node (lf 11289920813158069854226) (lf 1130504671472320532) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1098999269854691524) (lf 738667310071709708) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577896691) (lf 1099008059235991632) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532423) (lf 105563719991326) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 882796796832153638) (lf 3825655861) (lf 3825655861)) (node (lf 14832738461) (lf 8707601874500905631764) (lf 14832738461) (lf 14832738461)) (lf 9445881521099197104318)) (node (node (lf 15369347237) (lf 105565330604086) (lf 15369347237) (lf 15369347237)) (node (lf 17114325175) (lf 1098986071620747332) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 9076861016248450646038) (lf 16443547813) (lf 16443547813)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 828747552983023628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 7231916385199915925512) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666995246) (lf 8707908134668730171440) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 918828892453707908) (lf 112163071557696) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973740197) (lf 738675561106538518) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134423) (lf 140746884251660) (lf 14430134423) (lf 14430134423)) (node (lf 16443547829) (lf 1153056760107286632) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972860937) (lf 8855247897879028072492) (lf 5972860937) (lf 5972860937)) (node (lf 2056381) (lf 140748629696550) (lf 2056381) (lf 2056381)) (node (lf 2089183) (lf 8781532965983954173972) (lf 2089183) (lf 2089183)) (lf 1157564758318907584)) (node (node (lf 15503581351) (lf 139650862661696) (lf 15503581351) (lf 15503581351)) (node (lf 17248559293) (lf 135250333057104) (lf 17248559293) (lf 17248559293)) (node (lf 16040911015) (lf 8560081973902582349860) (lf 16040911015) (lf 16040911015)) (lf 3473723))) (node (node (node (lf 1543626759) (lf 131951865233436) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221903) (lf 698140415144149006) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395977) (lf 1044909887320621064) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 1153049060304551992) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422724115) (lf 131955757547606) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 1130534358420930582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761883) (lf 7969732108252646506510) (lf 761883) (lf 761883)) (lf 1144050111280365750)) (node (node (lf 10537312397) (lf 139649520484396) (lf 10537312397) (lf 10537312397)) (node (lf 8389140541) (lf 1098975076504469552) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 6789140491931134230550) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 12416589989) (lf 139654889193596) (lf 12416589989) (lf 12416589989)) (node (lf 13490495621) (lf 1071984265065775208) (lf 13490495621) (lf 13490495621)) (node (lf 15638241481) (lf 9002893903664964468772) (lf 15638241481) (lf 15638241481)) (lf 3162443))) (node (node (node (lf 13490004103) (lf 98967589650476) (lf 13490004103) (lf 13490004103)) (node (lf 1369155862660497452) (lf 1062934733740933134) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16309182611) (lf 9076870015751124008968) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107185) (lf 9003074065242245660740) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10537312389) (lf 7379472334386467536924) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 972867689868099620) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 140747018469390) (lf 1663131) (lf 1663131)) (lf 114852565098911132447113276)) (node (node (lf 15101075615) (lf 7379517383576880857140) (lf 15101075615) (lf 15101075615)) (node (lf 4362592311) (lf 1071957876786708536) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 7969822184643240591382) (lf 7047258181) (lf 7047258181)) (lf 3490077)) (node (node (lf 3154485291) (lf 1130494775062216712) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 1099009161364930670) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722466349) (lf 9076843009546522525732) (lf 62129722466349) (lf 62129722466349)) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 1130538755527983112) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679563) (lf 6789077433839769534472) (lf 1679563) (lf 1679563)) (node (lf 9298240007368016167116) (lf 7969876242132420296752) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95118293049483) (lf 109963242962996) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282388627) (lf 137998642053140) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269451923604) (lf 792710505600253964) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880243) (lf 140753461166160) (lf 16577880243) (lf 16577880243))) (node (node (lf 963857191810515078) (lf 9371909846634584522782) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416639157) (lf 972868789379727398) (lf 12416639157) (lf 12416639157)) (node (lf 8523620447) (lf 7231871355800711905300) (lf 8523620447) (lf 8523620447)) (lf 141304359002305)) (node (node (lf 99517413499013) (lf 8855401025763917086774) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 140750642962500) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 6494001601647080685604) (lf 7449944167) (lf 7449944167)) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 85221547048972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097464516) (lf 1153018270757289992) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192090799) (lf 9076861030542101807152) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1215997189164187654) (lf 139650862661696) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702322573477) (lf 792718756635082774) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 9076861010750892507148) (lf 1777753) (lf 1777753)) (lf 69826975260727)) (node (node (lf 1261056277933621256) (lf 100067101294636) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 2056383) (lf 882802294390292528) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 1044916484390387732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195139)) (node (node (lf 127005338427527) (lf 117661166649416) (lf 127005338427527) (lf 127005338427527)) (node (lf 17248559281) (lf 1044953871208480856) (lf 17248559281) (lf 17248559281)) (node (lf 1908841) (lf 7231952429390097743908) (lf 1908841) (lf 1908841)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 94568603549726) (lf 10134560903) (lf 10134560903)) (node (lf 7010555477762724118670) (lf 1130494775464869902) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716473473078755400) (lf 140746615816200) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946257) (lf 1062957271447371844) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796951) (lf 140747891458070) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810643) (lf 9002749776382260445198) (lf 1810643) (lf 1810643)) (lf 9372058511608756486326)) (node (node (lf 1302559) (lf 7896026214343152943150) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 140749300785200) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 8560027923010472411158) (lf 942183) (lf 942183)) (lf 3178765)) (node (node (lf 15637880997) (lf 138004682096667) (lf 15637880997) (lf 15637880997)) (node (lf 1026932878649892996) (lf 140753058881640) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449960491) (lf 1062939679261327396) (lf 7449960491) (lf 7449960491)) (lf 3342673))) (node (node (node (lf 1006739467) (lf 112161729380396) (lf 1006739467) (lf 1006739467)) (node (lf 106114751783085) (lf 1098963530759962638) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443400389) (lf 6051198665889813790732) (lf 16443400389) (lf 16443400389)) (node (lf 141303419347177) (lf 1044953867785797712) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237015) (lf 7379481341585722294300) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 1062939682415673380) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 6051207677487115059220) (lf 6510321693) (lf 6510321693)) (lf 9445872513900345131196)) (node (node (lf 123158188507292) (lf 9297978767246163886132) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309039) (lf 140749837656120) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 9076680872263355498518) (lf 7315693605) (lf 7315693605)) (lf 3440927)) (node (node (lf 11611234443) (lf 1130504670667014152) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 140754334629998) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104396091627) (lf 792724799251415078) (lf 139104396091627) (lf 139104396091627)) (lf 3309923)))) (node (node (node (node (lf 1409359877) (lf 3277175) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125901) (lf 698139315498287116) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663115) (lf 9076473698983914684424) (lf 1663115) (lf 1663115)) (node (lf 9298226494919463764140) (lf 1044931877553176624) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112710479093893) (lf 105565330604086) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 1130531059751780372) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1153022669072302092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415221) (lf 9003056061838852423768) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7896026205551422750854) (lf 139648580960286) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 1062940781927301158) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 792714903646765076) (lf 8523603999) (lf 8523603999)) (lf 141304224686305)) (node (node (lf 30239724199943) (lf 9372026953419035902006) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702584) (lf 127553751547984) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 7969741127546529169444) (lf 7449927719) (lf 7449927719)) (lf 3244337))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 1130531059214909452) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097415308) (lf 1153022668803866632) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114734831) (lf 7969876246530466807864) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671480971) (lf 1638472) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025317) (lf 1130511268676403222) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549291054346977352) (lf 8559955861018387841038) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 140204310421719)) (node (node (lf 1286299) (lf 109962706092076) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 972874286937866288) (lf 1400987) (lf 1400987)) (node (lf 1585320401457315920) (lf 8560262109091584475156) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3318163)) (node (node (lf 11208532105) (lf 138551887888456) (lf 11208532105) (lf 11208532105)) (node (lf 1459208065542299652) (lf 1071975468972752984) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1621353597059760200) (lf 8707691955289546227748) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 105563719991326) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 1130504671069667342) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513271053890756680) (lf 9002983960264349253640) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856716849) (lf 140750642348100) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 139654083887216) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 792723704772952100) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827027) (lf 7969741115451901263886) (lf 1827027) (lf 1827027)) (lf 2072827)) (node (node (lf 10551960982613777399822) (lf 9371846805035894243374) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559213) (lf 101165472284728) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 1153011674626949142) (lf 1990885) (lf 1990885)) (lf 3211535)) (node (node (lf 15637815433) (lf 1130481580922486792) (lf 15637815433) (lf 15637815433)) (node (lf 15503909065) (lf 1099008061853302892) (lf 15503909065) (lf 15503909065)) (node (lf 16040943819) (lf 140748494864420) (lf 16040943819) (lf 16040943819)) (lf 3277145))) (node (node (node (lf 11476770955) (lf 139649520484396) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607919) (lf 140754333843470) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832836757) (lf 7969660049559096819724) (lf 14832836757) (lf 14832836757)) (node (lf 1153054011731837160) (lf 1108004263508508752) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5838921751) (lf 112160655638556) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 1130537657895387172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843421) (lf 7969669061156398088212) (lf 1843421) (lf 1843421)) (lf 2089087)) (node (node (lf 1351717) (lf 109963242962996) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 972885282054144068) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 1071939182068891670) (lf 15906709733) (lf 15906709733)) (lf 3227941)) (node (node (lf 1053937981860438154) (lf 137997836746760) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12101532535098593320968) (lf 7969624018563054534664) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 139104127639725) (lf 1153029267886997542) (lf 139104127639725) (lf 139104127639725)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p33389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dac3ba505183fa0d12827c5a707ce1b4c201868f1b8a41346ed4fad9f5a1f0a826c023203941262d3840707ce12a42538d531bba012c82187530fc61e3c8248d9d2097168417181a6a093169c20383e70952354c0939047839636e2822c48307863712820c023003e4102821c06d0242008c820cd090906371281fc23b034940f60998db8a077401c0d250399bbe40de25390358a961322803d0070f2140ce1128219068940a681484c8a06304bc684502f829e05f2816c06520554036413900ca057049c6a950298a96377a813c5ab0e0e3f24812c5650ca1408e2b585bea043058c1a2501f847a069280ec5790785406e0998dd2a0331c1c6ef501788ca12d280ac68f202716342b3501188963762807c827004640363e183c2a01700e40a78fc2a0130b8c16950078f6620142dd500587d210042df856f1b89400e010801d191d0ac601c801700fe0ac41a2500182ca3f727ffc7e30ea53ff62d8830780b60f9a182c30506620c1a7fdc0311f9d3fe608d801100e53fde16d81a71f4a17027fac23b034a02cc7f9c78b1fe320743b04fef89520f9a783c011001a045240bc00d022d0b4e2cd8053034d0b3e1698329059d18861c98f06823b0d3c1a4834b1265046608e80150231187606880f48abb18842ae861c8f2f205c3cb4fed8b22066a7f5c47909e13fa603e80a49fcf1a3c3584fe58b1a1ac27f1c10701ae0b4418e4fe1871a0e440dc4fdf87160bfa7eec0d1022d3f6e2ad855d0ca13f663d988049faf16247774fd5804e08340c24fd381e20b327e8c07d01953f3e03e80a89f9b034403e80188dab1b8436f872a8da31b442b186d49c3f388471186551c3d3f2e2d981b89ee30e147b847b1864a1efc3d8482385ce20ec3d4c8230f513f262d587070d9d3f1e237850b01d2124a7e2c22f046e07dc0534fc380fa029a7e0c145027e029a7dfc4670d350ac615880f49f7b07dc00c4fbb85b6069a7dcc7811033204440c4fb785220d127dac32d067e08b27d9c5af0acd3ec63de874c9f5f01547c3477d80da1df47d6c8270e9d3eae3ff879f903a1e7a7d4c5bd1f4f06947d2c7bd0ff51f563f187d49f4720943cd4fa1904a1d327cfc1f504ad2aa65b982a515513e762b386e30d2a13c27cdc40d0ba520ae1b8839c8e8720ac3a187e70a751ba61a786e89f3313d43734f9789ba13bc21c46e98db61ba27cac05700e51b9e36d86e68d231b8c3484f938ade0fb41e04f918eb61dfa7c7c47709e11a4634884f09f1b0a942b88f8b8056061a7c4c56f07e216fa7c3c1f50106032a7c2c6ad0df102be29983950e1d02ae055800f015d3dde7bb853a9f07141c1e384389f031b8429586c90e193dfe09e837901f605727a6c3711e993df635486a30acd3dee1ac85f30dd93de629e8f7787423dd63f487eb0f753dce2ec87389ee307d413b825c9edf0e243874f6d8a3a04f407e815b0e8b127c3a287768df7143437d4f6b883a1b9429786450e1e0ccc2f147398dbe1be437d868f0b0e159a002c009000a109c049473780161ce439b4f698a7a1c147b3c8350fc91d9641187649ecb0e4c3884f638cba165c2e04f618ae206127afc4a707cd3d7623b8f5b890e13c2128c08304a2032a7acc6bd0aa616fa7abc17b0a0a05ca7aac0011e5d3d4e14c83449ea3141c21d4f4f85220c027a5c1611e96032a7a6c34f07413d2e00b81169e930d9c1b5819a9e8f152c0bd4f2b827e3caa7a2c0d102351c4637087109e87010c00c4f4188ca13c279fc50709e1206e79e85be901b2094406473f8e7e206a539ca7514e613c279ecf350ff93cee2c8804307ad3ce63f187c89e6f058408a801701953cd6413877c9e671a3c3694f31853e0c723c2c0d306891d063a08784810f05140434f2f8ade16fc796cef107853cae278832f02a93ca62d685b504b13c9e280841708713c4e0c680188ee73c4c3b94f258b16186a791c6e1037216bc2d987109e43193c78c4f1f81ae045278ec0d102293c6e0fa827504b93c6620b844c9e2f193c78ac0c904b93c4e41b87e49e2303bc07480189e1f0324786c1f504b93c2e28384909e131f7429e4f078dc214bc327870e9e0b16d40dc475b903a1d6a404c81d10113c0e36f86fa9e03209c3e14eff800215d42fa83c1101220743e247d9906e1f6277ec76b0fcd1e5641687948fbb3b043f347db8fd61f723a2c7450fb53bee13d83b89df31f243f187829def0d7c76e470b8dc21c2a77ac0010ade0f04779c5bf1de31f0c41387fc9ddf176430c4eed83ea0962775c5a50ba53ba60fa8613031e08ba773c5810d62158c2e94ee58ab61b3a23dc47b09e13b8e29f88309dc316ac367481581e60f4c24c47478e8e205276fc83510513b760fa82329db7106c2784ed98dbe0dac30a86fc9d8f1b6c7634ed79d920e7a76ac7b70ed720b43b54ed383160d8c11647a5905a1e92768c0df0d3a124a767c2911d9b07d41b183449d9704ec27e814a9d933b043db4ec789fa1baa3f7c77b0f7b20943c345418a820e8a3a5c74b0f791cd639a87ef0ab11e6640b87989d8b11942494ec3832207a2760c82d10553afe3da8ebd906e1dca75dc83d0ef31fac3bc4835906e20d275cc08904651dbe1b1822e8e930e842a0c835106e1ed229fc7490edd0e9643d808f11910e8e1d2831f0745132e2a084cb0a7d3ade188836f07453ad62f1833f09e1) (ReplayFast.packedGroup 6 0x7b40f38c2320b2354c03182ef0b6a12a478283e7023208e406483e90802055c6668dc50092008c05d806d1f421d72844c21f068941ae00f806ca0b309843f885b703da079c611804b0242342403385b520b20fa42008dc520d6129c6ee8599200a008c40187e30ea601b2835c0670b6a41642008dc500460fa48358ddd20e71fc42cc83e921121f243f18803200941ae3f882f10da23f2c3278dd90b2e197482050598fe22bb4575847f07ce14a425384a31bba13c42cc84411bb21974241904107ea3712820c7f10906406c6e285bd205b008c7964fd98eaa3f642de4fef9fb21d527adc64f1ec9375633185bc8fe3375481690ab1baa169c7ad83e915da2bac3f88d5300ca0f9c7f78529095e374c1f98dc50b0641623f8c7f120e60b8c6ee906b0fe20b54839804d205a37542d38f5b07d23d7c25380610da61b44666855f0ba60774329863f1b5641046ec823b0b3e0692409c7910ab21ecc3fc47f1a05a3d6c6ea81dd1b56204c2c18dc507e6374c3f88d53207301947f747f19eb6375481681dd1b56204c2c18dc507e6374c2bf8dd70b02376c2b49073009a2bb4575909300c2333411d81a10f12209c3f881211a1211fc81c8ddd0b421a2c2ac85d51bb2111c220847588ea13c281ccdd51026160c6e28f5b07e6374c1f49038a1273d6c6ea88130b0637141f98dd30afe375c2c08ddb0ad241cc02685a707d22bb457583e71ebe14a42518ddd0b421a2c0d38789104e04843f88d090ab211fc2ea84f108823762409cdd50b4e3d6c1f48aed15d6204c6e983f31b8a04a46a9806507ce14a42579059a0b240c2836c44909e1204e839804d20da37742d081a70f12209c3f88f5b07d237542d385d3102601946a981211a1212142418ddb1b8a1a2c8584813a0e601348368ddd0b42069c3c887b310263d6c1f48dd50b4e174c3298aed15d60f9c7f785290946354c0908d0908fe13c42218441199a376411d9092a0db3d6c1f48dd50b4e174c32990771aa641ac839804d1baa3d7c820806120da068283bc06509660f9a820c78b103a1d843c388250f361e2441387c320e601346ea8f5f2082004c006806500c2354c666823b016e09bc03b82010242323c684814f0906406c0568dc508460f12839cd9d205a072c6ea502d9b7240b402d90731ba604c484e80331a1141ce6ea902d00b63fbc84b506d8476333282cc04107ae1224857502d9b72308c81690771b3a36e46118dd50b4e3d6c1f483e70936416485a8ddb20e637747af8dd307e637148369056a0e701342d09072a16b3d6c1f48dd50b4e41dc2c085d320db41b40f14f698a2e3da283bcdd5039a308c6ea806720ee36e2849d0930c5d42ce1cb8172a16315e42ac90939bbe19c433b9092900f209c40350af882e13c2856c5790d4142ae0f08c22a15302dc853c8250eb9203e40e880ea14b082c2ba842b20e9428e03b80b2a1433e8c137509f9a1204846a9509d9eb60fa4039509b8c5e1e443d98812a133058408b505b847606943c5881d0ec202dc03b905aa12f36e47ad83e90932354a84ad08b1a11416e8418c8ea08700dc03947ab906e1eac192443f8a0e10fa815cd531b72049c6114f5b9baa3d6c8158061199a016c61180651aa6019c6ce804720d6416c20385a70476410c3a987e30f1e40fc0d085a10b3e0b546ee8dd9094e1b44369863f0abe174a815c05b1846019481550578b4e415a849cdd90baa375a848c5230a99423e34786cca11b15fc2ec866b0c35422680d9044a10f374c8438072893312640394f5b9eb6308c8448dd4a11700cc03950739f761a2c35e90730f21422620588be893300cc0918d08892b125426b8498a10f00cc0988d08a10b06941388fa39f461e1a841c03100e542062a7907f85b2069a830c03d20c1406e24184852036371283ec31b02e541ee25582f3023141e60a7817302fa13fc0b2854ca0b30b6c16c90591bb941de09381331aa63fbc6e950758baa17d2837c14f014d3fbe2d384071fdd41a62bf803d0806418621a83d6886710cc21784f0a0af160c82b50558a5213c2824c789104e1f0c0969068a08f150c2644f5f8b4a101c7af502ba05636e27adcdd51eb6412280dc5791bb53d6e2b4854f1eb641546e990471bba406c6ce804d20c21d4c3f1878f20e9419e3498344a09f14bc38850478a9e15a47ad90551ba6406c6ce804d20c21d3c3a988270fc61f0c3c781a7034a0b54833904f1b7212cc815501ba08e15a47ad905520350bde17b82fb068941562d3840720a93d6e2a78dd70ae615d46ed8dc50902374c7ad8ddd20ee01348378d9ca0ef41843a987e30f1e41bc6ce9075834e069416d90671b713d6e2d3840307ce14a45768aeb095a405420e8f5aa0e71ecc4105071904e1fc42ac473f8e7e1f22837c133208d41b633e8dde843300e40a7807f04320292835c1291ba541a68228d08a0cf07746d5823d047637642258ccca0cb01347ddc5a11f75415e20185d2a0ab174c33b8ddea09337548248dd320ae367402690551b7241843a987e30f1e1d3c41387c320ca100c82e8dc4a0cb169c026905d1b8a160c2e981dd1b56377c3388dd920c7167c80f50618b4e2bb4575806d025204bc00d80232006354c6848dc50806160c1eb83e708ca1224217905f896213c282ec0230785416e0ee8daaa0b312cc6a95057a08e4156824901aa0a7)) (q (ReplayFast.packedGroup 6 0x1d7405a87f10576041411b81c91b7212c42048dd30262342402b83d9206237742cc83e9080a3d546e244b1857604140e48db90b6a015c1f384a9210d121e34586a0846f1fc415d8487080a37142048dd307d236742cd81050fbe3e2468487fb01a220943c387f10b360aec082805707b208dc08b81a702c2014466644879b3a1d846dc87f10b360aec0828057090e374c84e84a907ce3fe42d681db05aa37646478daa890f1fc42cd82bb090e112c6ec90051b8a0fc47c487fd104e1f0c0ed84bf1b5600047d344878fe2166c15d810500ae33343b184af0962121c6e283f10fbe42523b1cccd00a21fc42cd82bb020a015c1f381db15da16b46d585511bb208ec32e909b203d1d866ce82bb020a015c6ed8ffd07ce37742d68dd90ec2333403980112131121e02882bb090e1fc42cd81db1b5608ec3b1903a9bb704142548dd30fe236742cd82bb00ae01cc01b80331b8a34246ebc3f10fbd323e11e865d200e068a576c2bb020a015c1f385ad1bb21fc42cd8ccd03b601446d5865d200e407a3b0c2bb020a015c02882471f761e2c40e876100e600440188117191e055c8514aeb8aa218ba243caeb05761fc4576856d0ade376c2438dc49aa712cc2d882f31e6512fe83d87f08933166c25f81a6846f0aec2028dc50812374c1f483d90fe2166c16a82bb020a015c08d80d10fbe3422082c2bb1aa6041402c84991b72048c684908b093236e46a9812b1ba6102415d423184620cac11b480589b21132243c0370b1a0f5c2438477215d1e4632186808ec70aec01b8aeb0fe22bb4331865d1bae37642c484411e7e0f5a24cc2bb039204166a98d9d093204146e981251a121fc415d805303b636ac0828dd30b363d1c666823b034a1e443d988050ec60aec3f884051f1237127a3c2bb0066016c3f8859b03b636ac03983e9080a37142b788012021377e32a85b88ec71fc415d805300b6166c82d41058576014c02d87f1081242d46ee82e3219a36ac16987910f1a1ecc40888050ec6432c6ef9095019a04140ab83b51e8d43360ed82baa1971fc415d8409213a016c2cd849b07ce16b46ec90b78cba16ea24ccd53216e0fa46dc8499057542de85b8dd31aa604ac6dc50c980ee02da863c6430d094316016907aa187053c07a90bd802e029285bcd53216e0aec85a8ddd213a1fc485e90c18b3212fc80450bd857607246ce50b79aa636e415d84090933016c24c50b58812129c7fe50ab8bb2185a84fc15702f541862c490609d9f0e2c767503181a240c284ed09d0fe141063d98790a07b1c1c368503185fa046a7d3cf63047a3e9a814c3b502f5406e20b843aa00b0aec7d0c0371eb301540394c238b563e82400c23d0cba3ea23efc02d20823e223a9cfbb097f3e942df42bb98461fc415883f51b8a0ff46e9848318461fc415883fd1ba60fa415d84a920510aee84f8c228563308c8558d9d009a1fc48558d9d0b36401480d849b0576374c1588dab184640f468490b51b8a40c4400880310221f8c3ef875307623d640a7817d0a6a12fa85ac7f10ade008c7968f88a15742f4802507b8ade0f0a818c7f1216a16fa80dc2bb1ba60ac46d58c230fe2401480d907b1bba1664818806503863d146ce82d5009a069c3c887b3100a42da818cc23057640c46e9507ba0364014179903d1a1201947a25073a066029281ec2bb1ba604bc611501ba036354a815ced50735406e15d8dd30252308a80cc5b305e23cca802c2bb1ba640f46114feb876e05f23e4c4891fd50aee1588dab18461fc43e4849b094e12a46ee8d530096049c6dc9005057642aa802c2e321551f261588dab184640ac3e4804d21551f268158c230fe21f246a990191bba166480d8d09003e4012822c247034940163f88ddd0b3240a43f88401200a3714820c7fd0ade403280dc0650fe23d1416a82ef1b3a069c3c887b3100a406c2df50198f92354c032902b056236ac57685b120f60bcc3688f331e8a046c80c80af07660c747f1854b06ca05f23e4c7f120e636742cd87c91bba40243c887b3100a42742df47c9a0e6367461181210f9234223fbc44109e11f262d887f10b3640a42008dc50ade008c82087f10b3641143e487e30fee1e3c0d282d305aa1b4436990190d1237643128558a0e742f481550498ade4172815c7f11b7216dc81590490b6a07a2824c0652092377461183e7025a10046848dc5004641ca824c2b11b56308c824804d009601246ce8d53199a092c41050498b62308c3f8812d024e34246a9806520ee0344200811b1b8a0b5417e856f004636742cd9049034d42fe2cd907ea13b15b484e50bd8562070c6d550ab8386367284ecddb0ade12046e24fa18e0e1b327acd00300d9208603182fd1f950aee2cd81a70f221ecc40288211eb10ac684e8c231f4242ac3f883fd04c216dc5768aeb03ce019c0948d5309660bbc6ee8f050b3208e40978d0901a23c740ab816302c2333402490bd00da006c8018019029e0ac415d861ca17b1fc43aa874d0f662094402875d1f1202cc6e280750082006285dc5510b7942e60a780f4a16f3e242df8dc5216b15b42468ddaa163030400c50ab8fe2308c7d082610b6e42740f390310252354c03182ef1e894276611903d1f41407e2da85ad1b3a407c6ec50978b3640fa849c56f0b2e19742de4fa19f42374a82cc5db09e13e8613087f10b6e) (ReplayFast.packedGroup 6 0xfa42048405058a36646de8db700a215bc1d680d10236155e16a8498875b36f42cd90ca858b04142ab8af515e636846f08dc900a204c468680d11fba053c07a90010432046c0b18291068a0b5400c9033075a0b1404080ab20f237b422684230cea15e41de82890f8208e4869455799262b6c56e8d9f1b3604c42b78d0101a23f740a780f50432046c0b1829f05220d1481982c50156368c21183bd0f8e3c0440c87fd0d42155c7c44c9380a2166c6498dc70ade404416a811b0b7e005c06887fd1b96342c780802d1f25324e2cd80510262324c8088dab1f11324e6498f6f1a0d372e21184250152089c6f14dab85aa1fec08d81190f7a005c0a180d701a203640d28a83048e3444298844109e2058c0a8907299271264649856d1b9d324e2cd8499034e15a42b587bd1b961fec11385c30ca6196c6e68dd10bb21bc430c400583b606a403783e9020a10242028f9b000a03447ee811b02ae0b547fa8dab1b42324c0288077005202d43af8ff11e021e2c1e0854f034d36ae6d5903b191136ae2b780770052376c3e28f010eb61ebc3fe80930b7e051c2cd8da5076e05f429a8458800b00146d58d991b7a34142cd8dd6800b367c6858c911bc2014401280771bb61f043e287330eb603840024dab8262340463b8d0d0b3636aa7cdcdb71b8e04c468380d11fba046c0ab82d51f3540ee02890109feb3fd42138051192640462b784989f3737246cd8c8d00a2166c0d380771f353e9e20b8f829f0b341c0928dc6835343540d44f8181d60372774c56d0b7d376e0148dda98471a3c61148bb87060ee419482fe8353416c7748fa7035222ea779cef1077922ee45d8cc09dd3016c1f385951e0a06a47d38105101e22ee45d80ff01fa22844308ed98a620e340b44d59824604ac685480f9aae352c6ac8051048e196c0d2878b0f7a203c3fd8cd7a17618ba0d4c1a919ae43546624cd79f4e06a466081051f02416c6688ef300b63ff4782859b0902336466a8cd705c6196c2b6900705a506a686a81a88017002c05b4ddd806e356e2c183d69a9f377405d41a9820a3e9c7c0805b199a3c141f385951a9e013c0d4855b03b6420c6ad8ed91f0a01dc7749005847636726adc03707ae105c823844c9a9f42746ab8d4b1ab21204028865b048e356c2b6903a83533ff402d8ccd1e0a0f9c2ca81a9210601cc845801b006e3ba47c28077200a033468683ed1a0d06a66a7909d1aae352c6ac90110902014432d82470352356c3de856d0ff616ea86ac0591a113e067c08104a1a71ef40d04f819f02434601b90cf80b601ca866c02d2039432e6db8d051b7a375c6dd50c58ce2174a861c5a5211d429614b80dca147153c1e0400b9fe2002a84ecd5707da354284bc49109ce10e284ac7af0f89421e6ab8d4f1aa235746a5856f00a21d4a7c0c05b199a3e046e383ed1bc142061eb858d092541de3fd85c38b86153c2e0505b80b63332818c53302d1407e20d8086a00b014480f90051a9e0b8c6e1501f80a24014808c2d905b63572802c1a70e7a1e3a7fcc42707813fde85380b89f4f015c6668fa69feb32242138d9a9f4f041402b8f95006e00c4008811702ae3e9c08d4fe39de23cca7eacfa51e653e9e02b82d51f4e22fa7dfcdb7084e322a7d3cef31f0a01dc1f38d090b2a3ba402881a71f371e2c7f880b49f0b324c1f68c8c9f030fdc1f58dc89ef73ccc2b7802d1e593dbe16a8f449eb7034480080191e97107c2264f4780a2425a79bc59b03493cce2b785bc9e0b16b41f34ef399a20fb46654ee99b420fb46cd4ed99b5e0fb46d44ec780a208ec0d28ff301753ad62bf85d29bbb3fcc0d04ddb884e3e4a6ecc025084e0efa6eac56d0b85374e2c483d69b8b04c46864db98d36159a6d5c427005215bc7798f929b3b02dc7f981a49a1316d41f34ccd8b4e0f9a647c0d11fc52bb60288ff4906f01747fc482d8b363fda413c039218520062cd8800904b15ac6ea481f8b363e9a3a9c59b0ea5207602e8f36902b01747a548118dca3ad23fcc049212d1fd632c90a48fe7013481f47f180a642023f5c6db1ef51fa636f8f848fc7160c7cd47e18a0e20520a5c13b0295056609e815882bf04f40af46ef8db61bba0a6c13b0299052609d814882bb04f40ae415b827a056a381c6dd0e051f4e13a8ee88dd71b6c37546ed8db61bb2382c6dd0e091efe1f890c48ee31efc3b847678f7e1d9a3d9c7eb0fd11d563d987548e7b1f8c39e44d3905a134a3d0c82d0f411e9e41b87a68e77204439d47cf9022207a3d7c81d0fa50a3e413828e8eb3209c3ac4415904a1052399c8250e6515663fc85588f5b1fd42ac47a38fe61562269c7e109a510563e78414864b1ebc19247a18f5a0c92147c7a1051d1cee3d1828e80171cec00547338e66002a39ec73d00151f7e3718fbe8f8715dc7ea46fb8dbe1bea3c3c6e11edd094602f825081bb050c06e469b8dc61a6a384c6e10e111c36370870c8e1f1b843874155827e05522f1c6e50bc51be636f86f88def1b7c37b46f58dbe1bd20b4c14102d11bf636f86fc8ec70d6c76347618a5e3d6a3aec5b120ed12fe1c78f80815f1b8405744b180ce3c1215dc50d1db108de19c83330601041615d810500ae08dc0e48db9096210246e981311a120344019801900ea1fc42028dc50ade0fa41ec90311fba37740ab81610b3233342df87fb104a))) (q (q (ReplayFast.packedGroup 6 0x39446f9859b1f1a3cf46854d59830e37ca6aace9107d2077c75583ed21a239c2681c05b1a063a94204908a9aa3120c7384d4f85b21262681c0331a9e363c02b8d03038a01cc70681df07d2101466d8eaa9a9f076c68ac12b1ca1340e0ef8eab1a2a39c46818d4d87da3a42681cd151a0639c268ac4051f41340e0ef81c51d563834681859b196e342c3fe8f011bb63a42681c0311d22340c0e281d11c1a37cc2cd8d151ce20fb46894d1580aa10140394d13805e15c42de87fd1e023cd41e08185084608047fd4d0f838a3832685c1d11be615c42df4d059d22340e32d8cf788963ac266dce911ce233d434a8e370ade166c2df87fd1e020744669cdf319a300bc1e146958b361a52667c3e9080239c4748865b1e65332e1778475096133262da8475197206e2663c2550b5e06e265cc019020e032a23ac1ab01920462176cfe31bb5089600c80cb052e06a61c6830282f311fc23a40b5876e05e2002c0b5000a06a42048ccf03920bb41128cc885db02d40d4840b19a210240028059080a332c66783e9020a07140388cc719b6199c2e187fd0ffe3c043d787bf08be116c65c82ed084a3d6c3368cd2816b00140e680b49983087c2ee8daa8c5f0e0c1dc44d38a76134c3f345518aa218ba649c6670b85323614882c89907053c16740b58352102400281c90169164e14c87de88f707f42b340bb89be139c22640b5835201c400280590b6a10146e483e9020a02d46a78da51b7636b433385c30ffa1fec3ff8f01214e1e7c3d78ddb08be324429a80bb047208fc2588de50882111c23d85931aaa05d40a78d5888f72bc4577882105ea379c2cc8f7b1a1603440a7847b01ea05f41ae82ca817709c405c8397213d02d62da80b50b2602ea467c417083e41ba05dc1050176324c6a686670b861ff43ff8f010f5e116c22f853502ea053c7df812b1906376c6a840bb9b8e33046a686670b861ff478080ba8b273f846e040bb8f7e33dc0958d04816b16d408280bb0882111c64680b515ea2bcc6de8daf1b8a3f74068811b05ea06ac467847b11a2236c25c86350fbe23547d984ff0b2619b42a6447b891611ea467c8d1111a12e413388d502de22ca05ac8cf1fba03440ab801900ea340c2b78d0f0cce170c3fe87fb1e02429c05a80010785343e6d985991f121fec8538f550169340e6d486670b861ffc3d7845f19af12e44684c8d85fa208432786d0919f36d446785991b66344c33387bf18ef3bc42e148cf9bae3e246818d150ffe199c3d7845b08be1094687866d05db12e446740bb9eb6371c08282ed0372046c08c82390722097400b815702ca07d422684170152323463b87c1214e02e605d8007017132366d48dcd191a3d8c03b8ff70ff50bb60d582fd1b6a0bb42cb85991be90bb66eb82ed1a06196c11f8cd7111212e422f4db59b6a36da6e4c1c50009324e6498dbc9b8f37146de462f847e18ba6e1c5610c2d3706298816899af165c3e887af101a1ffc66b4db58262341a6d8c5e11b5701fc0ff4da58812102c6f04da39bb6109c6ab45b99de216e26a6cd4d0256369a6d0c3b51b3f14d40bd4d9b8b3640126ccc1731eae05526cbc4251f25355e84a845a9a9f10242028dc69a97141c688c417086d34061c7834499b314d40ba4cd58a061bd2662c053217d31de3df8c7699833e146a84c938256355a63bcddb18ed32262b790c085db34446eb8dcc800b06a42058004844b04ac66040058352001411282ec956313fc24842ed99a236846d7823b05da355c40f859f0b4237ac6f78df100a240f416a88d101fa353a40fcec701fa2342176cda103ca01bc20482ed0b3e16846f58def05e640f46f842ed9bc233446d08daf04762bcc57a81e51d8e055c08b811901b20bb4468888d0972097c220844711aa13fc2784225800a07940d48105044a0fa42048405156233146638ccb00a6207c2b78cd52182126466c82d5207a336a558cab11b2e367c6cd86670b8636943fe87ff1e021ebc3df8ddb08be34046448535029e0ed40be4ab1809e166c1d68dad1b5215bc7c490c109321fec6d982d50f7a06941238db1207a36d2112c0050352089408246959e8e199c7ea422583ca01bc1f48409080a08946608cc5199e332c2cd8694844b08946a58d971b3e366c33385c30ffa1ffc78087af1bb61efc22f8c891a0214d47a28319205d08961d68dad044a36a21d6cf470cce1ef483b42258b3601442b78f891bae12643fd82d50f7a3d1c6a68f451a0500160d48005044a076c6de840902563782112c00503b606a41f48225198a332402982d9093215bc2028cca844b00140d48105044a0eb2407c14f010d0eb60ed8d99081204ac6cf4225880a203c0ed8db70ade2b94571859b009e01c41f485bf093243043fe87fb05aa370c78087bd1bb6069464582471b8210241d685b10882111c112480f809e0fa416c812b081240446e34005835200146608cc519a2166c03783e9081210146678ccb0d2b375c65c80d102360b547aa9010800b06a408280051aae352c2cd805103b62abc558807107d210242028d55210e35442d890111bae3e2416a8cf70ffa3c044078ddb0882111c641822599261a5427882250d2e1b4a34ac6950da508960a980f50916141c16582250155324e00b80d509e2054c28380a68f8f15bc2df42c58ad619842de4005800a076c0d4806f00e2) (ReplayFast.packedGroup 6 0x18403e801901a2363c0258be700da1d443d780d500123aac7588be917ca0a8474881530cb6116c2118fc282c700ec5f3821902c638da10cc22518d6012475880091d56165c32e823f00da1d447ff879f100609bc79985bd040239c42b68fed058e3aca0b1cbe917ca08840a78219104e0b0c15a8d03068a363c1d4816302e537361128c6b009200247558eb10e9a1ef40dd8e0d1aa3091c79b4be780123aac758822518d62fa45f2800100060084011801f1be639c46a48be719ea35440dd8e0d048e02dc7f98f369aa33ac40048eab1d22196c2cb822518d638dc3409005117a383420081bd1b992f9e22184490f912f8e0a780d10c670af407a46319be615f41e14009844a31ac004804b009a363c6e78e0c801300246f8428f840e09ba004c0091d2201841128c6b17d22f942aa828f0042008c00e8df31ce232dc2018f3b199a12242178da88aab089463583f907de3544752428f9bc238dc75880091d22197c030822518d601b43a7874d0ea23c043de879f0f5e155465b807d00720a3c00c80d11b1d15562aa803f008237cc7638e708aab116c21184271ce20b5e2c18254851f03dc7588de11c6e418c70680091d22197c03085a700fa00e414781b90032070414b81cb029e0c0c1938333045e116c21180ac8543110c836428f8072378471b8eb100123a4432f823904de080410ac14f1fd100266f08e371d6208946358cf50012394414787bd042a072c706428f80123944147822518d6378471b80490e9a1d5c3bd806d054232dc03b8df1054232dc1f4822518d60b5c738839987de3a4216bc28f0b0601040eb83d71be6108c103809485430a3c1128c6b1bca35240eb8df3054239c42418ea507f23a42150cde51a9215f40c38185053e0804413428f844a31ac01081d71be500261128c6b0012008c00f8e711a92120c6e442158b3e1fca05cc2a71ead01ee2c085d28013378471b8eb117ce2f8c11f822518d6375c0248dbd0e9e1d3440687510f3e429c05c80b7001201ec10a865f1d21085679a826f04e215541a583990a3e1c0c41c883d0f2a1e843bc8215054205740c382d70aa60a3a2aac6310aaa18ca6ebc22518d6378471b8eb1047e012400e80771bae36f61128c6b00da3a441f783f91ce23a9424190391b793dbe2118f5b8afa0f026f6c59f003a37b27abc57b030d3b1e2be8ff8883310642f14df585220c0a6f0c22518d607747288127026637826f8cde51a9137be2cf804d1bdb091c0368deb9f6206921dfcf01077d379e0978ea49bcb08946358121025e37866c790391d49375e854874c9b9f089463581cb207237367288dc982663a926e2c1211b1d340e1128c6b024e048472882bd1a91095620183d6844b089412a805b0812420a12ac255196d33de3d7845a84ab09547288d031c6e07540f081c91be63aac7068571040e372c3bd877f0f7a1e7c7a38cf51d22199c67b826e9b7b363c0918d489b7716e41e04d4d80a236ea12ac2251a0638dc6a68e0d1b7a3aac2088dc50b3e3ac402d90390896363c67a805305b208ec0d0878b1fe202dc84182549b8b37146e44dcb804e081c0c24dc5844a372c6f9857b0afa37126e5cdbd03b23aaa6e4cdbd1d5635347068dcb1b1e371c3c48f351b9207646f94dc9844a3724738848109063acc6a482a91f1537266e482249b9736f4755903904493726016802f1a92061c15384851d6500b601682a5030d371e029907e9b7b340c71b8d4d1c1a08942cd84091a1e371c2dd87fb0f7a3d1c6de8cf500a6112c6c78eb1095208f40d182d5106d371e112856f0ada371673884811d6536f62cd8f47034a33dc67a4dbb80ee40126a6c225081208940df8df31a9a0a9c1528eb31b6f12146a44d4d839a3aac6a6805900e5353601b80351ce237cc2b78d031c6e00bc0c38f351a1e1ff46a685c29b6b09bc7d585c29b673cd43fe85bc9b53119482a4da58a0e406a689c02f0afa0f0c1528d0b8f961d040c34d05840e36aa66dc48d1d65334e0e58e50844b3a946818e37044a006c01b8035006239c46f98cb7040e36a46d54225844a3a946698cf500ae01cc02b8d031c6e0fa4202840b1ce23aac74886670b861ff478087bf1bb635247e68cb699a708946818e3701623e541f48405081639c47558e910ade336c3338e0d0b861ff478081bf19a52bb6028823b0b36421212ac077196d08965768cb70062016c1128eab081601ca112c05b044a2bb465b803104aa38340398cdb87d2336a12acd8f1b4a3a92112caed196e363c7528d0b1be636cc6da8e0d0392073475583e900fa015401884051a0a39c468985971d62331c12a82249b6b0fa46858df3080a102c7388eab1a0a166c6894db395da32dc6aac055210534562d190c499ef08f467b4d0b83aa3452576cd8f1d4a2bb467a8d551a1536be01a80729a1701546854dab8afa061477c83c29b530fac7484d559d4a0fa46c78d031c6e3694706812b1ca207540f08df31d56009c10385710b363d8479a87fd0b7a343e3338e9095db363c75280771a1e35540ab8aed1c1a36960e48d1495db340c71b8aed0b36102c7554d559a1e01dc6c7804f011210142058e711d563a4421f8029084e376c43187c101f303e43994d0f9b1e3a9402d8d0b80e600cc0928d489a07340c6874cdb880a336a40dc59b1035340e6aa8d031a92077c0ed81d11d56)) (q (ReplayFast.packedGroup 6 0x430623284c3092137961638de4a17f07ec12e50bb8c0617dc2b346a58d4a1aac2b350a986da144436f8609082e1bf47c7cf8f086d427e77e853ca13b027c0aa509582be421e3b9853aa0ff0e1c1ca872ea0f30fbc1f68c68a0ef397c62583fb1cd941ce2ad85610c3e1a02837c36d0df13f362888fcca0db0d2c131906c9bcb163c0cd425f8c9e096e12f833304b51fae2798de50fd541b60f78212a07b06ac18246418c8240f282dc23704b140f61c9870e9fef140c7fb40dd88da037281dc3611e0540ce26b84b4a05f023c10950258eba342418050118c4e40161c0851f0e09400620f80869c6f037c71b4ff78e463c0a7fac56320493fce27c86ec9fc70bbc0318f1c8d2f1a5c0694fd9835609627eac1ef04ca084a7e6c36d1e053efe27c87ea9f57181c2fd85668fb70dd4381449f8fb6127a7d0c18b05260b226f3c36b1bcd3e6e0c582c89f17189c3824f8585220b32759c1b105fd3ac676486ec9bcf140c6f34eab906a1c12752c2971d2311a406e4de78e3e379a738c35b09fa17943764e6f83160b2a728c3e10acd38de34e82cc9c1b017c00c4df38bd61b9a1d8c55f0761379e3058f029bcb20c43d985369b9f3aec0af4dbd81ca052a6dbc57f0c2e15842e94d8f85a2356619c822e99eb0ccc1174cc7870a097265bc47309e131ae35d87028fb71f6c41e4be9845a2f8e0fc86168fe3123c3ccc0411ba51e4e2c386b10763159430b43998356095a1bbc57d1b950c96205905a812716042c18e6e80130024225809281a7034c14e424980be331a112c57100421d3c3a68f350f7a3d840c38f3706a207bc0a9416380421df47ab41538b36013479b81a7051a0ddc1248799064903562cd85710cce16f2049c093073208946358cf50092054c738802300da1d343de81631c1a1e4c81f81a71c6e0b543f88eab0ade03541d8831c81ab024c1cc822518d633d402481531ce2008c036874f1e6a035414f82bd1ab11fc60b18e0d044a31ac67a80490732054c738802300da1d343de8793207e38dc0ee80928f270e641128c6b19ea01240a98e71004601b43a78f010a9e0f0a318c59b1f1117061ec811a812739442e08399044a31ac67a804902a639c4011806d0e9e1d6406a8147029e32dc03b8093084e3a422e0c399044a31ac67a804902a639c4011806d0e9e3c0406a85c1007e18c22e0c399044a31ac67a804902a639c4011806d0e9e3c0406a85c119a237cc1e182c70af23aca2e0c399044a31ac67a804902a639c4011806d0e9a1ef43a78f0101aa058c706861d1b1e1fc41e1439982a639c4112839918d51556080873682a703540a984831d4909162b880210b3601243a7874d1e6a1ef47b081870ff23cdc0d3828d06a2090412284898f561e4c109415381aa3a442aa8153091232dc06a8041044a31ac67a804900da04a409980211b1e39445f18df282a708946358fff1006170475583fd02a517062448cb701aa01040048be917ca160c12a842f088e1f22244c0d502c6383467a822518d61224755859b091a3acc2b68db71d4a0ff42e04db7890603520a9c1631c1a166c06a81530b7d12262c180d50082095420b80d50b0601042448255011210ea6a4c01f07e60f0a669c2a5030103566a4822518d603546f345519e62061a06ac22518d6048467a8de51d560894635801f0092154403680090e9e3c046c7806509523c1420080d482c7058c7558cd3044a31ac6e78df30042058c7558cf5009236f43a78f3501723acc099812d1b6e3a92668c57d19a1373e0b181c11d55343e1a284758d260a720b1c551044a31ac67a804902c63ac47384163844a31ac67a84751c6e01242a8822518d6058c0368fff1006343c2e141638aa20894635801f1a923a4433384831d4a373c1128c6b00da008409981631be53d5e2b88dca9d63008c2b78df180da3786806874e9baf053c0564dcf9ffe200c2e14cc98ae233226e4c1ff0689336e2f081fe88eb11d40e38eaa88eb33d41128c6b19b611d41128c6b009206ec6f98dc5804201b266dccdb037637ca66dc22518d600843a78f350386394405c8eb31f1a35242428dc897cf15c42cb865d1b66372a2e0c3a904330074024806c81ab41ec73840098b82336c6c78be701aa32dc75880091d56165c1128c6b0432011c02680491c1a33d4748865b05da39c46e68ea502c237126e6c4a9080234226e2c22518d604bc0998d491ca20bbc78e421997ce0862681c01d00d9336e5f3822518d6035465b801d009601b42e0cbe71d62002475585971ffe200c748865b0b81333e00e85970cb633267ec806c97cf00247558551844a11d463544a3894a128c27840d580123aac1128c6b01aa11d61fd8e908587108c1e040d580123aac06a8df30ae23ac42cb82c304320ea67ff88030b7d0b0e1128c6b008e012c02680491b1e383467a80091d563ac40b08fd1049638dc340865d117a0f6423a421997ce08940368c6a81ab2f9c1128c6b01aa33d4024806d01aa33d475880091d56165c3a68fff1b9a20344018e370cba15442de40d58076018403e801901aa35245f3822518d62fa45f282191c6e08847e78fe90a1e0a8406c8dc484333ac40048eab1d22196c0308597044a31ac1308681117a0f640978ea5199e200c7ff806d009601346c78cc91c19058e0de8e5082a715b466d40d5844a31ac01d816319ea) (q (ReplayFast.packedGroup 6 0x1c5158b4721ca006c56f842b0aea0f143e587410f8506260c490f30f0523c62138876800f001c8728dcb141200d457b90e321d22e1c00d8dab11e22f2c1f68ba291e3001c8728dcb141200d4196833f046643a45c38a4121c600cc5508ba309ba13bc21e842711e1372e00390e521d22e1c520801b22062bdc01f8dcb17960fd4882844b17b619742cb82ed1745441600390e521d22e1c00d8a4122062bdc01f8dcb17960fd453782190e9e3c046ed8ba29b972a8409781211b962eea881c3770f063ce48818ec71745440e1f78ba2a1d300dc0208a09154204bc5dd81211592437e0a18141216712a408b4dcba0722b226abc037128b00cc24840e180ee0252003c32d067e08cc8728007128a082c27784dd01c210ec87a89fc81c3251427784dd006e10f401b820b01c123c609f88f1006600d4196833b03c20b2486f494589de13744ec8037006a10f487180e1a1d22512003c00721ca006c0a18145146e19940708f43146643a42ba83ef0e6b355c1e040e1800e28dc33290e5003604fc0a090e3144615dc070877f0f3e42cc13940e1a1c60614511406b88560fd41e04007800e082c03590e5065a0cfc11984ef09ba10ec881842921d22e7c02181051eae1dec2258a6500920382003c06b21ca1cd427784dd087615dc6e5877f0eb61dec105801b065a0cfc119800701c3006c09f8877108610a4874808b00821ccc0708a94800f001c0248095085243da881c20b065a0cfc11984ef09ba10ec43b5101825e2e6a87bc44b14c91cd6035820b21ca0cb419f823309de050c26e81450e6a3d0c01f81d7087a25142158b5b025a2a42870c13f01ca23c2479c4dd09d6125a39ac20b065a0cfc119873509de137421d81050cca250c3388b0490170f043facfad00d901ae19f806b0472439419682331016006c47986590fea276401b80351466438c511857504de0614403cf350f391fd632c820b04de1e744038f350fea1f0c77fceff008600dc4f44eff93f200d457348f389de13745228a0d041600dc21e8b8b085621da405c33f066a01ac12c823921ca006c47990e3101615dc0c2877f0f3e09bc32c8665174d23ce19f833500d60964872803f028a050c7a18239003605044798eff0cb2438487b820b04de1e7440387f51522048409690ff957a2d6c87dc2ef1e0d438632c806d0ea21e7c137820b21c2070451e4eff847229145c5820b03822f3c33183f51b6923ce0a281431e8623cc025814502863d0c0a090fb1dfe045c0258eff037a43fc254812d02662a6277fc6590baa288477f8abca1ff19642ea8a2f16b63bfe105842b1dfd43ee552812d037a2dba479c00721ee23cc87ccb8b07de2e9a87bca3307de28da479c659041609bc3ce875921d20252405d0e314462bec32c826f0f3a201c3fa8ae70e7b01042ceca8102860504096812115c62abc136c2ef022901ae196833f0466202c87190f70cb209b403589e90b3a3e8c56d459d901609b4035859d13d20cb419f823321ca43dc87185b503721cf40e588f315c5425628c909491e704cc0938aef20722aba39ec01b13d207b457982ef155e012c39e806d07ea0484573804115011cf62b586590baa1d3c40385f50e6b10a4082406b8b3a09b4196833f0466202c87b865921c605140a087c30efe1e7c87c806b01962772035c59d065a0cfc119880b21ee175487186590aee1f0c3bf88090bea10a43cf90f90fea1e0c0a2814104de08f439a90fb21c6439400d832d067e08cc09f8041152a43fc479808b00d60fa42018be7173d01ae09f88f3127a0384035873ca1ff2a5434081cb149304b45af4735828a05040658a548b3b09b4196833f0466439440590f721c6137427284ef09d6204400d8a2313b215dc0c2877b0f7a16745138689809a418a2cec5d50cb2288c2bb801b030a3cd43fe877b065a0cec87f8a3d0b52072c517859d0e6a1a242b385810b9a292416582a7125d16762ce8a4b1ebe439a87fc5970b7a0fd41fe8a33147601046e690fd943e248e0908a2084db0cb419f823321ca202c87b90e31246288c2bb8659003604fc0a081850efe1e7c8788a1d047e42cc136492389ba13bc8728037087a0cb419f8233101643dc32c90e3028a050449187c30efe20243cf87f521f243ee0658a60a1f308fc1374923806e05140a08ae70856248c11f80cb14a543de8718a4509de137421d8ba721eb10a443b480ba1ca0cb419f823309de050c09f84dd028a3d0c01f843d10162e2c5228aa50856082c478819121bf0394495480ba1ca196401f8035028a050c7a1801b21be082c40589f9152243d45878fa3847a167c026826f1f46069287ac14502863d0c0de812d16b5202e21585750fea202c879cf390789437e32c85d5006a27648798a27038228f42cb90dea1e708f42cf804d21360692871d0f321c62902879c20704162bda539ca73047e08ec5914a7389de139426e84eb14aa08f453950f1828a050406550ef961e08ec53050ed9f6201b2875c373073d43a68748429084a28ca874ca3708562dea6d9cdb31ec1439e0998a3aa1cb050c0a28018a1c7082451150e1828a050c2cb801921bf05140a18f43146600d401f89d9143e0fd47bd50dd81fa056a3f4c50906ce1fa286dc08f029943662fc86050acd435e2c48587091d435637290d38bbe13c2865c4f71b794316084810f0031) (ReplayFast.packedGroup 6 0xcb419d84eb028a2eac2c48f43045a03e44ec89e913fa081c0138f5707ee1dfc500875b0b5a112c78289dd094e038421185670c3e1a8c34d40f9865a0cfc0a2814300522eac7a1822d16660fa4022814107fa0fec5cd8a37200604141038f5708963c143bd8a650952215c03b804901f22b02599c029028605145998f4317572eac1fa83fb16f52eae4fe83ed13f12cce0148045027e050459989d9141a27a44fe865d040e3d5c1fb877f14021e7c139839702ee152c50c4b33828605141fe83f507f62dec5cd8a37174e041432e82071eae1dfc3cf826f047a2c4c6e6801915820104566c121152923f679a87fd0b751cf65528121159909b65df909316fd00a6022826d00521cf451d8a370cce23f239ec4ef09ba05140a1873d1e8610e4003858b166600645d585d9031a186a5d5c4ef09ba05140a1873d1e8610e4022826d166600a42db8bab0cce2ebc5bf8413084e26ca5d7c045005209b439e8bab0cce40625d5c14502863d0c5cd8ba716f619745d7473d808a09b4014873d1b6a2f9a39ec04504da16dc0a18145020a199c5d58afb0b2e0bb457380190e7a079a5d5c045020a199c0148aef04da2ccc689874f1e02376c573840111792cce136804500522ccc0a184dd09d605145d58be715de3d0c00c803f09212f9e0b18be700922efc2258a689757001c022802904da2ccc2db813f028236d45d586852092152c86f8177155e0ed40938ae2a093001c022826d00522ccc5d586532033050c0a28f43003200fc5d78a911fc7437c0908abc9e5f159430f4baf975e1ff47808f2f1bb6048486f8ac0975f424c6d18ba69757194c6da801d028605142ec866d0b5a344c3a78fff1e02200c582858b1e86159c5cb8ddb1e6640742cc8bab0d1e2eba797c143028a3d0c00c803f152a376c5484d13803a0864036804b21be344a6dac16317ce012402590df159a344e2258a4e9667194c51d88fd9a26288c2b8802116661d3c7ff8f01100636d42de8a330b2e16642008a4511fa129c7824db5944600842b883c2966701b40258b329a27050c0a28019007e287c0908b33a1be2882136cb33141a011432e826d13f227646d189fc9667001c50c866d04da27e44ec804509de13744fe84390cce109c463426d93b20114003833f02860cb40a28f43045a27a41038be7141a1764136866d1431292e253901884db16240a181450c3627f4333893d07960062014c04502860514014826d13b227e47a189e91eae3cd43fe8d1284db01141368a331496170c3338b7a949700743fe88031e6a3ffc7ab806d15ce04cc0268b5b037a2c3a136c045028604fc0a28f4304da288c2b8802114961ff479a8187053e04a40978a21143e2c06020861c9497170c3338a3684db292c0a281431e8609b47ff88030b86199c082426d803a050c0a0806d026604a40268ae3155e09b456d4a4b9eae2f9c3c18f351ffe1ff459985c291fb292c580816317ce01245f9844b14f500a602280290e9e3ffc780880311fa170a014c02920923c043fe85c321262cce3338a37174e086487b4029966627644fa80290b2a16642cd8a1513da0bc40dc81bd047227a41038f571b6a1e0c79c88fc805300a47974b3396661ff40998d138b86199c4fe4b33828605147808f350f7e04cc4ec89e106ee27a401f801891fb15bc333905d13f923ce2ec8fb2808b23f47f18b3311e601145a188fd1fc62ccc88490e5006e00d40198b3715be344c5444fe391fa01145a18143028242cc08a82d505de0bcc5848b5321ca441c8718499220a01343fe89f11e023f8a859d0b321c944261fb8b3aa16742cc47e510787fa0fc44f88037166d42ce55b90b30066049454450b3a1662ada882c5990b7d42ce09489f09fc700dc0198b370f7e2a2247ec0451686439447e8fe313e20fec59d4fe3806e2cdc1f68b3a91fb01145a190e521c6006c51584ef027e13747f18037006a00cc59b8adf15122cec21c8ddb084e1f2c3a0818701ca01c447e4fe3808a2d0c87290e300362cfc51589f121663f8c03650e38ade15c459b804315bd3f8e3a78f351e02006c1e18b3700863f8c56f50b382860504026804b16122adc6e684a9023e0bf459b8b3b16a6109c2cc8ef49fc7061c241848115120aac5a74045828605140228018928b1bc424748f3826627c2206c5610c3d01160228b3f081a2cdc51588f313e22cec4a283f30036050401f8adf1d8e1f2c3aa806d026604a40268b33156e3f8c5844945825e2a22479c045081a13742758944808b169c2068b37003628ac0228033007e27c456f8b3b07de3b1c3e590390eaa2adc025806c882310e430d43bf80da0efc3a740459512011401a90e313e1011620680070afe011420885d311e6001a206c0070afe42cc20685a711e6174a881c57f21d319ac2e948f38cee2d5a003d0e5000e23cc59b90e9216543ce32a85baa1d3010c0208a2b168e2b7c1068a89065a0cfc11984ef09ba0cec21d8b3b085212045a782d1055624aa871d03902422ada859c041151200dc87189f091e7001c5158b4721ca23cc1068adf006a00fc4f88a892166438e0978b3ea16700fc544803513e2050c0a0812121662ada6e5c3ef167523ce26e84ef077610f40038a2b168e10ac872832d067e08cc6e58035007e27c454488f321c304b459948f391e62a2415f90e1125523ce1dd88f29b97))))) (q (q (q (ReplayFast.packedGroup 6 0x4234226495b867e0cb4477822d01c200a4022800709de050c27284dd028a289c50e844d003200dc21c8a3312b6423434a8a3c92b713bc26e8439146642341f68a3c92ab01c44a1c8b91096023c43a49298286051401b80189247081c57348ef8052050c0a2803500310386070879b867e0cd40a281410196038e225825881c32c4c51b8029008a0cfc0a1832d066a051412b8a650476006401a822d21660412045c57f0cd60382014c0290116038c502879b028a050c00c8041153a04845628dcd025e2eda3cdc0450052038c502808b170605140a18019003628f45cf873d15e600fc8248a9c8e7b0fbc59740e38116001c19f832d0afe038c2ec866b038208b430d8205a0ae3e5a071c08b0396001c2bf808b0b6a038c1f4879b040a038c50c8b9707de2eca208c41116fe0fbc5cd441187e60fe45bd40e3800e104420380e30e7a19dc5bb8133178d23ae09f814102ed1cf60718411080e1cf40718411080e23ac5af8133173523ae0718411080e13bc26e82050872022c4758045067e0cb421388ef177e197c0e0822d15de081c4a148ef884e01144e2865f02662dba071c4ef09ba081421c8007008a27644fe8a0d13f2197c21380e3118d2286116855c882313bc26e820508720114003841113b227f450689f90cbe109c07189b28823022c0e08045040a0cfc196822d082240e439e88a11a0a23ae5ad813316fd2286571813315dd1cf68738a2e882321d4208859d9442049c5174411840e2b8c0938aae840b001c0a281430116006402284ef067e0cb4272833b1e86100c020822d089a104439e820503960b2445088eb040e1672475c13f11de24a40728a9902662a32450ca1f025a28ba102c1450286006402084031e86139419a8f5f0e22072c0a080b102720cb409f833b05921d6c430884b10ea225c46188a106a60a3436e83810a3e057c3ba87a104060814511473d808a001c045832d067e05140a18f43045a104400c80410e7a28dc50f83f9147640e4491473d828a050c00c80410e7a2a54880879da0720484560473d828a050c00c804107f21cf425881cb0eb62a640968b628eb70cd419d8f5f20720c0a39ec73d080605140a1801900823d0c2bf85b50cbe1d6c1038b050f3719dc2e9475b90f219dc19683350676072c0d582c9077221c44378873061a2dda208c145028600640208f43077627644fe8a0d1dfe197c10389e1065a0cec0e589f505920a9449780e38cee2862045c045067e050c19a81450eb6022c4ec89fd13da10440718259141a08f42cf865f11d63d0c4f48027040e09bc3ce879b1e6a2034575818491d727b44fe89d909de0cd426e833b087227e41f5842714023d7c81c8a1506122794171895481c71d6c07188eb1f2d10463ad84ef028613740a2895b08223d0c21c80e28823001c3ad895b0cd617642bf84ef067e0cb426e822d179e10424adc08b13da27f44ec875b008a0cfc0a1832d066a051412c8a0d047a197c4ad8f43080608b44f482071241256e4fe89d909de137421c89f9084e256c2e88960830304bc58b408b808a1d6c003857f09de0cfc0a1832d09ba05140458a27009a060452484391bca01b43a687bd20c637645224a498302022c513804d008a050c0a28f4311d62ccc522806d1f62418a0c0c08b146e1d6c1f783f9146628ec241903921f9022e3ad85a7011629240c08b1307f22c5c2419039150a0484559418181160fa43ad85a7149223ac1f38181174e0fe439e48eb8eb62f3c003473d977e120c81c873c83030134196833f028a050c7a1822d003a011409f83350282188c11e859f20c609643c4878b1e6a1e7c0c083f90cbe42141378397040e05dc2608aee830305140a18f43027e0414103818111d64394072804115292926022800709de137421c80e321f23c4c026823d20c61e243c58f350f3e292414783ef06ee0412147cb7b15ce197c1474a498286051400c803f21ee19dc0eb8a4907de2e5a524ca49152943de1f48eb49e272c4c1f78b0e81c7001c2bf833f02860cb40a28dd8811701143ad80070afe13bc19f8143065a13740a2808b0872038c6ecc5d90cd6186c789822c81c700740a1814501c6006401f90f7009a01b43a7874d1e021ef48318ba71716376455250f781c605140a18019007e3e465428121025e2acc81c8b1681c700740718b13161e2b6c597c3771df23b1a071c01d009a01b43a7874d1e6a1ef48318afb06ee2e2a045c0450eb6169c003833f02860cb40a28f43080608b45e7808b009a038a045c14502863d0c2bf808b01c72c4c5918adb0cbe081c49e8677165d022e00e806d0ea21ebc3a687bd0e9e3cd40a281431e8604fc8318afb040e0604477801900822a942e980e30ca61cdc045845b174d2f3e33590568eb700a40228143028a28f45028b9f16363e4487b8bcf009a007421383ef00da1d3c3a68f010f7a0f042a787f30eb543de026801d0286051432f823d20c61e2c3c7879f1ffe09bc036820707de2bcc7a18b82a167081c4365049837a04b45b34d05803a341280cc143027e00fc3195003a1f62b127c8cb831e86079a6f2c01d004628ca689cd131b6a21cc13288b09b6b098c13388789a2721b4445826911052f9e7c88094975f1fbc0d24b3380420074511475b889629aa07cc03f1bc903862d185d28053001c59985d900520fa4022833f0286) (ReplayFast.packedGroup 6 0xf439b8a6f01262bdc4ea813914120084024816312b62c7c176806d1bde09145ed86731795058e5048163028a001c520877d007a04fc19f8093065a08bc056842315ee2d1c39b8a6f009200844ea8139066a01b43a7874d0ea23cd43de879f0f5e24a4230895b163e095c7a3903f04762f2c2a781a104e209bc2018187051a0d2c1b7820311ee1eac27b87690299256e0a1814500ce0062494c77d0ca6199c82b8bca8efb13742778437170e1cdc537809315ee001c52082251f8208040188a0907de012439ec57d005e1df40c24737800e290439b8b47044a05140a0806104ea032a39bc093000e290419f832d04c21cce117822589de04fc26e81450156029405cc03d086d024e0038a4109de050c26e81450076024c02380b9044a2c7c0038a41007613bc09f84dd028a016c0308065141229bc5648733170e10dc01180ad04422d1c11d869500da2f2c3a687bd03420b640eb8b6a8e670194030805b1412011c5378ac90172089458f8007148200ec3998bcb024e2dac0e78b4704761fe4333878b0f1e1e7c7ff826f00da080400f8fed057a2a82399cac914de2c7c19f83350676100c0e981d7168e095c5b582ff04760b644a940b981720bb6504816387de0fe454c8b8717762b2424181628173016c05c424b80764392112c0670171058e0908aa08173001c520814500761374277814301273d0c21b8fc0800f02240498a6f02c602e41128b1f00be06ec00340b982c602e450484ef09ba022421d83e907de3cec5c3422582c602e4504809314de02241128bcb0496074c003424b80ba075c4ad42258172282400e804d00da1d3c7808163012629bc0a181451bb62e1c0308f4282c702e4504801d0126275409c8af705da2f2c1fd857104962c7c0268ccf00da058c112424b812629bc04481450282017c003824b01950bb657b82ed170e1ccc19f8089065a08d439b47338b0602e450484ef09ba022421d84e5067613ac1f483f90e660f5c5dd8811001a169c7af84811b711cde27784dd011210ec09f840312850bb605c8a09003a0fbc39e8ec7168e1f2c0e38755163e093e026806c8173024c537808900aa28ec003824f04962f6c58f80b9170e24a42cf865b016b0fb4176409381262824044833f02860cb40a2805b016a1cdc00c8035046902d60448093141202e45c3842700b6001c09f814107d2102c5e58ddb0f8a1ebc22c8535016a2faa39bc4ef09ba022421d8093141202e45c3805b000e04fc39b892983be2f2a39bc3ed128502e602d89288127022404980b900ce00a205cc0b109de1394226873716d6024c00e80890e6606ec0e3821915ee2f2c3a78f011e6a3b1c05c8f8d170e2f7c2468aa08e6f070c049cb1f009201dc044810117b61ccc10c8fb101251cce27784dd08760fec1f78bcb170e160c12a800d000e19ce3399056812701dc0248b1f02022f6c3998ac9003a08643a7874d1e023cd4059823b168e2abc1698bcb0e6e03340ee8aa116d6024c0e98af6812713bc26e808908763b1c05c8b870126010412a4aaf8472007416a82d905c62dac00481dd1796073c57b8a8d0ca6409c5f54733963e00740248a9904321d3c3a68f01155e1ef40d382d50e652abe2a7859b0b422f2c5f2875d08063fe45c34a9987f60fe45e5903917751cce0a1814100ca0452080c2470b3e3672059d0a70f7a068405981010e652a361fd859b1991292611d8886948b147c0af4a3b828a050402a80ca946715ac2de4a2f96762e9c8318b12944713f41ad86ec943f3afc1cf47b98f2e1ee24ecc3a510a1271609f814102e525f67ab8807900e09ba4adcac9024e2daa491c65911e308f48509062851f00a4147806113b923be100907d03350a3e4f8802900ce27b411d833501620cfc12b89d9065a0a3c1198a09041621b2147c28f016213bc27288ef0cd61132477c02907ba0a3c2bf86338b4e174a147c02913e2019c4f689d900ee011c6cd8a04840b04fc0a0817481c3050c09f801f166618cc50f4045805e15f44918376805300a40708205008a0cfc0a1832d028a07240df822d11de00640828b5f065a0cec0198a9505920a94437420589de137401480e1125210e4022833f02860cb409f833b028a0a3c0e681c9037e08b400c803300e20b244a188f107da0814548884301ca21ba478cb8315e6081c47849239df20f02147c02901c224a4519828f008a001c196813f066a0cec0a081cd039206fc51e8a2f1446199c1f690e5006601c450f82c9054a25f40b9866d07710a3e01480e11252011449181bf12b60a3c5118a3d148a28cc4aac02f0ae20fb47969092851f011401480e11252248c0df895b065a0cfc11684ef09ba10e40df892909de050c09f84e5028a050400c8071128611340658239051e23c41f6895492b728dc5bd8ba7173e04141bb85970cba15bc47e428f97062b9c5c5828f100e3d5a4aac20715e5248e01481cd01c123be51b8207020908164918a3281c31e6c196833f11de08b40708029008a001c4ad895514e608144e28a211eae1e0c79c89291bb643ba510ca6b04762c6a4e2cadb0476294a102d08d0cd608124aac0e1008a256c19a833f04ae0cb4477822d0052001c27784dd125210e44aa89c510da081c57383ed15e5271627784e512c125564ad833f065a23bc116802909de050c09f84dd028a10e44aa801892c3)) (q (ReplayFast.packedGroup 6 0x28aa161d0691b962cda09cc24500c22964070895b1612013406a800702722cfc203808b169637b45158a091bdd04e612280650271091607090e4827304a455b40e1801a00a401e80e1166e372c00680290072038454480d50272072c870413981c2003400d80d5000e2c240a48b4b1bde04e20a4c5a7001a00a419f8335048a112c12b40e1801a00a406a800709de13942d38149033a038420391030f361132070c04d0b4e00ec01c803d00360034003841101c20b0c540806d0e7a1d3c3a682011e021ef47ad90630846423455242c3807a1044026803b0036001c036874f0e9a3c043de9063058635241e08aef177e108c39e820121190b0e01d80070a9e15f40d28afb047209162bf832d09ba176433585670ca223dc0c0c617014218620a4c00701aa00340148089007200ec0c0824502920b0a016c57d00590b0e27584dd001a00a4158c03d007212420a4c5a7001a13bc19684e5066a0cec7af84072206072c388844d059202c40a4426d854a0b744b74149828204fc461884b10c2225c28f838106a6057c3ba876b01ca0522122c0d5001a00a401c8f908303060406a800d005200e401e83ef08221e7454a4181801a00a401c803d01c32a440978fe316fd0356034800701c203541f490611756060210cc7ef1ec1060606a80e1000e0fa48308b8307de2e7a06ac0d504da2c6c02680e1168606045c18023000e04fc0a28245001a018410c8a6b00da2bcc3a7874d04563c043de80ad207e108c851424581aa03840a18145048a2bcc01d8018848b038413680d5163601340c08245170509b606a80e10282256c01c8a9d025a09b45b3804b200509b606a80e103022e0c4ad803b15e609162be80231be108660c08b830afa008c09f814500da1cf43a782011e020b0c0564181800e00f421a8fc081ab03840348007027e051406a81810036008c0108a21015a08ac158418181aa03840c0821904da256c01e8b7a843303840c0821912b600f401c803b166e2e2c32e89d28433038406a8181075a050c0a282191e8604145d38b3b162615c41224219961e1e6c026806d166e29cc10c43ad800e28840068fc084db2c4c0268b3b0896299487687f884331d347ff87bd10063cdc10c4245809a20020c0c56f01aa37842b78f2d00da06042258ba721262cea0c0c04914c9035607083ad13aa003401e8039007603540c08667048a112c4e9856f1e5a424c7998afb154a16640968bf316de0bc47e5823904da1f143e5879f0e8209c40c383971e6109b6849901d0f7e2fbc525826c93a705045738a910ae22e2c2cb85bd0ffa3cd47c6812121fd0916333803d007600e400389d315ce2a445308571009201b43a78fff1e6a200c0c385bd055616642cb8b8f172609145c549d38cce41ec0a087cb1e021d543fe806d1e6601240258599149e29ec17e8f06848b176434785871f65060607083ad13aa00f459b90e3030229640248df08303001c09f844b1696165c32d8f330ffa3c0479a8a3b146e02aa09cc79b14b1035607089d5007200341d680d500da01340258a851566437c0c040d581c2275401d803d075a02247ff8803143a04e402680d482733ffc401874f1e02001c5848b0f0432199c2ec85ad203a3ccc59385990b0e2cac347856681ab15c43a78f35030e3d841a88fff10061d343de813901aa2a3479b89d30cb607bc1228152943b2b9c56f8adb0ade199c2cd85bc93ab0eb40708007028605144ad89d5084610d451e8a4100da1d3c3a68f010f7a28ec7c98b0f0ff200640308a1c9483050c0a28047003128f64ad806902fe079a4eacfc101c10eb60708069000e04fc0a280010036008c010801f1412256c3338a3d086a02b4100822b15b623c44ea83ad0896287251ecae71522162c115819b057a07aa51dc423086a2cec7c98b36946f001c100822b1ec22b7a504c13f028a2822513c2010159288621a8b7a93ab04fc0a28b8b13aa2bea50ec13f028a29844ea8a529413006c0118021166e2b7c4eac435045602b247bc8f711de1ce247bc4e5066a0cec275869b0de21c32477c5d90e0e19b432840e1805201a403380e103cd0bb62cf9063034a091c52c421996362c8c8498b0e81c301a4014806703d601944ea80e100d208641fd8bab07fa2b045cd848315990866562901911ed0386030806500ce011c0708a3d158a29ac58d8a2105d90386006804700ce019403080b309de139410c844c816729945608a371626038400e8077047602ca10cc0070bb2162c2d6856700c2019403380470cce086452a8a4f143a166c00e806d0e9a3ffc3de8803201216f453d856d0d1e29da10cc067008e0034070874f0e9a3c043ac87bd1e8e289c00e80771bb62c3c003858b001a04fc0a088ef012a108c1ee8f3a81c301b410c80e093ab0cd40148061067e019c12b8065000e2c2452c8b4314562adc59d859b003a0fec6f7821916961d3c3a68fff0bb216b478087bd1006376c8048b3716a640545a7856d0b7a194c328870716ad24a678486ec91ef048454e477d8de21d461d987288e7f0b8c24e89988ce704fc0a286728e6f1cfc8564673844e0292230c3e900d90bb600e821900ee02ce059874c800f001c5d142038fde06120b1c02f1eb61f2c3a0818481270cfc196813f028a029c055803b045d001e3be8007148200f40498405219d024e0038a410efa) (q (ReplayFast.packedGroup 6 0x8ba5bdc36306720ad41164b778d5e159a5b7c0f102f92dae05f801896cf2084791805f09c92d8e1c7904e96b70924791806302d12d5e19c832b059502f605e80188e6f1cdc8664b538726032478d4b4f86c603c4285815504560b3a5a5c41d0bc52d1e149801896873b3414a8566967f141c1e38ab7091d2cde287815495d71b1c5754b33835a030c12d44dd8a0e10da112c4dd09de089421d4b2f807a104a595c47b06892c9e14980e71d212c8e14a8344963f157c2ad86d295332a641684b1b8a16055258bc8090efd2bde1b18af69627018c7914b0f9d7e0e6a584c01702352c161e3843695f7020c0ff4af7845e0abc1a24af38a660e543884aef81e20552575c6c10acd2b9e233848e95c707e420c4adf8e960e7a56dc5d104fa1a02566c51d02bd2b260518da4958b0e341a24ac1820614740ae4abd86c6062c1418d8e956f139c21b4ab386c603c40518154955f17ac7f94aa5832607b2550c1930acd2a6619c8234952b17741a24a91829e0b22546c6350c76159a0d4c29103512a260c581ec950b14a42264a8186c609e40cc81f5045d29ee31b863d0acd29de36e8f6888170ff4205410180a204023bec67b0ef928ce2cd8a3294e704fc854469587da1a52537c37f1f15225e13c8896875b165c1d64a618ada44120a4c57b0291297628e90dc94b30d4c6de4a5586c639ba529c02b19a5233e01c88ce949f017484c4a4b809a3542524c02f1b552906028903e8c9709d43254a3d86ae27c2381c51f0e0527761bd89dc9477148c78c4a378a46212a3cdc35b0f3528be280901a945700bc7ad48ef8b5623ba510c3f32099275629889d48863162c2184a1d86c23fda508c51120dd103e2078ddc941b019c6844a0980863fb24fcc3811d7a20d428f870302ba1acc07b84b48c970e4c32581af1dd927d627984530a7927c627d90da93db13ec81590da93d303bc0aa470387021c0a4f2c35b09fa1dac760814b1c6e1d8a4f0c1ab1fbd277628d8c6a93ab0e44064816893a713c44b7c5b1095a0f9a4b0c5170a7523de14987be912f06bc31e8eec910b145427b853a90c3044476c484b8a0215323a2c74502b9200628e80fd02b91fe629d8f670e050e661c583988feb14cc1ca870c8f8b18fc05747bf84b2097403e8e0c8f3b0d8c6ac82ca8f3713f40a6475b829a1dc441986ec8e9b13042a646738b3a11322dcc6150df516760308fd08aab062c14181ec89cb0e548184431807608ac0cd442d885a10c427842eb8b0e23ca174c2eb06420ba2208c04d1e6d102e2b785b920990efe7808cd0875b15ac6ef42c3864a14a42058ddd0a0e119485742b18a0e0a3e20b8da884db015c7a2424581fa03fc4864163894e1b420a4c2ab030d047e0e782cc81c300bc80640ad80ba047a045c047000e00e43394047800e13bc0a184e5028a09b402382450116038400c408b89de13940a4844c808f022c0238163140227f450283f713e2199c13689dd051e001c09f81450562256c4f6823b0d2a3d1c4fc878b086a1e7c056820104dd0ac614784dd09d60ac2136c0610f3609160b1804701160a3c26e84eb0562256a0b1c3ad21ca01bc1d690ce827315f40b140b38afa00bc161408b8116016c20483be8117011c003813f051e27c404583e9080e10044fe8a0513f2199c2b780b312b6006c01c803b13c227a41618a110b0e04e43fe90930b7a28342cc85d91f661a3c50a41399e023cd47c982550846080405540b3880227e42038a050ade27c44fe866707d227b42cd86951e6627743fd87bd089601844f6859b07d227c40a18141141a200411e805303460f644f282d5023d022e0598047051e001c830808b17562812045c28f0afe169c04581390ba5022e147800d011600e44f0903913ca13bc272844d0f36072c09189f48167011c1478007065a0cec1228a052072279405980611ebe1e6c50a895b0396070401c89f50eb627a44f082c904d909160238007051e27f483089f913e216dc33382450ade003420887fd212616f450685991e0a129c50a4245808e0a3c003895b04891046780856f00360f0a122c24503cd0efe8418028875b0034018802885db050c00c42c3a03a0aac6854255805e15f40c24139827e0514052860d014d0386161844c808f03844ad804701ab01843cd4047808e0fa400380d50167169c2bf90e909de1394226404781c205140a1801901660354003906901c2256c09c813f028a011c03282c304aa08ac0eb80ad08460bb401183be85db2af40938b5a8587169c2bf866b07ba174a12ac2c304aa2dec517802321d90b0e09f814515f62e2c010873d00da08043a780ad1e023dba12ac13f028a197c12a8201015a108c161906319ee1e2a161cadb161e00843fa8f5a84ab23c456d873d161d02ce00380d509de139401482c300c202cc7da89608167038409c802901660b0c023800701aa15fc19f833512b60194030825504ae3794036874f03ae167419d833505fe05041768b0f15662954213807710c6155445142ed875a049c55e82ed149d0eb65ad8a5d05db109c52440b3808e256c0328061158202cc0938b5e85873e5c014813901c2001c06a833f066a0b0c4ad806104ae22145e78a7285873e5c20180d4848b04fc0a2822b014904e609c83e9048a018452c80e112b62c2402680d5000e022c5a582ed048e1e2c7f882c32192) (ReplayFast.packedGroup 6 0x2b28b3c57f03c937360c68dcca1670db4859516585e60c728b1c0311f85005600b80150195458614e8344966f0da459b49e98a160da404e89e8a2bf018c78f515d8a5a405a4fcc52913f1456e1cb817aa2b304444ea48139026068a8abc227051145561a786ec936710944d95153807a3f3a8a8c46b09e1453e2858da8a29b44548414f9d8b623e726e5c28d061e372a83ec55b0b1641f23d0c09d02a90a8e3ca87a1054608428a5c4cf0dd93bbe77785d9225116e61b585b8a27f063489f4b0f861a2c3a8a4c18f03c93c562e68f14a28f0e3c29791410c8a1c428a2c5ff0c222baa39cc7391e050b9e18782e68e7317fc39c514382820ac2349c6930d614506297856715d61924388513f814208b234cc69908da0a7289ec4c9092944ee14c8300900b09d40d5838b1bc1135626a8804a27309d40d5838b1dd943be1ba90eea26f11bc34d51358dc60a6c1a25133802e0044053513186be182c39085091e0544be1aa8aaea25b0c4c3a28a588d3f1a7c838512b8062029a894c55b0ca1208e07f8822a24f1a3c3674d49871e3522834c38306320ee27eac5a70acd2e9e286860920351c4e38987c493e33f545d389f0a0b70e2c0d5827b063241a43bc883d0e064014359862320b541a618c827b0702147c522815d016203dc1cc833913c1094e04490688107094c041503d84f606ac11b903d02c20e62411c37b0d76208c4ee51258e361882891c585046144861b7839ea23f00cc07a4ac186f22b0288ec55b0d61446e2c086b0a2330e1413b83b88ddf13f41ad86ef0f35445e1a58210823f047c1684f1787223c5a01fc2cd007e0b2a88ac013001a02a2889c7170c41444628f838102b9443e1b386ad0a121bf2522c381148910f6283843d09ce125a886c6431e31442e59185668ebf3cd43af4f218a660324790510983f6026480f510781520552881c5850b020b3a87fc0c921fd440631180b104b543fe321825aa1fb15942b086d2a1f3130c2328f0b878e3c2a87bc5870c3143be41f8704a1db07ec8004da7883a36a264ace131b4e083464a4dcfa00a0e0428f8dcea1d3171c34050e78b161862872c1af04b541463729050a1c7191c3268566a1c3158430c50df821a041c00c4b238dc62c8a86ec03900760b3a5b3c03916cd336e2838f40877f0efc3fe40838106336a86dc3950a66432638884b309c942ce2888fcd0e7217640574bc78a1e0d945e349d395e614cc37089d297970e540888bcaa163119424b849309864182856c36501da2d9a3bbc34b07411d963568b82826b1ddc3b28134a153113420e8e50a1470b242c782cca143107430f509980ca046a748cb6b05263a427fbc417089a18d47fb4ddf871a377a846c5e520352b161488ac4a1133af452e4aa181e22e0c1678295154141f60f281ed00b206e283dc3b9070e05d2837c50d0c121bf2836c7210fd1084e5d382129ea302242f28f50a0d317946d2504f86ea0e82826c2870ee1412607582cc841f07bc107503f807a3fa2818c52d02d140ae76483a0a04f109451550198a623c62806c5b10d9d400e1c48bae9ff316cc367477187121c6c1dc46ef8ee21bba7f6c3891fd937262768085083a37227fbc44d0c76159c86c8ff38b1a10da7f8c4e909b612427f6c71b175d3c4e2d18f128e8b3b541cf451d8a3a1d127f1c1f504ea08ba7efcfd1001a3f0a7e9c10d020e3ef27e5c05500b2095a39cc7f5015e16ac39c4fb98456055267accf507713d6e36f83630a2228447e682c1056642240aa42af86c60abc7ad4fb586c6065c6e64fb186c6065c7064f978e2e1fa27c9c5af0ca11bde297870f0e1a191457546ab86c61aac30886f69f23025c0434ecb86b63b2a7c5cfab1edf2d2c2b34cc98702147c66490049bc30e046f04f6985220bfa71bc0891c6d3d9e56c812115591d6e1ad84fd0eb51bbe41986ee9eb708741a24f3796d63702796c0eb16d53be61b18ef89e2b171c2b34f138b4a1c42784cf871fa208ca77fc33904593be60cc858105953b1e2d286ce9d77003c06541038a3a0e044ee810319913ace3d387689cdf07e45a54e378a7e1e6a3d4c363032e03b416442e98f520ba2706c031045937860fa82571dda02c43118de1148937c62d482589bdb1a9c2b34de581923dc26f0cebb2009377e0868eb29567143c5594ddd84f207d46824dd987223b32540c607150134161c88d049b9b02741164dcb81f60b9a577c50b15dd36f627c84290dd936e61b78311073d36ae7dc86a09b3b14cc1ca8b5a9b370a4c06882c89b1f0ce41684d51869e1baa6a4c6c90e21342631f87109a0b190c78a4cd383160a0c1184bf3a0da0d2c3ca8bf2999f07f45a54b6783220b225adcb6716b62bca5efc6f1059d2ebe31f8bde8df7182437d4adf80a62eba41fcadf107d23de198833911ed332675d815c97df14c43218bee98d7135c273843c97e71edc1d04bef81923c625a9c64f16a52fae19882c897cb1b940fc8344966f028c59b4bdf8a5e1c3a5b5c0c516d52f6e0c585e50d3a1e724e9cf19082e03144e94bcf818e42c25ddc14305263b32061c4fd06b62eec0a540bd818602f25e5c6c906052f1e076909c97773b8c3b14baba0da2e9e3cb876c9747065c7e14b939fa200347e74a9186c6086c5484b8f81ce03b400c4b058a0e2c125c5cebf07412e1e1e3843e97070d947e94b7f8bb2)))) (q (q (ReplayFast.packedGroup 6 0xce40de8067171e0b420c8c21b03ce0af40c891068b3b3aac3f244498a2e1f6a198c331064e0b2a10dc4b110c2283200bc017002202a20cbc535032e19b431d86350cea086c224859d1b421e740cc8567052a2e0c0ba45f9852a1f7a224c1970cea086c3388afb151111161b1822f174608ca112c5110df9086e8db81970cea18d431d86710cda03b48878083088a14d4395835d0756086c2ce8449044a13741e8910a8b3b1abc6f64197a36e14d40cb91ad01da1cac2ce8285070a07d412c83630bf21a040e0822e8bf319dc5444449a34e204466c4197832e46dc0768535172616740ba848b0d02204422486ad0c12469a224c8110182031c24586810bca011c39583ab199e372430285f9236a2f1c20b83db089243645a386e3196d37268bc8fce999f204428580f106ca3a448c890611fe212446d4846900322f1c7c0459d8a6a065c0ba859d10212e4e0768197236e19dc8878b93082e141c80d84dd00fa0f4c1e38fe9199e031c8c78b46999f14d439583ab016219cc7e885291f8e26dc4cdc99b09ea234e43488d31156040c472499b9336219a5c9c53501da19dc887872b07560d742458197236e2e4c667817501e2204488191a71f9e1a9c5b38567067237c25c9c535032e2e4c408817495df12c40f5481186ca2bba0cbc53501da065c245c67b076e40d20cbc197236e086e40881ec832f19dc0cb841709ba0f4c10d41978a6a03b433b910f0e5605ac1ae867d017e46dc2458dc90462065c10d4dc9814e065c6ac8b66891714d40768677221e1cac1ae867d018a03248db85d10b8e173424581b903c620460c8821b9e5a086a245c53102c2059c06280c902820a4417f83031b92070466682cb05921194361848b102146de29a8afb205146d626482b10dc639428d9c4bd117d0a4e2348292a3070a548c151b187ea394a8c8c41322f60f3c37285dd1b592b160a08ac495f714d41da8afb232205f28d7c72b235b182c887519181e227a410d5035a21e1caa57dc3b501da14d40be8167076a032457d919106ca2bbc28580f1076a1cac88786ad216242ec1ed9034a3231cac1b28aef01e2443c3569191007a12526bdcc4d1af6048469a51ab869e413a8d4c8cd089e230a8d3d0dd1f9d46964f981291571468e0f58681081a06e28d0c5b521b1274e10482071959215e4e98856a33f049c6bd519d8b8e06e28cdc5810b0a0b2a8c4d189117d26a635d89a8a3332794434519790fe224413188b6a32b0e0c1c284b097fb2ff4628842b18811a961b386a50df91fe628b87f8a327143421b48119022159a797c55f1e5d4646288860b0c123f3c0aa4b4786ca2d1c5c782cca113143c21b499b8a32425429d838106f21f94844899a90c7218c42b518f8d4e19dc2e385cd199e159a8c6cf3b059d218e4208a3d10c5462e2f28680a313113c4644f81881a0f9a149c2931f01421e30f80190d5e03ac24b440d8ab610320adc519210e056a8c3c88115822222163cf3b058d461635782caa3071a9c3ef518189ea13cc46549b7897212f44db42c789220b1c247517da1ae187a8bdc413078e0f3430f51778b06123a8bac00f001a032a65bc47d196d412635390489273269c49c8a3d11f545ce3b58a3ca2e3162c30f8363043a065c6d6515386620c9c16846c1871e1b0489d47738ee6057289ec519210e0572680c6e1052234025adcb5b10bd40ae19c832b05a112b625682a09f8f017402f8f6881db03b438d8ec98a6a05f2761c401080e125c34086af0c3d354627a8d509d23139c20b9153092138ae75e8f7e9c130d9409f8dad968e0d126b4cec90745348611f823b1c1132661238e2a959318345644b77869e40ac6a84b5b90ae098c42c4b27993208346d64afb86ca04fc2b28afb1645274e7df886881db03b438d8d9e81db18fc297853515e6274c07680f10a16086c27284b3164e1d741ed86d321321a9c7e34b2789920f6c22686d309ce1004363c6a7092d086e0b08e9081db03b41b286e1027e0e5431f8af305221b04363834517ca086a584cd6918660484690421b86ca03c4577821b16ee0b424e9c9e901db0d9431f8af301da3c8406489d513a612cc5ad8b0893a718fc07689d515e645f414882f3215903b607689d3164e2d6e31f852f23012c9e05f8b6b21be2c9a4e9c291062e42b2076c63f15e60e5409f852f0dc203b45e3850f1e322d6c1ec89d281db18fc579836501da13948b8917b09c903b61b280ed1f9e2bba5adc365027e43f457d834505262daa076c52f072a2d6c31f8af30dc203b476186c50d7e45da761c365027e14bc87e8afb16461b4c8b98f131d8503b61ca86e122ea0e54076863f15e60d9409f86e121fa2bec59183450da60acc5778535007a0f6c89e518189ca3d2c86f517f897226a28bec9d522f718fc5798011001a12cc08d5179807607b28bbc365027e2bbc28590dd1b521abc20e8566a2eb03b41b2813f15de142c232803d1b52125c1598dc8a2e70d947fd8aeea2e312cc584c15901522bba0acc013161104f61be813d02b145be22684f108ce438a7b5ca3d1daa1dda76fc5090a5e3dac37a8f031efa0c9c324870e93e3023c2f789f085cb14247be86f8848329bc76f8aae82b33af43d387ab02b20904172516d9dbe1bb28b5c1b303d545a62c786b0853b0c6418d829c9d77015475d8072815b162c0cd4015802a) (ReplayFast.packedGroup 6 0x136c2748dd510262f547ce90b512af163c247481383b206fc0e881d51baa2e1458e8b690dca1b8c19b833d0d66168416d830112a6159c2b4858b0b1e2f345e990cd0d162a7c4098bd112ae414e11d844b14d9255e58e82db0b42016c0d1878d0f9e1af424d8f0504da1024563812b1771204e11e85d51025254e58e82db06820cdc2d6825917a208f44a983df0812255c5dc849d02622b1c1368a9e9bab2c745b486e5068213b4371834309c60cdc26d833d0b2210147ce856717aa0c042d682db04b22f4411e89528f8f1b9437187c70b22159c2d690528f8f1b943718dd50ace16542d687c71ec62e326eac58b0b1e3ba42cd8b211652198c6ea4ee9904a3ba45f050539ec6324c5d4503d8ade15b45c84ec586c23b1281ac209030932461048c909253163476148cb88a617ac49448c7919623742f988c6919717bc2f688ca856b168c2d781e681a70ad406950298b3616fa39bc2a90e6d3ea632b85d5041a17d21cdc59b1f5104f61b98349051a0e6c09e87b4a04b3dd48904a778c4e29da7f8c3590bda24a279fc4171e7d06262be8188907f00cc7ca401582c200523edc83f0fb53f1e27384d9091d3ee626f854c9f1722f422788c686630d7419883b89f03115445c4e99820a3a641538e4a99eb0d7c67a4f6f86660ee2796c0fb06f244f2762c7230df13b0e27f84c11d892a661b1818b15313ae686b86170dca4162755ca5920a62002411c28d10453a46134877691ef0a5487188f69bf30d3c13485ed1d621dda6f8c4f710a137b629a8205056137261b087210df510662fe84189b43183c35486fc9b371c5c25f42d186fe1fe2157c13f055e136c1684d21863240f20a4c02b029134161a990ca99e30304876429b853644da671c33f008e1794196823299bf00840824cb980ba32e24f6c35713d924a627a892899a7019481243cf879e0a4c00c4745869a1d1264cc1432269167628b859d0a753166254899a9887310c1f68c58954b2a9466f8cf1047a338a552cd21193237e248bc35702991d163a2814c832f145c28c8515122d064629a819102f60edc0c8853502f6334c0cb86350c76190c33883b5154a0a441b280f11706428c0f586a71f652a961b2813f075607ac0dc8aa50026159c5918a8903fd334e0c88cd8999f12041664ba38a2e14644354b939dc63efa5c7c37310012a560318fdc952327943cd83391d710b1e8c38858832f14d40c882c720522a440cb817502f608141d581ed154a07ac1b284d501761a043f885b5102203c454a90b1092e10042644a958d4e0adc54a856695230b1c0cb84070b4e064429a90290fe202ec26a84c902ea081454282b101e210748818ded171d1fc627185f989da1132163c2c7032214d42fc828502f517e63f882c70bf20ed454447f1858e06440cb85350ce219dc26a85a702f60ed41d58cd302ea04fc0a78363220605543ce87f115222c8a4cdc06507cd2246009800d014922263b9853c879b16d42b342c7832203b429a82c70cda443c395835d0c8619c43368175040a0eac28580f1102236c459183cd1112105c84483d115192226444911508ca3c121e6c413079a2a32444c49309221abc245c03d07ad0b1e5c981910a6a05d440880f10a1603b424581970176124c24886af20c200f41eb8681082e0b1c54289b6858f065c5c981910a6a05ec390817501e2142c1b283ab040a03b424582c70cee169c88187f117060b2435381c10ace096c372841d1b520f9c861806506022c244cd8d2110b22244444810311012e4e0c8853502f61c840ba881106ca0eac10280ed09160b1c0cb83dd0ba21a048c8841322f610d403f90bf0dca0d1414891a296df2a141f347f186720a547b745f98322367a163cda103230b1c33a867103222a240c880ed0a6a17e23cec56703f23e2a168c363057a3ee2163c197032203b429a82d1058e2dbc8d745f9876a46ba163c1970a623c6416881910a6a03b48d6872b076a0e1c1b182c685a3065c2988f1903220d8c0a080ed0a6a0f6c22684ed083a107c1ee82d10e420a141c383b50bf2101c34091711f560a5435382ca8bf314d40768197032214c478c844d09da107420f82d1070e0ed41b182850282370439083dd0f3a19dc8b884131b360f3c00c4191832e03b429a85f90fe20644336910f16de1caa0c8c1970fe217e429a819116df0e1c6e084a9099106460cb87f10bf203b429a872b221e19dc33d819116dd2e3e8c6849696df132425483e107c637047f081ea832314c4226841f0a121ab40c847f1832e14c42fc87f101da14d439583b5076e2dbc3388643043607aa5b7c53501da065c29885f90fe21cac1c383b506ba3c64163c5311b82113427384d9083e01941638d9b003203cc2488afb05920f543538291215242623f8d10f0d5a1424304866d089a139c3f88afa8bf3065c07685350bf12bee27384d9092517e629882d10e420e1c1da83b715f62dbc31a863b0c8619c46e08aa50bf12dbe78c844d09ce136420e841f080e0f742008ec30d0203cc8434afb8a620e1c6e083b7076a1c8457d844d0f3a107433b917a95f719c4321863b0c6a104c1e685f98bf21a9c54645f983d6159c41085f88f3b14c434083db089a172c20184e709b210746f6848e85a314c4395910f0d5a1424336844d09ce2dbc2498401092d064676483670a623c640c88d0504b6)) (q (ReplayFast.packedGroup 6 0x27dc2c886e509da0d0c19784e3066e136c19e8f9d060228c42418481023e28241418281130e26ac186899c9463421c271859109b61b9427683431f3a15ac2ca8a57146204cc58c4a5782662f12518d00720c927de3298dc7210e164437284ed0686138c26d8f9d0b5a27dc5fa8655001127de84385ad077627dc5ee8b250ad601343a983fd1702120c0968aa693ef19540998bbd090608860968aa2834b01ac0718337067a27dc586822116ba421c24e85a70b5a0c040f58b6916e2295c84385ad16e2169c5b48595009a069484385a716d228c41fd8b60946328cc5b68dc70cf62de2110c6e50dc608845b485851fa90886586806b01c627dc24e8b750b420cf419b83010b6e0fd40f582210b5a2dc45188f3314af194c32a8dc716d928c602681a58ff61ef40d28a4b047229f2110c0e313ee008c37286e30ace162c0c98b6d04421ff47808d9716c1127637186e109660b162d886cc80d7038c37183370dc20cf417f849d13ee2aec0358b750b6204a436b84a716c901ae071849d13ee2c3455d8a5703a62da4197833d20121ef43fd806b058a0ff41fa8b6516ba120c6678a08858b29845b980f902422a3a035ca5703a612745b48b0d157640243de87fb0b36038c4fb822300d62db41fd82c484431b8c36f83f514c245a45b9406b94ae074c24e8b69161a2aec80487bd0ff61e24780859b01c627dc111822116da28c40358d4f14be2dc2035c01d0ad601aa24eca5703a629c424e8b3514ae29c424e8ec714f23bd46e38599093a41943de87fb14be407277ac49d0ca63bd482985c29deb1fec3de906514f13b1e5388a57093a3b1c77a8b250cea2cc277acef5009a20b4829c3fb1587049c5614ec79dea371c763856b203b049c5654ec78b3216ec3fd87bd203a0fec8328ec71649407653c804d0ea53bd653c86531b8e16640268fbb0f7a1fec0938acf1596408c3308ec787ea353a6e3c6e50dbe371a6a7c5ad210e2df25c0cb811782154e2d69086893b074c0718a0713de279c6a7849d1baa16b4507449da0121ef43fd878d0f9e0b6c2cd80e30b76154c2b7856d0d7a27ec509849d0902280a6eac6e50dbe194c32a8a0b1b8f088c8734d4f81c6421c4fd8c8915a30fb44ff4a7194ae074c19e833705fe038c37186e114e2403450b4a7194f22b442d88a7095a3013437286e30dc2421c2b3856915a22cd46a786d7094e371a6a7cd4f15a9371e37184e30dc213a436784b4966b049c5634ad18dc61b845688bd5170a1b5c1f984a717712b4637186e107fa0fd45ca8b81094e1b5a53cc127156929c60938ad494bf15ac8794a5781c607ac2d380e303d61614528c6e50dc6159a4abc6df0dc2152c39349538dc61b84763481390262e041f68b9c90270fc41fb8b7c820301dc08047c78ada2eb2071c05b01c60fa46d740e383aa07440df81d9066e0cf440987bd01c62da458e8b450f8e2b1c4ab90b508122f54180895318b1255e07181d910261ef40ea8b69037e2c740e88b450f8e2b1c37186e112ae29b411d8051148206847dd859505aa3bd45ea495783b206fc0e881d501c62d146ea88130f7a2da458e86e509da0d0c27184db08962f442cf823d0346255c16d8f9d17a9255e26d84e912ad1f1e02982d920c606848298bd081c7204c3de81d503a206fc59a87c70ffa3c040718a570b363d1c52880531b8e418c52f844b16e1294655d8a5114e22b5437284ed0686138c26d85b11f3a421c2c5858f157e2b2c5689059158529c616d81a3047a112c5674a5781c606fc55a81d5161a00d452b805b081201ca52bc12b1631038e0df81d103aa204c59a87c70ffa3c0407185950b3629c2071c1bf03a207544098b350f7a1b8c37080e314ae3d1c0d281a704720b5453c8f558b623bd625986d694f30b540ea8a7914fb207452f4a7990261ef47dd881d14f9295e0df81d503a2204c59a87c70ffa3c0401a8337067a295c1808a710b5a2c9432e8a79150e3dec58884051f2929e602b826d07be01ca538c33d066e06fc0ea8a5706021b9437184db09d2421c2b38b110b1e2ca48668a8704da12a42474a578dca13b41a184e309b616c47ce90870b16163c5888b151642416459440e3837e07440ea8813166a1f1c3fe8f010f7a1b9427686e30686138c26d86e10002038c2d884b31f3a421c36b858f05aa295c588901d1651295e7a381a304722054531901d14f109c625586cc81c70cf419b81bf03aa0c040e8834101c629c40df81d103aa204c59a87c70ffe1e7c3de8a5704e23d1c53e82db14bd09c65868b150cce0c441384a57833e295a538c33d066e06fc0ea830103a2204c59a87bd0dca0d043718f5504ae220452b8f47047a29d42d690870ace298c2c58ef514e210945334a578dca1b8c52b823f164a16b484385671622162c77a8b21084a2c527aac33d066e06fc0ea830103a20d04071c0e310392cd63de8337067a2c2c59a859b21960c045aa82db1eaa3eea41bc409095220da7aacf55167210144c950cba1961ff478086e509da0d0c27184db0b623e74843858b0b1e2ce459e8b4920b22d42409c1d1037e07643fd8813168a432c5855103969a196c59e50cb8b36170c2df856f1672421c59e90c38cb642fe2d68b4c90271fec3e081bf0f8e204a843c6e50dc616442b350598ae60ef621283bc902707640df81d503a21b94276834309c6) (q (ReplayFast.packedGroup 6 0x6f40dd81c10dca1b8c2ca9087039e007c1698bcc803f00540e081bb037a02442ca9087039e0af400f86e50dc6166415f82d38b16159a15fcb6d00122f842e187fd1e0228840938bbd003a2b2a15ec01503761b94276834309c6136c15e86670b322d545a4858b1f390af600a81bb03821b8c5a28bcd0cbe162c4798bd0839f073c33286611689073e0e7801f96ba2e142cc8b95024e2afc259801e839f153c01184250e69024600a81bb0382038c37286e3140e27cc2da90870ace27ec2b4858b1416198c2e187fd1e020ef44ff406b8cce196c5a6401d8956007200fc6e30dc216cc17e86d6803b1b8c37085b30d9900560718015039e01ac00f8b0b13de007458883f501222c6415f8b2902c62cb403a8a6082c71b8c370855281230fd437284ed0686138c26d8091165a3e742c5858f16422ca43318c77144103d63fe85c281230fd42b7910500eb1ff47808972803b038c00f89ef002a073c585806b162a421c2d68b250cba138c2c884db0dca13b41a18f9d165a0fec00e8b19057e10045948f3b14c2108c67b87fe803b0fec84385ad164a010c7b187fd0eb204a40978ab5150e034403282bd01ea3d0c5048147029e01d41008a29003a024200fc0e300d6166c00f8015039e27cc2ac87fb0f7a3d1c4ef82d3057e058c50182f307ee27fa179c4db09d20bcc843848e85e70b541e18a1713e60d0419b85ad04b2283c179823d07be25721e1c6e30dc240320b1c06b01c6007c00a859b039e27cc2ac87fb0f7a3d1c4ef82d302c6285c80489e70952112c179c9f306820cdc3708259141e08f44b586bb12c90b4e0d1823d0785058e0b182d505e60b4c4f341638dc2058a2acc01f01c600540e789f300d6166c2ac85bb0ada0afc509463193fe0fdc50145598cce27fa2a9c5b1094e1b3200fc01f0f7a1fec3c78fff00d6166c00a81cf0dc61b7c2a98559210e18c42b687c716a20fec6494553857e154a318c63107f616f433390c28c632cf42d690b71751154e81e855307f60fd45be45538b3616f42a98b390cce2df22a9c04d004601b200fc04d00d600540e7801f07f610c659e8f4720c6093e5d4844b14cd007e00a86e30dbe1564127804d002a073c035801f0862418c7a38b8d0896298a127c015039e01ac00f8431049e1ff4780903d20b9093e81e804d20c6166c0d382d50b7a199c5d68a610aa6008c127900f0e9d154e37186e1172a3b845c644318b362ce42b785bf0ade40b215fc6e30dbe156200fc06b002a073c00f9087217e292c52d85910b3601340d382d5082208e437284ed0686138c26d881d157240247ce8b54803f0134035859b002a418c2a98ba90cce10c415f82bd17e22a9c2b6801f08bf16f47f7824e8863013483185910dca13b41a184e309b610c47ce8bf4886301348318f4714ea1b8c36f9009159e01842188a471a063ffc4018a6108bd10c6026843100fa2f747a18a3301a2200c5538fff20d5156615f916888bf45a45f842c5876a1b52035c06b002a075c0718a07163a01340e78b4517420b1422f844b17a1117e36f86e10b3e08f4831865f210a1e2c1cb87af08be14d43958bd8858b00540eb81cf168a2c745d086e506821b8c19b84db04ae29b43f8823b0b5a421c2b38b850b162f34688842512c501ae00a81d701c6281c0358b8504470fbc5d0406b87d2088c79d9087002a075c58e80e3140e073c26d84e900d616b450482bf062e0af424984a9023213240b08a3a844700540eb8b1d01c6281c0e78ac700d6282415e81a582422a7a035d0870b5a2f44100804d168a23c432f8ba0802b088c1628015034a01ac37286e30dc218c42b385690b16163c0c78bcd17a6156425986cc8ab32c7419b86df067a0c045ea85a105b641943459041134224dc2f485588c6316c4318475382662ee2318c01504462c740d28337067a0c044d58bd48aaf04b454f449d82de0462162c01501c6281c111c58501f31b943718fd4802b069403580e3066e0cf42db81eb01f2088c4f789fb0b3615bc162800100a2277c24e8301142e0b6c00a85bb1baa0f0e2258a0e802b038c2b7859b0ffa1fec78087bd034608e400a84a914060fc41e142c581c6166c37186e1058a1fec3de8fbb034e285c16a8f54858b038c032856f0b3618c450184a9058a285c3a985bb07d237547828a0e858b1b8c37082c4844703e407185b703d6069403589871622013411190650f7a1fec2ab882d87f62df22abc59b105a408c3298dc71711088e37186e1172a088c25985b10eba15a436b83e90aad261e07185b703d615bc1fa89731e021ff42e190290ca6371c5908661162925ce2b783f520b9088e37284ed0686138c26d8f9d1729088658c812f150d047e099812d153503e684385950b22038c2db81eb034a1b94276834309c60cdc26d86e1067a08844f78f9d0b5a0c0450b8a0f05b6375408f8a03044603e46e3899f141615ac2ea8a5f0ffa41c435a83e1132d03e6071828301f204c44f14223942e1b84509856d0d1626744d185bb04fa1ff44ac862920e1047e071832f067a120c4f184811426047c1548a09050625ca110c987034a038c2db81eb13ee164437284ed0686138c19b84db067a3e7418082210446371c33d8b3117f626ae16d88a884472c840048bbd009a0ff44164221865e0cf42418481023e28241118220930f069407185b703d6) (ReplayFast.packedGroup 6 0x1ff479a8021030e0a7c3fd87bd0b320934026812f034e2ab416a80410c3a3c740b5831c8aa701948214499998a0b7637286e30d7909c60b1875d15b209c45ec8bc9049a07840948a1a84e3058c5e487cf0eba2b641268271143607245988053002a2c1c2b8849905aa0f0a138c75d15b2058c0948bc8849b2de41388a1b049a1d742a9424d97f61e345ec85a504e2286c00a881b12fe0b7415e84b11792161c0f6824d04fa0ff45f68bf70caa26e24bfc01503d10b7640d878d17b216941388a1b16f216d415e8c590b1a2b645cc82dd07ea264a40dc78d17b216945bc8015160e09c450d832f067a2fe416582a712fe25d41fe82dd03d22f2440d8ad88f1b2de41388a1b0f1a04cc5e4478d8b4a1e344a98bfa8f1b2de474885a5002a0cbc19e8b35059625d416d82dd16622b642d48c588b4b16942da827114362de4093813315b231645e445a5866e0cf4180875d05fd154e0938ad884e3016c5bc85530f1a3a446cb81cd0dc60cdc370833d06020bfc2d28270966b0054371832f0dbe0cf459a4e91802a2c1c37186df053e0a9c88d8bf89b2f1e342a98015065e1b8c36f833d1b2e2cd659a911a9b2f254c5fd8b79002a0cbc19e82cb039a2cc416d89748f1b154c85a878c903716d462c478d802a206c0f2855310362f645fd8b5916f20cdc19e85b518b22b6418182dd09622ed433390c71339154e2a98b31039a154c598878d179233165ec87cf87ee2ed23c6cbc916f21e3415e85690eba07345fd8015160e206c5ac8bd9220a1ff479a8f57149a00c47ca478d82562b6235ec5830acd154e40d8553066e0cf40ce82ff0786067400a84e309d212d466681e48aa7067400a8b7910362d642a9878d0f9e1d745fd85a105b6079437286e3199a169c24d86bd0d162fe42c085668aa71d745fd85a10aa629045fb844b14fd206e40d81df17b2016c6628bc907e2410c5cc4cc580b6077c5ec81c516622de400a8b07066e0cf48458aad1f1a1dec3de8cc515b23e5400890b509520c0408d481b9b2e206c0ef8bd890370054583857116f236f4556881b1f1937563fe90289b8f156c3664dbd80b6422a6cbc1c51661363e1898ab89a9f1194260848e9a0705542488493007a163421783d699ff0ce419582c892fb081c4be4cf78aba162421c4ccf8b1623ca125c24b0051205e0088816996732cc6678ca9084a328a667c4290856394a659ce791966109c7314abb86ea145c27a8aba93470d244d14c93869a1d62242c485142131de1c7870e972b0e0c5ca4beb862a3d3a5f0c51714dd29de1bf8a7697a70e1413b8eec978b0a1c8344baf8e2e1e1a5cac3151be92e4e1c08800971f0edc1da81ec8e170e243854b81841a081c7104b75870a3bea5b9cbed04122d625b8c01503d92db63a186ec96bb0054082820916792b461a08ad0966b1214164462f86ba18ba597d16d20092ca61b98e9095a300541174acfa0f241da4f8c35713e12b2e00a8341065e09dc117488984ee2222561c12d19fd2afe1a78aae95770d3c7bb4a6389ee298a55ccb8f1d7e43aa55ac3710a2a12e47bb4aa39f16114c7c04a9b897203f489e4a979eea0e7a53ec0ed175d29e68b987e694e30e5c76446098c123f32531c53914af3bf46824a3186fa3aaa510cbeb077127de24281549357284433d86fc93470c4c1cf499f86da0552317c3150c5d265e2848490930f3b540a54973869e36e24b5c3750ff1259628185250e2a15324aec2771ded22261c28f9e905b15dc81a475f8ebe02da412c2071965203e29584f0831300bc0c4480b8a320de444447f186220d3c81284ca8fab141c21c47c786c6062c6c78ed28e6b1cd4765478f972628f23a3c2671e9919a63a386688f170d74148831513c90b9e14682e68eb30dd41cf473786b61dac7608dbd0f351cd67718a228daf1a7406f80c28d9f1b8415845b381121d6a2cac031165d163e1fd856f00460f047d6854e8ab3053c01b8891078e01ca2abc14f01560804524455385b608f40d1454f80920fec036445f8ae216f2205c3590bda13d43764045884e01121efd08109210f362ec91290c2d0ef62818ec4868716c480a42d386b63b5c51142c58a960b1215fc04d1245088e2cd866708bd073e37286df0cd6185a0cad00b14c5047e1db872881c71b8c37085b305e21b3a048c6b720e1007e37286e1049a3e4a00ac0e3002a070400f85b5210e024408f8223140d047e1fa8ad0812327ec4168b84803f005400f81bb167a005415e8193032a163c2c58067039e047c00f8091037a070415f82d285e72cd45b442d395862d8215fcba1175a2e941798663152e170c77890cc839f047c00f8b7c823f0afc00a401f802a007c2c782bc803f024400a81bd0376070400f81cf0b6a0af48438569032a064c08f83430cc216f43fe8f0105a62d740938abe86872e145638023084a012c405411f80ce0bcc08f801d06862da45ae8a8f0cc23dea1a1c3430cca0ef43ea8803104a155a1a1cb3916aa2d441a18a8a877b116c212812d15250d0e3458736823f019c179811f16d22d745b98b650cc2102a179c4db09d2034400c848f068213b42548fdd0c3a02fc40742d38046365a0e7c015039e0afe2c882bc839f073c00f8091002a06ec15f858b17122d2403a8ee8857f005415ec6e50dc60f320e7c01503821b943718bcd0b6a0b4a00fc091002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c36f85890c32187c8d081e6816700541a0832f045a4184568404584e20054371824f008a2bd45d08b850166080405a8a0707de1cf4024804d14da2c7422585b517a23eac32f88bc816b0d04130832f002a10da059c271008a2e145d081cf0aea09c40228b85002a2bd42be802f049e073c37286e309b61b7c27482c50166187c2118a2b0f961d040c3829f0d62123a059c4db09d2435a022c24f04c2073c00a8045020a2df42be80b317520f041308015020a02cc5d4865d0b2e2df41fa89ff00b602d47ab9083147102d600a81050afa23f2059cb7d002a041437286df0dc219b405989ff07ea03d4100855d1dde43dc2118239175a28ac3e08f010f7a1ff420880b481eb0fd43368015020a00bc37286df0dc204e47b084230ef63cd41e686170f7a1ff411c858708222eb405aca610ca902ce2a98015068213b419784db0dbe02d2022c24f04c2073c00a834109da0cbc26d86df032a02cc022866d0aa602d621c88a0808b0fb405a8045006207240398b2500aa1a5453a40b592aa165c1f6866709b613a405a82c5091d02d600a86e30dbe161c35882c11ef62a0a059c1cf049e06541f6856f0cce098400a834109da0cbc26d86df016610e4116855d0cda01142cb9093016a1ff40708a24808b005457e8045148d02ce0e7824f032a0fb42b78667002a02cc4f580e101e902ce0e7824f032a0fb42b78667002a02cc2c7866d15fa40b4849458f87da22f2059c1cf04e210941f68667117a0fb42b7866d078213b437184e3057a4684226858717e202cc8058aa687830f04849442584c200540f34195802a2ba42b88425040e28d40ca8b110aa627ec1fd80210445065600a8ae9084a081c51a8195039227ea0cac667057a161c5c8801515d200841fd85c30ffa1ffc4018f350f5e3ffc0a4845b0a9e2a4c2118194884b00545748667084a27ec1fd80211ec23cd407a4425868209841978015084a10de2a9822c884b199c21b89fb084a09841a08337127a19b40e48b8d1622096411e8920886f005457483fb004224f47b0866d1e6a2e343fe859708bd093e1308271039e00541a0832f045e093c5748b89041224fc5c28425858a204a127c2710b1e136c2768437002a0d04130832f045e169412785990b36187432a84251276082458180e315b919565d880e3162918761f6881302c62ec22d2c1cf002a0d04130832f045e09c457a8ba10412109449d857587d60b145dc424f8aea136c2768437002a0d04130832f045e198c2d283ed07ea04145ae89ff005e3d843bd877f0f7a2024127842b14723fec5338a4103922c52127c26116ba41d40e4824f14822c522d2c6630aea00542d28105084a3bcc2de45a58cc615d401782091b65163e00a8ba515f22f34333857d07da163c2cc859b0012038c590458f9e660f0607087fc84e3072c13842dd84162892138c1cf0dca0d0419b86df0dc209c42d3844b0ce21944394827b04ad09c6162801506820cbc19b86df0dc207840ee827104b208bc2c783c1141e2f045d48bdd05ba0fe4332849912790f0600a85a507822bc458c8a03077e2ef22d2c015020a2c545d28209047a19642d243c1802a197c1e089ef13d6282c11e82090b4b126449243c1802a0fe41e08b2115f208f42cf804d1bd637121e0c65f09da136c07c85830b9a10dc4d983c08b1f07740f08b41167a2d344f98b4907f2195c4dc84998b9a03e21e0c01516222e244fd8ae9171a0efe10482be85bb005457e820917b909c633b824d876a1ca20e7c24d05ba2f240e7827117b240e42418ad9155a07840908a1a84e3073c1388bfb049a005458385710b320f041df8aad09323cd43fe8bb507f6286c0ed85bb0cce2d622a9c05b2105126600a8b0700561b8c36f818702920a7c7f28bf887830b745e481cf04e22fec00a8b070902120c5fc8aad14c23cf40a443bf839e0b742418bc8839f126450d83bf002a2c1c5cc857d005e0b745e4855316b2163c5ec903915b2012c036873d0e9e08247808bed0782108c12685a70dca1b7c2bf85d30396073c30f865316622fdc10088f08b1f126450d8bb50aa62d641df8015160e2e642be802f05ba2f241388bfb0b32088c3338f331662200c5068fff095201b40258ad88aa72ed41df8553149a126450d83bf002a2c1c5cc857d005e09c45fd824d038607745988bd90b421694211858f1b7629fc32d844b17ed16961388bfb049a070c59885a103ba2f641df8b9905ba2f2436f85a5084a2fb4113840d18b2322456c45a5802a2c1c2be802f0dbe04e44da8dbb0402194c2f6855d17d9154e5da8b9909da136c0448427087222e224cc3bf1732093402d8bb50932076c5ac4499802a2c1c022908314990efe5cc83bf17b20fb45da43bf97320efc50d83ef17690efe0f0824c85bb09c45fd82dd077e2f642d386e50dc6159c25b84db09d2160424743bf802a2c1c5cc859907e20efc7c442dd84e20b742da85a717b212642d283fd0aa5169613882dd0b6a169c24c8065166216942a9c553143512665fd8b31096e138c19b833d09d22b6425a83090e7d0b7625b827117f6005458384e309d20b745ec8571093244143fd87bd0c3a2b6425a9009141a2cc230ec27117f60b745ec8015160e15c424c91050ffa3cd412680650aa6286c0108f610b4a2cc415e81c30b122dca2d2c015160e2fec5ec8571220a) (ReplayFast.packedGroup 6 0x2da400f82a51b7a2a7a00fc001039e0714563826116d20cdc36f86e1067a0bfc58e82d912f225dc0958bb9076e152c4b68abb12e100060e780150dc2011405c80010ae215ac1278ae10efa2be2000c001039e011400f827101c202d405c809103460b5400a806b02a61ff479a83b507862c0c010855082a7166c36f86e10b7a194c39483b3220501ae05c81cf008a007c13880e1016a000404881a31baa054c05c81cf008a007c13880e1016a000404881a30b363cd4035907082a702d40cf809080d7073c022801f04e2038405a80b9000202440d182df05c201ac18580150db21b7c37081531386079c1d989a5069e0e743da87b71d8207c44a082750506257c4de81f30c4a275c3d541f183e217a48a587aa82a7166c00a86d90b7e1fec40187bd1ffe104431481f317522bf44eb8021030e3d842a7835102a5068e16a80150dbe1b8456e8b15164a2c2c2b880210cb6165c1d9845f0ffa1ffc79a87af07863d845968201033e41c42ea8b210cf6157439684230a6a115a0cfc6e10d6e2702048c001017202d40e78271008a007c07080150dbe1b840488b4d15fa2c941d9859b009a069c3de87290ff6194c22f4091800202e405a8045039e005436f86e10b2e067c02681a701221ef457081050ff60ecc32d8a330e5219ec57c419f8172165c00080b5003e01140e780150dca13b426d86df15ba2c5458585710042196c22f87fd1e6a061c7b0829f0402067c51487c304462c820cfc01f039e00041628827044102462cb81a70f7a1fec36f86e108be194c32d87511679000603580b9016a073c1388045003e038418580150db227cc4ff89ef141e27ac4e883b30b36196c2b8845f0ffa1fec7808f350f7a203413789df04e6022403e82c10002014c0c38f6113ce0d44100875d142e02440d18243033e08e4144867b1416409c65c803d13f5067e36c86e1132a26343808629073a41c43da868d0f5502461a8819f05c20a3416e80910c590b762eb85d509110b0600a89eb0b36117c3fe8f3504e601843fd87bd0ae20e6c0d3823905aa0f0c7e88a17201205844f34273802a27ac37284ed09b61b7c4ed80270f863d845058201044719ec67b861880d702e405a81cf04e2011400f80e10446076c00a8b0b167a2b845a68a5b00d615c4137c24700a20e6a111c1db00aa00545858b3d15c2166c035845f00e61ff401b80311e022ce46ed8a2c817301141388b45044609c40e780b5008a007c58e80e117a20b145dc801515ea00846f78a6d0172017413740b984e201145a281cf07661b7c370872904e201145a28ba1039e007c0708bd1002a2bd458e80b5004237bc53683b309da136c33d8bcd0daa0a0c13e80b9147e10ec124c42902c7083443b40b989da136c7e8816d1fd202e405540b5839e09c402280b5168a0b1412440b5803e011413881cf04e602d458a83fb03b627ba05ac1cf04e2011400f82730766005436f86e10b3602d408285710e52194c2dd87fd0ff63cd43de81db13fe013401081a7030e0b5479840b5839e09c4022801f04e602d40b181cf04e2011400f8273016a0fec16081db142d0b060e78271008a007c13983ed07f60b0424081db13f50b060e78271008a007c13986e107661b7c394867b01c2093c0ed8a130d16166c5078a0b0baa297c83887fc84e7038400a8b0b167a2b842cd806b07ee0fb42b885bb16822ce43fe84811e6a2d440a48483151503861398b45167a03841fb82c081c309cc07042c1858a2d02070cb45002a2c2c0f3801515c215c42cd85bf0ffa03848688b3884e71b7c37083b30cea1ca2137c129158d093e00a85710ada2bfa124c0b517422ee41fc822383b6281a05ac1db00eb18c41fd83fd1739007e0228271039e01d405a8675003d02d65a282c50dc61b947d98569168202d412481c905de469205acb3d1682296c1fb801515c207244f980210a9e3ffc401910501c62d5203ac04504e201d40e19103168901d61388045038600545708b4d168a165c2b880b50dbe0af40e4845f13e61ff479a80750042061c59c858d0b122d445a486810baa1a7c4dd4075802a2b8403a845e816b070c5a28b3d07f607244f94045816a016c0229043016903d626d84e9210102d60228271039e005405a80f5049e088c57a82091799093e00a89eb0412282a111c261039e09c402280b501ea04e4333801507f6093c57c85710042088c59088bd0b6a283403384e309d209bc340424f84c204e41fd866702721b7c2e187ff0f5e116c2f989be82732d745d240f5816a098400a8139049e04145d289ff0ae2008433180f51ec1093e09c8261016602d42128a0d0b6a019c139824f037109ce33382610f222522127c4e309d2093a137c6430372093e16282f105de12d209cc139016a005457a8ba1179a281c3328577004206143bf87830f3e1ebc7ff827304de0e5c127842308ba14d436a424f807a0984059824f1f9e29b2127c01515ea0084024823b00da2c741fc8a0d1772130436a4139816a098405984ed09b610ec0ca813917422f3487a8a3e827302d40ca8261016604e4160824f13b50b061fd8874849f065426d84ed087621d41fd90f51415065600a819505ba2be20cac209040e290a09cc261002a04145d289ff147215dc3318f5701eb1dec79a87bd0ffa03d432a85990b7503d60268430816b098405980150dca)) (q (ReplayFast.packedGroup 6 0x1616f81f5070a0d7416e86132016095c2bf8569008a17940238ecd05723b3c1158039177608041dc829f072e08e454481ad00e60fa4170816f0a92353c08a80050306155c3bf879f04d63594707812b1c2d0b8616e857f070a2a240fa86132016095c0d6803900e601142f280471d9e2eec0a781750b82275216fc1f5070a0d7416e86130afe184402285e5008e00e45dd87bf077219b40a7854b151244ac0ba80810e4e14cc0bc42dd870a01142f280471d9a00e447b404586ba0cf400a82c9070a0d04022822d16ce0b2c56885870dc603ac0d187be808b0d7419e80150592037c165869d0dca0d0437186df070a0ee416f81710e4a43dc17080f301d60b7402288f5018621f216fc35d067a005416482cb0dca0d0427686e309b60e1416f814f027202ac12e82571f660bac7f942df86ba1b7c370838507721c9c1ae833d002a0b24079835d067a005416480eb070a0d741dc834105c220440ba82df017a0972170c35d067a00548c242df802a1b943718fb30ce2079216ec1390f7e0b667d982568027004c00680a6858b287c0ae41fd83fa1062160c6ad169e443a15ec5f304e10aa6131882a854f193c7b842a5897214ea0e7c1cf0e190a3636286bf0acd09ce25c888484e30d3c75883a084df14346d086df028214c479f8467082e113413781a308ee1bf2077c36d0a2203bc84e426f882e11340d184dc84b30dd44d1424f83ea095c76e8ccf0459090e0fa809701824002114c5250e3a0e243864223869a261c649422189262c04247421d8a561c2210ac375069213f48964135826a0572106c76b1d823b2c76886ea84071c541b386f883e71494281870d039e1c3a0d3c6490c8a159a026c021009a080c0d341f1843a08a41a241e98d5a42c488741cf8b563dcc78141a38bb216b42b3411f8a3e047a0cac769105206520cfc3cb013e10e20cac79b144602242f28a2e823f0e0475e8835148a1c1405886231475038628c87730a710346297841d0c8a113202cc6d31a021b3202bc35d1441007601b805b080a0f9c15883d68003034402c801d0b6e00040e78015065e138c19b84db023e07a40f2854b076e05ec0b48057107e038208fc001003a03442db8015023e07a20a9c4f50a2e2db209cc0390429047e000801d01a216dc00a81e500aa01640e7832f09b6422c070c0e12106055207ac1611d7503460e78001003a034402c40e18a963faa068c0d1067a283425383370b6a316418184b10dbe1b8407a85b5141a019c19e833718b2129c18184b10b6e047c15e80e10b12005426d84e903da422c24b40e18dbe1b84070411f867a283425383370b6a316418184b1057a1b7c370858701a2038607080f584f609f439440e18d02255a068c33d141a129c19b85b518b20c0c258864312ad02e62cc859717e9016602c88be80eb034485c4059803a204c000801d00b203d434e8015067a0cbc16580b915e2038415e8589177a01d40e28b410166082449840b987ee03d434e8015067a0cbc16582bd0b1201d40e28139020a02e4059893081eb03d41fb82bd175a163440940f59786204c2c682bc80b300742db8001002a01640f440b5906214fc6824059803a073c00a84ed09c6136c27480b502a619ec141819f032a01548458d551e5610ec02c8943144901660e780b502a619ec1418195000200740cf80552116355433a81a30b36194c2b8845f0ffa3cd426d84ed0cf610ec00a833d065e0b2407a801b030e047c02c40f589b613a407a8490834700545868add16422c9458a83ad0ffa3c0479a90271f1a1f0c5888a87145215647fd4195839e02d40ca8152833f204c01b8f59032b138c33a85f882a7000400a801d0b6e079205ac01d0b6e000400a80b503c9047e37184db0dbe13a4358858d092102e607083f7017102d605a81ce81c32d941538bc2805b00b4070892b0bd624ba070c5f30bda2602016c985126617bc4c4401d803a00b40e7867d016b1b7c370811e805b00740e786e50dc600b405a8f1512ad02e65b082a7175902d636f86e3000202e488d84db09d245dc00a86e50dc602d205cc0150dca1b8c197833d233602d62b380918b52078a035c6e50dbe15fc30b4059802a01645728aff05522a0a02ccaa9054e0aac547401f8afe007a022c015032a2b84516820d169100b600e81cd039e00b40008045068213b427183370dbe1b8402c87270ce2096440e844c80b31b7c3708f951e0e05bc24c8728805b073c000855309da136c274802d12ae2cd433b843b081e36f424b402d80020cdc19e802d12a6073417f402d89c613a425a8324803f19dc30c401d8002073c00a832f067a2da400f8b7103ca0164016806b0592420c54f801515ea2d141a084ed065e138c26d86df0dc213a451f822d1e56081c5298933126a23b43c08131024613f440c8bb9158e152c00e892d17aa145c29d87e71d821d8c2bd848680d72dc400a81e500b2422a016cb71002a079402c8af516d20a948458a9e803f0054000801f03d2281c1798a07141a12a43a98b68803f000400f81c5002a2bd45b48b1d1f2a00cc01b8a9f170a00b43bd87bd008a1d745ea8fbb00a204c453688371771011619b833d0eba0c0200fc01515ea00045b4832f066e0cf4563801f053e0b2c164848d170a07142be802f05fe2c7402981870ef61ef47dd83c317a9007e00a8af50002) (ReplayFast.packedGroup 6 0x20643d646e38dc63d4a11ac6e30c59034e09f836901462cdc1a280d3046917d62fa88090f4524ee3218a37080e1a1249ad0bd022d24ce2388f3e925f16940e58bd28ee30a143b8492d80020a82495c0bb08d22f3a267c59501523f3c7a542a39d821b6c8aa86e9099e0a8a492c38d1b82437c7e9841f1f21093e1b8824e9243437c79b48fd8d3a2a6247bc3c709922bea02ccb2300b123b625b80c3136d235e1aa88ca91a70a0467a405783163b4c0a78056918f245407d899884df1efc13747e18d5a0d9c3f08b6b04dd06661af8d01062a2bac0cc8b568e930dd4133874914dd22f61c88f0e81af035c031811a9173182c29886df02820aec20b8f5d2325117e284845e914311743578291062a066416548778e3a188243acfbd200121360b88726906f0c2c5ed482f81d23c2a415ca7913e9209e234909890470d346dc481b871e1b243e546f58dda0224846428d8a56119428486df0dea3c0c3548327065a0a34869870e90270d8417245cb8b961a1a406c46513f100fe01f90de90170f441e98807834e1efc78c47cb8a5e1f2a401c51b21dd1ffe29690c502d10ece1d984e48ffb026404f80188ff716042bf82248c3b17b430e47cf9b9205ea3e6c2df0a2242c411241e981e207a416f479f8a221e7a3e5c70d0e2218fc39847bf8f7e3cfa3e0c53114e51efe2348b6a88af142422b47af8a5e073a3cfc52f08ad1e7638a86208b731c8c2dc478d87c601ca358cf130ba5065629086b0823f047c0ca4781827e0b823bfc4170a02050429189d5019228ec326899b095e1df600084f08ecf1d9c3e6477387ae15d21c9c4fb049d07ce1c981f281870f1c061869d167e3f1c2f285b31f051dbe2f58a228ea70e3c0f942e386ba3eda026c2e300991d462978d088e9f0a0c0c785cd03d901fe40880f105220d9418b90ad05920054562807f0e9e437c149474f85220c5c8568ddf003107f620b836d0ae203bc09f85090dbe13c431690e303fa11a42b38bcf22120f9400c45f9827e0ac420b853101922754278910908d217e484c42e794b23acc17340c38a0e030c3b180df106238dc84b430f861e0c444bd474d80c233323a0c5030df9175e4e985d68e7f142422d473d84ea0e62396c02f0e59073e1c483610a1a073a334c669105d068611d80510341061e1558dab030d1ce62c385db0acd1cb6668857d1a151c26029904a8e03419c37c46f7824a04bc60a46ef81da1f1236cc4f3101510c61a484308d9b023c5d58a3c804f01dc01346bda0ee2b3c74583f518ad1ade27f84c70a9909c627a82708d63119426084b48d3f06b4063825a8d2b1a142ec8686809f0be417a83448017013c03b800a81bb0a5c06e468d8ab60f5a32ac82d0412201a318c2b11419100e0218403199a0ac416b462d88ce3cfa112c36d04491896008800d023515de21485770f862c5c7d4461d86b209a46b486ec84e709cc68246198bd61d6a2fcd0df13a917a669381211879175e5c08c9682af055c2e1c53522b51506131854083e300540f8419f8a1e067a0f4c50903d117061a48d8e8b7f05046ec45bd861e208a19bc4ff066d0b7627f82dc8b4b0d7c88c458f87062faa2bac4ff1a9d01d601c80748ae314346d0456b8b023f9a2acc32f15a1155e3008ae28aa300544f54351802a2c1a151c3510545153e29490a88a830dc45f94539951a1e72276c38f2281138e2bf907c893304fc7ad4489852a4122243c3791b95117e1b5873888bb0e3c37b428d8a560a34386445b8a56115e1b08389039d111614c869a839f1c5c0e78bae88772a5c29d41f38e2a07ca21bc4f922a9009e0138be7030910c61b98b0f1581109613385412021106628b909e88230db428889aa8797120437a43c386ce2b121e0c627199109ce3b587e704e50ece2258af2875b40cc2a640bd862e02f21cec2a107370f6400043538e321f121a0ca452202401219bc5210e990bce2948f3e85e3091c11f8df685d713d45bb42e180020ac216fc511133d0b76263909085b336fc709820719390ae618683a2856b000479f424f86a644b211ccf9506090876364876083071b1410e4181871607d412e813f06d20d1414b8299049e025e04b809d003104560c681e2817b06ac7a74045918e21dc43c85eb10f90016022835d067600147cd4045808a0e140fa8ecd022a02f411c412d830230646b6812d19f906060c08c0f024e34920c0c123024230ea05ec38506ba0ee4002811504560b3c0fa8b230b0e01140c1853504d602f45dd87bf013a032466c40bd84560b3c2c386f11776176433681810c2e02f4051817484d70974479825683070454002838506ba0ee40c1826b04562f7a135d10f030704541c280451d9a07d40c182398ede066401d88f6830704541c281f506ba01140028bbb04560b3c2c38183013602843008dad0f7e2d0c7e582b48307001408a822b059e161c34e85e5030602241c280451d9e07d41ae8bbb0772185c2b085d90f7e02747d8803d151201ec11c816f0a921c7486088510dde234a11cc8d70dde21320c1c11501120e140fa835d164601145dd83b90e421c945408a7b1ee21efc04e80a121ba111446b884d0d3a1794377411583ea3b4a002c1f5008a0d741c2800516f6338c1a2400583ea00140c5876e800b00e40228385177607d43df835d0bca17640238b23000a10d42c4900b05b1))) (q (q (ReplayFast.packedGroup 6 0x14b40b48109021e3ef40fb88610e4e29fc08a41ad912e07d40de81ad12fe3f8c04b8c991f55087689f821d019205d459b80a3133e00543c28bce843b0d7c13b81f5227e1f4c1c28f71111208742d781bd19321b142b342af8a5216941c2827703ea0d7c2ac82af1f6a08b45e7815108da130c75c44e986be07d41c284e90dbe14441504aa78dbe3f342888aa680af0c6c7b780568b2f389c74b8d83195e3a2c70381051eae165c11e8ade954f1c044a04a998bb2168c3358650952f3e1c7e8822c947f34f46c1812118ad15662ac835f15ee0ee2362c1f916fd1afe00980310d2f0f64039424387061b8a10cc14f0402389c0828cef1c0e3a2c69e8f47005608620dac1f50fa644fc0d78a3f179d060613b8889036a060201dc27703ea0d7c01d421d911206b404d40938bca024a096c20502ea0f64000812d0e4e190c7b88443229d04b6000851108ca453c20e82a104863dc4444864d1efa1f340d68f1081a7182c13b8005043a1d841af86e1070a07d429a8205068a1a5c15380c71e2e3c7c0ba89870d8a1afc069807302592a4636f85091b51203e370880e951f2504119499788ca265a4cacdc102121ffc20f8994951715fc8914a898a563522543c55f1dc9270e0c68e0c9357021400a914e8c0f0154039818d006208c4303810a8b5301cc0c68031046219dc2588a4285ff27ec0c68031045a08c419c8bcb05fe1c9c0d98611134911f602a8073006212c41f08a60809f1d3c1028001009e042e08586c30d9614e2085c30307c2042a14dc20508ca283c15083e108fa0a6c29c42f7840a0b861ec82e080bb0f640b0820507560a041af800114b60bdc4d585a900b926ae00086c913861c9a17bc16102d60eac140835f171e07ac0c6818f03663f0c4d286e304660bdc4a0805d87661c9a027c05d02c23e1c784804f0cee07aa349c4651aae433a2fdc72110c211941d5828106be2a0c0ba850b13d201cc0d88f6905fe2064182833907ae26ac34985fb092e053c1194a8390c229e441f8b1b02e92a06540807113f52a061d58281219e27a40c6803102ea08c433b89fe94ff00c4006818d1e4608c48b38a2481bb0f8c06e49c38a121b0c365894113861bf417b81f91ef929e608980dc94eb0a04006818d171e46740f14a5f8c1628cc1408a5a81230a04006818d14be02445c74a738a562c4c0f58f131385003e00781151e0d29be140800d031a29ba4d2c33903f226941814a6f971e078c2e481b8822b04543ff4a5b8962296a533c40714cd29b61828303038235622d4c305060616a40e08339053225041174a6788122bba08acd9d0229042e14c853881bb21840ba8097029e042c06e4a61831a290c75a823094bf06e44e14a5b9386169c0f54a5389c6176430b87170ca1270e0f589c303c529360f581e30b0a34524ebc1d513ae08c2524c3f3149100ee4ae803b045d291e3008b04948b017c02a81ea948706340f24a3f9932159a51cc55b1b8528d60b0817494670ed43054a2d800237b2515ce1f0cc63a0c32e8e8c8cc719643318e848f0b050c3c24a2982ea0eac3ff4a2597d208c2510c5db1509287e0c58b571da5283e0ba816122b927fe2968169021e086c0f581e5031a01ca210c1f9003210844ff4a078ac6153a096caa30259280e1f18fd093e7049c6c1458b8466162c11646998a520f644f98001068913a62748699068927fe00c8097010d27ee1ec878c93f3042c7de804e93e71a6425a83e31e3d20662e6881893d70ff41f88c4093bf135c55b49db8bd6213a1b7c36f06e222024ebc0311f89274e0758f0a93a3019480b443f87a6028421f49c38b0a174a01dc03b1f85270601b8dd2937b1bf42c98940937711042514989869e0d34429460b8c163b2204dc989013600624dac1f90465182e29a817b027e182c370852b08ca142c278841f13d20e5415087fe931b048c726495995463a022bcce891d0e34dc72a85790d16061a187c959061e263a4acc30f12b125d6089810b0031256618989748fe325644b9896881a71804069460b8a6a05ec29a87f10c16119428886df027e14b4278841d11870f847be48ad9e5a219a3f8c3d9136a14d44c689bd236646044dd88b711ca233446188ad089e1fc24dec86102f526ee28b853b0fda1d2c45989b791c225cc45449b5827e0e76232850b073926ce14883088c03184c30085669313262400c49ab8d9626963618566933f07d413a822c933334f46c181231c95265608790c51f7a021a4c6c0a3027e26324c9c1291c8926361588fa7000126267de901e930f07d413a89848d3700cc16f446b88d61a6a4c2c3691b99260680080188c172844112860b0e5d25fe0fa8279045925ee464897988a6236a4bbc22d046215fc5f1497185020c6c83d496d835e204a43ac0e910ea3c424afca7b0d05255e81f8d1092ab105c36f82bb0c2a3e3a4a9c0ab195d035e06b82568d23105c3488ff6928714c41374807834e19ca316c53306da04fc36f80ef0ae218b4403482f88d220ba137c36d027e1b7c13741fd8a6207f24a0c6110bfe159a49fc141062e062c1488d0119fe377c3d481f701ce006241dc38b1fb10ba6174883a9017179463545138dc214cc316880a832f144c0cb86418e36190249ec4f50a7a1f747df492f8ed62a4240cc2832291202613b8643125e1a121e4c3c91a211e8e2b986a18d42) (ReplayFast.packedGroup 6 0xd7c10e4057801e013c02b860b0a6a09dc1af83850772190c6ee8bd3035a05d202bc60b001e013c02b835f04ee41a202bc60b001e013c29a820504ee0d7c1c283b903ea015c06480c1018e05d403a84991f6a3824157800080eb182c007804f0a6a03240ba80b10c42081413b835f070a07d44c384e9179e46044718c9910ce37841c08ff9212a12dc34c4057809e182c29a8057009e003c305835f03ea09dc1c283b90a6a08144448f710c9a06f47f1899f00ea05d45538151029e1e4c85840758c160d7c007804f04ee0e141dc88891ee219340de899f1fc6191c0b589d500ea204c899860b001e14d4102835f070a07d43c986172162157c26d9160809f182c027800f0e3614d46ee812c80bb044436483b2809f182c0078277009e0c6c002404f8c16003c29a804f00ba1c5c0964093808e024c671405d801e14d43058727076a0f64069404f88ca0e1413b81f506be05040b580c916a6275445e83b50c9a191c3938a911efa142420f86fd04421ffc30884c3031a270c2e981ec801f0384007860b2262013c02e80dd050a0d7c83481b080bb0f64305800f009e0a141af90690c16003c027900302d637c4142814111c646cc000805d056216748c4888d0962389c11e8e0680f73b0403d404f87b2013a06ecdf115924602027c00f0c16063c0d9853502ea0ed41c1828506be037475d804e81bb27a42858001040a0ac41da838306be17ec3a780dd0216055408988748367063c305800f2262238427a80e1036322b4454418f8a6a182c1af800f050a0e1c0c783b507b221840888607009d063e51980e10c16003c38d816b11c601746f8859d0ff21acc1ec860b001e050429a8001056246240c784b100020a141c3816b103206c406280bf0b520a6c53a8018836314b42548168831f0a141c3816b0402283c4ff8a81043619dc6268e791c020afc70e40e187b246ca02ec37b00b9032e46d88e111ae226a048c8a71e5a219203dce71125d01761bf8880801f182c1af800f07b201742848f030df217fc461405d8a6a182c007805d0502000446d820505624624713844b1d2e196432e8e931b6e3a2a02ec3d900b9017e3728da680bb28b402e405785020d7c02b897080bb14d402e800f0c160a041af805f077241ec19989850f19017e29a805d1546003c30583a7039207540f0805f02ea182c1408e2719de381c74582190b363534657405f9546182c18d852923660d7c140800f02d605a44eb86bf107e2654232803700be01ec254899680f70f343c984d5092d017e38684ab1d010176305835f0502003c8348a5b0a6a01ec0ba800f00ba3f3450886110d46068c2a7405d801e46cc29a82050c160e9c03d81750a160244551835f050241a48c08c5700be032c0a78d3d024203841be805c8197142c4f4860b06be05541f1887481231194294870f0882203a03dd1b30c16003c1d3852d02d212a44ac405f90ca216453b886a801f14d417b860b05020d7c29a800f01220e0c18c807b0362032c0d9805f04a23c247e88a970496162c37188f312822a2439340cb831e01540658a97049626ac0ba418f846645d40f181eb002a063c2e482970ace1c9c20e846d1fbe3f048a741b1801e01ec305828106be00040d8805f01962a5c12580850a6a453c0ba41b180f6182c140835f01220c641c1800f0a6a06fc02a8faf03623f442c586cb0d9211b439341bf8002003c03d91750c160a040488319070614d40f181eb031e3bac1808305067632e451a8085229d01ee1ec807a836308dc18289c31f2901ee121860b05020d7c0488319070614d403d81b3036206fc0fc823921060bfc5124239a10608c4308872683f3090c03d80910d9206c4305828106be0c641c181f906060ce44e1807283f3182c1af8535150501ee29a82430c16024418c838300f6063c01a82330a9e07e4365823884671b0c89d41f98122182c18c853500f6063c14b824305020d7c32885d903f208cc1f19082852f14a46a486c1034d01ee294828106be0c640f2829708d61b2c775807b084111ae11b830514f208b214bc3831e260a5a121c3d904850bfe116823106722694378894105fa11aa121c53501220bfc0d9860b06be090c0e0807b052e174c210c57f1fb61c9c26a86fc852f0a041af831907061c5c36485d312ee15fc53c8a6c8487000429a809105fe06c40d9860b05020d7c18c8383001e2e3c0c7818d049627e44d28243068a159c14b842102e90bfe305828101220c640f181eb031e06341ec82fe88db11b43618567128226d2236d13b046e2a3a17fc60b070614d47758301046e0c1414b8a7902262602048c4b107b2024204ec7fb0ba502463058535012228cc00783e307c20a040ba8073013a2982048c3d914bd017644388590db22202026c5a10099003e305828106be14d41c3800f0632044417f805c801f003c3058a330122017402a869680bb14d4305800f14660172048c281012201c423e4115831a1c9c6ce8a7f03c5003e3058535022a05ac43083b508da28a40a0800f083e2a42236c28106be270c048400f870e14b40b4816b076a2184140835f0e4e003c4ca86bf07b229ca007c9c3001d045630583870a5a05a40878109076a2184140835f0a6a3ef408a871708d90246537809088db063414084b11486078c01882311516063452181e3153201c450385d2822b)) (q (ReplayFast.packedGroup 6 0xafc16243418d76127a15fc04f11a213cc15f830c86770bfc42d430d82d6219a162c2c506760bd425c851709e614ec3f3876b0682114c12188510ed613cc51e906d06190d0617a833b19b213cc28b84b90a761f9441a89dd0fce21443b583610dbe12e428b8a63147a21bc438831505222b1483686ad221e0b2c2ee8f24858b0cec17a84b90a2e13cc29d87e71d820b141a088431f7e214a1a0c76b0e6e28f443e42c585ea13cc28b84b90a761f9441a89dd067613cc29d87e70ed60b14157830d10861e2c43e433b868225e417a83410a2e12e427985370fca20d44ee83a7067621245318893000b0c6c002433b8a2e12e417f833a874f236c53b888c868344c41a082f50972145c279853b0fce238439b8850868344c417a83410a2e12e427985370fca20d44ee88a886830bd41428517097213cc29b87e706be0d0418a88e100f621421a0c4b90a2e0cee4288a6311350bd602788d085e326a44c742bf87022a6a154c37d15350a5e1ba8373122504b63ee840a809f013c46440e18a12435c146405d8bde09a414b404f81c2013c02e864f02590a6e3b78878825b032486d405d825a017400784f305e2238c28b853d0fda1d2c43d834b0eb2037618888a880bb0a6c06e805d05520a6c28880e102d61b7c007852d028214d43978a111f9a161c30d85db1e810aa617a84f311c6145c29e87e70ed628f4428405d81c20afc0b588b70a2e017214dc12d01c20a6c0b588b285370afc00780e1009e13cc14d827f0282142402f82a921fd0c364218a5910dd0bc60709159009d0a6e4d7841912710a5e1a58f6b0646023a11bc31b16e9042e13e863d21c9038643380e1009e14d4085817b0a5619044bd410b81c214d40bd851909e614f43f28ebd1efe14ac007804f0c82042c17a882b127a238414b8d9b1091042e3f38ec1061a366c17840e181c2042c11b833a8217038466c810b0fce3b0400785350e4e1574178804508a63a4a070c0e110ce14d40bd8cd90fca3af428c8f7f0536238c3908511207617dc027827f0fca3af441a834105531c844b6429b809e1f9c760800f0552416c14d40e1974613cc070853a84a318f4128433b89e60cec1d3851708a6246a1d3c53d0a2e247a1cecfbf13410e2e4c58fbf12610d667888154867727d448c430d8fca3af47bf899c846f1464279853d07b208da180c52b0c810bfe18a8004811f28f40478212852f144422d404f91920a5c02780dd87b22a8a027c297009e03747f683d92351037617a80dd11c20d642f980e102a50a5e02780dd001e0bd4470893d0a32219c0b5829685eb003c43d42f191ba3efc43c42e392d23efc49342af89961f9c3b582ae858b21c43f588aa857f003c14b42af947a1fac42942a991c23efc438429b91ca3efc43f429790f623843c78850847308e41788ce1047a337206ec04f01ba1c841b085090df21a8c78186030bee394206ec3d92366037211bc44f08a626e206ec23707b22a8c26587e70ed6003c06e810b048503761ec8aa309961f9c3b5800f09e629dc06e810b8dbe086c20f8509027e017c1f083e31efa042a128c5c50d09090e4278a3d10f108de11b88e281bb0374422423f9cf6387411f8ce88473388c702823b19d908de39f804e8467105c523422186c624fa0a8c4e702a1034e7fa80d2843b1994331421b827e453a10cc725101107e60a0851283c70d8c7d041d587060b8a0dfc015080506ce17a915e8363003c46841ad880a43420c7c1f50e7902f61c580bc800b09dc002413d861a04f20c6c3730589054626c8d02809f013c096c3d92311044e27a834f0875042e78887cc80bb003c02e40ed819a002a02ec10b115d013e6cf888d009e218429a80ed02f9013e027811309ea003c459805d025a1edc3dd8ec10f66455429e851710fe17cc466412d821e01d2027c05d0a6a206c08988b306e2003c02e804f0f8a36d402282708227017447040ed82820e7202ec88d1166017400780ed09e62322076c51706e203b4131887a80bb017447141118a6a1cbc3f4405d9d9242cc02e804e821f0dc41318776821722d449e887282130d2c154407580ea21f2076cf79069621ea06eca3d10d9027606e90ce809f0f6429a817b013a14d402780ed0e5607a40be40dd80621a6a027c141009e03742218a9081bb027402785350daa1cac1ca87510a6a05f40a0850b0959013e084809d0a5214d4272816902fa1cac199804f0ce219dc1128b4b1185013e02784b107c60372084c81d021e027429a810901da06443958073107e00c416f817c821314d4027809d02161cac08781090daa14a400784b101ba19c433b844d083e10740ff817d02820db411284752041042e294863f072a432204ec53502f614d4398872f009e14a483f8d9d021640c4062809c821714d4027810f0e5e367483f87310a5202760be809d03d2037618e8056813b3c4c04e40d39fb6068a060c03703cd01d64b9887080af07946d781ea809f013c221839b0a6a23ac8a7817c809f003c14486750a5214d4226841d009e0f840be817b072a1cac7be8410809f003c144867507c214a4226841d09aa19ec29a804f01da1a94395404f801e14a41448675089a107420f81ff0a6a05ec2948675089a13bc1cd816902fa042425987510e5610441b68d0e801f14d4305800f04ee0d7c1c2804f0772015c1c2827703ea) (q (ReplayFast.packedGroup 6 0x1f9c3b58ec10dea245a067c37f0dba07bc1ab84f7027622142ce82d102a61f943f387ed0c521aec2f887ab0ed60444067814a83530dfc36e8141028e14c4100819111a207bc1ab841709ee04ec47088ed110a0b440a987e50d661aec2f287ab116622a4582828b070e0c5466981a8884300043df441982820b82208cec10dd615cc2fa438b86ce0e2a202c63b082e08d454690d907970f4426e434b82821b3a083c1070525083e1a58263041d0e765f0899d13ba24021c7c1f908790e2e35687e920de1cba0f1c88d03c6226a0c8c50d06ce1bec5d3906f03221a441bdc0311fd1078e0f1800514e22f1c4a141e394e20d8c1b888e110f613d46fc88db0dde238c0f1887a86c72acc0024361822a2682175c04f0437105c1ec80010435078e1b881e284e3450c00241e3821e098c3da82eb04e220d41b040e781ce078a1b0c5730a2e1c14224862b0c521a2c35042a385461eda186c30d06830d044f5821686830fac1fb83f918890c366218c4c85ff01041eb411780ca045a17ec1211a710afe58486f719f204a4605411d857e1914324870702390b8e2b38f1522d50b2e29c8a8d21d1023e1ab808e858f03f466442c18df23c0c2c3845c84d707bc08787b9222d03363da84d11c55023619c829504d5002e28f834d09f60dd46498745031a088c3da808d019a3af4005815e823b0dac284811d13790afe297838f06d61c448a285090dfa39bc08e40e188ca0382146c36b051a17fc17242bda0c20f2a157c74d089908361ad820c854b062c7698a1f0dae33fa14dd0bb1e05066627c819884cf0ef450e85870e460d8428186df070a09dc0fa80930e02250487181af17a5090e1b586110b021bf2110c44122dd085e72a8e7707e6313a0f2ce43193e109c725419984c60dc415e418786c610120c0c08901be179447e40cb9c12032c0ff41598af6061a08ec6a30d5213b208ac4b90a2e0dec35d8115099a1fe2002c005119104564ee80ff0681044636e837f05a21ec435a86b90821020e140906880eb14541524005822a0444279804f11a212e428a853b0fca1f64002888d13aa1d8407b86b30941001608e8115022201d4389808309e6013c00288d10972145429d87ed0e960dc40878db513463adc498807b126d0476088811516a6020c03a8713009e001444684f3072e234425c85150a761fb43a5809107460c2c16282c1061d024613388da80eb00141cb81110a6a024403a855d0e6218846898289008a38e203ac091000a0e5c0888115072a14d43e584f3009e234425c85150a761fb43a587e71d821bbc08e8db907160c4c4d183a306e2098417190ff13aa0bf41ce807481230014088811509e6020c5a9804f11a212e428a853b0fda1d2c04882c50fe104562e18004812312e428a853b0fda1d2c4db83711346088444d408394e2001202cc059010607fc0ac84e4800b0014459407b85220c5c3b2400580f6001408880911f2e05ac08882f5097214547f684f30a761f9c760876b0486114c1578843053621f2065c08303010246088807b000a0bd47cb84f30972145429d87e71d82215c0888fed09e612e428a853b0fce3b0454d831f008a1bb4470407b884222cc088804f11a21e7c28a8fed0195001603d80911166013c08a816b09e6234425c85150a761f9475e8199000a0b1a0ccc2a910cd04560888cd916a604447cb804f02223fb466c83630a6a25c41db8d9d0a660e241b1831b031604547e281e509c63c4c30b8a53030343f45794091916601ec088818105ea066415f816b097213cc892821701210afe09f81f506be0e2438b864b154d085e2798515097214ec3f38ec1042e216c8978868842f12e428a84f315363cb418f88cb115506660888b5319b1060602782bf083223420bbc52f08ad01ee08886e10a6a0604148807b05fe3b3c2df813f02ed01ee0c084f3009e01ec0cc88d111060aa403f885e83333b2403dc18106c6044418a82f50ee201ec0cc869d02d61e7c27984b90a2a14ec3f38ec1061a21946f9886883330e3c3708363052204fc1a281f717ca0c543d48199168e2e540318f4e80f704440c082f500f61c5c355845c80f704441b183150ee213cc25c85150a761f9c76082910dc20c3421d8ac500f6085c165869d11c227944ed86e680f70c5442884f30972145429d87e706c601ec470443ba3322102186c51509e62a6c154831f111e232c4454181822213cc027843b084222cc370818111a202c428a84b90a761f9475e8a5d06190afe088804f057e234221dc04f08422344459841989e605ac20c442185ea10842798515097214ec3f3876b112a341447d442182220afe15f8cd88833219c201c2a911190afe299845709e6145425c853b0fce3b043b582bf108e22743b78fed11310afe68288508223238c20182bf09e6044417a84b912d61aec45484f3097225843f6874b12d61acc43d810f017a2232208c73b0f5910160c5899e8223101420182bf235a0e5c088440588060afc1ba851709e6013c46884b912d6258435d87e70fda3b043a5840511560d3c8d58d510dda10ec1308836880b234425c829111c213cc4b087e706ea145c760834f1aa210ec34e830b14a9100e15f804f11360dd428b84f306260d2466b843a879b0a4418b90ad21be27821d3c5bd113e0b164f4892502c2031405f8b6b1e223a9215fc8b311c6) (ReplayFast.packedGroup 6 0x3234851869d0d4e2784171897503b2065c3c885e5035d032e046829f017e0e1401f80cb14fa247a065c1e3027e00fc37f811505c2245205ec08d1b92078c05e84b90422073c46840bd811a07ec0f18165062a0a7c05f827f05222f1c1c288111706026405e89e10d4e1acc07b897501962344058815b099a3db20b2c50f053e02fc13f803f0a6a07fc38d86410602137c4688119097203f46c484c9078e059407886c683ff04fc6e481ff0129084625e89be83f702346e4803f123906a622a88c082eb00fc6cf408d811a0012075c3570426245a06bc46913a5023629a803f02f60a7c05f81a90a6a00fc0ba829f017e05ec1c2835d040a035c1da83b7011a1c9c4088099178e14bc3278f3f08d21a7c00c408d902202645e380f1221e1ab42b881e90eca17f421a8495168e0a5404684c901d629120f1c03f19b106de663825b036e11ea0d7c4f50e863e620d5c6af05662caa065c10b06ca032c12b825d0c6e3ecc3578aa082cb094486c85cb12bd00fe01f800481970ce4065847a807f00fc14f8bef017d00fe14f80bf0192001414f80bf13aa00fc14f80bf03c606ac24d9109079a05945e3850f02820a7c0d780010bf106be1f483c7035e209c79f41af86a21cb45cc41ab853e02fc29a803f035205f2075c5c90b9e159a01fc005053e02fc29a803f1e421cba01fc29f017e27540b0803e81af1b8436f8726807f0a7c05f89d506360a7c05f827b06ba078c24d83910a6a00fc06b8f2101960e440a087270da21b7c3568345059a1f7c075826d08f6046c10881af149a2cca01fc27b06360d741488d2103560e6412d81fb184600fa108c1af0b9207aa06bc33901ad078e17a841911a10756075801883530d7411b414b83f6407a09acac3183502fe0d480bf111a016409a413b8dc214bc8574135800a12e41ae849b0a6a052c1be80fd0552133427a84f70a3a1acc0ea838305220c5409a858f21463e1435686a7228e078c317872712062acc09d41e383760b220eac4b902960df407e82a9099a147435984f5000a126c29a811903aa37240f181ff86c2273a0f1c35d07121c6c56b8d890e161c34264863909c22c147c190d919822c8a0eac2a909ea001424d853511c21fa438b825306fa20043bc883d055213dc24d839d1209052e002853503c6099418a8291000a08446e4835d093604ec0a58075123a1f9c4f288e6827704ec18a829106ba04fc40880f1050a2e0c04c8c8d002a07546d88cc103fe1584847858f03821a02132c2111fda0452108c0050a6a078c1328211000a126c29a82710e4e18bc0ba8285862a0a441ae813f102203c45c18099191a00540dd81d50b1e07fc2b0908e84e301ec0ba4265842204564868115123d094e07888110fd2443c35683b7076a10d424a8a67099108461088253000a2acc66c425389ea01d43f38ec11232102c48342119f2e24720f1cab302e904d606f837d0a2a126c15480fd099a04d428e830b0d6637d454a8f4e835306a446841cf81e243e2027c04f0a6a0bda0d4c059035104ee1ae813a83530bac66c419385c2013a0c8d0d90cfd052e27a84f711d104ee18d904c817f01646cf408386be020a02cc059111902be2b1911c80ff105c582405980b2226a03cc4e7017d016602c807900fe05ac2998005039e06c46f880750fce3b043b585330dc2050479f81f910a202bc470405980f201fc02c816b0e2e00144708df10dde0d2c46880750fce1dac760813b0f363b2c3b18a230112037c34e85e5071d04ee421840b109d02be3cd8a230112202a02cc07900fe0d743708141015e1fd4322813b062a016209dc079015e19143fa807f06ba1b840a0813b00b30164158804e82770d74148845d0197064c8c240bf8a0e23dc24b40598b560e540a0805880ff01e403f853506c605f203fc0050a6a05f409d807f0a66105c0a086e10a1e13c45e38395029602fc06280ca8297209c272413b8dc209c203cc07903c621440b5813b0a6a0e2c002413b819e04ec76482eb029506065b59018829723448bf8005022a052c1bf82d10b3a1acc1788623071a0a4480c8161062e0c0a0a5c4f500fe264209dc0cf135d044635d88a8819f05ac428409585c2234203cc00503c6044420c80cf0832335c27b80790d5a443c3f485e511a222143f3876b0f2a02541ab81ef029622dc46f80df04ca08440bf83b5059d025635682bb129d01e627b841919ae234444287e70ed63b040c881810a2a14c4211813b0282273c36d835b0f363b2c3768089004a179c7d380011e7e118c2698079082a1d5c04a4181929627341ad879b1d961bac0c086ec8323239420588de819f033c1bf84f703221ab415d88d109721674313894883230dfc28b84f711a2335c2ce82d10a7618a431586270d6a1f9c76089cb06b6054c3d186ea819f0dfc27b80cf0322167431388da832314c40a086df1e7e11a425b87e0819f0dfc27b88d119ae1674067862711b904460a3819109ee078c20c811111a206a4142835b097222143f3876b1d821e6c12986ec850b14c40a08951136218341428417080a2c1478c874d0d0106462988141117206420d4c37f0ca6108c27b88d103520d6c25c88850b3a0b440a987e70c5218ac35a84108353105c2988141080a3c644a6860d160a10fc21041118a62051c0a08201032223440d488e506ae13dc28384b9110a))))) (q (q (q (ReplayFast.packedGroup 6 0x12c40e181bd0b6a018c01481150dbe140c2a683b50236046418e8fe106ce06ac6474115941a001416e80050392072c5068413049a0bbc25881c30396431c135871f0b120bbc25881c30232332c5f78ddd1e5e04b2002c2ef033a0c2c46880f7031e0454002412d8722042c09641ab8d4e06aa13ac9dd11a109ce356902a84e309e4786420f841e196432b8e2484df157c6e3421b8c46086a136ce2f0cae38c2088c111192902362808417011909ae13e879084cb169c83942599efa094212bc2510ee5094e2cf904484a315d40208ec2849f13fc6d4424b9b1226346a040dd81ba22ca121c3690f4109061c88cf10ffd04261b881ef0546042210dc669144500961ad821b0049002e212800a804b147c01242379b1a31a40908d46846735b44c98c3a843b140c121421b8a3e090210bc58d0e81016602c856684270dd43ed42118e3a12fa101c5030405083e71d86651d2900962f58024827b0dcc5c58acc819b03ec15c80cd0279034e20b852301a61132105c50112ae28ba102c8911e0907f62ad90e083531404688419f9a8e36340918e4e826b067c09a8133026230220cfcc171ade04bc67d4193808a28740d4819f0bde064a0afc14304f62f3c00680298052092c19f832d008e1794399415d867a005416440ed8b06162434340258ede1cd43ad8829004a3af40ae80ed02bd076610e8a2b0cbe199c75341b586523bfa002c005114906c6002845883530014462419f800a251a0c9c0051391063e00288d882fb131c24a417b831e112c89c416b800a23520abc84d0e51054e0648172825b29ec23d825c822715fc855411184c20b64104820b191503be3188f3a819f110c25140b5878e2514582409f861a076404f821707de398204fc3fb2361025e1b48fbd012e08b204ac00512cd023629184f080f30444471404f8d76243201fc71f0c11001601f889b000a12e402788d080b33df42c94005800a13dc096851700b10016002885080b3295c29d4005800a027a007c41720a9001602c8005011a2fbc002813f05c201e418988d10a2a12e4007837502262384002805903fa02362e18078801f003c04688df00f20c4c00788e509ea05f430e887e811b0234077800f10d502360ab807980f205ac002813f05c22344433812d0b7a01e402c905b115101e603c8059012a001203cc08d097201e2046c08d06aa04b40a98535116217b443981b1074e05ea04acbef1b3d02364d6800500b207f46cf40758a0e101403a8f1880b3016444640759a2201fc1e981a880b300140468141012a023403a80b500b101d67648005011a050404a8005011a033c3e0807509ea238203ac08d00b2064c03a87ed0e96096445940cf8326023402c80cf1a0a1da441a8be111b5033e04680cf10a2003c002808d02820b8429a872f082e14c40c9805911a2335c2de81b51a260a245ac8e2d1e7e132403f819f02b205920dac08d058a22a20d4c00102b1064e04680590326003c0d48004832702340b581b5011a01640c9835509ea003c002814105c22b2445b88d1232e2ad20dac19309ea003c002808d00b2050417088b711be23441b8817d1bf221fa0c9c193001e001404680590353050442a82730129064e0c9816b0119064e0468059035237c40c941a9801e239404680ef81de00120c9c00f10aa093c45b408d90ce336409f8193011a0844470419383262342046c005011a06a4433407980f200120d4c88d000a14d40d48205012906a609688db0c4e0b1a096c8e3001f003c0da812d00b105f627a85150692001418984b900ea2cdc05181130fce1fb406f83210f4a3b043a582ad0dda0e8c0bf85e504c208c2007c00f0a6a05f40d480050c5a06d20d4c1a905d606d4470835509ea06a446880750fce3b0437685e5000a105c0fc9088836b003c6cf41a9801e3b2204fc03f1135003e04f800f025b3c84002409f801e444c04f800f036a001204fc20f19b204fc002800f0426025404f84f500ea04b443d409f8a1e04fc04f81a88427083c433851911c23fc443d409f9f4e193c09d809f125506d61af8389054e193c5e985570369003e00787af000902fe11a83db0465003e00786e100b2050400280b50562234205ac273019d003e00780bf1135003e05a88e1001e2344433821189ea100a05ac0b511c213d4002813f111a219c1548094816b083c470887b10a202d4205420f9fda236a0ffc2791dd904761b58509023a0b0208ac6bb022907ee131826a83c7142415e40ef8a6203ba0acc53102b1076625b8340821f141c08740bf853e02fa0e7c369163506de0d18f02836b09d40da40ef81de09ba0acc1410f7d00ae0158158835f175c0824197832e2c9c1058c90832f378c4128e2882eb03dc0c6416581a602ea0adc47b0bc5045617489dc821f050c234813a8197043c3dc820e817b11c4216403f807e0012046c5350f9d00fe0ba81e3007e12e403cc21b11a100fe0f180bd09ea0a7c05f80cb0a3214ec3f38ec1007e0a4418a8b8313c21a7407b86eb063e44f201fc0bd09ea032c28c853b0fce3b043f28ebd03c6143c09f808d053e02fc13f803f0a6a204407882e111a2046454d8a5d05260c7c05887fd0dda1bac2f2869d00f22c142648493092a119c1e88a7b036d032e0f18bc7027e02f4046829f017e09fc1c2835d007e032c148831520a220440788b830132) (ReplayFast.packedGroup 6 0x4c2a385490549004e2e782f7039607740f085cd0026035405940138b9e173417581e103ba072c17b82f5084615fc12f9039043638846fb8d6708561c2464b8e2500263d7a10dc1cb03ba0bac2c285830afe16042e685cf0b6e0bec54581af1a26011443e88f511b6086c12d425f8b9e0bdc2918423039607740f085830b02173413f854d0e52097c68982fb151502ce00085230b06112c3a682a1095a033c25780b304fe1ca47b283b31a26280c54542f58b06160417a88db0a0a04fc000857f0ab6157c47085eb1c42380c6288ceb0d1207ec3f981a11d1a39e42d082d513761b4c00442f783ba0bac2c185810b9e0bdc545817108460bee00982f98aea333217bc4230b0a15fc0b880ab035e21ea17ac5750e990bae2e682eb11b50bc603381c118da152c62d42ef9c72152c71442eb82d6173c14588c90b0615fc0d440cb8d5a032a174c17f1a7e04846c242e3973605fc5db41019a3632fc64081011a890b8661f8e430382392a16ccd7f038235d2168c1c10376398a167c10519be00bc62040c98802120c06483e6859b39e462c8d7c85673a8c0bf8e80854b0a947348e810382318a152c2a51cbe06ec62542a580ce07ec62b427f8582385c70e81c11865052e2d982a4810b131c1e3882f013e016c03887fd00323e0c042814a818f148c2808219221a190c13f8725212224ec063815f04161a1430280f905650b2e2858358819f033c3a642c9886a0b22138c97f064e09c2164c677013d0b1e6508cab039e32a20dac031006a06d2162c19b11a108ce51d8233146d0b0616081bb00ce30ba160cc3103f63852123c5d501de167c123909a857b148466d42bb8a9605aa15ac16f02d50a8e40b889112690a66464887b0be62382144c067187909b61ab902e84bb16b44cd42538cde3f5a119c5831a2908ae27f83de844339ac0338e9e83630fa40d8420387fe22fa0fdc3f3117d07661fa88be839f0fc445f41c187de22fa0dec3ed117d06ee1fc88be833712ec45f419387fa22fa0bfc3fb117d05761fb88be817f14bc05f41578bca064a099c3ed1b45044e28482a281df014412940e98cd6044a068c32f02b9032e101816a808301041eb8479056902b614182ca8137160c17f4087815a079a033c3eb117d01660998232808707d41af8385068900766bb88bf07de307a00ac0e90962007400a804312b603bc0dd85b500ce07042c8816b0a46016406c844d09ce176c2b38299083e0064043882105f60f3c0f8819a810f0a642c88043088a460c246819b214a0be40f8405982d6148c2c8804309fe00544ad80ef08021534074801d0b6a019c0bf8059010e159c0658f9311b61c7438a813b08de026c44688e1116621ec2f681fa819716d42c880870ace01640b58523008613fc00a895b01de10042a680e9003a019c0bf87250cda406c046808908de026c44688b3019621ea043c059008600544ad80ef0bb201fa02cc16b0a46164402184ff002a256c07784010a9a03a4258801d0b6a019c02c81bd0bc2177c86a8f5d08d2006404380d10c6a02240ab8f490e81055e46d81571192238430c8850837b159c23387f680b317640d188ef0cda01642338eb881d3007400a804312b6164407481d902d503a600a85910086256c077801d044209b420081c102d6148c074822b099d03a600e90ed02d6148c2c8804309fe00544ad81bb003a08840de85b500ce006423484f10bb6159c12e8327232a3f84244819b02e603a40e7425d9e360974504832b091109b64ad8067086a052c0b580190a4610b423781a3147508860b580150b22010c0e0895b0376007406c81d989fe148c11040d98d02236c0ec8a2b057609b200ec0150086256c09a8289002a010c4ad80ef080206f42c885b5003a04a400a804312b604d406c895b00ce0064527808508ca417a09ac4ff02d504a609a8128857728ac32d86611c690a2623c82a0826b0a2409a40d981b20a8215cc547019d0ace2d382b1819e0f9a156c8b305530c4c44d42a78a9628447e685430dbe32dc35185a70e71085e01b8216825304d42f4812502523032151c6a315cd09e60948a491ae504ce13c8133233d0a566bd8295024a04bc60c429f98ba304c0928c1c852b34d467e8129181d027e04f8413117d09ce2138e6681e703cc139429388e60a82145c451117d05960b290e301750a26091812b024e3042142c7ef0e1109ee35e88be84f331340958c18842f374c10b83d680db008c2b783f5075201b2126c4e32155090628589f6841b01e446842058c0a4364528915080571a2c01541c387560ebc1a241b98a0e13f41ad876b1d8208340a68a2309ce3d420d5c47113bd06762218860831f105c291864f0ec21134063896e831b119475c408f93da0c8c047411b86ea268c3da88350626147c2e08703023606320bac20b2036081451d412d87a6431208dc0f70d660654468411589ae3ee2059c5210759018e28f8174800b00141ec816b0392072c45f8005095e027c177806301663c1c78e895b0192000404640c992520f5a059c1c9039622fc00284af0966027c17780630b6a06e40e180c902de05b405982410082050408a831c81671dfc0a080ab117a02cc220824e822b13fc02f91831d86404c248400585de06f40e184b1000a1d846a986210ec2018c1778f4502323c5c1da902b22c90016002852305de)) (q (ReplayFast.packedGroup 6 0x8e404e8173028212b4430816922a60c3c18e83208067185c8558a2080370cac15d805b065e185c30d836b042e01cc054801b006a00cc0e7432f80b615842ed85d907ce2a147ac908b035a006c01a80a9039f04140e78e7f005634d20e7c579039e39740158d288657169c33b8184864704d4349415b8ace29ec0ad4321864238f2176c2c105120bb400743219c8e073c72242898406051476d416b858205aa110c5a7030907b6232831e815302a4110815d037a39920f5c67705f906360f5801503d90116022818d03820a220c6cc39037638fa0b5c1350319035606a816a809b01340b540c9819205aa178c2f102d50216042816a818f031c0b54233846605aa115c22b02d50c7e558816a857b0af40b543158b7205aa0c7c18f02d50ae615c816a842f085c0b5411b823605aa0bac17502d50a9e153816a822b04540b5425984b205aa128c25102d5095e12b816a849f093c0b5408d811a05aa105c20b02d50846108816a81a7034c0b5417d82fa05aa01fc03f02d5099e133816a843308640b5411f823e05aa189c79d02d50c361a9816a860721dc0b543018ea605aa0f9c1f302d506560ca816a85ff1adc0b542fd866e05aa16ec2dd02d508a6114816a85f742440b542f98aea05aa17bc96502d50bd6761816a85df0ef40b542eb947605aa171c84b02d50b6651b816a85ab28740b542cf9bce05aa160c52102d50ade263816a855713140b5429b8a4605aa145c71f02d509fe38c816a84f314940b5425f8e2a05aa12dc52702d505b60b6816a84ab1c940b542398e4605aa117c71d02d508b62a6816a843b15240b5421b8a8e05aa107c54502d50826282816a840b140c0b542038a0205aa0e3c1bb1d3906e60b58c351c4206ec17741a982d63d6401881ad1e4d068e0b585010c1e0f22016c20d00590686260816a819f033c46441899e4e05aa0b8c17102d5061600985d282df12c40f34163882e14a41024157999a00346ad414783721eda09bc307013d03fe0d1868481ab140c38f854c819f0a2c46d40a99d0e396c0e78e7c812b02540548b9f032627f2054c1bb02ba281204ac2e31401013638f804c804b033c01288db02d61c9404a833702d602a446886ff0da208340b5872501fe12746ca409582d61c940b588a902060252067c02511b60ad4433838102d61c94143862f119213ec44d8eab0129009646484fb06b617ac0128b2f02d605bc43340a982de2172012c8c906b62abc41488350ca61bfc3118627004a02a406788d1041a1b444ee802d1102379442e40cf804a189c31188c906b62abc418853f0bd613ec0a3816b02de1cd43ad886310b2037c044835f1ee225740fa8277070a29640af822d10b63b0c15b81f08153009431388c906b62abc418853f0bd605ac0b78859028e1cd443180e50675009646483810049025619b88d080eb004c358404d8a060a6a017c1410a6201d2016c1570aba0022010c02108c1004e04a801305d6392c2c2801305d602542c08e990b06397c2bf8e930b9a05ac0d48cd5020a00bc026802d01aa320c657402f8b9a16042bf858505d6004c04a802f02d6160c0d480a9019d0356026895281533354130833119ea3a4c74c802c805f0bac04a857f1d2605ac2bf85830352148c04a858505d6041400985cf0ad203545b08b5f1c7a384401781df038e011461d8dfb207235b40908d2501521dec3de87091c92129c1378b1f02f231da054cb5f16c21f0c0c28c9b040200e4055911501521414666841f0945035604a82eb1c4e077c1758583012a173c62b82a5207227ca04ac16b0a960252067c0dd055a0a4477c40958b9e16042c182eb002605ac2ad8575064a266c02c404d8856058a022ce3d1c8a07ec61d4013809a011417581e10b0640e40098c411a5204846b94013809a011425b82eb0afe173c2ad8013012a0bf4166409585d616140f08583059e041404a856901a9004e02680450b0a0bac0f08105012a15fc2c08c5118a6303c10482ab00260622026c58505d607842c182cf020a02540e5857f0b9e157c2b4804d019e314406ac82d0f063ce41e28013802605aa067c04d03f6380473c882d0ef61ef43448e7b089633a40d08a4105aa168473f8fc9054901367298e57188237f441682090ef61ef43448e590896339452085a11cba1d7413c404588fe160c2bf8d110b9e014c00080450099014e2529046808b16140ee857f0b021734196833f008e1bf41178044809b161417581e10b060b3c082809503960774185857f0b9e15a40678179089a08e420f80d52072014c72b8c41009a35ca06ace031c0a196432a4053a072014c6be8c19077e0b62029c4b701be16dc02982030ece04da029c04d19d63a34344859f0f12353479a8cad04aa00e40a78a26809b014c10486551246013410790371d2d02560ee81e105d6160c2e782c1167638746188b3d2072359c0908d1f012a111c0bc409583ba0bac2c181e10b9e0b0470e8b3b1c2a30c481c8d670242347c0e5847f167a0354067823904b60254009896282f311040bc40d58b0607740f085cf05820bac70e8c312072359c0908d1f0afe11fc68840b391660246048888c8027173c21181dd03c20bac2c285830afe160408280b300261e2479a8255040206bc88a82f88167108c2c1857f0b021fec66a821d01562ff40fd854b1965004e2e781e10b06) (q (ReplayFast.packedGroup 6 0x18410f82271e52024a021c417056a05c414d8d4b041600f4021844b0ce5010e0af8acb179e010c06d808c81270e1415a835f01423e1c3008c99179d01ae15a8171015644cc7ef81ff0126099c01d85a500d60ec4060c29d008502a65068f3b0152055c06041ff82e202ac10c8fde805b08e412a8229005907ee79d81e683d7068419141d5801e31820e8c03d05ad071e12288c6838b09fc13c82fe82b715947be87df06520b92027c51b009e084a09bc68501da3c142d68a51001a02341eb4057858e015c0ae8067194902b61418137015904be12a812e8217042c0ad41b98b3216ec7d28708834b069456341499426279c4f789e30aa2285c1428148835f312c0bf8e6c8357105c14d82ae8353016c78281a905d5065e6c181bd1b19009601288e282630a445068cd31ed10096428802511c104be1438684820b016c4dd8f0481eb00f46ad81ab086501de03b80f5057631b403b80f503820aec74940f587760bc407a81fb18a101de0038077020a04bc0778203082e352c09581311b521d34119412b8256352a077c07701de04be5e68b890b0603e2077c10501de395c16882bb1ce503be14d810500ee001c077824f000e055c09a8e8309e206ec2388e9c81df3cec0828077088611040978a0d02ae3a0c0dd8e9d0902120c6f48cf31d4e382c7548d4301de1fbc0a4412f883a110422184d9020a01dc1f081a1025e04c60e38e82825f0a6c1168f3b0b06356c2a7803d04b2094434791831dce19f4118887b032e06ec0d7410580ee311c6328583020a3cec1eb8c27026a003401e8ccd18020b040d09057045a19f40dc8231040e21ea082ca0b000e105c0468471057a0b1462d407780ee041462d815d18a1041615d8c6c80ef05fc03b8131034228340978f3b090604d424084711a7204840bf8193000e2e9470181051d1e0b3415081490b5a33ac3bd8e8d0f7a292a097c007025d04c60bf81931cf104be5d2812a80ef05fc72b405180b600dc0234027835a016c0399083006a04bc0138325039a06240988cbd1a3234a463e810500ee08ec028875f06ed04c6067813118f6019c0d08c7e8263194c4648429084e34b468b8d07197619ac028820711e234ba013cd0d1a6e32fc6958027190104060ef81c51a6e2a7c54e81ad00b634ac8418067190234fc2138131020223247828203137504c60ef81ad00b6420c640844b0312077c0e88d0d1a8a15dc6a180111a8d04be68f8d1d18f2109c0c488c8825711c4046400f801e0b1425b8322801f003c02cc0591d12064c62a405982ba06ec633400f801e066c032819511a1003e00984b70256003c0ee80f9199a105c014824e801f12dc0958ccd05b2003c0a0813f00520edc0b9400f896e04ac16080f9025e080c00784af00b204a403381bb00823122097c4b70256016c8418073006e0622095c09b081e078402d812b2116019c72481311a75026e0978c6101360752097c8c9025e39fc0e08e671ab600f409a82fb196a00442148008825f026c09741d598c231240338c54825f06ec0fd8e5c8137356c04d8f3b001a00f466681d5025e06ec69d41d5826a160c07c8a151852300c6d484410442315463781eb0aee0022095ce41025604c46bb883f1a61050e0a184690865073e09a8465125906d6030874d07ce0ba42ad829b0081009e2be8207004d05be0b18d4a82d70a6c09a822c82cf3a8c73481bd1d0104de008868481eb398c1788e788193168c0c240a981da0f5a03cc069147e05fc11b40478d1a0322018c65b0cce386200dc06105610046107821d05761794000832b00221bc40548137141a059c02d89c11ffa0b141f38f051472103413f867b015e011c0da80bb1eb2234401a80311f62006c02b833301ea26cc464807904e5059e09b8a0d00221bc42c3832b041e087415d8001012a027c79d8dd320c211dc7ae800d1d720a84220867b006609c4468819b154a223209bc0110de2161c195820f043a0aec0008167012a027c79d87991ba6418423b8f5d02d6017c150844104aa19ec30f8271048605cc0ce816e815304dc0548167843a0aec34941378152004437885870656087415d8095013e1e646e9816b07c2017c12a827f0ace187c35382431136238442888b3042a238a054c2c500221bc4195820f043a0aec00080a90ca619b433d8167141a04dc02d83e7039e02ba09bc09f08ee04da0e7ce1d1cf6380411e86531cee2e6c4e081b501763d6401a8031020a25f416341b589e2355c18f841f03a9059e2328693026f387473b8b9b013e3cec8308105054232a411f897c81530aec5cd80110de2161c195820f043a000430b85db09e2161c30b85db14723d7404ec465026d004619582bb0022156c2c4809f00b60be41f34027884e009a02bcca3037a32c2019c40d0c3e176c5b74011802219ec19582bb0066016c04e8daf00ad027612b8a0c80af0aec19580110cda19ec01989c104ae0aec02d828b04aa08741f38ffd04ca015c05d848e80af015c841801a80af03d475d8073210606d40b3908b00ae0c243e3831c8067027c79d8257141a079a00dc97f064e07fa008c32b041e0aec00d809f0f32374c12b8afb00220034782844d019e293c14a401b819e270402d832b043a000400d8ffd13f6420c01a809d0aba00cc256832d133e43c204ecffd057612cc02d89fb006a422c107821d0002) (ReplayFast.packedGroup 6 0x11943be8781002201dc01181ed013e0be40a7803680471e042328023029e00f4115402385361e040f58209045a004403b813f08ca1df406a83e3083e0b2c1b482988027008c09f8001002608241474013853601a401181a1027e0824232877d05fa09fc06a817102da0044009809f07c6017c20f84411e220364115815105ea0a0c1ea834706ca0d0c03582ad096a22d4434806311c9004e14d80690046068417e801100ee04fc10484650efa03540098257006e053c0e88490806f0a6c23281a1102215ac4e8841f1e2208ac4f4829880470a6c1048023045a0354468819b00d2283401b88c9002201dc02080470ce2055c1578cb309ce053c18f404783f6027a020c283053100de14d802300d20824116802d013e0f4400088d1033605b409f808d080a010423480bb022e06d414a402d8ce206aa011c001057601a409f8023001a40e414d893304f5008e03482bb02da008c006827b00ca205c0234023857640e401340219fda012a00fc61516090076247817d08d2447a00ac657048d003e74d800d0c4a3e5463a817f20723aba004c1190011000e0e3800280130adc0064003800604641db8050800704643688d6b1b02002400e8c1f0006003c1e3801f0311003e14d8ad515a6003a001c4230536360456a8ad31986000c007c00f0382361c4998d76800701240d887d10fae429c3aa84610042000c0118d5d016e35dc11d80151ac1007636881191ad6002414d8d81003a3c6419285ad00b6362c1f386670812010c46d401d8012105c00f8189006e3e0c7ac400982321b446b58ad3072e36040048d8b0cce236c12a812f0c8600746bb80ab190a007c66184b115da358200ec63b0d2a03b42b382dd08ce04da004c6d1023236040048d810ba20a1c12a80a9064a0072004c1190da2236c0288239005a0a046b5865f0cca36440748008818322a407d8866817b2ae443340b984b60504046846907a610140c040a784b60a240964079a2ea1132033c11110f5014e4cd800c807301c40378018806b058409c82be8063348c0de8d24804f0b74006c00d1b7a003401881e100720144033824b03c2077c2db800100b60c94841802903120ae401388c902460792018c00d00720004028805b00e6422c841803500ce059c10d80311766266408281db0392165a018c03900a2003402d908b00ce059c10d800100a6048c03c81bd172e390c08281db0d0a00c446d407980720144006805b2116019c0b3821b00022f5c0cf810503b63ab43428e330cbe236a029c0531a65019e0928d3300ce34f2029c1bd1a8d00e60d6800d8172000401c85b7014e014c03c8c57143206f462580bd04360bf423883e709e200342208dd30cfe033a05ecc57037a312c50c80bc80f316dc03c40bd8002014c49940a7807216dc05c8051014e01e60ec817f00f2397a053c5b10b6a16b462b8c71185a31d40de865b18961204639856d037100e601c8c690b4e00e450c8c690172000402881850ca6014c17e874d141a301c61680a7088231c42cf824700ee19e440f8c36814f004c09a82af017a13c201cc0b9014e3a2c01c8483147d00e605c82210ca6169c0298bb3000201440638127147e0b8410d801b02f233bc2268e97083e077471381cb1c0e167c7d18d4d040200e465740a78172014406080a70b4e014c11081c1172e00040638121024e34cc17081d70436374400d8179089a339c73a841f01b601dc2bb88cf194d036e32986790396386c6ff8fa30b3e35341008ca7007300e46eb40c78b4e080c6a584170cd6058c15740a78172029c02840bd88ce2a32053c0a70242014c11082030906000455580db017a19e406340db80a60884101866b018f03d480d40c1838202e40d78079890601e205cc2a5017203040638e8b037631a2063c19302ba315a060c2a501720acc63140b985fa0b640ab40519b06014406380c1017235e456b8ad90b4e0b0c61081bb1b121f8c06d866b0255036e06385a7017235e40608ad915ae0b0c61081bb1b12014c3f18d93017a19e40e9807701ea357c2bb8c86817b02f434140c7818202e46bc8d8d02fe434461040c1856e0b6205cc0b900a2080c06083bb15ae070461085a7035205bc0c240b98182101c05c40c185ba065a05ccd8905ba019a055c667026501460b582dd00a230840bf81c11b1a35e4053c2fd02ad014616e80511af2065c85a8d9500b6420c0f081cd190e35c41828d63084e0b6c45140a1831a027a049c2c105560b8a03ec48505bd01b61678a1106da4534120406b9192428443d85f300ed012e186817280870954171403b84fe271c01d827f02da0a5c4d187b512223af45c9880d11a100ee12a89a6803f01f40b882b5003e02ac8999163014e402c7ef81ff04ce00f401d83b108962f4c021809f0576169487d806b01c6286c0d280b915b2012c090806d152501ae0af80c08087007c0b89163056a3f7c055803b08962f4c0af81f504ee402c035857f01f20ed415d81c3036604a200fc44b008610d420b8203056a05c414d867300c20e14063815f01260dec09c80a1040e15fc07c82a101b6045411c801f075e0edc1da85dd20a220ec78f8128840f080c021843502e20ad414d84170ce6031c0af809306f6028409c809f0576036c1cd82b502e20a8c7b38a1a81b70aec16e801a814307f42d386df05de0a4c04f4093870a)))) (q (q (ReplayFast.packedGroup 6 0x226a007c00511c6236c15a817110ce214482d811f111a238431382d51b9e02c40694003800622cc47182b502e221440bb88e109fa08a435988a910ce03041bc82e711360026002829b06ba05c4428817711c213f411787870712236c181888d06360ee4130828110f617b40f780eb011236941298188800722cc37f82b50006003c00483d907c6000423282f3076e00a2007cf0707b20f8c257800100e50026049800c800b009c14d802100460d3c004801311a20dd400e816d000a098413e86750cf6413c3da87b71d7a3b04400800f1222105c3398da4800b00740158005002e03c400d400580120aec00285d10141005e00d801d0056005c0688365163600b40b6802100460d3c004801311a20954002806f00721ff404080bd005e3e1406e402f8536002412a89c5043a13c423382bb000a17443578a8d099d005e1b28b1b005a00140328016805b00142e8828303161554038806f01ce025a015c01d02da006c0108023069e004c468830b062e2ae4027401d80420dd400d8023000a1744428801d0c4600ac43d82830d021794169830b029500ae011885100120aec002878f0186232200ec02310a213f4010834f0012004c46883750a36006c15d80050e0a20e43b58ec11d9605343b18a2301be1a742f28abd0186276200dc02100460d3c004801311a20aec10e80050ba2009c1ba802b005a200c1cf86230f6e3b0444d82150036179437484370d3a23fc1e3801d013d006e0118021000a174456d868111f20a0c00d88f5033223fa016c2a9004100ae0048255055a05b40108023069e004c468802706ea00142e88ab910060e7c48586230f6e3b040078911159202141e38907121200ac2f28d4a801f008c0108009051600142e8800f231610da013c005038a238a011c00905162382010c00904aa22ca00dc0090cf60a0c15d80050ba22c145c3841b0b2a0292009c3d90009004636f83c2801f0a1c13e8283121e241c48481991239002614d82ff000b001412a82fd000a002402f831907060ca466980050012006c12a8319141a22ea004c29b000a003c02182b504aa0022001c20d0005003e002800f02e20084012400f806e00160098173138a0004002830b01ba0e34007813105590016000801302e6271400d8005001e004415d800d207209743424011800a0a6c01184e7026a08b44e2801302e60004007838d00360a8479f84411b8200440868ccd0d01008e14d8135045a271400981730002003c011803b004d008e00d8553035a016c19287d50061003e14d813508ca06742784005938a008400286d1150e16c40e791270046095a002c29b026a0084007822d0002004c0b989c5003600b40f589d1032a058400285cd0cee19c42a7802f23060c7402281d1037e08c4033400583d6006c04f8079031a0014023402d853604d4010800f045a083400d802d0aa606b402d8325031200c678280110d0100b6016805918c239fc0bf8ea0805b00b404d4027941a006c04f80b9008d003e15d81a10da2083400740238536101478c401b850e006c00981728037006c20c829b003605b4141820304fa05d4337867b1e322054013401b82da0a1c4e28023051600c43f4801b0c76171c33f85e504fa0a1c141826110f623241568851147a1db43cb826d011e07bc441401b8536035414586df040a00844cd801b02d23b6419386d100d20132018c28b05f9008e018828300460a1c4e281a108ca014403e829900ed00c61418023008201dc008840d00a5008e0b6828303be154c0d6818903d60c1c01880230576276402b403185161fa414382ad05161fa404c81df0cfe17941438553035a062402d908b03b605b414182610062232443d885101ca023c44a409980b607ac782403180620402043c2bb04f501f609a917c806704d4019407988ca029a039c20305d901b612f828c80d7068407040698ac6056a032c2b701ad018e101813a80bf09545e24051826a017a025c25f1dbd012609a90d6807f0c54133403d84be42ca01bc28705aa0bbc35182550b0e17dc78a80fe80430714009802080670adc05a402b84c6042200ac17b10f5004e0098015057604fc015806d00fa0a9c0f1827a8057004c00a81a10576008c62c80268047008c2b1855b0b8e16b41f280ad006619fa011c0610e9a112c1f3867f0d0a0a0c2064013853600540d082bb002605b4104813f007e283420b8235080a06ac0c88685089a16c41f2827d102a3f4475d88110872120c05781491265005614d802b041208b4011803707a628340d6802d002a20446d2867b0c1a021a00ac29b0026008c468819b041208b40158037035a31345068c2b07a60f44000817102da04fc0a78433085e028c04c82c90286119c00c8077022e018460d8c05021603f400a8b5b053e19d46194037882e06242a9803c80570a6c0118209045a00dc273802b007a0a6c104822d002205b4183832500b609ac2d6807900e500f614d809f007719c4157402b853600dc0118209045a0044468819b04fe004c1dd8f3b08f211dc0158155035a03bc1b48c4d17fe0924612402b9e76122c2ad826f060e30946088c5f0056075201bc29b00460824116801111a2066c01b829b1e760eec104822d0022035450681ad02ae03bc02081e6806f0a6c104822d063e03c40a78cb30076260a011c29b041208b406a813f03d6) (ReplayFast.packedGroup 5 0xc454838d00220a4408381f103ee03cc4904003800e002c44d816d10a2000446484fb00121ab400188e30622208c11187b501be20d417a82748017001c00188e306ea0004464816d07262142003c0050006238c46d8867000e147c428834d0e92223400088c900ba21ec4028005072e219c00380011192000c46d885111c6037400540078006238c0048007113607a403d88d1020622a2001c00500120e5c065889b001e219c001836d03e60c0444680b3019a22a2001c005001e219c00480cb11360e5c00088c910a2012c18985e5111a02cc366887b0006047446884311151003e00280090196097c00088c911b6117c01e887b10a209a42f782a9011d002600288e1069e236c00088c9157e20cc3a580091b721d1c43388a9111a2ca400a4009800a236c00088c911c217ac004875b00260e92004c16d10a1001e1a4811a80070dac102825f00da01ac2b181b703050006002829b0002105c004810f000601fc6a58da5079607e41e98017028a0cd400c807500b60252001c29b001200040018397000e006c00780b11e32069c4e282348037156c02483d10afe0272007c0050536001c0008009001e3c6431981a7046a29a4535815d14c9003e14d8005000e00040878009003606241e98bcf001e0cd4878807500aa0252007c29b000a0004087818907a62f3c0fc800700120bdc20b86e10006018c12787c911a201841f3800f03fa0dbc59b8989003a04f41d08869028e210200ec0050122000a00dc29b0bca10d400d8063046a005c0d38af3018a25ba00dc4eb01160c7a00bc29b082e018c11a818f100d001e14d8005000e3e9c000810f0012000c1cb88db138a08d405f81a710f63c6413483dd0ffa0dec0b9815322ae00d2003c29b1f4e02241e385e50002002400186130b0e21ec00d85411e32193c4464001800a0024001839705b2000400e860f0e51000603f8003072e27140008007082e093c1624007800a002416c8003072e236c3948017000e183c00e400785361b7c20b82031a96001c12789551eba08940ba4007800a2e6c00386570cc22efc0648bb6803b00140048003072e0b6439486df003a2714046401d800a0a6c001839700120b6439486150de21bcc00b86df082e13ac233816500360f4c3e4906102b2366200dc1890272125200bc00505b2105c7d381a300fe0f1c00f80330de2044c24a813902c9004e00288db0eb6288c39a8089106603943a5889b0e8e061c4464009856e0a6c0018397000200244e289328013001411081a10352021a001c003001222ca007cf0512de2d8a004c00f0422234415a886702ee23840b8885109fa0c0c004888d1462)) (q (ReplayFast.packedGroup 2 0x27c443d8009113629643b487a7010622a415a848710cd0026002800702e22144181888d0002232446d89f110f60d7c11788a105360014003817110a20c0c44680011192236c4f8887b045e1e1c0bb818b06360a0412688d2800f22cc001c005000e002c44d816d10a2002488781410002232446d805d10f6) (q (ReplayFast.packedGroup 1 0x1c11c80011192236c00680f722220f043ba876b147a21ec01f888c800f238c00280070606223400088c902ee238427c88db02e2214411782290d66) (ReplayFast.packedGroup 0 0x188b300020ad40b880070dfe00944338851000a08e416e4005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33389 : (runProg 6 (evenMask 217) (s33389,get4 s33389 0) p33389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h60 h64 h72 h76 h80 h84 h99 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have good : Claims4 f s33389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3797,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,Z6002,Z1095,Z1095⟩,⟨(R u99 Z1846 99),Z6726,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2770,(R Z7605 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4814 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1238 84),Z6178,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u106 Z2176 106),Z6911,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2889 u104 104),(R (R Z7802 u64 64) u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z524,Z5179,Z524,Z524⟩,⟨Z1408,Z6394,Z1408,Z1408⟩,⟨(R u109 Z2357 109),Z7202,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3229⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z5621,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u29 Z1569 29),Z6544,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2550 113),(R Z7375 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3857,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,Z6038,Z1133,Z1133⟩,⟨(R u109 Z1917 109),(R Z6778 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2786,(R Z7662 u104 104),Z2786,Z2786⟩⟩,⟨⟨Z292,(R (R Z4839 u8 8) u72 72),Z292,Z292⟩,⟨Z1309,Z6214,Z1309,Z1309⟩,⟨(R Z2214 u35 35),(R Z6993 u104 104),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R (R Z2970 u42 42) u60 60),Z7821,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u12 Z567 12),Z5421,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1473 29),Z6432,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),Z7231,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3305⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z5705 u60 60) u124 124),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6608 u104 104),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),Z7495,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4751 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1160,Z6082,Z1160,Z1160⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z6840 u104 104),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2822,Z7695,Z2822,Z2822⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4866 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1349,(R Z6262 u104 104),Z1349,Z1349⟩,⟨(R u106 Z2269 106),Z7054,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3038⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5472,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z6468,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7277 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3328⟩,⟨⟨(R u84 Z1019 84),(R (R Z5787 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1735 u33 33),Z6640,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7518,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3632⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4774 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1201,Z6130,Z1201,Z1201⟩,⟨(R Z2056 u8 8),Z6867,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2852,Z7748,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1378,Z6356,Z1378,Z1378⟩,⟨(R u109 Z2319 109),(R Z7110 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 Z755 80),Z5555,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1530 93),(R Z6504 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2511 113),Z7330,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3385⟩,⟨⟨(R u84 Z1035 84),Z5962,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6680,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2720 113),Z7546,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1108,Z6010,Z1108,Z1108⟩,⟨(R u99 Z1853 99),Z6748,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2774,Z7614,Z2774,Z2774⟩⟩,⟨⟨Z247,(R (R Z4820 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1251 u72 72),Z6186,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u106 Z2180 106),Z6946,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2893,(R Z7806 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z551,(R (R Z5232 u60 60) u124 124),Z551,Z551⟩,⟨Z1412,Z6402,Z1412,Z1412⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7207 u104 104),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3258⟩,⟨⟨(R Z908 u17 17),Z5648,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1583 93),Z6552,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2554 113),(R Z7382 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1139,Z6052,Z1139,Z1139⟩,⟨Z1940,Z6804,Z1940,Z1940⟩,⟨Z2802,Z7668,Z2802,Z2802⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1323,Z6224,Z1323,Z1323⟩,⟨(R u99 Z2224 99),(R Z7009 u104 104),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u106 Z2989 106),Z7834,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z574 12),Z5433,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1485 93),Z6440,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7249 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R Z3312 u124 124)⟩,⟨⟨(R Z962 u17 17),(R (R Z5740 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u80 Z1640 80),(R Z6616 u104 104),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2605 113),Z7502,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4756 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1172,Z6090,Z1172,Z1172⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6846,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2830 103),(R Z7710 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1354,Z6274,Z1354,Z1354⟩,⟨(R (R Z2293 u76 76) u124 124),Z7084,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3044⟩,⟨⟨(R Z692 u16 16),(R (R Z5503 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),Z6476,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2477 80),Z7285,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3337⟩,⟨⟨(R u84 Z1023 84),(R (R Z5863 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1750,(R Z6652 u64 64),Z1750,Z1750⟩,⟨(R u84 Z2664 84),Z7525,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3639⟩⟩,⟨⟨⟨Z141,(R (R Z4782 u8 8) u72 72),Z141,Z141⟩,⟨Z1216,Z6142,Z1216,Z1216⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6873 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2861 u64 64),(R Z7753 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u106 Z492 106),Z5071,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1384,Z6364,Z1384,Z1384⟩,⟨(R u109 Z2323 109),(R Z7145 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z776,(R (R Z5584 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1534 93),Z6512,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2522,Z7336,Z2522,Z2522⟩,Z3451⟩,⟨⟨(R u84 Z1039 84),Z5974,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1818,Z6684,Z1818,Z1818⟩,⟨Z2743,Z7552,Z2743,Z2743⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1117,Z6018,Z1117,Z1117⟩,⟨Z1864,Z6757,Z1864,Z1864⟩,⟨Z2778,(R Z7635 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4825 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1281 93),Z6194,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2184 106),Z6952,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2927 113),(R Z7810 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,(R (R Z5282 u60 60) u124 124),Z557,Z557⟩,⟨(R u12 Z1419 12),Z6412,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2365 109),Z7211,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3263⟩,⟨⟨(R u84 Z923 84),Z5661,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1593 93),Z6560,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2558 113),Z7393,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1144,Z6060,Z1144,Z1144⟩,⟨Z1967,(R Z6821 u104 104),Z1967,Z1967⟩,⟨(R Z2811 u39 39),Z7674,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z300,(R (R Z4855 u8 8) u72 72),Z300,Z300⟩,⟨Z1336,Z6240,Z1336,Z1336⟩,⟨(R u99 Z2233 99),Z7016,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R Z2994 u124 124),Z7844,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z5440 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1489 93),(R Z6448 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7255,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u84 Z970 84),Z5752,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u80 Z1649 80),(R Z6624 u104 104),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7508,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1186,Z6108,Z1186,Z1186⟩,⟨Z2042,(R Z6858 u104 104),Z2042,Z2042⟩,⟨Z2835,Z7725,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z6284,Z1358,Z1358⟩,⟨(R u45 Z2304 45),Z7089,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u80 Z712 80),Z5508,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1505 29),Z6484,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),Z7310,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3353⟩,⟨⟨(R u84 Z1027 84),Z5874,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u106 Z1755 106),Z6660,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u84 Z2673 84),(R Z7530 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3689⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4801 u8 8) u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1226 u8 8) u20 20),Z6152,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u106 Z2164 106),(R Z6880 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2871,Z7761,Z2871,Z2871⟩⟩,⟨⟨(R u106 Z504 106),Z5093,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1395,Z6376,Z1395,Z1395⟩,⟨(R u109 Z2328 109),Z7154,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3195⟩,⟨⟨(R u80 Z819 80),Z5593,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1555 29),Z6520,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),(R Z7352 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3458⟩,⟨⟨(R u29 Z1051 29),Z5982,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1832,Z6692,Z1832,Z1832⟩,⟨Z2752,(R Z7556 u64 64),Z2752,Z2752⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3847,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1124,(R Z6026 u64 64),Z1124,Z1124⟩,⟨(R u109 Z1905 109),(R Z6771 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2782,Z7648,Z2782,Z2782⟩⟩,⟨⟨Z282,(R (R Z4834 u8 8) u72 72),Z282,Z282⟩,⟨(R u93 Z1293 93),Z6206,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2188 106),Z6975,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u113 Z2939 113),(R (R Z7816 u64 64) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5307 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u84 Z1444 84),Z6424,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2386 45),(R Z7219 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3298⟩,⟨⟨Z927,(R (R Z5695 u60 60) u124 124),Z927,Z927⟩,⟨Z1611,(R Z6568 u64 64),Z1611,Z1611⟩,⟨(R u49 Z2577 49),Z7490,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,(R Z6072 u104 104),Z1148,Z1148⟩,⟨(R Z1972 u104 104),Z6829,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2818,(R Z7681 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4859 u8 8) u72 72),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1343,Z6248,Z1343,Z1343⟩,⟨(R u12 Z2249 12),Z7039,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3016⟩,⟨⟨Z618,(R (R Z5461 u60 60) u124 124),Z618,Z618⟩,⟨(R u93 Z1493 93),Z6456,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),(R Z7267 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3320⟩,⟨⟨(R Z988 u81 81),(R (R Z5783 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1654,Z6632,Z1654,Z1654⟩,⟨(R Z2649 u60 60),(R Z7514 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4770 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1196,Z6122,Z1196,Z1196⟩,⟨(R (R Z2052 u8 8) u39 39),Z6863,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2844,(R Z7744 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4897 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,(R Z6292 u64 64),Z1368,Z1368⟩,⟨(R u109 Z2315 109),Z7093,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3105⟩,⟨⟨(R Z745 u16 16),(R (R Z5529 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1509 29),(R Z6492 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7316,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3373⟩,⟨⟨(R u84 Z1031 84),Z5954,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z6672 u64 64),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2708 113),(R Z7542 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4809 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1231,Z6160,Z1231,Z1231⟩,⟨(R u106 Z2171 106),Z6905,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2879,(R Z7798 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5112 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1403,Z6384,Z1403,Z1403⟩,⟨(R u45 Z2337 45),Z7176,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3207⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5597,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1565 29),(R Z6532 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),(R Z7361 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3465⟩,⟨⟨(R u93 Z1077 93),Z5990,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R Z6708 u64 64),Z1836,Z1836⟩,⟨Z2763,Z7571,Z2763,Z2763⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1096,Z6004,Z1096,Z1096⟩,⟨(R u99 Z1847 99),Z6729,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2771,(R Z7607 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4815 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1240 84),Z6180,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u106 Z2177 106),Z6918,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2890 u104 104),(R Z7803 u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z531,(R (R Z5190 u60 60) u124 124),Z531,Z531⟩,⟨Z1409,Z6396,Z1409,Z1409⟩,⟨(R u109 Z2358 109),Z7203,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5622 u60 60) u124 124),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u93 Z1580 93),Z6546,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,Z6046,Z1134,Z1134⟩,⟨Z1924,(R Z6798 u104 104),Z1924,Z1924⟩,⟨Z2787,(R Z7663 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z293,(R (R Z4840 u8 8) u72 72),Z293,Z293⟩,⟨Z1316,Z6216,Z1316,Z1316⟩,⟨(R u99 Z2217 99),Z6994,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u106 Z2978 106),(R Z7822 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u12 Z568 12),Z5422,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1474 29),Z6434,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7238,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3306⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z5706 u60 60) u124 124),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6610 u104 104),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),Z7498,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4753 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1161,Z6084,Z1161,Z1161⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6841,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2823 103),(R Z7696 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z343,(R (R Z4867 u8 8) u72 72),Z343,Z343⟩,⟨Z1350,(R Z6264 u104 104),Z1350,Z1350⟩,⟨(R u106 Z2270 106),Z7066,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3041⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5477,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z6470,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2468 80),Z7278,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3331⟩,⟨⟨(R u84 Z1020 84),Z5788,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1736 u33 33) u42 42),Z6644,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7520,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4775 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1203,Z6132,Z1203,Z1203⟩,⟨Z2083,(R Z6868 u64 64),Z2083,Z2083⟩,⟨Z2853,Z7749,Z2853,Z2853⟩⟩,⟨⟨Z465,(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),Z465,Z465⟩,⟨Z1380,Z6358,Z1380,Z1380⟩,⟨(R u109 Z2320 109),Z7111,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 Z756 80),(R (R Z5556 u60 60) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1531 93),Z6506,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),(R Z7331 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3427⟩,⟨⟨(R u84 Z1036 84),Z5964,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6681,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2731,Z7547,Z2731,Z2731⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3816,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1111,Z6012,Z1111,Z1111⟩,⟨(R u99 Z1854 99),Z6752,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2775,Z7618,Z2775,Z2775⟩⟩,⟨⟨Z256,(R (R Z4822 u8 8) u72 72),Z256,Z256⟩,⟨Z1254,Z6188,Z1254,Z1254⟩,⟨(R u106 Z2181 106),Z6948,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u49 Z2895 49),(R (R Z7807 u64 64) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,(R (R Z5244 u60 60) u124 124),Z554,Z554⟩,⟨Z1413,Z6404,Z1413,Z1413⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7208,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3259⟩,⟨⟨(R u84 Z920 84),(R (R Z5650 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1590 93),Z6554,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2555 113),Z7386,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,Z6054,Z1140,Z1140⟩,⟨Z1943,Z6811,Z1943,Z1943⟩,⟨Z2805,Z7669,Z2805,Z2805⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4847 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1327,(R Z6230 u64 64),Z1327,Z1327⟩,⟨Z2225,(R Z7010 u104 104),Z2225,Z2225⟩,⟨Z2990,Z7835,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z575 12),Z5434,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1486 93),Z6442,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),Z7251,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u84 Z967 84),(R (R Z5747 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u80 Z1642 80),(R Z6618 u104 104),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2612 113),(R Z7504 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4758 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1180,Z6094,Z1180,Z1180⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z6847 u64 64),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2831,(R (R Z7711 u64 64) u104 104),Z2831,Z2831⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4874 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1355,Z6276,Z1355,Z1355⟩,⟨(R u45 Z2297 45),Z7085,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3045⟩,⟨⟨(R Z694 u16 16),Z5505,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),Z6478,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2480 80),Z7307,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3339⟩,⟨⟨(R u84 Z1024 84),(R (R Z5869 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1751,Z6654,Z1751,Z1751⟩,⟨Z2666,Z7526,Z2666,Z2666⟩,Z3641⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4783 u8 8) u72 72),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R (R Z1222 u8 8) u20 20),Z6146,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2121 109),Z6876,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,Z7756,Z2867,Z2867⟩⟩,⟨⟨(R u106 Z495 106),Z5088,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1385,(R Z6370 u104 104),Z1385,Z1385⟩,⟨(R u109 Z2324 109),(R Z7147 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 Z806 80),(R (R Z5585 u60 60) u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1535 93),Z6514,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),Z7341,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3452⟩,⟨⟨(R u84 Z1040 84),Z5976,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1829,(R Z6686 u64 64),Z1829,Z1829⟩,⟨Z2748,Z7553,Z2748,Z2748⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1119,Z6020,Z1119,Z1119⟩,⟨(R Z1870 u104 104),Z6760,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2779,Z7638,Z2779,Z2779⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4826 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1286 93),Z6196,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2185 106),Z6953,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2928 113),(R (R Z7811 u64 64) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z558,Z5284,Z558,Z558⟩,⟨(R u12 Z1425 12),(R Z6418 u104 104),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2382,Z7213,Z2382,Z2382⟩,Z3292⟩,⟨⟨(R u84 Z924 84),(R (R Z5669 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1594 93),Z6562,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2574,(R Z7394 u64 64),Z2574,Z2574⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1145,Z6062,Z1145,Z1145⟩,⟨Z1968,Z6822,Z1968,Z1968⟩,⟨(R Z2812 u39 39),(R Z7677 u64 64),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1337,Z6242,Z1337,Z1337⟩,⟨(R u99 Z2235 99),Z7017,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2999,Z7846,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z585 12),Z5441,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1490 93),Z6450,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2424 109),(R Z7256 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3317⟩,⟨⟨(R u84 Z971 84),Z5757,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1650,(R (R Z6626 u64 64) u104 104),Z1650,Z1650⟩,⟨(R u113 Z2616 113),Z7510,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4766 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1190,Z6114,Z1190,Z1190⟩,⟨Z2044,(R Z6860 u104 104),Z2044,Z2044⟩,⟨Z2840,(R Z7741 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4892 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,Z6286,Z1359,Z1359⟩,⟨(R u45 Z2312 45),Z7090,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3049 u124 124)⟩,⟨⟨Z715,Z5522,Z715,Z715⟩,⟨(R u29 Z1506 29),Z6486,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),(R Z7312 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3357⟩,⟨⟨(R u84 Z1028 84),Z5907,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u106 Z1756 106),Z6664,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2675 u124 124),(R Z7539 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4802 u8 8) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1227 u8 8) u20 20),Z6154,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u106 Z2165 106),(R Z6882 u64 64),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2873,(R Z7762 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u106 Z505 106),Z5098,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1396,Z6378,Z1396,Z1396⟩,⟨(R u45 Z2331 45),Z7158,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3199⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z5594,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),Z6524,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),(R Z7354 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3460⟩,⟨⟨(R u29 Z1057 29),Z5984,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1833,Z6694,Z1833,Z1833⟩,⟨Z2754,Z7559,Z2754,Z2754⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨Z35,Z3848,Z35,Z35⟩,⟨Z1127,(R Z6028 u64 64),Z1127,Z1127⟩,⟨(R u109 Z1906 109),Z6772,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2783,(R Z7651 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z283,(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),Z283,Z283⟩,⟨(R u93 Z1299 93),Z6208,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,(R Z6984 u104 104),Z2189,Z2189⟩,⟨Z2942,(R (R Z7817 u64 64) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z562 u76 76),Z5309,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1450 84),Z6426,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2394 45),Z7221,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3299⟩,⟨⟨(R Z934 u81 81),Z5697,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1627 u16 16),(R Z6602 u104 104),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2579 49),Z7491,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,Z6074,Z1154,Z1154⟩,⟨(R Z1974 u104 104),(R Z6831 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2819 103),Z7683,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4862 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1345,Z6252,Z1345,Z1345⟩,⟨(R u12 Z2251 12),Z7043,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3018⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5464,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R Z6462 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7270 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3321⟩,⟨⟨(R u84 Z1016 84),Z5784,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1712,Z6634,Z1712,Z1712⟩,⟨(R (R Z2650 u20 20) u60 60),Z7515,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3618⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4771 u8 8) u72 72),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1197,Z6124,Z1197,Z1197⟩,⟨(R (R Z2053 u8 8) u39 39),Z6864,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2846,(R Z7745 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,Z6350,Z1369,Z1369⟩,⟨(R u109 Z2316 109),(R Z7094 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z746 u16 16),Z5542,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1510 29),Z6494,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),Z7317,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3375⟩,⟨⟨(R u84 Z1032 84),Z5956,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6674,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2713 113),(R Z7543 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1232 84),Z6162,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u106 Z2172 106),Z6907,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2881,(R Z7799 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5145 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1404,Z6386,Z1404,Z1404⟩,⟨(R u45 Z2338 45),Z7177,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3208⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5605 u60 60) u124 124),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),(R Z6538 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),(R Z7370 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩,⟨⟨(R u93 Z1082 93),Z5992,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R Z6712 u64 64),Z1837,Z1837⟩,⟨Z2764,(R Z7580 u104 104),Z2764,Z2764⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1098,Z6006,Z1098,Z1098⟩,⟨(R u99 Z1848 99),Z6741,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2772,(R Z7608 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4816 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1242,Z6182,Z1242,Z1242⟩,⟨(R u106 Z2178 106),Z6930,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2891 u104 104),(R Z7804 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z538,(R (R Z5191 u60 60) u124 124),Z538,Z538⟩,⟨Z1410,(R Z6398 u64 64),Z1410,Z1410⟩,⟨(R u109 Z2359 109),Z7204,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5623,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1581 93),Z6548,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),Z7377,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1135,Z6048,Z1135,Z1135⟩,⟨Z1936,Z6799,Z1936,Z1936⟩,⟨Z2791,(R Z7665 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4844 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1321,Z6218,Z1321,Z1321⟩,⟨(R u99 Z2220 99),Z6995,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2979,Z7825,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z569 12),Z5427,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1483 29),Z6436,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2411 109),(R Z7240 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3310⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5716,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6612 u104 104),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z7500 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3564⟩⟩,⟨⟨⟨Z87,(R (R Z4754 u8 8) u72 72),Z87,Z87⟩,⟨Z1165,Z6086,Z1165,Z1165⟩,⟨(R u103 Z2019 103),Z6842,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2827 103),(R Z7705 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4871 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1352,Z6270,Z1352,Z1352⟩,⟨Z2273,Z7082,Z2273,Z2273⟩,Z3042⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5478 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z6472,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2471 80),Z7279,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3333⟩,⟨⟨(R u84 Z1021 84),(R (R Z5811 u60 60) u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1737 u33 33) u42 42),Z6648,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨Z2660,(R Z7523 u104 104),Z2660,Z2660⟩,Z3635⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4780 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1205,(R Z6138 u104 104),Z1205,Z1205⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6869,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2856,Z7751,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4903 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1381,Z6360,Z1381,Z1381⟩,⟨(R u109 Z2321 109),(R Z7129 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 Z757 80),(R (R Z5574 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1532 93),Z6508,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2515 113),Z7333,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3434⟩,⟨⟨(R u84 Z1037 84),Z5966,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6682,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2734,Z7548,Z2734,Z2734⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z6014,Z1114,Z1114⟩,⟨Z1858,Z6753,Z1858,Z1858⟩,⟨Z2776,Z7625,Z2776,Z2776⟩⟩,⟨⟨Z265,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),Z265,Z265⟩,⟨(R u29 Z1255 29),Z6190,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2182 106),Z6949,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u49 Z2908 49),(R Z7808 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z555,(R (R Z5255 u60 60) u124 124),Z555,Z555⟩,⟨Z1414,Z6408,Z1414,Z1414⟩,⟨(R u109 Z2363 109),Z7209,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3260⟩,⟨⟨(R u84 Z921 84),Z5653,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1591 93),Z6556,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2556 113),(R Z7387 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,Z6056,Z1142,Z1142⟩,⟨Z1956,(R Z6817 u64 64),Z1956,Z1956⟩,⟨Z2809,(R Z7672 u64 64),Z2809,Z2809⟩⟩,⟨⟨Z298,(R (R Z4848 u8 8) u72 72),Z298,Z298⟩,⟨Z1328,(R Z6232 u64 64),Z1328,Z1328⟩,⟨(R u99 Z2229 99),(R Z7011 u104 104),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u106 Z2991 106),(R Z7839 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u12 Z579 12),Z5438,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1487 93),Z6444,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),Z7252,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3314⟩,⟨⟨(R u84 Z968 84),(R (R Z5750 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u80 Z1646 80),(R Z6620 u104 104),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7505,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4763 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,(R Z6100 u64 64),Z1181,Z1181⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6856 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2832 103),(R Z7717 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4875 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,Z6278,Z1356,Z1356⟩,⟨(R u45 Z2298 45),(R Z7087 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3046 u124 124)⟩,⟨⟨(R Z695 u16 16),(R (R Z5506 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),Z6480,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2482 u104 104),Z7308,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3351⟩,⟨⟨(R u84 Z1025 84),Z5871,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u106 Z1752 106),Z6656,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u84 Z2667 84),Z7527,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3660⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4799 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1223 u20 20),Z6148,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 Z2122 109),(R Z6877 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2868,(R Z7758 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z502,Z5089,Z502,Z502⟩,⟨Z1392,(R Z6372 u104 104),Z1392,Z1392⟩,⟨(R u109 Z2325 109),(R Z7148 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 Z807 80),Z5587,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1536 93),Z6516,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2524 49),(R Z7345 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3455⟩,⟨⟨(R u84 Z1041 84),Z5978,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1830,(R Z6688 u64 64),Z1830,Z1830⟩,⟨Z2749,Z7554,Z2749,Z2749⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1120,Z6022,Z1120,Z1120⟩,⟨(R (R Z1894 u33 33) u39 39),Z6767,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2780,(R Z7644 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4827 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),(R Z6202 u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2186 106),Z6971,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2933 113),(R Z7813 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5300 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1440,(R Z6420 u104 104),Z1440,Z1440⟩,⟨(R u45 Z2383 45),(R Z7214 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3293⟩,⟨⟨(R u84 Z925 84),Z5671,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1595 93),Z6564,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2575,(R Z7397 u64 64),Z2575,Z2575⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,Z6064,Z1146,Z1146⟩,⟨Z1969,Z6824,Z1969,Z1969⟩,⟨(R u103 Z2816 103),Z7678,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4857 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1341,Z6244,Z1341,Z1341⟩,⟨Z2238,Z7020,Z2238,Z2238⟩,Z3011⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5442,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1491 93),Z6452,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,(R Z7265 u104 104),Z2435,Z2435⟩,Z3318⟩,⟨⟨Z979,Z5759,Z979,Z979⟩,⟨(R u80 Z1651 80),(R (R Z6628 u64 64) u104 104),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7511 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4767 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,Z6118,Z1193,Z1193⟩,⟨Z2047,(R Z6861 u104 104),Z2047,Z2047⟩,⟨Z2841,(R Z7742 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,Z6288,Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z7091,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3050 u124 124)⟩,⟨⟨Z722,Z5523,Z722,Z722⟩,⟨(R u29 Z1507 29),Z6488,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2495 49),Z7313,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3359⟩,⟨⟨(R u84 Z1029 84),Z5935,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u106 Z1758 106),Z6668,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2682 49),(R Z7540 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3694⟩⟩,⟨⟨⟨Z194,(R (R Z4803 u8 8) u72 72),Z194,Z194⟩,⟨(R u84 Z1228 84),Z6156,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u106 Z2166 106),(R Z6883 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2875,(R Z7765 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5099 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1400,Z6380,Z1400,Z1400⟩,⟨(R u45 Z2332 45),Z7165,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3205⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z5595 u60 60) u124 124),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1557 29),Z6528,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),Z7358,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3462⟩,⟨⟨(R u93 Z1070 93),Z5986,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z6696,Z1834,Z1834⟩,⟨Z2757,Z7562,Z2757,Z2757⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,Z6030,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6775,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2784,(R Z7660 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z290,(R (R Z4836 u8 8) u72 72),Z290,Z290⟩,⟨(R Z1304 u81 81),Z6210,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2199,Z6987,Z2199,Z2199⟩,⟨Z2946,Z7818,Z2946,Z2946⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5310 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6428,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2395 45),Z7228,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3300⟩,⟨⟨Z936,(R (R Z5702 u60 60) u124 124),Z936,Z936⟩,⟨(R Z1628 u64 64),(R Z6604 u104 104),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2586 49),(R Z7493 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,Z6078,Z1155,Z1155⟩,⟨Z1975,Z6832,Z1975,Z1975⟩,⟨Z2820,(R Z7689 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z340,(R (R Z4864 u8 8) u72 72),Z340,Z340⟩,⟨Z1347,Z6254,Z1347,Z1347⟩,⟨(R u12 Z2260 12),(R Z7045 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5469,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),(R Z6464 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7271 u64 64) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3325⟩,⟨⟨(R u84 Z1017 84),Z5785,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1733 u33 33) u42 42),Z6636,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R Z2651 u20 20),Z7516,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4772 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1198,Z6126,Z1198,Z1198⟩,⟨(R (R Z2054 u8 8) u39 39),Z6865,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2847,(R Z7746 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z455,(R (R Z4899 u8 8) u72 72),Z455,Z455⟩,⟨Z1370,Z6352,Z1370,Z1370⟩,⟨(R u109 Z2317 109),(R Z7099 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z747 u16 16),(R (R Z5548 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1527 93),Z6496,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),Z7318,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3382⟩,⟨⟨(R u84 Z1033 84),Z5958,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6676,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2714 113),(R Z7544 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4811 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1234 84),Z6164,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u106 Z2174 106),(R Z6909 u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2884,(R Z7800 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u12 Z519 12),Z5148,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1406,Z6388,Z1406,Z1406⟩,⟨(R u45 Z2339 45),(R Z7180 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3209⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5613,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),(R Z6540 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),(R Z7372 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩,⟨⟨(R u93 Z1083 93),(R Z5998 u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,(R Z6723 u104 104),Z1838,Z1838⟩,⟨Z2768,(R Z7589 u104 104),Z2768,Z2768⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3811,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1107,Z6008,Z1107,Z1107⟩,⟨(R u99 Z1852 99),(R Z6747 u64 64),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2773,(R (R Z7611 u64 64) u104 104),Z2773,Z2773⟩⟩,⟨⟨Z244,(R (R Z4817 u8 8) u72 72),Z244,Z244⟩,⟨(R u84 Z1245 84),Z6184,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u106 Z2179 106),(R Z6931 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2892 u104 104),(R Z7805 u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z550,(R (R Z5219 u60 60) u124 124),Z550,Z550⟩,⟨Z1411,(R Z6400 u64 64),Z1411,Z1411⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7205,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3242⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5647 u60 60) u124 124),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1582 93),Z6550,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),Z7381,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1137,Z6050,Z1137,Z1137⟩,⟨Z1937,Z6801,Z1937,Z1937⟩,⟨Z2796,(R (R Z7666 u64 64) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4845 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1322,Z6220,Z1322,Z1322⟩,⟨(R u99 Z2223 99),(R Z7000 u64 64),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u106 Z2982 106),Z7833,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z5428 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1484 93),Z6438,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),Z7241,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5722 u60 60) u124 124),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u80 Z1638 80),(R Z6614 u104 104),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7501,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3572⟩⟩,⟨⟨⟨Z88,(R (R Z4755 u8 8) u72 72),Z88,Z88⟩,⟨Z1167,Z6088,Z1167,Z1167⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6843,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u103 Z2829 103),(R Z7706 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4872 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1353,Z6272,Z1353,Z1353⟩,⟨(R u106 Z2279 106),Z7083,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3043⟩,⟨⟨Z671,(R (R Z5500 u60 60) u124 124),Z671,Z671⟩,⟨Z1500,Z6474,Z1500,Z1500⟩,⟨(R u80 Z2474 80),(R Z7282 u64 64),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3335⟩,⟨⟨(R u84 Z1022 84),(R (R Z5815 u60 60) u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u106 Z1749 106),(R Z6650 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u84 Z2661 84),Z7524,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3637⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1210,(R Z6140 u104 104),Z1210,Z1210⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6872,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2859,Z7752,Z2859,Z2859⟩⟩,⟨⟨Z491,(R (R Z5070 u60 60) u124 124),Z491,Z491⟩,⟨Z1383,Z6362,Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R Z7136 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 Z758 80),(R (R Z5578 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1533 93),Z6510,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7335 u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3439⟩,⟨⟨(R u84 Z1038 84),Z5968,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6683,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2736,Z7550,Z2736,Z2736⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1116,Z6016,Z1116,Z1116⟩,⟨Z1860,(R Z6756 u104 104),Z1860,Z1860⟩,⟨Z2777,Z7633,Z2777,Z2777⟩⟩,⟨⟨Z267,(R (R Z4824 u8 8) u72 72),Z267,Z267⟩,⟨(R Z1278 u17 17),Z6192,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u106 Z2183 106),(R Z6951 u104 104),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2921 113),(R Z7809 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z556,(R (R Z5265 u60 60) u124 124),Z556,Z556⟩,⟨(R u12 Z1416 12),Z6410,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2364 109),Z7210,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3261⟩,⟨⟨(R u84 Z922 84),(R (R Z5660 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1592 93),Z6558,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),Z7390,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1143,Z6058,Z1143,Z1143⟩,⟨Z1957,Z6819,Z1957,Z1957⟩,⟨(R Z2810 u39 39),Z7673,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4850 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1335,Z6238,Z1335,Z1335⟩,⟨(R u99 Z2230 99),(R (R Z7015 u64 64) u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u106 Z2992 106),(R Z7842 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u12 Z580 12),Z5439,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1488 93),(R Z6446 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7253,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u84 Z969 84),(R (R Z5751 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u80 Z1648 80),(R Z6622 u104 104),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2614 113),Z7506,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4764 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1184,Z6106,Z1184,Z1184⟩,⟨Z2041,(R Z6857 u104 104),Z2041,Z2041⟩,⟨(R u103 Z2833 103),(R Z7722 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4890 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1357,Z6280,Z1357,Z1357⟩,⟨(R u45 Z2301 45),Z7088,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u80 Z708 80),(R (R Z5507 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1504 29),Z6482,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),Z7309,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3352⟩,⟨⟨(R u84 Z1026 84),(R (R Z5872 u60 60) u124 124),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u106 Z1753 106),Z6658,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2670 84),Z7528,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3661⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4800 u8 8) u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6150,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2128 109),Z6879,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2870,Z7760,Z2870,Z2870⟩⟩,⟨⟨(R u106 Z503 106),Z5092,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1394,Z6374,Z1394,Z1394⟩,⟨(R u109 Z2326 109),(R (R Z7151 u64 64) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3183⟩,⟨⟨(R u80 Z813 80),Z5588,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1554 29),Z6518,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),Z7346,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3456⟩,⟨⟨(R u29 Z1044 29),Z5980,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z6690,Z1831,Z1831⟩,⟨Z2750,Z7555,Z2750,Z2750⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1122,Z6024,Z1122,Z1122⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6768,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2781,Z7645,Z2781,Z2781⟩⟩,⟨⟨Z281,(R (R Z4828 u8 8) u72 72),Z281,Z281⟩,⟨(R u93 Z1292 93),(R Z6204 u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2187 106),(R Z6974 u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2934 113),(R (R Z7814 u64 64) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z560 u76 76),Z5302,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u84 Z1441 84),Z6422,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2385 45),Z7217,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3294⟩,⟨⟨Z926,Z5694,Z926,Z926⟩,⟨Z1606,(R Z6566 u64 64),Z1606,Z1606⟩,⟨(R u49 Z2576 49),Z7489,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1147,(R Z6070 u104 104),Z1147,Z1147⟩,⟨(R Z1971 u104 104),(R Z6828 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2817,Z7680,Z2817,Z2817⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4858 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1342,Z6246,Z1342,Z1342⟩,⟨Z2242,Z7029,Z2242,Z2242⟩,Z3012⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5451 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1492 93),Z6454,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u64 64),(R Z7266 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3319⟩,⟨⟨Z981,(R (R Z5776 u60 60) u124 124),Z981,Z981⟩,⟨(R u80 Z1652 80),Z6630,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2628,Z7512,Z2628,Z2628⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4769 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1195,Z6120,Z1195,Z1195⟩,⟨(R Z2051 u39 39),(R (R Z6862 u64 64) u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2843,(R Z7743 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4896 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,(R Z6290 u64 64),Z1363,Z1363⟩,⟨(R u109 Z2314 109),Z7092,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3051⟩,⟨⟨Z724,Z5526,Z724,Z724⟩,⟨(R u29 Z1508 29),(R Z6490 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2496 49),Z7314,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3372⟩,⟨⟨(R u84 Z1030 84),Z5938,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1761 u97 97),(R Z6670 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2694 49),(R Z7541 u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4804 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1229,Z6158,Z1229,Z1229⟩,⟨(R u106 Z2170 106),Z6903,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2877,(R Z7797 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z512,Z5105,Z512,Z512⟩,⟨Z1401,Z6382,Z1401,Z1401⟩,⟨(R u45 Z2333 45),Z7174,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3206⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5596,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1564 29),(R Z6530 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z7360,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3463⟩,⟨⟨(R u93 Z1076 93),Z5988,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,(R Z6700 u64 64),Z1835,Z1835⟩,⟨Z2762,(R Z7570 u104 104),Z2762,Z2762⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3855,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1131,Z6034,Z1131,Z1131⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6777,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2785,(R Z7661 u104 104),Z2785,Z2785⟩⟩,⟨⟨Z291,(R (R Z4838 u8 8) u72 72),Z291,Z291⟩,⟨Z1307,Z6212,Z1307,Z1307⟩,⟨Z2212,(R Z6991 u64 64),Z2212,Z2212⟩,⟨Z2953,Z7820,Z2953,Z2953⟩⟩,⟨⟨Z564,(R (R Z5311 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1468 29),Z6430,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2398 45),(R Z7230 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3304⟩,⟨⟨Z953,Z5704,Z953,Z953⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6606 u104 104),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),Z7494,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,Z6080,Z1158,Z1158⟩,⟨(R Z1976 u104 104),(R Z6838 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2821 103),Z7690,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1348,Z6256,Z1348,Z1348⟩,⟨(R (R Z2263 u42 42) u60 60),Z7047,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,Z3037⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5470 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z6466,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7272,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3326⟩,⟨⟨(R u84 Z1018 84),(R (R Z5786 u60 60) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1734 u33 33) u42 42),Z6638,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7517,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4773 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1199,Z6128,Z1199,Z1199⟩,⟨(R (R Z2055 u8 8) u39 39),Z6866,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2850,(R (R Z7747 u64 64) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z459,(R (R Z4900 u8 8) u72 72),Z459,Z459⟩,⟨Z1375,Z6354,Z1375,Z1375⟩,⟨(R u109 Z2318 109),Z7100,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z748 u16 16),Z5550,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1528 93),(R Z6502 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),(R Z7319 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3384⟩,⟨⟨(R u84 Z1034 84),Z5960,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u99 Z1799 99),Z6678,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2719 113),(R (R Z7545 u64 64) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4812 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1236,(R Z6168 u64 64),Z1236,Z1236⟩,⟨(R u106 Z2175 106),Z6910,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2887 u104 104),(R Z7801 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5162 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1407,Z6392,Z1407,Z1407⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7181,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3211⟩,⟨⟨Z883,(R (R Z5614 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 Z1568 29),Z6542,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),(R Z7373 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3491⟩,⟨⟨(R Z1091 u81 81),(R Z6000 u104 104),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1843 u35 35),Z6724,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2769,(R Z7596 u64 64),Z2769,Z2769⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33389 ok33389)
